/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.SchauderEstimate

/-!
# $N$-Particle Yukawa–Coulomb Bounds on `Config N`

Under standard Lean axioms, single-particle, pair, $L^\infty$, Lipschitz, and exponentially
weighted Yukawa–Coulomb
estimates for multi-center $N$-particle Coulomb potentials on `Config N` (building on
`SchauderEstimate.lean`).

## Main declarations

* `integral_heatKernel_config_singleParticle`, `integral_heatKernel_config_nuclear`,
  `integral_yukawaKernel_config_nuclear`, `integral_heatKernel_config_pair`,
  `integral_yukawaKernel_config_pair`: exact marginalization and nuclear/pair heat- and
  Yukawa–Coulomb estimates on `Config N`.
* `coulombWeight`, `coulombWeight_nonneg`, `integral_yukawaKernel_mul_abs_coulombPotential_le`,
  `integral_yukawaKernel_mul_abs_coulombPotentialWithout_le`,
  `abs_integral_yukawaKernel_mul_coulombPotential_sub_le`,
  `integral_yukawaKernel_mul_abs_coulombPotential_exp_le`: $N$-particle Yukawa–Coulomb
  $L^\infty$, Lipschitz, and exponentially weighted estimates.

## Source correspondence

standard Lean axioms Layer 3 $N$-particle Coulomb–Yukawa bounds supporting Kato (1957)
Lipschitz regularity
and Fournais–Sørensen (2018) single-particle derivative bounds (cf. Sobolev 2020, Theorem 3.1).
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

/-! ### $N$-Particle Yukawa–Coulomb and Kernel-Difference Bounds on `Config N` -/

section NParticle

/-- Orthogonal 45-degree rotation of particles `j` and `k` (`j ≠ k`): maps
`(x j, x k) ↦ (2^{-1/2} (x j - x k), 2^{-1/2} (x j + x k))` while fixing all other particles. -/
private def pairOrthoEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) : Config N ≃ₗᵢ[ℝ] Config N where
  toFun x := WithLp.toLp 2 fun i ↦
    if i = j then (√2)⁻¹ • (x j - x k)
    else if i = k then (√2)⁻¹ • (x j + x k) else x i
  invFun z := WithLp.toLp 2 fun i ↦
    if i = j then (√2)⁻¹ • (z k + z j)
    else if i = k then (√2)⁻¹ • (z k - z j) else z i
  map_add' _ _ := by
    ext i a; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp <;> ring
  map_smul' _ _ := by
    ext i a; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp <;> ring
  left_inv x := by
    have hs : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
    have hsq : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
    ext i a; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hjk.symm, WithLp.ofLp_smul, WithLp.ofLp_add,
        WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hs]; rw [hsq]; ring
    · by_cases hik : i = k
      · subst hik; simp only [hjk.symm, ↓reduceIte, WithLp.ofLp_smul, WithLp.ofLp_add,
          WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hs]; rw [hsq]; ring
      · simp [hij, hik]
  right_inv z := by
    have hs : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
    have hsq : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
    ext i a; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hjk.symm, WithLp.ofLp_smul, WithLp.ofLp_add,
        WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hs]; rw [hsq]; ring
    · by_cases hik : i = k
      · subst hik; simp only [hjk.symm, ↓reduceIte, WithLp.ofLp_smul, WithLp.ofLp_add,
          WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hs]; rw [hsq]; ring
      · simp [hij, hik]
  norm_map' x := by
    set z : Config N := WithLp.toLp 2 fun i ↦
      if i = j then (√2)⁻¹ • (x j - x k)
      else if i = k then (√2)⁻¹ • (x j + x k) else x i
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ z, PiLp.norm_sq_eq_of_L2 _ x]
      have hpair : ‖z j‖ ^ 2 + ‖z k‖ ^ 2 = ‖x j‖ ^ 2 + ‖x k‖ ^ 2 := by
        have hzj : ‖z j‖ ^ 2 = (1 / 2 : ℝ) * ‖x j - x k‖ ^ 2 := by
          change ‖(if j = j then _ else _)‖ ^ 2 = _
          simp only [↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg 2)),
            mul_pow, inv_pow, sq_sqrt zero_le_two]; ring
        have hzk : ‖z k‖ ^ 2 = (1 / 2 : ℝ) * ‖x j + x k‖ ^ 2 := by
          change ‖(if k = j then _ else if k = k then _ else _)‖ ^ 2 = _
          simp only [hjk.symm, ↓reduceIte, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg 2)), mul_pow, inv_pow,
            sq_sqrt zero_le_two]; ring
        rw [hzj, hzk, norm_add_sq_real, norm_sub_sq_real]; ring
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖z i‖ ^ 2) (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) (fun i ↦ ‖z i‖ ^ 2)
          (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖x i‖ ^ 2) (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) (fun i ↦ ‖x i‖ ^ 2)
          (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
        ← add_assoc, ← add_assoc, hpair]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      change ‖(if i = j then _ else if i = k then _ else x i)‖ ^ 2 = ‖x i‖ ^ 2
      simp [hij, hik]
    change ‖z‖ = ‖x‖; nlinarith [norm_nonneg z, norm_nonneg x]

private theorem heatKernel_splitParticle {N : ℕ} (j : Fin N) {t : ℝ} (ht : 0 < t) (z : Config N) :
    heatKernel t z = heatKernel t (z j) * heatKernel t ((splitParticleEquiv j z).snd) := by
  have hnorm : ‖z‖ ^ 2 = ‖z j‖ ^ 2 + ‖(splitParticleEquiv j z).snd‖ ^ 2 := by
    have h1 := (splitParticleEquiv j).norm_map z
    rw [← h1, WithLp.prod_norm_sq_eq_of_L2, splitParticleEquiv_apply_fst]
  have hfin : (Module.finrank ℝ (Config N) : ℝ) =
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) +
      (Module.finrank ℝ (PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)) : ℝ) := by
    exact_mod_cast ((splitParticleEquiv j).toLinearEquiv.finrank_eq.trans
      (by rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]))
  simp only [heatKernel_apply, hnorm, hfin]
  rw [show -((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) +
        (Module.finrank ℝ (PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦
          EuclideanSpace ℝ (Fin 3)) : ℝ)) / 2 =
      -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 +
      -(Module.finrank ℝ (PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦
        EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 by ring,
    rpow_add (by positivity : 0 < 4 * π * t),
    show -(‖z j‖ ^ 2 + ‖(splitParticleEquiv j z).snd‖ ^ 2) / (4 * t) =
      -‖z j‖ ^ 2 / (4 * t) + -‖(splitParticleEquiv j z).snd‖ ^ 2 / (4 * t) by ring,
    Real.exp_add]
  ring

/-- Marginalizing `heatKernel t (x - y) * f (y j)` over particles `i ≠ j` reduces it to 3D. -/
theorem integral_heatKernel_config_singleParticle {N : ℕ} (j : Fin N) {t : ℝ} (ht : 0 < t)
    (x : Config N) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable (fun u : EuclideanSpace ℝ (Fin 3) ↦ heatKernel t (x j - u) * f u) volume) :
    Integrable (fun y : Config N ↦ heatKernel t (x - y) * f (y j)) volume ∧
    (∫ y : Config N, heatKernel t (x - y) * f (y j)) =
      ∫ u : EuclideanSpace ℝ (Fin 3), heatKernel t (x j - u) * f u := by
  let E_j := PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)
  let Φ : Config N ≃ₜ EuclideanSpace ℝ (Fin 3) × E_j :=
    (splitParticleEquiv j).toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3)) E_j).toHomeomorph
  have hmp : MeasurePreserving Φ.toMeasurableEquiv volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) E_j).comp
      (measurePreserving_splitParticleEquiv j)
  have : (volume : Measure E_j).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq⟩
  let q : E_j := (splitParticleEquiv j x).snd
  have hK_int : Integrable (fun w : E_j ↦ heatKernel t (q - w)) volume :=
    (integrable_heatKernel ht).comp_sub_left q
  have hK_val : (∫ w : E_j, heatKernel t (q - w)) = 1 := by
    rw [integral_sub_left_eq_self (heatKernel t) volume q, integral_heatKernel ht]
  have hcomp : (fun y : Config N ↦ heatKernel t (x - y) * f (y j)) =
      (fun p : EuclideanSpace ℝ (Fin 3) × E_j ↦
        (heatKernel t (x j - p.1) * f p.1) * heatKernel t (q - p.2)) ∘
        Φ.toMeasurableEquiv := by
    ext y
    have hΦ : Φ.toMeasurableEquiv y = (y j, (splitParticleEquiv j y).snd) :=
      Prod.ext (splitParticleEquiv_apply_fst j y) rfl
    simp only [Function.comp_apply, hΦ]
    rw [heatKernel_splitParticle j ht (x - y)]
    have h1 : (x - y) j = x j - y j := rfl
    have h2 : (splitParticleEquiv j (x - y)).snd = q - (splitParticleEquiv j y).snd := by
      rw [map_sub]; rfl
    rw [h1, h2]; ring
  rw [hcomp]
  refine ⟨(hmp.integrable_comp_emb Φ.toMeasurableEquiv.measurableEmbedding).mpr
      (hf.mul_prod hK_int), ?_⟩
  rw [Function.comp_def,
    hmp.integral_comp (g := fun p : EuclideanSpace ℝ (Fin 3) × E_j ↦
      (heatKernel t (x j - p.1) * f p.1) * heatKernel t (q - p.2))
      Φ.toMeasurableEquiv.measurableEmbedding,
    Measure.volume_eq_prod,
    integral_prod_mul (fun u ↦ heatKernel t (x j - u) * f u) (fun w ↦ heatKernel t (q - w)),
    hK_val, mul_one]

/-- Exact nuclear heat–Coulomb integral on `Config N` and its uniform `(π t)^(-1/2)` bound. -/
theorem integral_heatKernel_config_nuclear {N : ℕ} (j : Fin N) (a : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : 0 < t) (x : Config N) :
    Integrable (fun y : Config N ↦ heatKernel t (x - y) * ‖y j - a‖⁻¹) volume ∧
    (∫ y : Config N, heatKernel t (x - y) * ‖y j - a‖⁻¹) =
      ∫ v : EuclideanSpace ℝ (Fin 3), heatKernel t ((x j - a) - v) * ‖v‖⁻¹ ∧
    (∫ y : Config N, heatKernel t (x - y) * ‖y j - a‖⁻¹) ≤ (π * t) ^ (-1 / 2 : ℝ) := by
  obtain ⟨h3int, _, _, h3le⟩ := integral_heatKernel_three_inv_norm ht (x j - a)
  have hshift : Integrable (fun u : EuclideanSpace ℝ (Fin 3) ↦
      heatKernel t (x j - u) * ‖u - a‖⁻¹) volume :=
    (h3int.comp_sub_right a).congr (ae_of_all _ fun u ↦ by simp [sub_sub_sub_cancel_right])
  obtain ⟨hint, heq⟩ := integral_heatKernel_config_singleParticle j ht x hshift
  have heq2 : (∫ u : EuclideanSpace ℝ (Fin 3), heatKernel t (x j - u) * ‖u - a‖⁻¹) =
      ∫ v : EuclideanSpace ℝ (Fin 3), heatKernel t ((x j - a) - v) * ‖v‖⁻¹ := by
    rw [← integral_sub_right_eq_self (fun v : EuclideanSpace ℝ (Fin 3) ↦
      heatKernel t ((x j - a) - v) * ‖v‖⁻¹) a]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [sub_sub_sub_cancel_right])
  exact ⟨hint, heq.trans heq2, (heq.trans heq2) ▸ h3le⟩

/-- Exact nuclear Yukawa–Coulomb integral on `Config N`: equals
`λ⁻¹ yukawaCoulombAux (λ ‖x j - a‖)` and is uniformly bounded by `λ⁻¹`. -/
theorem integral_yukawaKernel_config_nuclear {N : ℕ} (j : Fin N) (a : EuclideanSpace ℝ (Fin 3))
    {lam : ℝ} (hlam : 0 < lam) (x : Config N) :
    Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) * ‖y j - a‖⁻¹) volume ∧
    (∫ y : Config N, yukawaKernel lam (x - y) * ‖y j - a‖⁻¹) =
      lam⁻¹ * yukawaCoulombAux (lam * ‖x j - a‖) ∧
    (∫ y : Config N, yukawaKernel lam (x - y) * ‖y j - a‖⁻¹) ≤ lam⁻¹ := by
  have hmeas_ty : Measurable (fun p : Config N × ℝ ↦
      ENNReal.ofReal (Real.exp (-lam ^ 2 * p.2) * heatKernel p.2 (x - p.1) * ‖p.1 j - a‖⁻¹)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hK : Measurable (fun p : Config N × ℝ ↦ heatKernel p.2 (x - p.1)) := by
      simp only [heatKernel_apply]; fun_prop
    have hjn : Measurable (fun p : Config N × ℝ ↦ ‖p.1 j - a‖⁻¹) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j).comp
        continuous_fst).sub continuous_const).norm.measurable.inv
    exact ((measurable_exp.comp (measurable_const.mul measurable_snd)).mul hK).mul hjn
  have hlint : (∫⁻ y : Config N, ENNReal.ofReal (yukawaKernel lam (x - y) * ‖y j - a‖⁻¹)) =
      ENNReal.ofReal (lam⁻¹ * yukawaCoulombAux (lam * ‖x j - a‖)) := by
    have hstep1 : (∫⁻ y : Config N, ENNReal.ofReal (yukawaKernel lam (x - y) * ‖y j - a‖⁻¹)) =
        ∫⁻ y : Config N, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel t (x - y) * ‖y j - a‖⁻¹) := by
      refine lintegral_congr_ae ?_
      have hne0 : ∀ᵐ y : Config N ∂volume, x - y ≠ 0 := by
        rw [ae_iff]
        have : {y : Config N | ¬x - y ≠ 0} = {x} := by ext y; simp [sub_eq_zero, eq_comm]
        rw [this]
        have : Nontrivial (Config N) :=
          ⟨⟨0, updateParticle 0 j (EuclideanSpace.single 0 1), fun h ↦ by
            have := congrArg (fun z : Config N ↦ z j 0) h; simp at this⟩⟩
        exact measure_singleton x
      filter_upwards [hne0] with y hy
      rw [yukawaKernel_def, ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le),
        ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_heatKernel_Ioi hlam hy) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le),
        ← lintegral_mul_const _ (by simp only [heatKernel_apply]; fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        (ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le)).symm
    rw [hstep1, lintegral_lintegral_swap hmeas_ty.aemeasurable]
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        (∫⁻ y : Config N, ENNReal.ofReal
          (Real.exp (-lam ^ 2 * t) * heatKernel t (x - y) * ‖y j - a‖⁻¹)) =
        ∫⁻ v : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal
          (Real.exp (-lam ^ 2 * t) * heatKernel t ((x j - a) - v) * ‖v‖⁻¹) := fun t ht ↦ by
      have ht0 : 0 < t := ht
      obtain ⟨hintN, heqN, _⟩ := integral_heatKernel_config_nuclear j a ht0 x
      obtain ⟨hint3, _, _, _⟩ := integral_heatKernel_three_inv_norm ht0 (x j - a)
      have hL : (∫⁻ y : Config N, ENNReal.ofReal
            (Real.exp (-lam ^ 2 * t) * heatKernel t (x - y) * ‖y j - a‖⁻¹)) =
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t)) *
            ENNReal.ofReal (∫ y : Config N, heatKernel t (x - y) * ‖y j - a‖⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal hintN
            (ae_of_all _ fun y ↦ mul_nonneg (heatKernel_pos ht0 _).le (by positivity)),
          ← lintegral_const_mul'' _ (by
            have hK : Measurable (fun y : Config N ↦ heatKernel t (x - y)) := by
              simp only [heatKernel_apply]; fun_prop
            exact (ENNReal.measurable_ofReal.comp (hK.mul
              ((PiLp.continuous_apply 2 _ j).sub
                continuous_const).norm.measurable.inv)).aemeasurable)]
        exact lintegral_congr fun y ↦ by rw [mul_assoc, ENNReal.ofReal_mul (exp_pos _).le]
      have hR : (∫⁻ v : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal
            (Real.exp (-lam ^ 2 * t) * heatKernel t ((x j - a) - v) * ‖v‖⁻¹)) =
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t)) *
            ENNReal.ofReal (∫ v : EuclideanSpace ℝ (Fin 3),
              heatKernel t ((x j - a) - v) * ‖v‖⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint3
            (ae_of_all _ fun v ↦ mul_nonneg (heatKernel_pos ht0 _).le (by positivity)),
          ← lintegral_const_mul'' _ (by simp only [heatKernel_apply]; fun_prop)]
        exact lintegral_congr fun v ↦ by rw [mul_assoc, ENNReal.ofReal_mul (exp_pos _).le]
      rw [hL, hR, heqN]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hmeas_tv3 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ENNReal.ofReal (Real.exp (-lam ^ 2 * p.2) *
          heatKernel p.2 ((x j - a) - p.1) * ‖p.1‖⁻¹)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hK : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          heatKernel p.2 ((x j - a) - p.1)) := by simp only [heatKernel_apply]; fun_prop
      exact ((measurable_exp.comp (measurable_const.mul measurable_snd)).mul hK).mul
        (continuous_norm.measurable.inv.comp measurable_fst)
    rw [← lintegral_lintegral_swap hmeas_tv3.aemeasurable]
    have hback : (∫⁻ v : EuclideanSpace ℝ (Fin 3), ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t) *
            heatKernel t ((x j - a) - v) * ‖v‖⁻¹)) =
        ∫⁻ v : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (yukawaKernel lam ((x j - a) - v) * ‖v‖⁻¹) := by
      refine lintegral_congr_ae ?_
      have hae : ∀ᵐ v : EuclideanSpace ℝ (Fin 3) ∂volume, (x j - a) - v ≠ 0 := by
        rw [ae_iff]
        have : {v : EuclideanSpace ℝ (Fin 3) | ¬(x j - a) - v ≠ 0} = {x j - a} := by
          ext v; simp [sub_eq_zero, eq_comm]
        rw [this]; exact measure_singleton _
      filter_upwards [hae] with v hv
      rw [yukawaKernel_def, ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le),
        ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_heatKernel_Ioi hlam hv) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le),
        ← lintegral_mul_const _ (by simp only [heatKernel_apply]; fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le)
    obtain ⟨hint3, heq3⟩ := integral_yukawaKernel_three_inv_norm hlam (x j - a)
    rw [hback, ← ofReal_integral_eq_lintegral_ofReal hint3
      (ae_of_all _ fun v ↦ mul_nonneg (yukawaKernel_nonneg lam _) (by positivity)), heq3]
  have hmeas_y : AEStronglyMeasurable
      (fun y : Config N ↦ yukawaKernel lam (x - y) * ‖y j - a‖⁻¹) volume :=
    ((integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable
      |>.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
      (((PiLp.continuous_apply 2 _ j).sub
        continuous_const).norm.measurable.inv.aestronglyMeasurable)
  have hnn_y : ∀ y : Config N, 0 ≤ yukawaKernel lam (x - y) * ‖y j - a‖⁻¹ := fun y ↦
    mul_nonneg (yukawaKernel_nonneg lam _) (by positivity)
  have hint_y : Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) * ‖y j - a‖⁻¹) volume :=
    ⟨hmeas_y, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_y), hlint]; exact ENNReal.ofReal_lt_top⟩
  have heq : (∫ y : Config N, yukawaKernel lam (x - y) * ‖y j - a‖⁻¹) =
      lam⁻¹ * yukawaCoulombAux (lam * ‖x j - a‖) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hnn_y)
    rw [hlint] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_y)
      (mul_nonneg (inv_nonneg.mpr hlam.le) (yukawaCoulombAux_nonneg _))).mp h1
  refine ⟨hint_y, heq, ?_⟩
  rw [heq]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hlam.le) (yukawaCoulombAux_le_one (by positivity))

/-- Exact pair heat–Coulomb integral on `Config N` (`j ≠ k`) and its `(π t)^(-1/2)` bound. -/
theorem integral_heatKernel_config_pair {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {t : ℝ} (ht : 0 < t) (x : Config N) :
    Integrable (fun y : Config N ↦ heatKernel t (x - y) * ‖y j - y k‖⁻¹) volume ∧
    (∫ y : Config N, heatKernel t (x - y) * ‖y j - y k‖⁻¹) =
      (√2)⁻¹ * ∫ v : EuclideanSpace ℝ (Fin 3),
        heatKernel t ((√2)⁻¹ • (x j - x k) - v) * ‖v‖⁻¹ ∧
    (∫ y : Config N, heatKernel t (x - y) * ‖y j - y k‖⁻¹) ≤ (π * t) ^ (-1 / 2 : ℝ) := by
  let U := pairOrthoEquiv hjk
  have hU_mp : MeasurePreserving U.toMeasurableEquiv volume volume := U.measurePreserving
  have hU_j : ∀ z : Config N, U z j = (√2)⁻¹ • (z j - z k) := fun z ↦ by
    change (if j = j then _ else _) = _; simp
  have hcomp : (fun y : Config N ↦ heatKernel t (x - y) * ‖y j - y k‖⁻¹) =
      (fun z : Config N ↦ (√2)⁻¹ * (heatKernel t (U x - z) * ‖z j - 0‖⁻¹)) ∘
        U.toMeasurableEquiv := by
    ext y; simp only [Function.comp_apply, LinearIsometryEquiv.coe_toMeasurableEquiv, sub_zero]
    have hnorm : ‖x - y‖ = ‖U x - U y‖ := by rw [← map_sub, U.norm_map]
    have hK : heatKernel t (x - y) = heatKernel t (U x - U y) := by
      simp only [heatKernel_apply, hnorm]
    have hjn : ‖U y j‖ = (√2)⁻¹ * ‖y j - y k‖ := by
      rw [hU_j y, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hK, hjn, mul_inv, inv_inv]
    field_simp [(sqrt_pos.mpr zero_lt_two).ne']
  obtain ⟨hint0, heq0, hle0⟩ := integral_heatKernel_config_nuclear j 0 ht (U x)
  rw [hcomp]
  refine ⟨(hU_mp.integrable_comp_emb U.toMeasurableEquiv.measurableEmbedding).mpr
      (hint0.const_mul _), ?_, ?_⟩
  · rw [Function.comp_def,
      hU_mp.integral_comp (g := fun z : Config N ↦
        (√2)⁻¹ * (heatKernel t (U x - z) * ‖z j - 0‖⁻¹))
        U.toMeasurableEquiv.measurableEmbedding,
      integral_const_mul, heq0, hU_j x, sub_zero]
  · rw [Function.comp_def,
      hU_mp.integral_comp (g := fun z : Config N ↦
        (√2)⁻¹ * (heatKernel t (U x - z) * ‖z j - 0‖⁻¹))
        U.toMeasurableEquiv.measurableEmbedding,
      integral_const_mul]
    calc _ ≤ 1 * (π * t) ^ (-1 / 2 : ℝ) := mul_le_mul
          ((inv_le_one₀ (sqrt_pos.mpr zero_lt_two)).mpr (Real.one_le_sqrt.mpr (by norm_num)))
          hle0 (integral_nonneg fun _ ↦ mul_nonneg (heatKernel_pos ht _).le (by positivity))
          zero_le_one
      _ = _ := one_mul _

/-- Exact pair Yukawa–Coulomb integral on `Config N` (`j ≠ k`) and its `λ⁻¹` bound. -/
theorem integral_yukawaKernel_config_pair {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {lam : ℝ} (hlam : 0 < lam) (x : Config N) :
    Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) * ‖y j - y k‖⁻¹) volume ∧
    (∫ y : Config N, yukawaKernel lam (x - y) * ‖y j - y k‖⁻¹) =
      (√2)⁻¹ * (lam⁻¹ * yukawaCoulombAux (lam * ((√2)⁻¹ * ‖x j - x k‖))) ∧
    (∫ y : Config N, yukawaKernel lam (x - y) * ‖y j - y k‖⁻¹) ≤ lam⁻¹ := by
  let U := pairOrthoEquiv hjk
  have hU_mp : MeasurePreserving U.toMeasurableEquiv volume volume := U.measurePreserving
  have hU_j : ∀ z : Config N, U z j = (√2)⁻¹ • (z j - z k) := fun z ↦ by
    change (if j = j then _ else _) = _; simp
  have hcomp : (fun y : Config N ↦ yukawaKernel lam (x - y) * ‖y j - y k‖⁻¹) =
      (fun z : Config N ↦ (√2)⁻¹ * (yukawaKernel lam (U x - z) * ‖z j - 0‖⁻¹)) ∘
        U.toMeasurableEquiv := by
    ext y; simp only [Function.comp_apply, LinearIsometryEquiv.coe_toMeasurableEquiv, sub_zero]
    have hnorm : ‖x - y‖ = ‖U x - U y‖ := by rw [← map_sub, U.norm_map]
    have hY : yukawaKernel lam (x - y) = yukawaKernel lam (U x - U y) := by
      simp only [yukawaKernel_def, heatKernel_apply, hnorm]
    have hjn : ‖U y j‖ = (√2)⁻¹ * ‖y j - y k‖ := by
      rw [hU_j y, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hY, hjn, mul_inv, inv_inv]
    field_simp [(sqrt_pos.mpr zero_lt_two).ne']
  obtain ⟨hint0, heq0, hle0⟩ := integral_yukawaKernel_config_nuclear j 0 hlam (U x)
  rw [hcomp]
  refine ⟨(hU_mp.integrable_comp_emb U.toMeasurableEquiv.measurableEmbedding).mpr
      (hint0.const_mul _), ?_, ?_⟩
  · rw [Function.comp_def,
      hU_mp.integral_comp (g := fun z : Config N ↦
        (√2)⁻¹ * (yukawaKernel lam (U x - z) * ‖z j - 0‖⁻¹))
        U.toMeasurableEquiv.measurableEmbedding,
      integral_const_mul, heq0, hU_j x, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
  · rw [Function.comp_def,
      hU_mp.integral_comp (g := fun z : Config N ↦
        (√2)⁻¹ * (yukawaKernel lam (U x - z) * ‖z j - 0‖⁻¹))
        U.toMeasurableEquiv.measurableEmbedding,
      integral_const_mul]
    calc _ ≤ 1 * lam⁻¹ := mul_le_mul
          ((inv_le_one₀ (sqrt_pos.mpr zero_lt_two)).mpr (Real.one_le_sqrt.mpr (by norm_num)))
          hle0 (integral_nonneg fun _ ↦ mul_nonneg (yukawaKernel_nonneg lam _) (by positivity))
          zero_le_one
      _ = lam⁻¹ := one_mul _

/-- Total Coulomb coupling weight `W(N, Z) = N ∑_l |Z_l| + N²`. -/
def coulombWeight (N : ℕ) {M : ℕ} (Z : Fin M → ℝ) : ℝ :=
  (N : ℝ) * (∑ l : Fin M, |Z l|) + (N : ℝ) ^ 2

theorem coulombWeight_nonneg (N : ℕ) {M : ℕ} (Z : Fin M → ℝ) : 0 ≤ coulombWeight N Z :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (sq_nonneg _)

/-- Nonnegative majorant of `|V(y)|` and `|V_{\hat{i}}(y)|`. -/
private def coulombUpper {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (y : Config N) : ℝ :=
  (∑ l : Fin M, ∑ j : Fin N, |Z l| * ‖y j - R l‖⁻¹) +
    ∑ j : Fin N, ∑ k : Fin N, if j < k then ‖y j - y k‖⁻¹ else 0

private lemma abs_coulombPotential_le_upper {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (y : Config N) : |coulombPotential R Z y| ≤ coulombUpper R Z y := by
  rw [coulombPotential_def, coulombUpper]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    split_ifs <;> simp [abs_of_nonneg (norm_nonneg _)]

private lemma abs_coulombPotentialWithout_le_upper {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N) (y : Config N) :
    |coulombPotentialWithout R Z i y| ≤ coulombUpper R Z y := by
  rw [coulombPotentialWithout_def, coulombUpper]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)])).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        fun _ _ _ ↦ by positivity))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    split_ifs with h1 h2
    · simp [abs_of_nonneg (norm_nonneg _)]
    · exact absurd h1.1 h2
    · simp
    · simp

private lemma measurable_coulombUpper {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : Measurable (coulombUpper (N := N) R Z) := by
  unfold coulombUpper
  refine (Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (((PiLp.continuous_apply 2 _ j).sub
      continuous_const).norm.measurable.inv)).add
    (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_)
  split_ifs
  · exact ((PiLp.continuous_apply 2 _ j).sub
      (PiLp.continuous_apply 2 _ k)).norm.measurable.inv
  · exact measurable_const

private lemma measurable_coulombPotential {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : Measurable (coulombPotential (N := N) R Z) := by
  rw [funext (coulombPotential_def R Z)]
  refine (Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.div ((PiLp.continuous_apply 2 _ j).sub
      continuous_const).norm.measurable).neg.add
    (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ by
      split_ifs
      · exact measurable_const.div (((PiLp.continuous_apply 2 _ j).sub
          (PiLp.continuous_apply 2 _ k)).norm.measurable)
      · exact measurable_const)

private lemma measurable_coulombPotentialWithout {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) : Measurable (coulombPotentialWithout (N := N) R Z i) := by
  rw [funext (coulombPotentialWithout_def R Z i)]
  refine (Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.div ((PiLp.continuous_apply 2 _ j).sub
      continuous_const).norm.measurable).neg.add
    (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ by
      split_ifs
      · exact measurable_const.div (((PiLp.continuous_apply 2 _ j).sub
          (PiLp.continuous_apply 2 _ k)).norm.measurable)
      · exact measurable_const)

private lemma coulombUpper_nonneg {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (y : Config N) : 0 ≤ coulombUpper R Z y :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Generic kernel bound against `coulombUpper` whenever nuclear and pair terms are bounded by
`B`. -/
private lemma integral_kernel_mul_coulombUpper_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) {K : Config N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hnuc : ∀ (j : Fin N) (a : EuclideanSpace ℝ (Fin 3)),
      Integrable (fun y : Config N ↦ K y * ‖y j - a‖⁻¹) volume ∧
      (∫ y : Config N, K y * ‖y j - a‖⁻¹) ≤ B)
    (hpair : ∀ {j k : Fin N}, j ≠ k →
      Integrable (fun y : Config N ↦ K y * ‖y j - y k‖⁻¹) volume ∧
      (∫ y : Config N, K y * ‖y j - y k‖⁻¹) ≤ B) :
    Integrable (fun y : Config N ↦ K y * coulombUpper R Z y) volume ∧
    (∫ y : Config N, K y * coulombUpper R Z y) ≤ coulombWeight N Z * B := by
  have h1_int : Integrable (fun y : Config N ↦ K y *
      ∑ l : Fin M, ∑ j : Fin N, |Z l| * ‖y j - R l‖⁻¹) volume := by
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    simpa [mul_left_comm, mul_assoc] using (hnuc j (R l)).1.const_mul |Z l|
  have h2_int : Integrable (fun y : Config N ↦ K y *
      ∑ j : Fin N, ∑ k : Fin N, if j < k then ‖y j - y k‖⁻¹ else 0) volume := by
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]; exact (hpair (ne_of_lt hjk)).1
    · simp [hjk]
  refine ⟨by simpa [Pi.add_def, coulombUpper, mul_add] using h1_int.add h2_int, ?_⟩
  simp_rw [coulombUpper, mul_add]; rw [integral_add h1_int h2_int]
  have h1_le : (∫ y : Config N, K y * ∑ l : Fin M, ∑ j : Fin N, |Z l| * ‖y j - R l‖⁻¹) ≤
      ((N : ℝ) * ∑ l : Fin M, |Z l|) * B := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ by
      simpa [mul_left_comm, mul_assoc] using (hnuc j (R l)).1.const_mul |Z l|]
    calc _ = ∑ l : Fin M, ∑ j : Fin N, |Z l| * ∫ y : Config N, K y * ‖y j - R l‖⁻¹ := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ by
            simpa [mul_left_comm, mul_assoc] using (hnuc j (R l)).1.const_mul |Z l|]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      _ ≤ ∑ l : Fin M, ∑ _j : Fin N, |Z l| * B :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hnuc j (R l)).2 (abs_nonneg _)
      _ = ∑ l : Fin M, ((N : ℝ) * |Z l|) * B := Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = _ := by rw [← Finset.sum_mul]
  have h2_le : (∫ y : Config N, K y *
        ∑ j : Fin N, ∑ k : Fin N, if j < k then ‖y j - y k‖⁻¹ else 0) ≤ (N : ℝ) ^ 2 * B := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ by
      by_cases hjk : j < k
      · simp only [hjk, ↓reduceIte]; exact (hpair (ne_of_lt hjk)).1
      · simp [hjk]]
    calc _ = ∑ j : Fin N, ∑ k : Fin N,
            ∫ y : Config N, K y * if j < k then ‖y j - y k‖⁻¹ else 0 :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ by
            by_cases hjk : j < k
            · simp only [hjk, ↓reduceIte]; exact (hpair (ne_of_lt hjk)).1
            · simp [hjk]
      _ ≤ ∑ _j : Fin N, ∑ _k : Fin N, B :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            by_cases hjk : j < k
            · simp only [hjk, ↓reduceIte]; exact (hpair (ne_of_lt hjk)).2
            · simp only [hjk, ↓reduceIte, mul_zero, integral_zero]; exact hB
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq]; ring
  calc _ ≤ ((N : ℝ) * ∑ l : Fin M, |Z l|) * B + (N : ℝ) ^ 2 * B := add_le_add h1_le h2_le
    _ = coulombWeight N Z * B := by unfold coulombWeight; ring

/-- Heat-kernel bound against `coulombUpper`:
`∫ K_t(x - y) coulombUpper(y) dy ≤ W(N, Z) (π t)^(-1/2)`. -/
private theorem integral_heatKernel_config_coulombUpper_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (x : Config N) :
    Integrable (fun y : Config N ↦ heatKernel t (x - y) * coulombUpper R Z y) volume ∧
    (∫ y : Config N, heatKernel t (x - y) * coulombUpper R Z y) ≤
      coulombWeight N Z * (π * t) ^ (-1 / 2 : ℝ) :=
  integral_kernel_mul_coulombUpper_le R Z (by positivity)
    (fun j a ↦ ⟨(integral_heatKernel_config_nuclear j a ht x).1,
      (integral_heatKernel_config_nuclear j a ht x).2.2⟩)
    (fun hjk ↦ ⟨(integral_heatKernel_config_pair hjk ht x).1,
      (integral_heatKernel_config_pair hjk ht x).2.2⟩)

/-- Uniform $L^\infty$ Yukawa–Coulomb bound: `∫ G_λ(x - y) |V(y)| dy ≤ W(N, Z) λ⁻¹`. -/
theorem integral_yukawaKernel_mul_abs_coulombPotential_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Config N) :
    Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) * |coulombPotential R Z y|) volume ∧
    (∫ y : Config N, yukawaKernel lam (x - y) * |coulombPotential R Z y|) ≤
      coulombWeight N Z * lam⁻¹ := by
  obtain ⟨hup_int, hup_le⟩ := integral_kernel_mul_coulombUpper_le R Z (inv_nonneg.mpr hlam.le)
    (fun j a ↦ ⟨(integral_yukawaKernel_config_nuclear j a hlam x).1,
      (integral_yukawaKernel_config_nuclear j a hlam x).2.2⟩)
    (fun hjk ↦ ⟨(integral_yukawaKernel_config_pair hjk hlam x).1,
      (integral_yukawaKernel_config_pair hjk hlam x).2.2⟩)
  have hint : Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) * |coulombPotential R Z y|)
      volume := hup_int.mono'
    (((integrable_yukawaKernel (E := Config N)
        hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
      (measurable_coulombPotential R Z).aestronglyMeasurable.norm)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (yukawaKernel_nonneg lam _) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_coulombPotential_le_upper R Z y)
        (yukawaKernel_nonneg lam _))
  exact ⟨hint, (integral_mono hint hup_int fun y ↦ mul_le_mul_of_nonneg_left
    (abs_coulombPotential_le_upper R Z y) (yukawaKernel_nonneg lam _)).trans hup_le⟩

/-- Uniform $L^\infty$ Yukawa–Coulomb bound for `V_{\hat{i}}`. -/
theorem integral_yukawaKernel_mul_abs_coulombPotentialWithout_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    {lam : ℝ} (hlam : 0 < lam) (x : Config N) :
    Integrable (fun y : Config N ↦
      yukawaKernel lam (x - y) * |coulombPotentialWithout R Z i y|) volume ∧
    (∫ y : Config N, yukawaKernel lam (x - y) * |coulombPotentialWithout R Z i y|) ≤
      coulombWeight N Z * lam⁻¹ := by
  obtain ⟨hup_int, hup_le⟩ := integral_kernel_mul_coulombUpper_le R Z (inv_nonneg.mpr hlam.le)
    (fun j a ↦ ⟨(integral_yukawaKernel_config_nuclear j a hlam x).1,
      (integral_yukawaKernel_config_nuclear j a hlam x).2.2⟩)
    (fun hjk ↦ ⟨(integral_yukawaKernel_config_pair hjk hlam x).1,
      (integral_yukawaKernel_config_pair hjk hlam x).2.2⟩)
  have hint : Integrable (fun y : Config N ↦
      yukawaKernel lam (x - y) * |coulombPotentialWithout R Z i y|) volume := hup_int.mono'
    (((integrable_yukawaKernel (E := Config N)
        hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
      (measurable_coulombPotentialWithout R Z i).aestronglyMeasurable.norm)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (yukawaKernel_nonneg lam _) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_coulombPotentialWithout_le_upper R Z i y)
        (yukawaKernel_nonneg lam _))
  exact ⟨hint, (integral_mono hint hup_int fun y ↦ mul_le_mul_of_nonneg_left
    (abs_coulombPotentialWithout_le_upper R Z i y) (yukawaKernel_nonneg lam _)).trans hup_le⟩

/-- Global Lipschitz bound on `G_λ ⋆ V`:
`|∫ G_λ(x₁ - y) V(y) dy - ∫ G_λ(x₂ - y) V(y) dy| ≤ (1/2) W(N, Z) ‖x₁ - x₂‖`. -/
theorem abs_integral_yukawaKernel_mul_coulombPotential_sub_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x₁ x₂ : Config N) :
    |(∫ y : Config N, yukawaKernel lam (x₁ - y) * coulombPotential R Z y) -
      (∫ y : Config N, yukawaKernel lam (x₂ - y) * coulombPotential R Z y)| ≤
      (1 / 2 : ℝ) * coulombWeight N Z * ‖x₁ - x₂‖ := by
  have heval : ∀ x : Config N,
      (∫ y : Config N, yukawaKernel lam (x - y) * coulombPotential R Z y) =
        -(∑ l : Fin M, ∑ j : Fin N, Z l * (lam⁻¹ * yukawaCoulombAux (lam * ‖x j - R l‖))) +
        ∑ j : Fin N, ∑ k : Fin N, if j < k then
          (√2)⁻¹ * (lam⁻¹ * yukawaCoulombAux (lam * ((√2)⁻¹ * ‖x j - x k‖))) else 0 := fun x ↦ by
    have h1 : Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) *
        -∑ l : Fin M, ∑ j : Fin N, Z l / ‖y j - R l‖) volume := by
      simp_rw [mul_neg, Finset.mul_sum, div_eq_mul_inv]
      refine (integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ ?_).neg
      simpa [mul_left_comm, mul_assoc] using
        (integral_yukawaKernel_config_nuclear j (R l) hlam x).1.const_mul (Z l)
    have h2 : Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) *
        ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖y j - y k‖ else 0) volume := by
      simp_rw [Finset.mul_sum, one_div]
      refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
      by_cases hjk : j < k
      · simp only [hjk, ↓reduceIte]
        exact (integral_yukawaKernel_config_pair (ne_of_lt hjk) hlam x).1
      · simp [hjk]
    simp_rw [coulombPotential_def, mul_add]; rw [integral_add h1 h2]; congr 1
    · simp_rw [mul_neg, integral_neg, Finset.mul_sum, div_eq_mul_inv]; congr 1
      rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ by
        simpa [mul_left_comm, mul_assoc] using
          (integral_yukawaKernel_config_nuclear j (R l) hlam x).1.const_mul (Z l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ by
        simpa [mul_left_comm, mul_assoc] using
          (integral_yukawaKernel_config_nuclear j (R l) hlam x).1.const_mul (Z l)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← (integral_yukawaKernel_config_nuclear j (R l) hlam x).2.1, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    · simp_rw [Finset.mul_sum, one_div]
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ by
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceIte]
          exact (integral_yukawaKernel_config_pair (ne_of_lt hjk) hlam x).1
        · simp [hjk]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ by
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceIte]
          exact (integral_yukawaKernel_config_pair (ne_of_lt hjk) hlam x).1
        · simp [hjk]]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceIte]
          exact (integral_yukawaKernel_config_pair (ne_of_lt hjk) hlam x).2.1
        · simp [hjk]
  have hcomp_le : ∀ j : Fin N, ‖x₁ j - x₂ j‖ ≤ ‖x₁ - x₂‖ := fun j ↦ PiLp.norm_apply_le (x₁ - x₂) j
  rw [heval x₁, heval x₂, show ∀ a b c d : ℝ, (-a + b) - (-c + d) = -(a - c) + (b - d) from
    fun _ _ _ _ ↦ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hA : |∑ l : Fin M, ((∑ j : Fin N, Z l * (lam⁻¹ * yukawaCoulombAux (lam * ‖x₁ j - R l‖))) -
        ∑ j : Fin N, Z l * (lam⁻¹ * yukawaCoulombAux (lam * ‖x₂ j - R l‖)))| ≤
      (1 / 2 : ℝ) * ((N : ℝ) * ∑ l : Fin M, |Z l|) * ‖x₁ - x₂‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l : Fin M, ∑ _j : Fin N, |Z l| * (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub, abs_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
          have htri : |‖x₁ j - R l‖ - ‖x₂ j - R l‖| ≤ ‖x₁ - x₂‖ :=
            (abs_norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_right]; exact hcomp_le j)
          calc _ ≤ |Z l| * (lam⁻¹ * ((1 / 2 : ℝ) * |lam * ‖x₁ j - R l‖ - lam * ‖x₂ j - R l‖|)) := by
                gcongr; exact abs_yukawaCoulombAux_sub_le (by positivity) (by positivity)
            _ = |Z l| * ((1 / 2 : ℝ) * |‖x₁ j - R l‖ - ‖x₂ j - R l‖|) := by
                rw [← mul_sub, abs_mul, abs_of_pos hlam]; field_simp [hlam.ne']
            _ ≤ |Z l| * ((1 / 2 : ℝ) * ‖x₁ - x₂‖) := by gcongr
            _ = _ := by ring
      _ = ∑ l : Fin M, |Z l| * ((N : ℝ) * ((1 / 2 : ℝ) * ‖x₁ - x₂‖)) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hB : |∑ j : Fin N, ((∑ k : Fin N, if j < k then
          (√2)⁻¹ * (lam⁻¹ * yukawaCoulombAux (lam * ((√2)⁻¹ * ‖x₁ j - x₁ k‖))) else 0) -
        ∑ k : Fin N, if j < k then
          (√2)⁻¹ * (lam⁻¹ * yukawaCoulombAux (lam * ((√2)⁻¹ * ‖x₂ j - x₂ k‖))) else 0)| ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ 2 * ‖x₁ - x₂‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin N, ∑ _k : Fin N, (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          by_cases hjk : j < k
          · simp only [hjk, ↓reduceIte]
            rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (sqrt_pos.mpr zero_lt_two)),
              ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
            have htri : |‖x₁ j - x₁ k‖ - ‖x₂ j - x₂ k‖| ≤ 2 * ‖x₁ - x₂‖ := by
              calc _ ≤ ‖(x₁ j - x₁ k) - (x₂ j - x₂ k)‖ := abs_norm_sub_norm_le _ _
                _ = ‖(x₁ j - x₂ j) - (x₁ k - x₂ k)‖ := by abel_nf
                _ ≤ ‖x₁ j - x₂ j‖ + ‖x₁ k - x₂ k‖ := norm_sub_le _ _
                _ ≤ 2 * ‖x₁ - x₂‖ := by linarith [hcomp_le j, hcomp_le k]
            have hsq2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
              rw [← mul_inv, mul_self_sqrt zero_le_two, one_div]
            calc _ ≤ (√2)⁻¹ * (lam⁻¹ * ((1 / 2 : ℝ) *
                    |lam * ((√2)⁻¹ * ‖x₁ j - x₁ k‖) - lam * ((√2)⁻¹ * ‖x₂ j - x₂ k‖)|)) := by
                  gcongr; exact abs_yukawaCoulombAux_sub_le (by positivity) (by positivity)
              _ = (1 / 4 : ℝ) * |‖x₁ j - x₁ k‖ - ‖x₂ j - x₂ k‖| := by
                  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hlam,
                    abs_of_pos (inv_pos.mpr (sqrt_pos.mpr zero_lt_two))]
                  calc _ = ((√2)⁻¹ * (√2)⁻¹) * (lam⁻¹ * lam) * (1 / 2 : ℝ) *
                          |‖x₁ j - x₁ k‖ - ‖x₂ j - x₂ k‖| := by ring
                    _ = _ := by rw [hsq2, inv_mul_cancel₀ hlam.ne']; ring
              _ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by linarith
          · simp [hjk]
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq]; ring
  calc _ ≤ (1 / 2 : ℝ) * ((N : ℝ) * ∑ l : Fin M, |Z l|) * ‖x₁ - x₂‖ +
          (1 / 2 : ℝ) * (N : ℝ) ^ 2 * ‖x₁ - x₂‖ := add_le_add hA hB
    _ = (1 / 2 : ℝ) * coulombWeight N Z * ‖x₁ - x₂‖ := by unfold coulombWeight; ring

/-- Exponentially weighted Yukawa–Coulomb bound on `Config N` for `2 κ ≤ λ`. -/
theorem integral_yukawaKernel_mul_abs_coulombPotential_exp_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {lam κ : ℝ}
    (hκ : 0 ≤ κ) (hlam : 0 < lam) (h2κ : 2 * κ ≤ lam) (x : Config N) :
    Integrable (fun y : Config N ↦
      Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y) * |coulombPotential R Z y|) volume ∧
    (∫ y : Config N,
      Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y) * |coulombPotential R Z y|) ≤
      (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) * coulombWeight N Z * lam⁻¹ := by
  obtain ⟨hint_half, hle_half⟩ :=
    integral_yukawaKernel_mul_abs_coulombPotential_le R Z (half_pos hlam) x
  have hae : ∀ᵐ y : Config N ∂volume,
      Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y) * |coulombPotential R Z y| ≤
        (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
          (yukawaKernel (lam / 2) (x - y) * |coulombPotential R Z y|) := by
    by_cases hN : Nontrivial (Config N)
    · have hne0 : ∀ᵐ y : Config N ∂volume, x - y ≠ 0 := by
        rw [ae_iff]
        have : {y : Config N | ¬x - y ≠ 0} = {x} := by ext y; simp [sub_eq_zero, eq_comm]
        rw [this]; exact measure_singleton x
      filter_upwards [hne0] with y hy
      calc _ ≤ ((2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
              yukawaKernel (lam / 2) (x - y)) * |coulombPotential R Z y| :=
            mul_le_mul_of_nonneg_right (exp_mul_yukawaKernel_le hκ hlam h2κ hy) (abs_nonneg _)
        _ = _ := by ring
    · rw [not_nontrivial_iff_subsingleton] at hN
      refine ae_of_all _ fun y ↦ ?_
      have hN0 : N = 0 := by
        by_contra h
        have j : Fin N := ⟨0, Nat.pos_of_ne_zero h⟩
        have := congrArg (fun z : Config N ↦ z j 0)
          (hN.elim (0 : Config N) (updateParticle 0 j (EuclideanSpace.single 0 1)))
        simp at this
      subst hN0; simp [coulombPotential_def]
  have hint : Integrable (fun y : Config N ↦
      Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y) * |coulombPotential R Z y|) volume :=
    (hint_half.const_mul _).mono'
      ((((continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id).norm)).aestronglyMeasurable).mul
        ((integrable_yukawaKernel (E := Config N)
            hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x))).mul
        (measurable_coulombPotential R Z).aestronglyMeasurable.norm)
      (by
        filter_upwards [hae] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (yukawaKernel_nonneg lam _))
          (abs_nonneg _))]
        exact hy)
  refine ⟨hint, (integral_mono_ae hint (hint_half.const_mul _) hae).trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
          (coulombWeight N Z * (lam / 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hle_half (by positivity)
    _ = _ := by field_simp [hlam.ne']


end NParticle

end CoulombEigenfunction
