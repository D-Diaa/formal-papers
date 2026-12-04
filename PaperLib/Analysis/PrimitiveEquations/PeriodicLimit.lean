module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicCauchy

/-!
# Zero-Viscosity Local Strong Existence for Periodic Concentration

Passes to the limit along $\mu_j = 1 / (j + 1) \to 0^+$ from the uniform $\mu$-regularized
parabolic family in `PeriodicCauchy` to construct a local strong solution of the partially
diffusive periodic hydrostatic shifted concentration equation on any positive horizon $[0, T]$
together with strong convergence in $H^1(\Omega)$ and $L^2(0, T; \nabla_d H^1(\Omega))$.

## Main declarations

* `TauCeti.PDE.exists_zeroViscosityLimit_local`: constructs on any $[0, T]$ ($T > 0$) a sequence
  of $\mu_j$-regularized modal solutions and a limit `(cLoc, dtCLoc)` with explicit modal
  representation `w₀` satisfying all local hydrostatic shifted concentration solution clauses and
  strong $\mu_j \to 0^+$ convergence.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open PaperLib.Analysis.PrimitiveEquations PaperLib.Analysis.PDE.PrimitiveEquations
open scoped ComplexConjugate ENNReal RealInnerProductSpace

section ZeroViscosityLimit

/-- Coordinatewise passage to the limit in the $H^1$ modal integral identity as $\mu_n \to 0^+$. -/
private lemma limit_modal_integral
    {ν₁ ν₂ ν₃ γ L₁ L₂ h K₂ K₃ T C₀ K_c : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (solSeq : ∀ n : ℕ, MuRegModalSol hinit hV K₂ K₃ (muRegSeq n) T c₀ s
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
    (hw_bound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖(solSeq n).w t‖ ^ 2 ≤ C₀)
    (w₀ lap₁ lap₂ : ℝ → PerOddH)
    (hw₀_zero : w₀ 0 =
      ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per) hc₀_odd)
    (hz_rate : ∀ n, ∀ t ∈ Icc 0 T,
      ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w t - w₀ t)‖ ^ 2 ≤
        K_c * Real.sqrt (muRegSeq n))
    (hlap_coeff : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      (∀ k, (lap₁ r).1 k = derivFactor L₁ L₂ h 1 k *
        (Complex.I * (freqVec L₁ L₂ h k 1 : ℂ) * (w₀ r).1 k)) ∧
      (∀ k, (lap₂ r).1 k = derivFactor L₁ L₂ h 2 k *
        (Complex.I * (freqVec L₁ L₂ h k 2 : ℂ) * (w₀ r).1 k)))
    (dtCHat₀ : ℝ → PerOddH) (hdt₀_lp : MemLp dtCHat₀ 2 (volume.restrict (Ioo 0 T)))
    (hdt₀_eq : ∀ r, dtCHat₀ r =
      -convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
          (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (w₀ r) +
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
          ((1 / h) • velU3Hat hinit hV r +
            ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
              (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per) hs_odd) +
        K₂ • lap₁ r + K₃ • lap₂ r) :
    ∀ t ∈ Icc 0 T,
      embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ t) -
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ 0) =
      ∫ r in (0 : ℝ)..t, dtCHat₀ r := by
  obtain ⟨Mh, M3, hMh_nn, hM3_nn, hMh, hM3⟩ := exists_uniform_velHat_bounds hinit hV
  have hCS_nn := (perSobolevConst_pos hinit.1 hinit.2.1 hinit.2.2.1).le
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  intro t ht
  apply perOddToPerH.injective
  ext k
  let ev : PerOddH →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x : PerOddH ↦ x.1 k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun x ↦ by
        rw [one_mul]
        have h1 := (hasSum_norm_sq_L2Freq x.1).summable.le_tsum k (fun _ _ ↦ sq_nonneg _)
        have h2 : ∑' m, ‖x.1 m‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← perOddToPerH.norm_map, norm_sq_PerH]; rfl
        change ‖x.1 k‖ ≤ ‖x‖
        nlinarith only [h1, h2, norm_nonneg (x.1 k), norm_nonneg x]
  have hev (x : PerOddH) : ev x = x.1 k := rfl
  have hdt₀_int : IntegrableOn dtCHat₀ (Ioc 0 t) volume :=
    (IntegrableOn.congr_set_ae (hdt₀_lp.integrable one_le_two) Ioo_ae_eq_Ioc.symm).mono_set
      (Ioc_subset_Ioc_right ht.2)
  have hrhs_ev :
      (∫ r in (0 : ℝ)..t, dtCHat₀ r).1 k = ∫ r in (0 : ℝ)..t, (dtCHat₀ r).1 k := by
    rw [← hev, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← ev.integral_comp_comm hdt₀_int]
    rfl
  have hseq_eq (n : ℕ) :
      (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w t) -
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w 0)).1 k =
      ∫ r in (0 : ℝ)..t, ((solSeq n).dtCHat r).1 k := by
    have hn_int : IntegrableOn (solSeq n).dtCHat (Ioc 0 t) volume :=
      (IntegrableOn.congr_set_ae ((solSeq n).dtCHat_memLp.integrable one_le_two)
        Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht.2)
    have h1 := congrArg ev ((solSeq n).modal_integral t ht)
    rw [hev, intervalIntegral.integral_of_le ht.1, ← ev.integral_comp_comm hn_int,
      ← intervalIntegral.integral_of_le ht.1] at h1
    exact h1
  -- LHS convergence at mode `k`:
  have hL_tend : Tendsto (fun n ↦
        (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w t) -
          embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w 0)).1 k) atTop
      (𝓝 ((embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ t) -
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ 0)).1 k)) := by
    have hdiff_tend : Tendsto (fun n ↦ ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
        ((solSeq n).w t - w₀ t)‖) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun n ↦ Real.sqrt (K_c * Real.sqrt (muRegSeq n)))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · exact Real.le_sqrt_of_sq_le (hz_rate n t ht)
      · have h : Tendsto (fun n ↦ Real.sqrt (K_c * Real.sqrt (muRegSeq n))) atTop
            (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp
            (by simpa only [mul_zero] using tendsto_sqrt_muRegSeq.const_mul K_c)
        simpa only [Real.sqrt_zero] using h
    have hz_tend : Tendsto (fun n ↦ embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w t))
        atTop (𝓝 (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ t))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [← map_sub] using hdiff_tend
    have h0_eq (n : ℕ) : (solSeq n).w 0 = w₀ 0 := ((solSeq n).w_zero).trans hw₀_zero.symm
    simp_rw [h0_eq]
    exact (ev.continuous.tendsto _).comp (hz_tend.sub tendsto_const_nhds)
  -- RHS convergence at mode `k`: uniform pointwise bound on `Ioo 0 t`.
  set W : ℝ := 1 + freqSq L₁ L₂ h k
  have hW : 0 < W := by linarith [freqSq_nonneg L₁ L₂ h k]
  let Ck : ℝ := Real.sqrt W * (perSobolevConst L₁ L₂ h * (2 * Mh + M3) +
      |K₂| * |freqVec L₁ L₂ h k 1| + |K₃| * |freqVec L₁ L₂ h k 2|)
  have hCk_nn : 0 ≤ Ck := by positivity
  let Dk : ℝ := |freqVec L₁ L₂ h k 0| * Real.sqrt C₀
  have hDk_nn : 0 ≤ Dk := by positivity
  have hR_tend : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..t, ((solSeq n).dtCHat r).1 k) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, (dtCHat₀ r).1 k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n ↦ t * (Ck * Real.sqrt (K_c * Real.sqrt (muRegSeq n)) + Dk * muRegSeq n))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hn_int : IntegrableOn (fun r ↦ ((solSeq n).dtCHat r).1 k) (Ioo 0 t) volume :=
        ev.integrable_comp
          (IntegrableOn.mono_set ((solSeq n).dtCHat_memLp.integrable one_le_two)
            (Ioo_subset_Ioo_right ht.2))
      have h0_int : IntegrableOn (fun r ↦ (dtCHat₀ r).1 k) (Ioo 0 t) volume :=
        ev.integrable_comp
          (IntegrableOn.mono_set (hdt₀_lp.integrable one_le_two) (Ioo_subset_Ioo_right ht.2))
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_sub hn_int h0_int]
      have hsub_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 t),
          ‖((solSeq n).dtCHat r).1 k - (dtCHat₀ r).1 k‖ ≤
            Ck * Real.sqrt (K_c * Real.sqrt (muRegSeq n)) + Dk * muRegSeq n := by
        have hsub_set : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset hsub_set (solSeq n).u_ae_eq_w,
          ae_restrict_of_ae_restrict_of_subset hsub_set hlap_coeff]
          with r hr huw ⟨hl1, hl2⟩
        have hrIcc : r ∈ Icc 0 T := Ioo_subset_Icc_self (hsub_set hr)
        have hdif : ((solSeq n).dtCHat r).1 k - (dtCHat₀ r).1 k =
            -(convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
                (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
                ((solSeq n).w r - w₀ r)).1 k +
              (muRegSeq n : ℂ) * (lapModeOdd L₁ L₂ h 0 ((solSeq n).u r)).1 k +
              (K₂ : ℂ) * ((lapModeOdd L₁ L₂ h 1 ((solSeq n).u r)).1 k - (lap₁ r).1 k) +
              (K₃ : ℂ) *
                ((lapModeOdd L₁ L₂ h 2 ((solSeq n).u r)).1 k - (lap₂ r).1 k) := by
          have h1 := (solSeq n).dtCHat_eq r
          have h2 := hdt₀_eq r
          rw [h1, h2, muRegDtCHat_def, convOddH1_eq_convOddH1OfW, huw]
          have hsub_c := convOddH1OfW_sub hinit.1 hinit.2.1 hinit.2.2.1
            (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
            ((solSeq n).w r) (w₀ r)
          have hsub_ck : (convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
              ((solSeq n).w r - w₀ r)).1 k =
            (convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
              ((solSeq n).w r)).1 k -
            (convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
              (w₀ r)).1 k := by
            rw [hsub_c]; rfl
          rw [hsub_ck]
          simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul_of_tower,
            lp.coeFn_add, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply, Pi.neg_apply,
            Pi.smul_apply, Complex.real_smul]
          ring
        have hrate_r :
            ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w r - w₀ r)‖ ≤
            Real.sqrt (K_c * Real.sqrt (muRegSeq n)) :=
          Real.le_sqrt_of_sq_le (hz_rate n r hrIcc)
        have hconv_k :
            ‖(convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
                (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
                ((solSeq n).w r - w₀ r)).1 k‖ ≤
              Real.sqrt W * (perSobolevConst L₁ L₂ h * (2 * Mh + M3)) *
                Real.sqrt (K_c * Real.sqrt (muRegSeq n)) := by
          let cH : PerH := convH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV r 0))
              (perEvenToPerH (velUhHat hinit hV r 1)) (perOddToPerH (velU3Hat hinit hV r)))
            (perOddToPerH ((solSeq n).w r - w₀ r))
          have hck : (convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
              ((solSeq n).w r - w₀ r)).1 k = cH.1 k := rfl
          have hemb0 : (embedPerH L₁ L₂ h (Nat.zero_le 1) cH).1 k =
              (((Real.sqrt W)⁻¹ : ℝ) : ℂ) * cH.1 k := by
            rw [embedPerH_apply_coeff, embedFactor_succ, Real.sqrt_inv]
          have hnorm_ck :
              ‖cH.1 k‖ =
                Real.sqrt W * ‖(embedPerH L₁ L₂ h (Nat.zero_le 1) cH).1 k‖ := by
            rw [hemb0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hW)), ← mul_assoc,
              mul_inv_cancel₀ (Real.sqrt_pos.mpr hW).ne', one_mul]
          have hle_e : ‖(embedPerH L₁ L₂ h (Nat.zero_le 1) cH).1 k‖ ≤
              ‖embedPerH L₁ L₂ h (Nat.zero_le 1) cH‖ := by
            have h1 := (hasSum_norm_sq_L2Freq
              (embedPerH L₁ L₂ h (Nat.zero_le 1) cH).1).summable.le_tsum
              k (fun _ _ ↦ sq_nonneg _)
            have h2 := (norm_sq_PerH (embedPerH L₁ L₂ h (Nat.zero_le 1) cH)).symm
            nlinarith [norm_nonneg ((embedPerH L₁ L₂ h (Nat.zero_le 1) cH).1 k),
              norm_nonneg (embedPerH L₁ L₂ h (Nat.zero_le 1) cH)]
          have hnb := norm_embedPerH_convH1OfW_le hinit.1 hinit.2.1 hinit.2.2.1
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV r 0))
              (perEvenToPerH (velUhHat hinit hV r 1)) (perOddToPerH (velU3Hat hinit hV r)))
            (perOddToPerH ((solSeq n).w r - w₀ r))
          have hvs : ∑ j : Fin 3, ‖velVec L₁ L₂ h
              (perEvenToPerH (velUhHat hinit hV r 0))
              (perEvenToPerH (velUhHat hinit hV r 1))
              (perOddToPerH (velU3Hat hinit hV r)) j‖ ≤ 2 * Mh + M3 := by
            rw [Fin.sum_univ_three]
            simp only [velVec_zero, velVec_one, velVec_two]
            have h0 := (norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3)
              (perEvenToPerH (velUhHat hinit hV r 0))).trans (hMh r 0)
            have h1 := (norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3)
              (perEvenToPerH (velUhHat hinit hV r 1))).trans (hMh r 1)
            have h2 : ‖perOddToPerH (velU3Hat hinit hV r)‖ ≤ M3 := hM3 r
            linarith
          have hz_eq :
              ‖embedPerH L₁ L₂ h (by omega : 1 ≤ 2)
                (perOddToPerH ((solSeq n).w r - w₀ r))‖ =
              ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w r - w₀ r)‖ := by
            rw [← perOddToPerH_embedPerOdd, perOddToPerH.norm_map]
          rw [hck, hnorm_ck]
          calc Real.sqrt W * ‖(embedPerH L₁ L₂ h (Nat.zero_le 1) cH).1 k‖
            _ ≤ Real.sqrt W * ‖embedPerH L₁ L₂ h (Nat.zero_le 1) cH‖ :=
                mul_le_mul_of_nonneg_left hle_e (Real.sqrt_nonneg _)
            _ ≤ Real.sqrt W * (perSobolevConst L₁ L₂ h * (2 * Mh + M3) *
                  Real.sqrt (K_c * Real.sqrt (muRegSeq n))) := by
                refine mul_le_mul_of_nonneg_left (hnb.trans ?_) (Real.sqrt_nonneg _)
                rw [hz_eq]; gcongr
            _ = _ := by ring
        have hmu_k :
            ‖(muRegSeq n : ℂ) * (lapModeOdd L₁ L₂ h 0 ((solSeq n).u r)).1 k‖ ≤
              Dk * muRegSeq n := by
          have hl0 : (lapModeOdd L₁ L₂ h 0 ((solSeq n).u r)).1 k =
              derivFactor L₁ L₂ h 0 k * (Complex.I * (freqVec L₁ L₂ h k 0 : ℂ) *
                ((solSeq n).w r).1 k) := by
            have := congrArg (fun x : PerH ↦ x.1 k)
              (perOddToPerH_lapModeOdd L₁ L₂ h 0 ((solSeq n).u r))
            rw [perOddToPerH_val, derivMode_apply_coeff, derivMode_embedPerH_coeff,
              ← perOddToPerH_embedPerOdd, huw, perOddToPerH_val] at this
            exact this
          have hdf_le : ‖derivFactor L₁ L₂ h 0 k‖ ≤ 1 := by
            rw [derivFactor_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (Real.sqrt_pos.mpr hW), div_le_one (Real.sqrt_pos.mpr hW),
              ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by
              have h0 := Finset.single_le_sum (f := fun i : Fin 3 ↦ freqVec L₁ L₂ h k i ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
              dsimp only [W]; rw [freqSq_def]; linarith)
          have hw_k : ‖((solSeq n).w r).1 k‖ ≤ Real.sqrt C₀ := by
            have h1 := (hasSum_norm_sq_L2Freq ((solSeq n).w r).1).summable.le_tsum k
              (fun _ _ ↦ sq_nonneg _)
            have h2 : ∑' m, ‖((solSeq n).w r).1 m‖ ^ 2 = ‖(solSeq n).w r‖ ^ 2 := by
              rw [← perOddToPerH.norm_map, norm_sq_PerH]; rfl
            exact Real.le_sqrt_of_sq_le (by linarith [hw_bound n r hrIcc])
          rw [hl0, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Complex.norm_I, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (muRegSeq_pos n)]
          have hprod :
              ‖derivFactor L₁ L₂ h 0 k‖ *
                  (|freqVec L₁ L₂ h k 0| * ‖((solSeq n).w r).1 k‖) ≤
                1 * (|freqVec L₁ L₂ h k 0| * Real.sqrt C₀) := by gcongr
          dsimp only [Dk]
          nlinarith [muRegSeq_pos n]
        have hlap_diff (j : Fin 3) (lap : PerOddH)
            (hl : lap.1 k = derivFactor L₁ L₂ h j k *
              (Complex.I * (freqVec L₁ L₂ h k j : ℂ) * (w₀ r).1 k)) :
            ‖(lapModeOdd L₁ L₂ h j ((solSeq n).u r)).1 k - lap.1 k‖ ≤
              Real.sqrt W * |freqVec L₁ L₂ h k j| *
                Real.sqrt (K_c * Real.sqrt (muRegSeq n)) := by
          have hl_u : (lapModeOdd L₁ L₂ h j ((solSeq n).u r)).1 k =
              derivFactor L₁ L₂ h j k *
                (Complex.I * (freqVec L₁ L₂ h k j : ℂ) * ((solSeq n).w r).1 k) := by
            have := congrArg (fun x : PerH ↦ x.1 k)
              (perOddToPerH_lapModeOdd L₁ L₂ h j ((solSeq n).u r))
            rw [perOddToPerH_val, derivMode_apply_coeff, derivMode_embedPerH_coeff,
              ← perOddToPerH_embedPerOdd, huw, perOddToPerH_val] at this
            exact this
          have hdf_le : ‖derivFactor L₁ L₂ h j k‖ ≤ 1 := by
            rw [derivFactor_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (Real.sqrt_pos.mpr hW), div_le_one (Real.sqrt_pos.mpr hW),
              ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by
              have hj := Finset.single_le_sum (f := fun i : Fin 3 ↦ freqVec L₁ L₂ h k i ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
              dsimp only [W]; rw [freqSq_def]; linarith)
          have hdw_k : ‖((solSeq n).w r).1 k - (w₀ r).1 k‖ ≤
              Real.sqrt W * Real.sqrt (K_c * Real.sqrt (muRegSeq n)) := by
            have hzeq :
                (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w r - w₀ r)).1 k =
                (((Real.sqrt W)⁻¹ : ℝ) : ℂ) * (((solSeq n).w r).1 k - (w₀ r).1 k) := by
              have := congrArg (fun x : PerH ↦ x.1 k)
                (perOddToPerH_embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                  ((solSeq n).w r - w₀ r))
              rw [perOddToPerH_val, embedPerH_apply_coeff, embedFactor_succ, Real.sqrt_inv,
                perOddToPerH_val] at this
              exact this
            have hnorm_dw : ‖((solSeq n).w r).1 k - (w₀ r).1 k‖ =
                Real.sqrt W * ‖(embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                  ((solSeq n).w r - w₀ r)).1 k‖ := by
              rw [hzeq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hW)), ← mul_assoc,
                mul_inv_cancel₀ (Real.sqrt_pos.mpr hW).ne', one_mul]
            have hle_z : ‖(embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                  ((solSeq n).w r - w₀ r)).1 k‖ ≤
                ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq n).w r - w₀ r)‖ := by
              have h1 := (hasSum_norm_sq_L2Freq
                (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                  ((solSeq n).w r - w₀ r)).1).summable.le_tsum
                k (fun _ _ ↦ sq_nonneg _)
              have h2 : ∑' m, ‖(embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                  ((solSeq n).w r - w₀ r)).1 m‖ ^ 2 =
                  ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                    ((solSeq n).w r - w₀ r)‖ ^ 2 := by
                rw [← perOddToPerH.norm_map, norm_sq_PerH]; rfl
              nlinarith [norm_nonneg ((embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                ((solSeq n).w r - w₀ r)).1 k),
                norm_nonneg (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
                  ((solSeq n).w r - w₀ r))]
            rw [hnorm_dw]
            exact mul_le_mul_of_nonneg_left (hle_z.trans hrate_r) (Real.sqrt_nonneg _)
          have hfac : (lapModeOdd L₁ L₂ h j ((solSeq n).u r)).1 k - lap.1 k =
              derivFactor L₁ L₂ h j k * (Complex.I * (freqVec L₁ L₂ h k j : ℂ) *
                (((solSeq n).w r).1 k - (w₀ r).1 k)) := by
            rw [hl_u, hl]; ring
          rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          calc ‖derivFactor L₁ L₂ h j k‖ *
                (|freqVec L₁ L₂ h k j| * ‖((solSeq n).w r).1 k - (w₀ r).1 k‖)
            _ ≤ 1 * (|freqVec L₁ L₂ h k j| *
                  (Real.sqrt W * Real.sqrt (K_c * Real.sqrt (muRegSeq n)))) := by gcongr
            _ = _ := by ring
        rw [hdif]
        have h1 := norm_add_le
          (-(convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
              ((solSeq n).w r - w₀ r)).1 k +
            (muRegSeq n : ℂ) * (lapModeOdd L₁ L₂ h 0 ((solSeq n).u r)).1 k +
            (K₂ : ℂ) * ((lapModeOdd L₁ L₂ h 1 ((solSeq n).u r)).1 k - (lap₁ r).1 k))
          ((K₃ : ℂ) * ((lapModeOdd L₁ L₂ h 2 ((solSeq n).u r)).1 k - (lap₂ r).1 k))
        have h2 := norm_add_le
          (-(convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
              ((solSeq n).w r - w₀ r)).1 k +
            (muRegSeq n : ℂ) * (lapModeOdd L₁ L₂ h 0 ((solSeq n).u r)).1 k)
          ((K₂ : ℂ) * ((lapModeOdd L₁ L₂ h 1 ((solSeq n).u r)).1 k - (lap₁ r).1 k))
        have h3 := norm_add_le
          (-(convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r)
              ((solSeq n).w r - w₀ r)).1 k)
          ((muRegSeq n : ℂ) * (lapModeOdd L₁ L₂ h 0 ((solSeq n).u r)).1 k)
        rw [norm_neg] at h3
        have hk2 : ‖(K₂ : ℂ) *
              ((lapModeOdd L₁ L₂ h 1 ((solSeq n).u r)).1 k - (lap₁ r).1 k)‖ ≤
            |K₂| * (Real.sqrt W * |freqVec L₁ L₂ h k 1| *
              Real.sqrt (K_c * Real.sqrt (muRegSeq n))) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hlap_diff 1 (lap₁ r) (hl1 k)) (abs_nonneg K₂)
        have hk3 : ‖(K₃ : ℂ) *
              ((lapModeOdd L₁ L₂ h 2 ((solSeq n).u r)).1 k - (lap₂ r).1 k)‖ ≤
            |K₃| * (Real.sqrt W * |freqVec L₁ L₂ h k 2| *
              Real.sqrt (K_c * Real.sqrt (muRegSeq n))) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hlap_diff 2 (lap₂ r) (hl2 k)) (abs_nonneg K₃)
        dsimp only [Ck]
        linarith
      calc ‖∫ r in Ioo 0 t, (((solSeq n).dtCHat r).1 k - (dtCHat₀ r).1 k)‖
        _ ≤ ∫ r in Ioo 0 t, ‖((solSeq n).dtCHat r).1 k - (dtCHat₀ r).1 k‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _r in Ioo 0 t,
              (Ck * Real.sqrt (K_c * Real.sqrt (muRegSeq n)) + Dk * muRegSeq n) :=
            setIntegral_mono_ae_restrict (hn_int.sub h0_int).norm
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hsub_ae
        _ = t * (Ck * Real.sqrt (K_c * Real.sqrt (muRegSeq n)) + Dk * muRegSeq n) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), sub_zero]
    · have ht1 :
          Tendsto (fun n ↦ Ck * Real.sqrt (K_c * Real.sqrt (muRegSeq n))) atTop (𝓝 0) := by
        have h : Tendsto (fun n ↦ Real.sqrt (K_c * Real.sqrt (muRegSeq n))) atTop
            (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp
            (by simpa only [mul_zero] using tendsto_sqrt_muRegSeq.const_mul K_c)
        simpa only [Real.sqrt_zero, mul_zero] using h.const_mul Ck
      have ht2 : Tendsto (fun n ↦ Dk * muRegSeq n) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_muRegSeq.const_mul Dk
      simpa only [add_zero, mul_zero] using (ht1.add ht2).const_mul t
  have hL_eq : (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ t) -
      embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ 0)).1 k =
      ∫ r in (0 : ℝ)..t, (dtCHat₀ r).1 k :=
    tendsto_nhds_unique hL_tend (hR_tend.congr fun n ↦ (hseq_eq n).symm)
  rw [perOddToPerH_val, perOddToPerH_val, hrhs_ev]
  exact hL_eq

/-- Strong $L^2(0, T; \nabla_d H^1(\Omega))$ convergence of `(solSeq j).cPhys` to `cLoc`
obtained by passing the $\mu$-Cauchy diffusive-gradient integral bound to the limit $l \to \infty$
via Fatou and Monotone Convergence. -/
private lemma zeroViscosityLimit_diffusiveGrad_tendsto
    {ν₁ ν₂ ν₃ γ L₁ L₂ h K₂ K₃ T C₀ K_c : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hKc : 0 ≤ K_c)
    (solSeq : ∀ j : ℕ, MuRegModalSol hinit hV K₂ K₃ (muRegSeq j) T c₀ s
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
    (hw_bound : ∀ j : ℕ, ∀ t ∈ Icc 0 T, ‖(solSeq j).w t‖ ^ 2 ≤ C₀)
    (w₀ : ℝ → PerOddH) (cLoc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hw₀_bound : ∀ t ∈ Icc 0 T, ‖w₀ t‖ ^ 2 ≤ C₀)
    (hw₀_cont_k : ∀ k : Fin 3 → ℤ, ContinuousOn (fun t ↦ (w₀ t).1 k) (Icc 0 T))
    (hw_tend_k : ∀ t ∈ Icc 0 T, ∀ k : Fin 3 → ℤ,
      Tendsto (fun j ↦ ((solSeq j).w t).1 k) atTop (𝓝 ((w₀ t).1 k)))
    (hw₀_meas_Ioo : AEStronglyMeasurable w₀ (volume.restrict (Ioo 0 T)))
    (hcauchy_grad : ∀ j l : ℕ, ∫ r in Ioo 0 T,
        (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2 +
          K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2) ≤
      K_c * (Real.sqrt (muRegSeq j) + Real.sqrt (muRegSeq l)))
    (hdiff_ae_phys : ∀ j t,
      ((solSeq j).cPhys t - cLoc t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2
          (perOddToPerH ((solSeq j).w t - w₀ t)))
    (hdiff_grad_int : ∀ j : ℕ, IntegrableOn
      (fun t : ℝ ↦
        diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys t - cLoc t))
      (Icc 0 T) volume) :
    Tendsto (fun j : ℕ ↦
        ∫ t in Icc 0 T,
          diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys t - cLoc t))
      atTop (𝓝 0) := by
  let cMin : ℝ := min (2 * K₂) K₃
  have hcMin_pos : 0 < cMin := lt_min (by positivity) hK₃
  refine squeeze_zero
    (g := fun j ↦ (4 * boxVol L₁ L₂ h / cMin) * (K_c * Real.sqrt (muRegSeq j)))
    (fun j ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by
      simp only [diffusiveGradHkNormSq_apply]
      exact add_nonneg (domainHkNormSq_nonneg _ _ _) (domainHkNormSq_nonneg _ _ _))
    (fun j ↦ ?_) ?_
  · let fSeq : ℕ → ℝ → (Fin 3 → ℤ) → ℝ := fun l r k ↦
      2 * K₂ * ‖(derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - (solSeq l).w r)).1 k‖ ^ 2 +
        K₃ * ‖(derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - (solSeq l).w r)).1 k‖ ^ 2
    let fLim : ℝ → (Fin 3 → ℤ) → ℝ := fun r k ↦
      2 * K₂ * ‖(derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)).1 k‖ ^ 2 +
        K₃ * ‖(derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)).1 k‖ ^ 2
    have hcoord_cont_l (l : ℕ) (m : Fin 3) (k : Fin 3 → ℤ) :
        ContinuousOn (fun r ↦ (derivModeOdd L₁ L₂ h m ((solSeq j).w r - (solSeq l).w r)).1 k)
          (Icc 0 T) :=
      (((continuous_eval_L2Freq k).comp continuous_subtype_val).comp
        (derivModeOdd L₁ L₂ h m).continuous).comp_continuousOn
        ((solSeq j).w_cont.sub (solSeq l).w_cont)
    have hcoord_cont_0 (m : Fin 3) (k : Fin 3 → ℤ) :
        ContinuousOn (fun r ↦ (derivModeOdd L₁ L₂ h m ((solSeq j).w r - w₀ r)).1 k)
          (Icc 0 T) := by
      have heq : (fun r ↦ (derivModeOdd L₁ L₂ h m ((solSeq j).w r - w₀ r)).1 k) =
          fun r ↦ derivFactor L₁ L₂ h m k * (((solSeq j).w r).1 k - (w₀ r).1 k) := by
        funext r
        rw [derivModeOdd_apply, derivMode_apply_coeff, perOddToPerH_val]; rfl
      rw [heq]
      have hcj : ContinuousOn (fun r ↦ ((solSeq j).w r).1 k) (Icc 0 T) :=
        ((continuous_eval_L2Freq k).comp continuous_subtype_val).comp_continuousOn
          (solSeq j).w_cont
      exact continuousOn_const.mul (hcj.sub (hw₀_cont_k k))
    have hfSeq_m (l : ℕ) (k : Fin 3 → ℤ) :
        AEMeasurable (fun r ↦ ENNReal.ofReal (fSeq l r k)) (volume.restrict (Ioo 0 T)) :=
      ((ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul ((hcoord_cont_l l 1 k).norm.pow 2)).add
          (continuousOn_const.mul ((hcoord_cont_l l 2 k).norm.pow 2)))).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).aemeasurable
    have hfLim_m (k : Fin 3 → ℤ) :
        AEMeasurable (fun r ↦ ENNReal.ofReal (fLim r k)) (volume.restrict (Ioo 0 T)) :=
      ((ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul ((hcoord_cont_0 1 k).norm.pow 2)).add
          (continuousOn_const.mul ((hcoord_cont_0 2 k).norm.pow 2)))).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).aemeasurable
    have hlim_pt : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∀ k,
        Tendsto (fun l ↦ fSeq l r k) atTop (𝓝 (fLim r k)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr k
      have hmt (m : Fin 3) :
          Tendsto
            (fun l ↦ ‖(derivModeOdd L₁ L₂ h m ((solSeq j).w r - (solSeq l).w r)).1 k‖ ^ 2)
            atTop
            (𝓝 (‖(derivModeOdd L₁ L₂ h m ((solSeq j).w r - w₀ r)).1 k‖ ^ 2)) := by
        have h1 (l : ℕ) : (derivModeOdd L₁ L₂ h m ((solSeq j).w r - (solSeq l).w r)).1 k =
            derivFactor L₁ L₂ h m k * (((solSeq j).w r).1 k - ((solSeq l).w r).1 k) := by
          rw [derivModeOdd_apply, derivMode_apply_coeff, perOddToPerH_val]; rfl
        have h0 : (derivModeOdd L₁ L₂ h m ((solSeq j).w r - w₀ r)).1 k =
            derivFactor L₁ L₂ h m k * (((solSeq j).w r).1 k - (w₀ r).1 k) := by
          rw [derivModeOdd_apply, derivMode_apply_coeff, perOddToPerH_val]; rfl
        simp_rw [h1, h0]
        exact (((tendsto_const_nhds.sub
          (hw_tend_k r (Ioo_subset_Icc_self hr) k)).const_mul _).norm).pow 2
      exact ((hmt 1).const_mul (2 * K₂)).add ((hmt 2).const_mul K₃)
    have hbound_l (l N : ℕ) :
        ∫⁻ r in Ioo 0 T, ∑ k ∈ symBox N, ENNReal.ofReal (fSeq l r k) ≤
          ENNReal.ofReal (K_c * (Real.sqrt (muRegSeq j) + Real.sqrt (muRegSeq l))) := by
      have hint_l : IntegrableOn (fun r ↦
          2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2 +
            K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2)
          (Ioo 0 T) volume := by
        have hc (m : Fin 3) : ContinuousOn
            (fun r ↦ ‖derivModeOdd L₁ L₂ h m ((solSeq j).w r - (solSeq l).w r)‖ ^ 2)
            (Icc 0 T) :=
          (((derivModeOdd L₁ L₂ h m).continuous.comp_continuousOn
            ((solSeq j).w_cont.sub (solSeq l).w_cont)).norm).pow 2
        exact (((hc 1).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (2 * K₂)).add
          (((hc 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul K₃)
      have hpt_le (r : ℝ) : ∑ k ∈ symBox N, ENNReal.ofReal (fSeq l r k) ≤
          ENNReal.ofReal
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by dsimp only [fSeq]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 := (hasSum_norm_sq_L2Freq
          (derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - (solSeq l).w r)).1).summable.sum_le_tsum
          (symBox N) (fun _ _ ↦ sq_nonneg _)
        have h2 := (hasSum_norm_sq_L2Freq
          (derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - (solSeq l).w r)).1).summable.sum_le_tsum
          (symBox N) (fun _ _ ↦ sq_nonneg _)
        rw [← norm_sq_PerH] at h1 h2
        nlinarith
      calc ∫⁻ r in Ioo 0 T, ∑ k ∈ symBox N, ENNReal.ofReal (fSeq l r k)
        _ ≤ ∫⁻ r in Ioo 0 T, ENNReal.ofReal
              (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2 +
                K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2) :=
            lintegral_mono hpt_le
        _ = ENNReal.ofReal (∫ r in Ioo 0 T,
              (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2 +
                K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - (solSeq l).w r)‖ ^ 2)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_l
              (Eventually.of_forall fun _ ↦ by positivity)).symm
        _ ≤ ENNReal.ofReal (K_c * (Real.sqrt (muRegSeq j) + Real.sqrt (muRegSeq l))) :=
            ENNReal.ofReal_le_ofReal (hcauchy_grad j l)
    have hB_lim : Tendsto (fun l ↦ K_c * (Real.sqrt (muRegSeq j) + Real.sqrt (muRegSeq l)))
        atTop (𝓝 (K_c * Real.sqrt (muRegSeq j))) := by
      simpa only [add_zero] using (tendsto_const_nhds.add tendsto_sqrt_muRegSeq).const_mul K_c
    have hlint := lintegral_tsum_ennreal_le_of_tendsto _ hB_lim fSeq fLim hfSeq_m hfLim_m
      hlim_pt hbound_l
    have hint_lim : IntegrableOn (fun r ↦
        2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
          K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2)
        (Ioo 0 T) volume := by
      have hm (m : Fin 3) : IntegrableOn
          (fun r ↦ ‖derivModeOdd L₁ L₂ h m ((solSeq j).w r - w₀ r)‖ ^ 2)
          (Ioo 0 T) volume := by
        have hdw_m := ((solSeq j).w_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).sub hw₀_meas_Ioo
        refine Integrable.mono'
          (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 4 * C₀))
          (((derivModeOdd L₁ L₂ h m).continuous.comp_aestronglyMeasurable hdw_m).norm.pow 2)
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), derivModeOdd_apply]
        have h1 := norm_derivMode_le L₁ L₂ h m (perOddToPerH ((solSeq j).w r - w₀ r))
        rw [perOddToPerH.norm_map] at h1
        have htri := norm_sub_le ((solSeq j).w r) (w₀ r)
        have ha := hw_bound j r (Ioo_subset_Icc_self hr)
        have hb := hw₀_bound r (Ioo_subset_Icc_self hr)
        nlinarith [sq_nonneg (‖(solSeq j).w r‖ - ‖w₀ r‖),
          norm_nonneg ((solSeq j).w r - w₀ r),
          norm_nonneg (derivMode L₁ L₂ h m (perOddToPerH ((solSeq j).w r - w₀ r)))]
      exact ((hm 1).const_mul (2 * K₂)).add ((hm 2).const_mul K₃)
    have htsum_eq_lim (r : ℝ) :
        ∑' k, ENNReal.ofReal (fLim r k) =
          ENNReal.ofReal
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) := by
      have hs1 := ((hasSum_norm_sq_L2Freq
        (derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)).1).summable).mul_left (2 * K₂)
      have hs2 := ((hasSum_norm_sq_L2Freq
        (derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)).1).summable).mul_left K₃
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp only [fLim]; positivity)
        (hs1.add hs2)]
      congr 1
      rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, ← norm_sq_PerH, ← norm_sq_PerH]
    have hreal_bound : ∫ r in Ioo 0 T,
        (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
          K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) ≤
        K_c * Real.sqrt (muRegSeq j) := by
      simp_rw [htsum_eq_lim] at hlint
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lim
        (Eventually.of_forall fun _ ↦ by positivity)] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
    have hpt_grad (r : ℝ) :
        diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys r - cLoc r) ≤
          (4 * boxVol L₁ L₂ h / cMin) *
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) := by
      have hd_m (m : Fin 3) :
          weakPartialDeriv (periodicBox L₁ L₂ h) m ((solSeq j).cPhys r - cLoc r)
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (derivModeOdd L₁ L₂ h m ((solSeq j).w r - w₀ r)) := by
        rw [weakPartialDeriv_congr_ae m (hdiff_ae_phys j r), derivModeOdd_apply]
        exact weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 m _
      simp only [diffusiveGradHkNormSq_apply]
      rw [domainHkNormSq_congr_ae (hd_m 1), domainHkNormSq_congr_ae (hd_m 2)]
      have h1 := domainHkNormSq_toPhys_le hinit.1 hinit.2.1 hinit.2.2.1 1
        (derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r))
      have h2 := domainHkNormSq_toPhys_le hinit.1 hinit.2.1 hinit.2.2.1 1
        (derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r))
      have hfour : ((1 + 1 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
      rw [hfour] at h1 h2
      have hbv := (boxVol_pos hinit.1 hinit.2.1 hinit.2.2.1).le
      have hc1 : cMin ≤ 2 * K₂ := min_le_left _ _
      have hc2 : cMin ≤ K₃ := min_le_right _ _
      have hsum_le : cMin * (‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
          ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) ≤
        2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
          K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2 := by
        nlinarith [sq_nonneg ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖,
          sq_nonneg ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖]
      have hdiv_le : ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
          ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2 ≤
        (1 / cMin) * (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
          K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hcMin_pos]; exact hsum_le
      have hmul := mul_le_mul_of_nonneg_left hdiv_le
        (show 0 ≤ 4 * boxVol L₁ L₂ h by positivity)
      have heq_alg : 4 * boxVol L₁ L₂ h * (1 / cMin *
          (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
            K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2)) =
          (4 * boxVol L₁ L₂ h / cMin) *
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) := by ring
      linarith
    rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
    calc ∫ r in Ioo 0 T,
          diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys r - cLoc r)
      _ ≤ ∫ r in Ioo 0 T, (4 * boxVol L₁ L₂ h / cMin) *
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) :=
          setIntegral_mono_on ((hdiff_grad_int j).congr_set_ae Ioo_ae_eq_Icc)
            (hint_lim.const_mul _) measurableSet_Ioo fun r _ ↦ hpt_grad r
      _ = (4 * boxVol L₁ L₂ h / cMin) * ∫ r in Ioo 0 T,
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).w r - w₀ r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).w r - w₀ r)‖ ^ 2) :=
          integral_const_mul _ _
      _ ≤ (4 * boxVol L₁ L₂ h / cMin) * (K_c * Real.sqrt (muRegSeq j)) :=
          mul_le_mul_of_nonneg_left hreal_bound
            (by have := (boxVol_pos hinit.1 hinit.2.1 hinit.2.2.1).le; positivity)
  · simpa only [mul_zero] using
      (tendsto_sqrt_muRegSeq.const_mul K_c).const_mul (4 * boxVol L₁ L₂ h / cMin)

/-- **Zero-viscosity local strong existence and convergence** on any $[0, T]$ ($T > 0$):
constructs a $\mu_j = 1/(j+1)$ family of `MuRegModalSol`s and a limit `(cLoc, dtCLoc)` with an
explicit `perFourierEval` modal representation `w₀ : ℝ → PerOddH` satisfying all local
concentration solution clauses and strong convergence in $H^1(\Omega)$ and
$L^2(0, T; \nabla_d H^1(\Omega))$. -/
theorem exists_zeroViscosityLimit_local
    {ν₁ ν₂ ν₃ γ L₁ L₂ h K₂ K₃ T : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hT : 0 < T)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    ∃ (cLoc dtCLoc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (w₀ : ℝ → PerOddH)
      (solSeq : ∀ j : ℕ, MuRegModalSol hinit hV K₂ K₃ (muRegSeq j) T c₀ s
        hc₀ hc₀_per hc₀_odd hs hs_per hs_odd),
      cLoc 0 = c₀ ∧
      (∀ t : ℝ, t ≠ 0 → cLoc t = perFourierEval L₁ L₂ h 2 (perOddToPerH (w₀ t))) ∧
      (∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (cLoc t) ∧ IsOddInZ (cLoc t)) ∧
      (∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (cLoc t)) ∧
      (∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ t ∈ Icc 0 T,
        domainHkNormSq (periodicBox L₁ L₂ h) 2 (cLoc t) ≤ Mc) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cLoc t)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (cLoc t)) ∧
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cLoc t)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (cLoc t))) ∧
      IntegrableOn (fun t : ℝ ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cLoc t))
        (Icc 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), MemPeriodicDomainHk L₁ L₂ h 1 (dtCLoc t)) ∧
      IntegrableOn (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtCLoc t))
        (Icc 0 T) volume ∧
      HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T cLoc dtCLoc ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        (fun x ↦ dtCLoc t x + weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (cLoc t) x -
          (1 / h) * u3 t x -
          (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
              (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cLoc t)) x +
            K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cLoc t)) x) - s x)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun j : ℕ ↦
          domainHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys t - cLoc t))
        atTop (𝓝 0)) ∧
      (∀ j : ℕ, IntegrableOn
        (fun t : ℝ ↦
          diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys t - cLoc t))
        (Icc 0 T) volume) ∧
      Tendsto (fun j : ℕ ↦
          ∫ t in Icc 0 T,
            diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys t - cLoc t))
        atTop (𝓝 0) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hex⟩ :=
    exists_muRegModalSol_uniform hinit hV hK₂ hK₃ hT hc₀ hc₀_per hc₀_odd hs hs_per hs_odd
  let solSeq : ∀ j : ℕ, MuRegModalSol hinit hV K₂ K₃ (muRegSeq j) T c₀ s
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd :=
    fun j ↦ (hex (muRegSeq j) (muRegSeq_pos j)).choose
  have hsol_w (j : ℕ) : ∀ t ∈ Icc 0 T, ‖(solSeq j).w t‖ ^ 2 ≤ C₀ :=
    ((hex (muRegSeq j) (muRegSeq_pos j)).choose_spec).1
  have hsol_diff (j : ℕ) : ∫ r in Ioo 0 T,
      (muRegSeq j * ‖derivModeOdd L₁ L₂ h 0 ((solSeq j).u r)‖ ^ 2 +
        K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq j).u r)‖ ^ 2 +
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 ((solSeq j).u r)‖ ^ 2) ≤ C₁ :=
    ((hex (muRegSeq j) (muRegSeq_pos j)).choose_spec).2
  obtain ⟨K_c, hKc, hcauchy⟩ :=
    muRegModalSol_h1_cauchy hinit hV hK₂ hK₃ hT
      (hc₀ := hc₀) (hc₀_per := hc₀_per) (hc₀_odd := hc₀_odd)
      (hs := hs) (hs_per := hs_per) (hs_odd := hs_odd)
  let c₀Hat : PerOddH :=
    ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per) hc₀_odd
  let sHat : PerOddH :=
    ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per) hs_odd
  obtain ⟨w₀, hw₀_zero, hw₀_bound, hz_rate, hw₀_cont_k, hw_tend_k⟩ :=
    exists_modal_h2_limit hT.le hKc c₀Hat (fun j ↦ (solSeq j).w)
      (fun j ↦ (solSeq j).w_cont) (fun j ↦ (solSeq j).w_zero) hsol_w
      (fun j l ↦ (hcauchy (muRegSeq_pos j) (muRegSeq_pos l) (solSeq j) (solSeq l)).1)
  have hdiff_23 (n : ℕ) : ∫ r in Ioo 0 T,
      (K₂ * ‖derivModeOdd L₁ L₂ h 1 ((solSeq n).u r)‖ ^ 2 +
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 ((solSeq n).u r)‖ ^ 2) ≤ C₁ := by
    have hc (j : Fin 3) : IntegrableOn
        (fun r ↦ ‖derivModeOdd L₁ L₂ h j ((solSeq n).u r)‖ ^ 2) (Ioo 0 T) volume :=
      (memLp_two_iff_integrable_sq_norm
        ((derivModeOdd L₁ L₂ h j).continuous.comp_aestronglyMeasurable
          (solSeq n).u_memLp.aestronglyMeasurable)).1
        ((derivModeOdd L₁ L₂ h j).comp_memLp' (solSeq n).u_memLp)
    refine (setIntegral_mono_on (((hc 1).const_mul K₂).add ((hc 2).const_mul (K₃ / 2)))
      ((((hc 0).const_mul (muRegSeq n)).add ((hc 1).const_mul K₂)).add
        ((hc 2).const_mul (K₃ / 2)))
      measurableSet_Ioo fun r _ ↦ ?_).trans (hsol_diff n)
    have h0 : 0 ≤ muRegSeq n * ‖derivModeOdd L₁ L₂ h 0 ((solSeq n).u r)‖ ^ 2 := by
      have := muRegSeq_pos n; positivity
    dsimp only [Pi.add_apply]; linarith
  obtain ⟨d₁, d₂, lap₁, lap₂, hd₁_lp, hd₂_lp, hlap₁_lp, hlap₂_lp, hderiv_ae⟩ :=
    exists_diffusiveDeriv_limit hK₂ hK₃ (fun n ↦ (solSeq n).u) (fun n ↦ (solSeq n).w) w₀
      (fun n ↦ (solSeq n).u_memLp) (fun n ↦ (solSeq n).u_ae_eq_w)
      hw₀_cont_k hw_tend_k hdiff_23
  -- Assemble `dtCHat₀` and verify `MemLp dtCHat₀ 2 (Ioo 0 T)` and the modal integral identity.
  let dtCHat₀ : ℝ → PerOddH := fun r ↦
    -convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
        (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (w₀ r) +
      embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((1 / h) • velU3Hat hinit hV r + sHat) +
      K₂ • lap₁ r + K₃ • lap₂ r
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hrestrict_eq : volume.restrict (Ioo 0 T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hw₀_meas_Icc : AEStronglyMeasurable w₀ (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_perOddH_of_coords fun k ↦
      (hw₀_cont_k k).aestronglyMeasurable measurableSet_Icc
  have hw₀_meas_Ioo : AEStronglyMeasurable w₀ (volume.restrict (Ioo 0 T)) := by
    rw [hrestrict_eq]; exact hw₀_meas_Icc
  obtain ⟨Mh, M3, hMh_nn, hM3_nn, hMh, hM3⟩ := exists_uniform_velHat_bounds hinit hV
  have hCS_nn := (perSobolevConst_pos hinit.1 hinit.2.1 hinit.2.2.1).le
  have hvel_m := aestronglyMeasurable_velHat_Icc hinit hV hT.le
  have hvel_m_Ioo_3 : AEStronglyMeasurable (velU3Hat hinit hV) (volume.restrict (Ioo 0 T)) :=
    hvel_m.2.1.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hvel_m_Ioo_3v (j : Fin 3) : AEStronglyMeasurable (fun r ↦ vel3Hat hinit hV r j)
      (volume.restrict (Ioo 0 T)) :=
    (hvel_m.2.2 j).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hdt₀_lp : MemLp dtCHat₀ 2 (volume.restrict (Ioo 0 T)) := by
    have hconv_lp : MemLp (fun r ↦ convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
        (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (w₀ r))
        2 (volume.restrict (Ioo 0 T)) := by
      have hcomp_m : AEStronglyMeasurable
          (fun r ↦ convH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV r 0))
              (perEvenToPerH (velUhHat hinit hV r 1)) (perOddToPerH (velU3Hat hinit hV r)))
            (perOddToPerH (w₀ r))) (volume.restrict (Ioo 0 T)) := by
        have heq_s : (fun r ↦ convH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV r 0))
              (perEvenToPerH (velUhHat hinit hV r 1)) (perOddToPerH (velU3Hat hinit hV r)))
            (perOddToPerH (w₀ r))) =
          fun r ↦ ∑ j : Fin 3, mulH2H1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (vel3Hat hinit hV r j) (derivMode L₁ L₂ h j (perOddToPerH (w₀ r))) := by
          funext r
          simp only [convH1OfW_def, Fin.sum_univ_three, velVec_zero, velVec_one, velVec_two,
            vel3Hat_zero, vel3Hat_one, vel3Hat_two]
        rw [heq_s]
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
        have hm2 := ((derivMode L₁ L₂ h j).continuous.comp
          perOddToPerH.continuous).comp_aestronglyMeasurable hw₀_meas_Ioo
        exact (mulH2H1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1).aestronglyMeasurable_comp₂
          (hvel_m_Ioo_3v j) hm2
      have hmeas_c : AEStronglyMeasurable
          (fun r ↦ convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (w₀ r))
          (volume.restrict (Ioo 0 T)) :=
        aestronglyMeasurable_perOddH_of_coords fun k ↦ by
          change AEStronglyMeasurable
            (fun r ↦ (convH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV r 0))
              (perEvenToPerH (velUhHat hinit hV r 1)) (perOddToPerH (velU3Hat hinit hV r)))
            (perOddToPerH (w₀ r))).1 k) (volume.restrict (Ioo 0 T))
          exact ((continuous_eval_L2Freq k).comp
            continuous_subtype_val).comp_aestronglyMeasurable hcomp_m
      refine MemLp.of_bound hmeas_c
        (4 * perSobolevConst L₁ L₂ h * (2 * Mh + M3) * Real.sqrt C₀)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      rw [← perOddToPerH.norm_map, perOddToPerH_convOddH1OfW]
      have hnb := norm_convH1OfW_le hinit.1 hinit.2.1 hinit.2.2.1
        (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV r 0))
          (perEvenToPerH (velUhHat hinit hV r 1)) (perOddToPerH (velU3Hat hinit hV r)))
        (perOddToPerH (w₀ r))
      have hvs : ∑ j : Fin 3, ‖velVec L₁ L₂ h
          (perEvenToPerH (velUhHat hinit hV r 0))
          (perEvenToPerH (velUhHat hinit hV r 1))
          (perOddToPerH (velU3Hat hinit hV r)) j‖ ≤ 2 * Mh + M3 := by
        rw [Fin.sum_univ_three]
        simp only [velVec_zero, velVec_one, velVec_two]
        have h0 := (norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3)
          (perEvenToPerH (velUhHat hinit hV r 0))).trans (hMh r 0)
        have h1 := (norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3)
          (perEvenToPerH (velUhHat hinit hV r 1))).trans (hMh r 1)
        have h2 : ‖perOddToPerH (velU3Hat hinit hV r)‖ ≤ M3 := hM3 r
        linarith
      have hwn : ‖perOddToPerH (w₀ r)‖ ≤ Real.sqrt C₀ := by
        rw [perOddToPerH.norm_map]
        exact Real.le_sqrt_of_sq_le (hw₀_bound r (Ioo_subset_Icc_self hr))
      exact hnb.trans (by gcongr)
    have hrhs_lp : MemLp (fun r ↦ embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
        ((1 / h) • velU3Hat hinit hV r + sHat)) 2 (volume.restrict (Ioo 0 T)) :=
      MemLp.of_bound
        ((embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)).continuous.comp_aestronglyMeasurable
          ((hvel_m_Ioo_3.const_smul (1 / h)).add aestronglyMeasurable_const))
        ((1 / h) * M3 + ‖sHat‖) (Eventually.of_forall fun r ↦ by
          refine (norm_embedPerOdd_le L₁ L₂ h (by omega : 1 ≤ 2) _).trans ?_
          calc ‖(1 / h) • velU3Hat hinit hV r + sHat‖
            _ ≤ ‖(1 / h) • velU3Hat hinit hV r‖ + ‖sHat‖ := norm_add_le _ _
            _ = (1 / h) * ‖velU3Hat hinit hV r‖ + ‖sHat‖ := by
                rw [norm_smul, Real.norm_eq_abs,
                  abs_of_pos (by have := hinit.2.2.1; positivity)]
            _ ≤ (1 / h) * M3 + ‖sHat‖ := by have := hinit.2.2.1; gcongr; exact hM3 r)
    exact ((hconv_lp.neg.add hrhs_lp).add (hlap₁_lp.const_smul K₂)).add
      (hlap₂_lp.const_smul K₃)
  have hlap_coeff : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      (∀ k, (lap₁ r).1 k = derivFactor L₁ L₂ h 1 k *
        (Complex.I * (freqVec L₁ L₂ h k 1 : ℂ) * (w₀ r).1 k)) ∧
      (∀ k, (lap₂ r).1 k = derivFactor L₁ L₂ h 2 k *
        (Complex.I * (freqVec L₁ L₂ h k 2 : ℂ) * (w₀ r).1 k)) := by
    filter_upwards [hderiv_ae] with r ⟨_, _, hl1, hl2, hd1k, hd2k⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have := congrArg (fun x : PerH ↦ x.1 k) hl1
      rw [perOddToPerH_val, derivMode_apply_coeff, hd1k k] at this; exact this
    · have := congrArg (fun x : PerH ↦ x.1 k) hl2
      rw [perOddToPerH_val, derivMode_apply_coeff, hd2k k] at this; exact this
  have hmodal₀ := limit_modal_integral hinit hV solSeq hsol_w w₀ lap₁ lap₂
    hw₀_zero hz_rate hlap_coeff dtCHat₀ hdt₀_lp fun _ ↦ rfl
  -- Define physical limit fields `cLoc`, `dtCLoc`.
  let cLoc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    if t = 0 then c₀ else perFourierEval L₁ L₂ h 2 (perOddToPerH (w₀ t))
  let dtCLoc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (dtCHat₀ t))
  have hcLoc_box (t : ℝ) :
      cLoc t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (perOddToPerH (w₀ t)) := by
    by_cases ht : t = 0
    · subst ht
      simp only [cLoc, ↓reduceIte, hw₀_zero, c₀Hat, perOddToPerH_ofPeriodicOddHk]
      exact (toPhys_ofPeriodicHk_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per)).symm
    · simp only [cLoc, ht, ↓reduceIte]
      exact (toPhys_ae_eq_fourierEval_box hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _).symm
  have hcLoc_ext (t : ℝ) :
      cLoc t =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (perOddToPerH (w₀ t)) := by
    by_cases ht : t = 0
    · subst ht
      simp only [cLoc, ↓reduceIte, hw₀_zero, c₀Hat, perOddToPerH_ofPeriodicOddHk]
      exact (toPhys_ofPeriodicHk_ae_eq_ext hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per)).symm
    · simp only [cLoc, ht, ↓reduceIte]
      exact (toPhys_ae_eq_fourierEval_ext hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _).symm
  have hderiv_Icc : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (d₁ r) =
        derivMode L₁ L₂ h 1 (perOddToPerH (w₀ r)) ∧
      embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (d₂ r) =
        derivMode L₁ L₂ h 2 (perOddToPerH (w₀ r)) ∧
      perOddToPerH (lap₁ r) = derivMode L₁ L₂ h 1 (d₁ r) ∧
      perOddToPerH (lap₂ r) = derivMode L₁ L₂ h 2 (d₂ r) ∧
      (∀ k, (d₁ r).1 k = Complex.I * (freqVec L₁ L₂ h k 1 : ℂ) * (w₀ r).1 k) ∧
      (∀ k, (d₂ r).1 k = Complex.I * (freqVec L₁ L₂ h k 2 : ℂ) * (w₀ r).1 k) := by
    rw [← hrestrict_eq]; exact hderiv_ae
  -- Diffusive regularity, integrability, weak time derivative, and PDE residual for `cLoc`.
  have hper_odd : ∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (cLoc t) ∧ IsOddInZ (cLoc t) := by
    intro t _
    by_cases ht : t = 0
    · subst ht; simp only [cLoc, ↓reduceIte]; exact ⟨hc₀_per, hc₀_odd⟩
    · simp only [cLoc, ht, ↓reduceIte]
      exact ⟨isBoxPeriodic_perFourierEval hinit.1 hinit.2.1 hinit.2.2.1 2 _,
        isOddInZ_perFourierEval 2 _⟩
  have hmem2 : ∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (cLoc t) := by
    intro t _
    by_cases ht : t = 0
    · subst ht; simp only [cLoc, ↓reduceIte]; exact hc₀
    · simp only [cLoc, ht, ↓reduceIte]
      exact memPeriodicDomainHk_fourierEval hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _
  have hMc : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ t ∈ Icc 0 T,
      domainHkNormSq (periodicBox L₁ L₂ h) 2 (cLoc t) ≤ Mc := by
    refine ⟨9 * boxVol L₁ L₂ h * C₀,
      by have := boxVol_pos hinit.1 hinit.2.1 hinit.2.2.1; positivity, fun t ht ↦ ?_⟩
    rw [domainHkNormSq_congr_ae (hcLoc_box t)]
    have h1 := domainHkNormSq_toPhys_le hinit.1 hinit.2.1 hinit.2.2.1 2 (perOddToPerH (w₀ t))
    rw [perOddToPerH.norm_map] at h1
    have h2 : ((2 + 1 : ℕ) : ℝ) ^ 2 = 9 := by norm_num
    rw [h2] at h1
    have hbv := (boxVol_pos hinit.1 hinit.2.1 hinit.2.2.1).le
    have h3 := hw₀_bound t ht
    nlinarith
  have hd_box_ext : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cLoc t)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (d₁ t) ∧
      weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (cLoc t)
        =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (d₁ t) ∧
      weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cLoc t)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (d₂ t) ∧
      weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (cLoc t)
        =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (d₂ t) := by
    filter_upwards [hderiv_Icc] with t ⟨he1, he2, _, _, _, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [weakPartialDeriv_congr_ae 1 (hcLoc_box t)]
      refine (weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 1 _).trans ?_
      rw [← he1]
      exact toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 (by omega : 1 ≤ 2) (d₁ t)
    · rw [weakPartialDeriv_congr_ae 1 (hcLoc_ext t)]
      refine (weakPartialDeriv_toPhys_ext_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 1 _).trans ?_
      rw [← he1]
      exact toPhys_embedPerH_ae_eq_ext hinit.1 hinit.2.1 hinit.2.2.1 (by omega : 1 ≤ 2) (d₁ t)
    · rw [weakPartialDeriv_congr_ae 2 (hcLoc_box t)]
      refine (weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 2 _).trans ?_
      rw [← he2]
      exact toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 (by omega : 1 ≤ 2) (d₂ t)
    · rw [weakPartialDeriv_congr_ae 2 (hcLoc_ext t)]
      refine (weakPartialDeriv_toPhys_ext_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 2 _).trans ?_
      rw [← he2]
      exact toPhys_embedPerH_ae_eq_ext hinit.1 hinit.2.1 hinit.2.2.1 (by omega : 1 ≤ 2) (d₂ t)
  have hmem_diff : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemDomainHk (periodicBox L₁ L₂ h) 2
        (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cLoc t)) ∧
      MemDomainHk (extPeriodicBox L₁ L₂ h) 2
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (cLoc t)) ∧
      MemDomainHk (periodicBox L₁ L₂ h) 2
        (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cLoc t)) ∧
      MemDomainHk (extPeriodicBox L₁ L₂ h) 2
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (cLoc t)) := by
    filter_upwards [hd_box_ext] with t ⟨hb1, he1, hb2, he2⟩
    have hm1 := memPeriodicDomainHk_toPhys hinit.1 hinit.2.1 hinit.2.2.1 2 (d₁ t)
    have hm2 := memPeriodicDomainHk_toPhys hinit.1 hinit.2.1 hinit.2.2.1 2 (d₂ t)
    exact ⟨hm1.1.congr_ae hb1.symm, hm1.2.congr_ae he1.symm,
      hm2.1.congr_ae hb2.symm, hm2.2.congr_ae he2.symm⟩
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cLoc t))
      (Icc 0 T) volume := by
    have hd1_Icc : MemLp d₁ 2 (volume.restrict (Icc 0 T)) := by
      rw [← hrestrict_eq]; exact hd₁_lp
    have hd2_Icc : MemLp d₂ 2 (volume.restrict (Icc 0 T)) := by
      rw [← hrestrict_eq]; exact hd₂_lp
    have hi1 := integrableOn_domainHkNormSq_toPhys hinit.1 hinit.2.1 hinit.2.2.1 2
      hd1_Icc.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hd1_Icc.aestronglyMeasurable).1 hd1_Icc)
    have hi2 := integrableOn_domainHkNormSq_toPhys hinit.1 hinit.2.1 hinit.2.2.1 2
      hd2_Icc.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hd2_Icc.aestronglyMeasurable).1 hd2_Icc)
    refine (hi1.add hi2).congr_fun_ae ?_
    filter_upwards [hd_box_ext] with t ⟨hb1, _, hb2, _⟩
    simp only [Pi.add_apply, diffusiveGradHkNormSq_apply]
    rw [domainHkNormSq_congr_ae hb1.symm, domainHkNormSq_congr_ae hb2.symm]
  have hdt_mem1 : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicDomainHk L₁ L₂ h 1 (dtCLoc t) :=
    Eventually.of_forall fun t ↦
      memPeriodicDomainHk_toPhys hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (dtCHat₀ t))
  have hint_dt : IntegrableOn
      (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtCLoc t)) (Icc 0 T) volume := by
    have hdt_Icc : MemLp dtCHat₀ 2 (volume.restrict (Icc 0 T)) := by
      rw [← hrestrict_eq]; exact hdt₀_lp
    have hsq := (memLp_two_iff_integrable_sq_norm
      (perOddToPerH.continuous.comp_aestronglyMeasurable hdt_Icc.aestronglyMeasurable)).1
      (perOddToPerH.toContinuousLinearMap.comp_memLp' hdt_Icc)
    exact integrableOn_domainHkNormSq_toPhys hinit.1 hinit.2.1 hinit.2.2.1 1
      (perOddToPerH.continuous.comp_aestronglyMeasurable hdt_Icc.aestronglyMeasurable) hsq
  have hwt : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T cLoc dtCLoc :=
    perHasScalarWeakTimeDerivOn_of_modal_integral hinit.1 hinit.2.1 hinit.2.2.1
      hdt₀_lp hmodal₀ (fun t _ ↦ hcLoc_box t) (fun _ _ ↦ EventuallyEq.rfl)
  have hpde : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (fun x ↦ dtCLoc t x + weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (cLoc t) x -
        (1 / h) * u3 t x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cLoc t)) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cLoc t)) x) - s x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hderiv_Icc, hd_box_ext]
      with t ht ⟨_, _, hl1, hl2, _, _⟩ ⟨hb1, _, hb2, _⟩
    have hd_all (j : Fin 3) :
        weakPartialDeriv (periodicBox L₁ L₂ h) j (cLoc t)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
          (derivMode L₁ L₂ h j (perOddToPerH (w₀ t))) := by
      rw [weakPartialDeriv_congr_ae j (hcLoc_box t)]
      exact weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 j _
    have hdd1 :
        weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cLoc t))
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (lap₁ t)) := by
      rw [weakPartialDeriv_congr_ae 1 hb1, hl1]
      exact weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 1 (d₁ t)
    have hdd2 :
        weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cLoc t))
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (lap₂ t)) := by
      rw [weakPartialDeriv_congr_ae 2 hb2, hl2]
      exact weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 2 (d₂ t)
    have hconv_ae :
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
          (perOddToPerH (convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (w₀ t)))
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (cLoc t) := by
      rw [perOddToPerH_convOddH1OfW]
      let m0 : PerH := mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t 0)
        (embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h 0 (perOddToPerH (w₀ t))))
      let m1 : PerH := mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t 1)
        (embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h 1 (perOddToPerH (w₀ t))))
      let m2 : PerH := mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t 2)
        (embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h 2 (perOddToPerH (w₀ t))))
      have hterm (j : Fin 3) :
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 0
            (mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t j)
              (embedPerH L₁ L₂ h (Nat.zero_le 1)
                (derivMode L₁ L₂ h j (perOddToPerH (w₀ t)))))
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          fun x ↦ perFourierEval L₁ L₂ h 2 (vel3Hat hinit hV t j) x *
            weakPartialDeriv (periodicBox L₁ L₂ h) j (cLoc t) x := by
        refine (toPhys_mulH2L2_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 _ _).trans ?_
        filter_upwards [toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1
            (Nat.zero_le 1) (derivMode L₁ L₂ h j (perOddToPerH (w₀ t))), hd_all j]
          with x hx1 hx2
        rw [hx1, hx2]
      have hstep0 :
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (convH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
                (perEvenToPerH (velUhHat hinit hV t 1)) (perOddToPerH (velU3Hat hinit hV t)))
              (perOddToPerH (w₀ t)))
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 0 (m0 + m1 + m2) := by
        refine (toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1
          (Nat.zero_le 1) _).symm.trans ?_
        have heq_m : embedPerH L₁ L₂ h (Nat.zero_le 1)
            (convH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
                (perEvenToPerH (velUhHat hinit hV t 1)) (perOddToPerH (velU3Hat hinit hV t)))
              (perOddToPerH (w₀ t))) = m0 + m1 + m2 := by
          simp only [convH1OfW_def, Fin.sum_univ_three, map_add,
            embedPerH_mulH2H1 hinit.1 hinit.2.1 hinit.2.2.1,
            velVec_zero, velVec_one, velVec_two, vel3Hat_zero, vel3Hat_one, vel3Hat_two,
            m0, m1, m2]
        rw [heq_m]
      refine hstep0.trans ?_
      filter_upwards [toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 0 (m0 + m1) m2,
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 0 m0 m1,
        hterm 0, hterm 1, hterm 2,
        fourierEval_vel3Hat_ae_eq_box hinit hV ht.1 0,
        fourierEval_vel3Hat_ae_eq_box hinit hV ht.1 1,
        fourierEval_vel3Hat_ae_eq_box hinit hV ht.1 2]
        with x ha1 ha2 ht0 ht1 ht2 hv0 hv1 hv2
      simp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, ht0, ht1, ht2, hv0, hv1, hv2, weakConvect3D_apply]
    have hrhs_ae :
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
          (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
            ((1 / h) • velU3Hat hinit hV t + sHat)))
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        fun x ↦ (1 / h) * u3 t x + s x := by
      rw [perOddToPerH_embedPerOdd]
      refine (toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1
        (by omega : 1 ≤ 2) _).trans ?_
      simp only [map_add, map_smul]
      let v3H : PerH := perOddToPerH (velU3Hat hinit hV t)
      let sH : PerH := perOddToPerH sHat
      filter_upwards [toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 ((1 / h) • v3H) sH,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 (1 / h) v3H,
        toPhys_velU3Hat_ae_eq_box hinit hV ht.1,
        toPhys_ofPeriodicHk_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
          (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per)] with x ha hs1 hu3 hsx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1
      have hsx' : toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 sH x = s x := hsx
      rw [ha, hs1, hu3, hsx']
    have hdt_exp :
        dtCLoc t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        fun x ↦
          -toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (w₀ t))) x +
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
              ((1 / h) • velU3Hat hinit hV t + sHat))) x +
          K₂ * toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (lap₁ t)) x +
          K₃ * toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (lap₂ t)) x := by
      change toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
        (perOddToPerH (dtCHat₀ t)) =ᵐ[_] _
      dsimp only [dtCHat₀]
      rw [map_add, map_add, map_add, map_neg, map_smul, map_smul]
      let pC : PerH := perOddToPerH (convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
        (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (w₀ t))
      let pR : PerH := perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
        ((1 / h) • velU3Hat hinit hV t + sHat))
      let pL1 : PerH := perOddToPerH (lap₁ t)
      let pL2 : PerH := perOddToPerH (lap₂ t)
      filter_upwards [
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1
          (-pC + pR + K₂ • pL1) (K₃ • pL2),
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 (-pC + pR) (K₂ • pL1),
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 (-pC) pR,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 (-1 : ℝ) pC,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 K₂ pL1,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 K₃ pL2]
        with x ha1 ha2 ha3 hneg hm1 hm2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 ha3 hneg hm1 hm2
      have hneg' : toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (-pC) x =
          -toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 pC x := by
        simpa only [neg_one_smul, neg_one_mul] using hneg
      rw [ha1, ha2, ha3, hneg', hm1, hm2]
    filter_upwards [hdt_exp, hconv_ae, hrhs_ae, hdd1, hdd2] with x hdt hc hr hl1 hl2
    rw [hdt, hc, hr, hl1, hl2]
    simp only [Pi.zero_apply]; ring
  -- Strong convergence clauses in $H^1(\Omega)$ and $L^2(0, T; \nabla_d H^1(\Omega))$.
  have hdiff_ae_phys (j : ℕ) (t : ℝ) :
      ((solSeq j).cPhys t - cLoc t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2
          (perOddToPerH ((solSeq j).w t - w₀ t)) := by
    refine (((solSeq j).cPhys_ae_eq_toPhys_box t).sub (hcLoc_box t)).trans ?_
    rw [map_sub]
    exact (toPhys_sub_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 _ _).symm
  have hconv_H1 : ∀ t ∈ Icc 0 T, Tendsto (fun j : ℕ ↦
      domainHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys t - cLoc t)) atTop (𝓝 0) := by
    intro t ht
    refine squeeze_zero
      (g := fun j ↦ (4 * boxVol L₁ L₂ h * K_c) * Real.sqrt (muRegSeq j))
      (fun _ ↦ domainHkNormSq_nonneg _ _ _) (fun j ↦ ?_) ?_
    · have hae1 : ((solSeq j).cPhys t - cLoc t) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
              ((solSeq j).w t - w₀ t))) := by
        refine (hdiff_ae_phys j t).trans ?_
        rw [perOddToPerH_embedPerOdd]
        exact (toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 (by omega : 1 ≤ 2) _).symm
      rw [domainHkNormSq_congr_ae hae1]
      have h1 := domainHkNormSq_toPhys_le hinit.1 hinit.2.1 hinit.2.2.1 1
        (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((solSeq j).w t - w₀ t)))
      rw [perOddToPerH.norm_map] at h1
      have h2 : ((1 + 1 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
      rw [h2] at h1
      have hbv := (boxVol_pos hinit.1 hinit.2.1 hinit.2.2.1).le
      exact h1.trans (by nlinarith [hz_rate j t ht])
    · simpa only [mul_zero] using
        tendsto_sqrt_muRegSeq.const_mul (4 * boxVol L₁ L₂ h * K_c)
  have hdiff_grad_int (j : ℕ) : IntegrableOn
      (fun t : ℝ ↦
        diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 1 ((solSeq j).cPhys t - cLoc t))
      (Icc 0 T) volume := by
    have hdw_meas : AEStronglyMeasurable (fun t ↦ perOddToPerH ((solSeq j).w t - w₀ t))
        (volume.restrict (Icc 0 T)) :=
      perOddToPerH.continuous.comp_aestronglyMeasurable
        (((solSeq j).w_cont.aestronglyMeasurable measurableSet_Icc).sub hw₀_meas_Icc)
    have hdw_sq (m : Fin 3) : IntegrableOn
        (fun t ↦ ‖derivMode L₁ L₂ h m (perOddToPerH ((solSeq j).w t - w₀ t))‖ ^ 2)
        (Icc 0 T) volume := by
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 4 * C₀))
        (((derivMode L₁ L₂ h m).continuous.comp_aestronglyMeasurable hdw_meas).norm.pow 2)
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := norm_derivMode_le L₁ L₂ h m (perOddToPerH ((solSeq j).w t - w₀ t))
      rw [perOddToPerH.norm_map] at h1
      have htri : ‖(solSeq j).w t - w₀ t‖ ≤ ‖(solSeq j).w t‖ + ‖w₀ t‖ :=
        norm_sub_le _ _
      have ha := hsol_w j t ht
      have hb := hw₀_bound t ht
      nlinarith [sq_nonneg (‖(solSeq j).w t‖ - ‖w₀ t‖),
        norm_nonneg ((solSeq j).w t - w₀ t),
        norm_nonneg (derivMode L₁ L₂ h m (perOddToPerH ((solSeq j).w t - w₀ t)))]
    refine (integrableOn_diffusiveGradHkNormSq_toPhys hinit.1 hinit.2.1 hinit.2.2.1 1
      hdw_meas (hdw_sq 1) (hdw_sq 2)).congr_fun_ae (Eventually.of_forall fun t ↦ ?_)
    exact diffusiveGradHkNormSq_congr_ae (hdiff_ae_phys j t).symm
  have hconv_grad := zeroViscosityLimit_diffusiveGrad_tendsto hinit hV hK₂ hK₃ hKc
    solSeq hsol_w w₀ cLoc hw₀_bound hw₀_cont_k hw_tend_k hw₀_meas_Ioo
    (fun j l ↦ (hcauchy (muRegSeq_pos j) (muRegSeq_pos l) (solSeq j) (solSeq l)).2)
    hdiff_ae_phys hdiff_grad_int
  refine ⟨cLoc, dtCLoc, w₀, solSeq, by simp [cLoc], fun t ht ↦ by simp [cLoc, ht],
    hper_odd, hmem2, hMc, hmem_diff, hint_diff, hdt_mem1, hint_dt, hwt, hpde,
    hconv_H1, hdiff_grad_int, hconv_grad⟩

end ZeroViscosityLimit

end TauCeti.PDE
