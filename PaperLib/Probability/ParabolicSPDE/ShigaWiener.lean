module

public import PaperLib.Probability.ParabolicSPDE.ShigaDyadic

import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Cylindrical Wiener Integrals and Cross-Variation Identities

This module passes from the dyadic elementary stochastic integrals `shigaElemInt` (proven
`L²`-Cauchy in `ShigaDyadic`) to continuous cylindrical Wiener integrals
`IsCylindricalWienerIntegral`, and proves the cross-channel orthogonality and martingale–Wiener
cross-expectation identities needed for the `L²` identification `M = I₁ + I₂` of Shiga's weak SPDE
solution:

* `ProbabilityTheory.Shiga.exists_cylindricalWienerIntegral`: constructs a continuous cylindrical
  Wiener integral `I` satisfying `IsCylindricalWienerIntegral ℱ P T W Φ I` for all `T : ℝ≥0`,
  together with `L²(P)` convergence `shigaElemInt W Φ_ad m t → I t`.
* `ProbabilityTheory.Shiga.integral_mul_eq_zero_of_indep_channels`: `L²` orthogonality across
  the two channels `β` and `w` of `Sum.elim β w`.
* `ProbabilityTheory.Shiga.integral_mart_mul_wiener_eq_bracket`: exact cross-expectation
  `∫ ω, M t ω * I t ω ∂P = ∫ ω, cylindricalBracket Φ t ω ∂P`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory.Shiga

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- **Existence of a continuous cylindrical Wiener integral**: given a continuous cylindrical
pre-Brownian family `W` and an integrand `Φ` with `ℱ`-adapted a.e. representatives `Φ_ad`,
modewise continuous paths, continuous squared `ℓ²`-norm, and local `L²(P)` domination, there
exists a continuous `ℱ`-martingale `I` satisfying `IsCylindricalWienerIntegral ℱ P T W Φ I` for
every horizon `T : ℝ≥0`, together with fixed-time `L²(P)` convergence
`shigaElemInt W Φ_ad m t → I t`. -/
theorem exists_cylindricalWienerIntegral [IsProbabilityMeasure P]
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    (hW_cont : ∀ k ω, Continuous (fun t ↦ W k t ω))
    {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_norm_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      (∀ T : ℝ≥0, IsCylindricalWienerIntegral ℱ P T W Φ I) ∧
      (∀ t : ℝ≥0, Tendsto (fun m ↦ eLpNorm (shigaElemInt W Φ_ad m t - I t) 2 P)
        atTop (𝓝 0)) := by
  have hΦ_l2 (r : ℝ≥0) (k : ℕ) : MemLp (fun ω ↦ Φ_ad r ω k) 2 P :=
    memLp_Φ_ad_of_dom hΦ_sm hΦ_eq hΦ_dom r k
  have hM (m : ℕ) : Martingale (shigaElemInt W Φ_ad m) ℱ P :=
    martingale_gridElemInt hW (dyadicGrid_mono m) (m * 2 ^ m) m
      (fun j _ k _ ↦ hΦ_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ_l2 (dyadicGrid m j) k)
  have hc (m : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ shigaElemInt W Φ_ad m t ω) :=
    .of_forall fun ω ↦ continuous_gridElemInt hW_cont (dyadicGrid m) (m * 2 ^ m) m _ ω
  have hmem (m : ℕ) (t : ℝ≥0) : MemLp (shigaElemInt W Φ_ad m t) 2 P :=
    memLp_gridElemInt hW (dyadicGrid_mono m) (m * 2 ^ m) m
      (fun j _ k _ ↦ hΦ_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ_l2 (dyadicGrid m j) k) t
  have hcau (t : ℝ≥0) :
      CauchySeq (fun m ↦ (hmem m t).toLp (shigaElemInt W Φ_ad m t)) :=
    cauchySeq_shigaElemInt hW hΦ_sm hΦ_eq hΦ_cont hΦ_norm_cont hΦ_dom hmem t
  obtain ⟨Y, hY_mart, _, hY_lp, _, _, _, hY_path⟩ :=
    MeasureTheory.exists_continuous_martingale_of_cauchySeq_Lp (p := 2) (hp := ⟨one_le_two⟩)
      hM hc hmem hcau
  have hY0_zero : Y 0 =ᵐ[P] (0 : Ω → ℝ) := by
    have h0_eq : ∀ m, eLpNorm (shigaElemInt W Φ_ad m 0 - Y 0) 2 P = eLpNorm (Y 0) 2 P := fun m ↦ by
      have hsub : shigaElemInt W Φ_ad m 0 - Y 0 = -Y 0 := by ext ω; simp
      rw [hsub, eLpNorm_neg]
    have hconst : Tendsto (fun _ : ℕ ↦ eLpNorm (Y 0) 2 P) atTop (𝓝 0) := by
      simpa only [h0_eq] using (hY_lp 0).2
    have hnorm0 : eLpNorm (Y 0) 2 P = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hnorm0
  let I : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω - Y 0 ω
  have hIY (t : ℝ≥0) : I t =ᵐ[P] Y t := by
    filter_upwards [hY0_zero] with ω hω
    simp only [I, Pi.zero_apply] at hω ⊢
    rw [hω, sub_zero]
  have hI0 : I 0 = 0 := by ext ω; simp [I]
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω) := by
    filter_upwards [hY_path] with ω hω
    exact hω.1.sub continuous_const
  have hI_sm (t : ℝ≥0) : StronglyMeasurable[ℱ t] (I t) :=
    (hY_mart.stronglyAdapted t).sub ((hY_mart.stronglyAdapted 0).mono (ℱ.mono (zero_le : 0 ≤ t)))
  have hI_l2 (t : ℝ≥0) : MemLp (I t) 2 P := (hY_lp t).1.ae_eq (hIY t).symm
  have hI_lim (t : ℝ≥0) :
      Tendsto (fun m ↦ eLpNorm (shigaElemInt W Φ_ad m t - I t) 2 P) atTop (𝓝 0) := by
    have heq (m : ℕ) : eLpNorm (shigaElemInt W Φ_ad m t - I t) 2 P =
        eLpNorm (shigaElemInt W Φ_ad m t - Y t) 2 P :=
      eLpNorm_congr_ae (EventuallyEq.sub EventuallyEq.rfl (hIY t))
    simpa only [heq] using (hY_lp t).2
  have hI_mart (s t : ℝ≥0) (hst : s ≤ t) : P[I t | ℱ s] =ᵐ[P] I s :=
    (condExp_congr_ae (hIY t)).trans ((hY_mart.condExp_ae_eq hst).trans (hIY s).symm)
  -- Helper: set-integral quadratic variation equality for all `s ≤ t` and `A ∈ ℱ s`
  have hqv_set (s t : ℝ≥0) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
      ∫ ω in A, ((I t ω) ^ 2 - (I s ω) ^ 2) ∂P =
        ∫ ω in A, (cylindricalBracket Φ t ω - cylindricalBracket Φ s ω) ∂P := by
    have hA_m : MeasurableSet A := ℱ.le s A hA
    obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom t
    have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
    have hlhs_lim : Tendsto (fun m ↦ ∫ ω in A,
        ((shigaElemInt W Φ_ad m t ω) ^ 2 - (shigaElemInt W Φ_ad m s ω) ^ 2) ∂P)
        atTop (𝓝 (∫ ω in A, ((I t ω) ^ 2 - (I s ω) ^ 2) ∂P)) := by
      have ht_lim := tendsto_setIntegral_mul_of_tendsto_eLpNorm_two hA_m
        (fun m ↦ hmem m t) (hI_l2 t) (fun m ↦ hmem m t) (hI_l2 t) (hI_lim t) (hI_lim t)
      have hs_lim := tendsto_setIntegral_mul_of_tendsto_eLpNorm_two hA_m
        (fun m ↦ hmem m s) (hI_l2 s) (fun m ↦ hmem m s) (hI_l2 s) (hI_lim s) (hI_lim s)
      have hsub := ht_lim.sub hs_lim
      have hrew_n (m : ℕ) : (∫ ω in A, shigaElemInt W Φ_ad m t ω * shigaElemInt W Φ_ad m t ω ∂P) -
          (∫ ω in A, shigaElemInt W Φ_ad m s ω * shigaElemInt W Φ_ad m s ω ∂P) =
          ∫ ω in A, ((shigaElemInt W Φ_ad m t ω) ^ 2 - (shigaElemInt W Φ_ad m s ω) ^ 2) ∂P := by
        simp_rw [← sq]
        exact (integral_sub (hmem m t).integrable_sq.integrableOn
          (hmem m s).integrable_sq.integrableOn).symm
      have hrew_0 : (∫ ω in A, I t ω * I t ω ∂P) - (∫ ω in A, I s ω * I s ω ∂P) =
          ∫ ω in A, ((I t ω) ^ 2 - (I s ω) ^ 2) ∂P := by
        simp_rw [← sq]
        exact (integral_sub (hI_l2 t).integrable_sq.integrableOn
          (hI_l2 s).integrable_sq.integrableOn).symm
      simpa only [hrew_n, hrew_0] using hsub
    have hstep_rew (m : ℕ) (ω : Ω) : ∫ r in Set.Ioc s t,
        (∑ k ∈ range m, (shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume =
        ∑ k ∈ range m, ∑ j ∈ range (m * 2 ^ m),
          ((max s (min t (dyadicGrid m (j + 1))) : ℝ) - (max s (min t (dyadicGrid m j)) : ℝ)) *
            (clampedCoeff (dyadicGrid m) s t
              (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω) ^ 2 := by
      rw [integral_finsetSum _ fun k _ ↦ integrableOn_shigaElemStep_sq Φ_ad m k s t ω]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [setIntegral_shigaElemStep_sq_eq Φ_ad m k hst ω]
      simp [Finset.mem_range.1 hk]
    have hstep_eq (m : ℕ) : ∫ ω in A,
        ((shigaElemInt W Φ_ad m t ω) ^ 2 - (shigaElemInt W Φ_ad m s ω) ^ 2) ∂P =
        ∫ ω in A, (∫ r in Set.Ioc s t,
          (∑ k ∈ range m, (shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) ∂P := by
      change ∫ ω in A,
        ((gridElemInt W (dyadicGrid m) (m * 2 ^ m) m
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) t ω) ^ 2 -
          (gridElemInt W (dyadicGrid m) (m * 2 ^ m) m
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) s ω) ^ 2) ∂P = _
      rw [setIntegral_gridElemInt_sq_sub_eq hW (dyadicGrid_mono m) (m * 2 ^ m) m
        (fun j _ k _ ↦ hΦ_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ_l2 (dyadicGrid m j) k) hst hA]
      have hint_jk (j k : ℕ) : IntegrableOn
          (fun ω ↦ (clampedCoeff (dyadicGrid m) s t
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω) ^ 2) A P :=
        (clampedCoeff_memLp (hΦ_l2 (dyadicGrid m j) k)).integrable_sq.integrableOn
      have hswap : (∑ j ∈ range (m * 2 ^ m),
          ((max s (min t (dyadicGrid m (j + 1))) : ℝ) - (max s (min t (dyadicGrid m j)) : ℝ)) *
            ∑ k ∈ range m, ∫ ω in A, (clampedCoeff (dyadicGrid m) s t
              (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω) ^ 2 ∂P) =
          ∫ ω in A, (∑ k ∈ range m, ∑ j ∈ range (m * 2 ^ m),
            ((max s (min t (dyadicGrid m (j + 1))) : ℝ) - (max s (min t (dyadicGrid m j)) : ℝ)) *
              (clampedCoeff (dyadicGrid m) s t
                (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω) ^ 2) ∂P := by
        rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
          (hint_jk j k).const_mul _]
        have hinner : (∑ k ∈ range m, ∫ ω in A, ∑ j ∈ range (m * 2 ^ m),
            ((max s (min t (dyadicGrid m (j + 1))) : ℝ) -
              (max s (min t (dyadicGrid m j)) : ℝ)) *
              (clampedCoeff (dyadicGrid m) s t
                (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω) ^ 2 ∂P) =
            ∑ k ∈ range m, ∑ j ∈ range (m * 2 ^ m), ∫ ω in A,
              ((max s (min t (dyadicGrid m (j + 1))) : ℝ) -
                (max s (min t (dyadicGrid m j)) : ℝ)) *
                (clampedCoeff (dyadicGrid m) s t
                  (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω) ^ 2 ∂P :=
          Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun j _ ↦ (hint_jk j k).const_mul _
        rw [hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
      rw [hswap]
      exact setIntegral_congr_fun hA_m fun ω _ ↦ (hstep_rew m ω).symm
    have hrhs_lim : Tendsto (fun m ↦ ∫ ω in A, (∫ r in Set.Ioc s t,
        (∑ k ∈ range m, (shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) ∂P)
        atTop (𝓝 (∫ ω in A, (∫ r in Set.Ioc s t, ∑' k : ℕ, (Φ r ω k) ^ 2 ∂nnvolume) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ ((t : ℝ) - (s : ℝ)) * (D ω) ^ 2) ?_
        (hD_l2.integrable_sq.const_mul _).integrableOn ?_ ?_
      · intro m
        simp_rw [hstep_rew m]
        refine (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
          Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
            stronglyMeasurable_const.mul ?_).aestronglyMeasurable
        have hsm_c := clampedCoeff_stronglyMeasurable (τ := dyadicGrid m) (s := s) (t := t)
          (a := fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) (j := j) (k := k)
          (hΦ_sm (dyadicGrid m j) k)
        exact ((hsm_c.mono (ℱ.mono (max_le hst (min_le_left _ _)))).mono (ℱ.le t)).pow 2
      · intro m
        refine ae_restrict_of_ae ?_
        filter_upwards [hD_ae, ae_shigaElemStep_eq hΦ_eq] with ω hdom heq
        simp_rw [heq]
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hint_r : IntegrableOn (fun r ↦ ∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2)
            (Set.Ioc s t) nnvolume :=
          integrable_finsetSum _ fun k _ ↦ integrableOn_shigaElemStep_sq Φ m k s t ω
        calc ∫ r in Set.Ioc s t, (∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2) ∂nnvolume
            ≤ ∫ _r in Set.Ioc s t, (D ω) ^ 2 ∂nnvolume :=
              setIntegral_mono_on hint_r (integrableOn_const (hs := hmeas_lt)) measurableSet_Ioc
                fun r hr ↦ (shigaElemStep_sq_tsum_le hdom m hr.2).2.2
          _ = ((t : ℝ) - (s : ℝ)) * (D ω) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
                ENNReal.coe_toReal, NNReal.coe_sub hst]
      · refine ae_restrict_of_ae ?_
        filter_upwards [ae_all_iff.2 hΦ_cont, hΦ_norm_cont, hD_ae, ae_shigaElemStep_eq hΦ_eq]
          with ω hcont hnorm hdom heq
        have h0 := tendsto_setIntegral_sum_sq_shigaElemStep_sub_pointwise hcont hnorm hdom 0 le_rfl
          (s := s) (t := t)
        simpa only [shigaElemStep_zero, sub_zero, zero_sub, neg_sq, heq] using h0
    have huniq := tendsto_nhds_unique hlhs_lim (by simpa only [← hstep_eq] using hrhs_lim)
    rw [huniq]
    refine setIntegral_congr_ae hA_m ?_
    filter_upwards [hΦ_norm_cont] with ω hnorm _
    have hint_t : IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      hnorm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ≥0) s ∪ Set.Ioc s t :=
      (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2 h2.1
    have hsplit : cylindricalBracket Φ t ω = cylindricalBracket Φ s ω +
        ∫ r in Set.Ioc s t, ∑' k : ℕ, (Φ r ω k) ^ 2 ∂nnvolume := by
      rw [cylindricalBracket_apply, cylindricalBracket_apply, hunion,
        setIntegral_union hdisj measurableSet_Ioc
          (hint_t.mono_set (Set.Ioc_subset_Ioc_right hst))
          (hint_t.mono_set fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
    linarith
  -- Helper: set-integral cross-variation equality against mode `W l` for all `s ≤ t` and `A ∈ ℱ s`
  have hcv_set (l : ℕ) (s t : ℝ≥0) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
      ∫ ω in A, (I t ω * W l t ω - I s ω * W l s ω) ∂P =
        ∫ ω in A, ((∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω l ∂nnvolume) -
          (∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω l ∂nnvolume)) ∂P := by
    have hA_m : MeasurableSet A := ℱ.le s A hA
    obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom t
    have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
    have hWt := (hW.isFilteredPreBrownianReal l).memLp_eval t (p := 2) (by simp)
    have hWs := (hW.isFilteredPreBrownianReal l).memLp_eval s (p := 2) (by simp)
    have hlhs_lim : Tendsto (fun m ↦ ∫ ω in A,
        (shigaElemInt W Φ_ad m t ω * W l t ω - shigaElemInt W Φ_ad m s ω * W l s ω) ∂P)
        atTop (𝓝 (∫ ω in A, (I t ω * W l t ω - I s ω * W l s ω) ∂P)) := by
      have ht_lim := tendsto_setIntegral_mul_of_tendsto_eLpNorm_two hA_m
        (fun m ↦ hmem m t) (hI_l2 t) (fun _ ↦ hWt) hWt (hI_lim t) (by simp)
      have hs_lim := tendsto_setIntegral_mul_of_tendsto_eLpNorm_two hA_m
        (fun m ↦ hmem m s) (hI_l2 s) (fun _ ↦ hWs) hWs (hI_lim s) (by simp)
      have hsub := ht_lim.sub hs_lim
      have hrew_n (m : ℕ) : (∫ ω in A, shigaElemInt W Φ_ad m t ω * W l t ω ∂P) -
          (∫ ω in A, shigaElemInt W Φ_ad m s ω * W l s ω ∂P) =
          ∫ ω in A, (shigaElemInt W Φ_ad m t ω * W l t ω -
            shigaElemInt W Φ_ad m s ω * W l s ω) ∂P :=
        (integral_sub ((hmem m t).integrable_mul hWt).integrableOn
          ((hmem m s).integrable_mul hWs).integrableOn).symm
      have hrew_0 : (∫ ω in A, I t ω * W l t ω ∂P) - (∫ ω in A, I s ω * W l s ω ∂P) =
          ∫ ω in A, (I t ω * W l t ω - I s ω * W l s ω) ∂P :=
        (integral_sub ((hI_l2 t).integrable_mul hWt).integrableOn
          ((hI_l2 s).integrable_mul hWs).integrableOn).symm
      simpa only [hrew_n, hrew_0] using hsub
    have hstep_ev : ∀ᶠ m in atTop, ∫ ω in A,
        (shigaElemInt W Φ_ad m t ω * W l t ω - shigaElemInt W Φ_ad m s ω * W l s ω) ∂P =
        ∫ ω in A, (∫ r in Set.Ioc s t, shigaElemStep Φ_ad m r ω l ∂nnvolume) ∂P := by
      filter_upwards [eventually_ge_atTop (max (l + 1) (Nat.ceil (t : ℝ)))] with m hm
      have hlm : l < m := Nat.lt_of_succ_le (le_of_max_le_left hm)
      have htN : t ≤ dyadicGrid m (m * 2 ^ m) := by
        rw [dyadicGrid_end, ← NNReal.coe_le_coe, NNReal.coe_natCast]
        exact (Nat.le_ceil (t : ℝ)).trans (Nat.cast_le.2 (le_of_max_le_right hm))
      change ∫ ω in A,
        (gridElemInt W (dyadicGrid m) (m * 2 ^ m) m
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) t ω * W l t ω -
          gridElemInt W (dyadicGrid m) (m * 2 ^ m) m
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) s ω * W l s ω) ∂P = _
      rw [setIntegral_gridElemInt_mul_W_sub_eq hW (dyadicGrid_mono m) (dyadicGrid_zero m)
        (m * 2 ^ m) m (fun j _ k _ ↦ hΦ_sm (dyadicGrid m j) k)
        (fun j _ k _ ↦ hΦ_l2 (dyadicGrid m j) k) l hst htN hA]
      simp only [hlm, ↓reduceIte]
      have hint_j (j : ℕ) : IntegrableOn (clampedCoeff (dyadicGrid m) s t
          (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j l) A P :=
        ((clampedCoeff_memLp (hΦ_l2 (dyadicGrid m j) l)).integrable one_le_two).integrableOn
      have hswap : (∑ j ∈ range (m * 2 ^ m),
          ((max s (min t (dyadicGrid m (j + 1))) : ℝ) - (max s (min t (dyadicGrid m j)) : ℝ)) *
            ∫ ω in A, clampedCoeff (dyadicGrid m) s t
              (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j l ω ∂P) =
          ∫ ω in A, (∑ j ∈ range (m * 2 ^ m),
            ((max s (min t (dyadicGrid m (j + 1))) : ℝ) - (max s (min t (dyadicGrid m j)) : ℝ)) *
              clampedCoeff (dyadicGrid m) s t
                (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j l ω) ∂P := by
        rw [integral_finsetSum _ fun j _ ↦ (hint_j j).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
      rw [hswap]
      refine setIntegral_congr_fun hA_m fun ω _ ↦ ?_
      rw [setIntegral_shigaElemStep_eq Φ_ad m l hst ω]
      simp [hlm]
    have hrhs_lim : Tendsto (fun m ↦ ∫ ω in A,
        (∫ r in Set.Ioc s t, shigaElemStep Φ_ad m r ω l ∂nnvolume) ∂P)
        atTop (𝓝 (∫ ω in A, (∫ r in Set.Ioc s t, Φ r ω l ∂nnvolume) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ ((t : ℝ) - (s : ℝ)) * |D ω|) ?_
        ((hD_l2.integrable one_le_two).abs.const_mul _).integrableOn ?_ ?_
      · intro m
        have hrew : (fun ω ↦ ∫ r in Set.Ioc s t, shigaElemStep Φ_ad m r ω l ∂nnvolume) =
            fun ω ↦ if l < m then
              ∑ j ∈ range (m * 2 ^ m),
                ((max s (min t (dyadicGrid m (j + 1))) : ℝ) -
                  (max s (min t (dyadicGrid m j)) : ℝ)) *
                  clampedCoeff (dyadicGrid m) s t
                    (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j l ω
            else 0 := funext fun ω ↦ setIntegral_shigaElemStep_eq Φ_ad m l hst ω
        rw [hrew]
        split_ifs
        · refine (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
            stronglyMeasurable_const.mul ?_).aestronglyMeasurable
          have hsm_c := clampedCoeff_stronglyMeasurable (τ := dyadicGrid m) (s := s) (t := t)
            (a := fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) (j := j) (k := l)
            (hΦ_sm (dyadicGrid m j) l)
          exact (hsm_c.mono (ℱ.mono (max_le hst (min_le_left _ _)))).mono (ℱ.le t)
        · exact aestronglyMeasurable_const
      · intro m
        refine ae_restrict_of_ae ?_
        filter_upwards [hD_ae, ae_shigaElemStep_eq hΦ_eq] with ω hdom heq
        simp_rw [heq]
        have hpt_le : ∀ r ∈ Set.Ioc s t, |shigaElemStep Φ m r ω l| ≤ |D ω| := fun r hr ↦ by
          have h1 := shigaElemStep_sq_tsum_le hdom m hr.2
          exact sq_le_sq.1 ((h1.1.le_tsum l fun _ _ ↦ sq_nonneg _).trans (h1.2.1 ▸ h1.2.2))
        have hint_r : IntegrableOn (fun r ↦ |shigaElemStep Φ m r ω l|) (Set.Ioc s t) nnvolume := by
          refine (integrableOn_const (hs := hmeas_lt) (C := |D ω|)).mono'
            (continuous_abs.measurable.comp
              (measurable_shigaElemStep Φ m ω l)).aestronglyMeasurable ?_
          refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
          rw [Real.norm_eq_abs, abs_abs]
          exact hpt_le r hr
        rw [Real.norm_eq_abs]
        calc |∫ r in Set.Ioc s t, shigaElemStep Φ m r ω l ∂nnvolume|
            ≤ ∫ r in Set.Ioc s t, |shigaElemStep Φ m r ω l| ∂nnvolume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _r in Set.Ioc s t, |D ω| ∂nnvolume :=
              setIntegral_mono_on hint_r (integrableOn_const (hs := hmeas_lt)) measurableSet_Ioc
                hpt_le
          _ = ((t : ℝ) - (s : ℝ)) * |D ω| := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
                ENNReal.coe_toReal, NNReal.coe_sub hst]
      · refine ae_restrict_of_ae ?_
        filter_upwards [hΦ_cont l, hD_ae, ae_shigaElemStep_eq hΦ_eq] with ω hcont hdom heq
        have hrew_m (m : ℕ) : (fun r ↦ shigaElemStep Φ_ad m r ω l) =
            fun r ↦ shigaElemStep Φ m r ω l := funext fun r ↦ heq m r l
        simp_rw [hrew_m]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ |D ω|)
          (fun m ↦ (measurable_shigaElemStep Φ m ω l).aestronglyMeasurable)
          (integrableOn_const (hs := hmeas_lt)) ?_ ?_
        · intro m
          refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
          rw [Real.norm_eq_abs]
          have h1 := shigaElemStep_sq_tsum_le hdom m hr.2
          exact sq_le_sq.1 ((h1.1.le_tsum l fun _ _ ↦ sq_nonneg _).trans (h1.2.1 ▸ h1.2.2))
        · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
          exact tendsto_shigaElemStep_of_continuous hcont
            (lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1)
    have huniq := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' (hstep_ev.mono fun _ h ↦ h.symm))
    rw [huniq]
    refine setIntegral_congr_ae hA_m ?_
    filter_upwards [hΦ_cont l] with ω hcont _
    have hint_t : IntegrableOn (fun r ↦ Φ r ω l) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ≥0) s ∪ Set.Ioc s t :=
      (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2 h2.1
    have hsplit : (∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω l ∂nnvolume) =
        (∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω l ∂nnvolume) +
        (∫ r in Set.Ioc s t, Φ r ω l ∂nnvolume) := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hint_t.mono_set (Set.Ioc_subset_Ioc_right hst))
        (hint_t.mono_set fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
    linarith
  -- Assemble all 7 conjuncts of `IsCylindricalWienerIntegral` for every `T : ℝ≥0`
  refine ⟨I, fun T ↦ ?_, hI_lim⟩
  refine ⟨hI0, hI_cont.mono fun _ h ↦ h.continuousOn, fun t _ ↦ ⟨hI_sm t, hI_l2 t⟩,
    fun s t hst _ ↦ hI_mart s t hst, ?_, ?_, ?_⟩
  · obtain ⟨_, _, hD_ae⟩ := hΦ_dom T
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hD_ae] with ω hdom
      exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ (hdom r hr.2).1)
    · filter_upwards [hΦ_norm_cont] with ω hnorm
      exact hnorm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · intro k
      filter_upwards [hΦ_cont k] with ω hcont
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · have hbr (t : ℝ≥0) := aestronglyMeasurable_and_integrable_bracket_inc
      hΦ_sm hΦ_eq hΦ_cont hΦ_norm_cont hΦ_dom (zero_le : (0 : ℝ≥0) ≤ t)
    have hbr_int (t : ℝ≥0) : Integrable (cylindricalBracket Φ t) P := (hbr t).2
    refine ⟨fun t _ ↦ hbr_int t, fun s t hst _ ↦ ?_⟩
    have hf_int : Integrable (fun ω ↦ (I t ω) ^ 2 - cylindricalBracket Φ t ω) P :=
      (hI_l2 t).integrable_sq.sub (hbr_int t)
    have hg_int : Integrable (fun ω ↦ (I s ω) ^ 2 - cylindricalBracket Φ s ω) P :=
      (hI_l2 s).integrable_sq.sub (hbr_int s)
    have hg_aesm : AEStronglyMeasurable[ℱ s]
        (fun ω ↦ (I s ω) ^ 2 - cylindricalBracket Φ s ω) P :=
      ((hI_sm s).pow 2).aestronglyMeasurable.sub (hbr s).1
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_aesm).symm
    have hq := hqv_set s t hst hA
    rw [integral_sub (hI_l2 t).integrable_sq.integrableOn (hI_l2 s).integrable_sq.integrableOn,
      integral_sub (hbr_int t).integrableOn (hbr_int s).integrableOn] at hq
    rw [integral_sub (hI_l2 s).integrable_sq.integrableOn (hbr_int s).integrableOn,
      integral_sub (hI_l2 t).integrable_sq.integrableOn (hbr_int t).integrableOn]
    linarith
  · have hmd (l : ℕ) (t : ℝ≥0) := aestronglyMeasurable_and_memLp_modeDrift
      hΦ_sm hΦ_eq hΦ_cont hΦ_dom l (zero_le : (0 : ℝ≥0) ≤ t)
    have hIW_int (l : ℕ) (t : ℝ≥0) : Integrable (fun ω ↦ I t ω * W l t ω) P :=
      (hI_l2 t).integrable_mul
        ((hW.isFilteredPreBrownianReal l).memLp_eval t (p := 2) (by simp))
    refine ⟨fun l t _ ↦ ⟨hIW_int l t, (hmd l t).2.integrable one_le_two⟩, fun l s t hst _ ↦ ?_⟩
    have hf_int : Integrable (fun ω ↦ I t ω * W l t ω -
        ∫ r in Set.Ioc (0 : ℝ≥0) t, Φ r ω l ∂nnvolume) P :=
      (hIW_int l t).sub ((hmd l t).2.integrable one_le_two)
    have hg_int : Integrable (fun ω ↦ I s ω * W l s ω -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω l ∂nnvolume) P :=
      (hIW_int l s).sub ((hmd l s).2.integrable one_le_two)
    have hg_aesm : AEStronglyMeasurable[ℱ s] (fun ω ↦ I s ω * W l s ω -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, Φ r ω l ∂nnvolume) P :=
      ((hI_sm s).mul ((hW.stronglyAdapted l).stronglyMeasurable_le le_rfl)).aestronglyMeasurable.sub
        (hmd l s).1
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_aesm).symm
    have hc := hcv_set l s t hst hA
    rw [integral_sub (hIW_int l t).integrableOn (hIW_int l s).integrableOn,
      integral_sub ((hmd l t).2.integrable one_le_two).integrableOn
        ((hmd l s).2.integrable one_le_two).integrableOn] at hc
    rw [integral_sub (hIW_int l s).integrableOn ((hmd l s).2.integrable one_le_two).integrableOn,
      integral_sub (hIW_int l t).integrableOn ((hmd l t).2.integrable one_le_two).integrableOn]
    linarith

/-- **`L²` orthogonality of cylindrical Wiener integrals across independent channels**: if
`Sum.elim β w` is cylindrical pre-Brownian and `I₁, I₂` are `L²(P)` limits of their dyadic
elementary approximants, then `∫ ω, I₁ t ω * I₂ t ω ∂P = 0`. -/
theorem integral_mul_eq_zero_of_indep_channels
    {β w : ℕ → ℝ≥0 → Ω → ℝ} (hBW : IsCylindricalPreBrownian ℱ (Sum.elim β w) P)
    {Φ₁_ad Φ₂_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ₁_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ₁_ad r ω k))
    (hΦ₁_l2 : ∀ r k, MemLp (fun ω ↦ Φ₁_ad r ω k) 2 P)
    (hΦ₂_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ₂_ad r ω k))
    (hΦ₂_l2 : ∀ r k, MemLp (fun ω ↦ Φ₂_ad r ω k) 2 P)
    {I₁ I₂ : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hI₁_l2 : MemLp (I₁ t) 2 P) (hI₂_l2 : MemLp (I₂ t) 2 P)
    (hI₁_lim : Tendsto (fun m ↦ eLpNorm (shigaElemInt β Φ₁_ad m t - I₁ t) 2 P) atTop (𝓝 0))
    (hI₂_lim : Tendsto (fun m ↦ eLpNorm (shigaElemInt w Φ₂_ad m t - I₂ t) 2 P) atTop (𝓝 0)) :
    ∫ ω, I₁ t ω * I₂ t ω ∂P = 0 := by
  have hβ : IsCylindricalPreBrownian ℱ β P := hBW.comp_injective Sum.inl_injective
  have hw : IsCylindricalPreBrownian ℱ w P := hBW.comp_injective Sum.inr_injective
  have hm1 (m : ℕ) : MemLp (shigaElemInt β Φ₁_ad m t) 2 P :=
    memLp_gridElemInt hβ (dyadicGrid_mono m) (m * 2 ^ m) m
      (fun j _ k _ ↦ hΦ₁_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ₁_l2 (dyadicGrid m j) k) t
  have hm2 (m : ℕ) : MemLp (shigaElemInt w Φ₂_ad m t) 2 P :=
    memLp_gridElemInt hw (dyadicGrid_mono m) (m * 2 ^ m) m
      (fun j _ k _ ↦ hΦ₂_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ₂_l2 (dyadicGrid m j) k) t
  have hlim := tendsto_integral_mul_of_tendsto_eLpNorm_two hm1 hI₁_l2 hm2 hI₂_l2 hI₁_lim hI₂_lim
  have hzero (m : ℕ) : ∫ ω, shigaElemInt β Φ₁_ad m t ω * shigaElemInt w Φ₂_ad m t ω ∂P = 0 :=
    integral_gridElemInt_mul_other_channel_eq_zero hBW (dyadicGrid_mono m) (m * 2 ^ m) m
      (fun j _ k _ ↦ hΦ₁_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ₁_l2 (dyadicGrid m j) k)
      (fun j _ k _ ↦ hΦ₂_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ₂_l2 (dyadicGrid m j) k) t
  exact tendsto_nhds_unique hlim (by simpa only [hzero] using tendsto_const_nhds)

/-- **Martingale–Wiener cross-expectation identity**: if `M` is an `L⁴` `ℱ`-martingale with
modewise cross-variation `Φ` against `W`, and `I` is the `L²(P)` limit of `shigaElemInt W Φ_ad`,
then `∫ ω, M t ω * I t ω ∂P = ∫ ω, cylindricalBracket Φ t ω ∂P`. -/
theorem integral_mart_mul_wiener_eq_bracket [IsProbabilityMeasure P]
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M ℱ P) (hM_l4 : ∀ r, MemLp (M r) 4 P)
    {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_norm_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2)
    (hcross : ∀ k, ∀ ⦃u v : ℝ≥0⦄, u ≤ v →
      P[fun ω ↦ M v ω * W k v ω - ∫ s in Set.Ioc (0 : ℝ≥0) v, Φ s ω k ∂nnvolume | ℱ u]
        =ᵐ[P] fun ω ↦ M u ω * W k u ω - ∫ s in Set.Ioc (0 : ℝ≥0) u, Φ s ω k ∂nnvolume)
    {I : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (hI_l2 : MemLp (I t) 2 P)
    (hI_lim : Tendsto (fun m ↦ eLpNorm (shigaElemInt W Φ_ad m t - I t) 2 P) atTop (𝓝 0)) :
    ∫ ω, M t ω * I t ω ∂P = ∫ ω, cylindricalBracket Φ t ω ∂P := by
  have hΦ_l2 (r : ℝ≥0) (k : ℕ) : MemLp (fun ω ↦ Φ_ad r ω k) 2 P :=
    memLp_Φ_ad_of_dom hΦ_sm hΦ_eq hΦ_dom r k
  have hmd_l2 (r : ℝ≥0) (k : ℕ) :
      MemLp (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) r, Φ s ω k ∂nnvolume) 2 P :=
    (aestronglyMeasurable_and_memLp_modeDrift hΦ_sm hΦ_eq hΦ_cont hΦ_dom k
      (zero_le : (0 : ℝ≥0) ≤ r)).2
  have hMt_l2 : MemLp (M t) 2 P := (hM_l4 t).mono_exponent (by norm_num)
  have hmem (m : ℕ) : MemLp (shigaElemInt W Φ_ad m t) 2 P :=
    memLp_gridElemInt hW (dyadicGrid_mono m) (m * 2 ^ m) m
      (fun j _ k _ ↦ hΦ_sm (dyadicGrid m j) k) (fun j _ k _ ↦ hΦ_l2 (dyadicGrid m j) k) t
  have hlhs_lim : Tendsto (fun m ↦ ∫ ω, M t ω * shigaElemInt W Φ_ad m t ω ∂P)
      atTop (𝓝 (∫ ω, M t ω * I t ω ∂P)) :=
    tendsto_integral_mul_of_tendsto_eLpNorm_two (fun _ ↦ hMt_l2) hMt_l2 hmem hI_l2
      (by simp) hI_lim
  have hstep_ev : ∀ᶠ m in atTop, ∫ ω, M t ω * shigaElemInt W Φ_ad m t ω ∂P =
      ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k) ∂nnvolume) ∂P := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (t : ℝ))] with m hm
    let u : ℕ → ℝ≥0 := fun j ↦ max 0 (min t (dyadicGrid m j))
    have hu_mono : Monotone u := fun a b hab ↦
      max_le_max_left 0 (min_le_min_left t (dyadicGrid_mono m hab))
    have hu_le (j : ℕ) : u j ≤ t := max_le (zero_le : (0 : ℝ≥0) ≤ t) (min_le_left _ _)
    have ht_le_m : t ≤ (m : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact (Nat.le_ceil (t : ℝ)).trans (Nat.cast_le.2 hm)
    have hu0 : u 0 = 0 := by simp [u, dyadicGrid_zero]
    have huN : u (m * 2 ^ m) = t := by simp [u, dyadicGrid_end, min_eq_left ht_le_m]
    have hexp : (fun ω ↦ M t ω * shigaElemInt W Φ_ad m t ω) =
        fun ω ↦ ∑ j ∈ range (m * 2 ^ m), ∑ k ∈ range m,
          M t ω * (clampedCoeff (dyadicGrid m) 0 t
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
            (W k (u (j + 1)) ω - W k (u j) ω)) := by
      ext ω
      have hsub := gridElemInt_sub_eq (W := W) (dyadicGrid_mono m) (m * 2 ^ m) m
        (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) (zero_le : (0 : ℝ≥0) ≤ t) ω
      rw [gridElemInt_zero, sub_zero] at hsub
      change M t ω * gridElemInt W (dyadicGrid m) (m * 2 ^ m) m _ t ω = _
      rw [hsub, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    have hint_jk (j k : ℕ) : Integrable (fun ω ↦ M t ω * (clampedCoeff (dyadicGrid m) 0 t
        (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
        (W k (u (j + 1)) ω - W k (u j) ω))) P :=
      hMt_l2.integrable_mul ((hW.isFilteredPreBrownianReal k).memLp_mul_sub
        (hu_mono (Nat.le_succ j)) (clampedCoeff_stronglyMeasurable (hΦ_sm (dyadicGrid m j) k))
        (clampedCoeff_memLp (hΦ_l2 (dyadicGrid m j) k)))
    rw [hexp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
    have hcell (j k : ℕ) : ∫ ω, M t ω * (clampedCoeff (dyadicGrid m) 0 t
        (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
        (W k (u (j + 1)) ω - W k (u j) ω)) ∂P =
        ∫ ω, clampedCoeff (dyadicGrid m) 0 t (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
          (∫ r in Set.Ioc (u j) (u (j + 1)), Φ r ω k ∂nnvolume) ∂P :=
      integral_mart_mul_single_cell hW hM_mart hM_l4 k (hu_mono (Nat.le_succ j)) (hu_le (j + 1))
        (hΦ_cont k) (fun r ↦ hmd_l2 r k) (hcross k (hu_mono (Nat.le_succ j)))
        (clampedCoeff_stronglyMeasurable (hΦ_sm (dyadicGrid m j) k))
        (clampedCoeff_memLp (hΦ_l2 (dyadicGrid m j) k))
    have hsum_j : (∑ j ∈ range (m * 2 ^ m), ∫ ω, ∑ k ∈ range m,
        M t ω * (clampedCoeff (dyadicGrid m) 0 t
          (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
          (W k (u (j + 1)) ω - W k (u j) ω)) ∂P) =
        ∑ j ∈ range (m * 2 ^ m), ∑ k ∈ range m,
          ∫ ω, clampedCoeff (dyadicGrid m) 0 t (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
            (∫ r in Set.Ioc (u j) (u (j + 1)), Φ r ω k ∂nnvolume) ∂P := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
      exact Finset.sum_congr rfl fun k _ ↦ hcell j k
    rw [hsum_j]
    have hint_rhs (j k : ℕ) : Integrable (fun ω ↦ clampedCoeff (dyadicGrid m) 0 t
        (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
        (∫ r in Set.Ioc (u j) (u (j + 1)), Φ r ω k ∂nnvolume)) P :=
      (clampedCoeff_memLp (hΦ_l2 (dyadicGrid m j) k)).integrable_mul
        (aestronglyMeasurable_and_memLp_modeDrift hΦ_sm hΦ_eq hΦ_cont hΦ_dom k
          (hu_mono (Nat.le_succ j))).2
    have hpull_k : (∑ j ∈ range (m * 2 ^ m), ∑ k ∈ range m,
        ∫ ω, clampedCoeff (dyadicGrid m) 0 t
          (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
          (∫ r in Set.Ioc (u j) (u (j + 1)), Φ r ω k ∂nnvolume) ∂P) =
        ∑ j ∈ range (m * 2 ^ m), ∫ ω, ∑ k ∈ range m,
          clampedCoeff (dyadicGrid m) 0 t
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
            (∫ r in Set.Ioc (u j) (u (j + 1)), Φ r ω k ∂nnvolume) ∂P :=
      Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hint_rhs j k).symm
    rw [hpull_k, ← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_rhs j k]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hΦ_cont, ae_forall_dyadicGrid_eq hΦ_eq] with ω hcont hgrid
    rw [Finset.sum_comm]
    have hint_k (k : ℕ) : IntegrableOn (fun r ↦ shigaElemStep Φ m r ω k * Φ r ω k)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
      have hcont_k : IntegrableOn (fun r ↦ |Φ r ω k|) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
        (hcont k).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine (hcont_k.const_mul (∑ j ∈ range (m * 2 ^ m), |Φ (dyadicGrid m j) ω k|)).mono'
        ((measurable_shigaElemStep Φ m ω k).mul (hcont k).measurable).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_shigaElemStep_le_sum Φ m r ω k) (abs_nonneg _)
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpart (n : ℕ) (hn : n ≤ m * 2 ^ m) :
        ∑ j ∈ range n, clampedCoeff (dyadicGrid m) 0 t
            (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) j k ω *
            (∫ r in Set.Ioc (u j) (u (j + 1)), Φ r ω k ∂nnvolume) =
          ∫ r in Set.Ioc (0 : ℝ≥0) (u n), shigaElemStep Φ m r ω k * Φ r ω k ∂nnvolume := by
      induction n with
      | zero => simp [hu0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
        have hun : u n ≤ u (n + 1) := hu_mono (Nat.le_succ n)
        have hunion : Set.Ioc (0 : ℝ≥0) (u (n + 1)) =
            Set.Ioc (0 : ℝ≥0) (u n) ∪ Set.Ioc (u n) (u (n + 1)) :=
          (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ u n) hun).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) (u n)) (Set.Ioc (u n) (u (n + 1))) :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2 h2.1
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc
          ((hint_k k).mono_set (Set.Ioc_subset_Ioc_right (hu_le n)))
          ((hint_k k).mono_set fun _ hr ↦
            ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ u n) hr.1, hr.2.trans (hu_le (n + 1))⟩)]
        congr 1
        by_cases hlt : u n < u (n + 1)
        · have hd_lt_t : dyadicGrid m n < t := by
            by_contra h
            push Not at h
            have h1 : u n = t := by simp [u, min_eq_left h]
            have h2 : u (n + 1) = t := by
              simp [u, min_eq_left (h.trans (dyadicGrid_mono m (Nat.le_succ n)))]
            rw [h1, h2] at hlt
            exact lt_irrefl _ hlt
          have hle_c : dyadicGrid m n ≤ u n := by simp [u, min_eq_right hd_lt_t.le]
          have hcoeff : clampedCoeff (dyadicGrid m) 0 t
              (fun j k ω ↦ Φ_ad (dyadicGrid m j) ω k) n k ω = Φ (dyadicGrid m n) ω k := by
            rw [clampedCoeff_of_le hle_c, hgrid m n k]
          rw [hcoeff, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          have hr_cell : r ∈ Set.Ioc (dyadicGrid m n) (dyadicGrid m (n + 1)) :=
            ⟨hle_c.trans_lt hr.1,
              hr.2.trans (max_le (zero_le : (0 : ℝ≥0) ≤ dyadicGrid m (n + 1)) (min_le_right _ _))⟩
          rw [shigaElemStep_eq_of_mem_Ioc Φ (Nat.lt_of_succ_le hn) (Finset.mem_range.1 hk)
            hr_cell ω]
        · have heq_u : u n = u (n + 1) := le_antisymm hun (not_lt.1 hlt)
          rw [heq_u, Set.Ioc_self, setIntegral_empty, setIntegral_empty, mul_zero]
    simpa only [huN] using hpart (m * 2 ^ m) le_rfl
  obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom t
  have hmeas_lt : nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  have hrhs_lim : Tendsto (fun m ↦ ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
      (∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k) ∂nnvolume) ∂P)
      atTop (𝓝 (∫ ω, cylindricalBracket Φ t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ (t : ℝ) * (D ω) ^ 2) ?_
      (hD_l2.integrable_sq.const_mul _) ?_ ?_
    · intro m
      have hrew : (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t,
          (∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k) ∂nnvolume) =ᵐ[P]
          fun ω ↦ ∑ k ∈ range m, ∑ j ∈ range (m * 2 ^ m),
            Φ_ad (dyadicGrid m j) ω k *
              (∫ r in Set.Ioc (max 0 (min t (dyadicGrid m j)))
                (max 0 (min t (dyadicGrid m (j + 1)))), Φ r ω k ∂nnvolume) := by
        filter_upwards [ae_all_iff.2 hΦ_cont, ae_forall_dyadicGrid_eq hΦ_eq] with ω hcont hgrid
        have hint_k (k : ℕ) : IntegrableOn (fun r ↦ shigaElemStep Φ m r ω k * Φ r ω k)
            (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
          have hcont_k : IntegrableOn (fun r ↦ |Φ r ω k|) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
            (hcont k).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          refine (hcont_k.const_mul (∑ j ∈ range (m * 2 ^ m), |Φ (dyadicGrid m j) ω k|)).mono'
            ((measurable_shigaElemStep Φ m ω k).mul (hcont k).measurable).aestronglyMeasurable ?_
          refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r _ ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_shigaElemStep_le_sum Φ m r ω k) (abs_nonneg _)
        rw [integral_finsetSum _ fun k _ ↦ hint_k k]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [shigaElemStep_mul_eq_sum_indicator Φ (Finset.mem_range.1 hk) ω (fun r ↦ Φ r ω k),
          integral_finsetSum _ fun j _ ↦
            ((hcont k).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.const_mul
              _).indicator measurableSet_Ioc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Ioc_inter_Ioc_eq_clamp,
          integral_const_mul, hgrid m j k]
      refine AEStronglyMeasurable.congr ?_ hrew.symm
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
      have hu_step : max 0 (min t (dyadicGrid m j)) ≤ max 0 (min t (dyadicGrid m (j + 1))) :=
        max_le_max_left 0 (min_le_min_left t (dyadicGrid_mono m (Nat.le_succ j)))
      exact ((hΦ_sm (dyadicGrid m j) k).mono (ℱ.le _)).aestronglyMeasurable.mul
        ((aestronglyMeasurable_and_memLp_modeDrift hΦ_sm hΦ_eq hΦ_cont hΦ_dom k hu_step).1.mono
          (ℱ.le _))
    · intro m
      filter_upwards [ae_all_iff.2 hΦ_cont, hD_ae] with ω hcont hdom
      have hpt : ∀ r ∈ Set.Ioc (0 : ℝ≥0) t,
          |∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k| ≤ (D ω) ^ 2 := fun r hr ↦ by
        calc |∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k|
            ≤ ∑ k ∈ range m, |shigaElemStep Φ m r ω k * Φ r ω k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ range m, ((1 / 2 : ℝ) * (shigaElemStep Φ m r ω k) ^ 2 +
              (1 / 2 : ℝ) * (Φ r ω k) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by
              have h1 := abs_mul_le_half_weighted_sq (by norm_num : (0 : ℝ) < 1)
                (shigaElemStep Φ m r ω k) (Φ r ω k)
              rw [mul_one] at h1; exact h1
          _ = (1 / 2 : ℝ) * (∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2) +
              (1 / 2 : ℝ) * (∑ k ∈ range m, (Φ r ω k) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (D ω) ^ 2 := by
              have h1 := (shigaElemStep_sq_tsum_le hdom m hr.2).2.2
              have h2 := ((hdom r hr.2).1.sum_le_tsum (range m) fun _ _ ↦ sq_nonneg _).trans
                (hdom r hr.2).2
              linarith
      have hint_abs : IntegrableOn (fun r ↦ |∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k|)
          (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
        refine (integrableOn_const (hs := hmeas_lt) (C := (D ω) ^ 2)).mono'
          (continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦
            (measurable_shigaElemStep Φ m ω k).mul (hcont k).measurable)).aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]; exact hpt r hr
      rw [Real.norm_eq_abs]
      calc |∫ r in Set.Ioc (0 : ℝ≥0) t,
              (∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k) ∂nnvolume|
          ≤ ∫ r in Set.Ioc (0 : ℝ≥0) t,
              |∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k| ∂nnvolume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _r in Set.Ioc (0 : ℝ≥0) t, (D ω) ^ 2 ∂nnvolume :=
            setIntegral_mono_on hint_abs (integrableOn_const (hs := hmeas_lt)) measurableSet_Ioc hpt
        _ = (t : ℝ) * (D ω) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
              ENNReal.coe_toReal, tsub_zero]
    · filter_upwards [ae_all_iff.2 hΦ_cont, hΦ_norm_cont, hD_ae] with ω hcont hnorm hdom
      rw [cylindricalBracket_apply]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (D ω) ^ 2)
        (fun m ↦ (Finset.measurable_sum _ fun k _ ↦
          (measurable_shigaElemStep Φ m ω k).mul (hcont k).measurable).aestronglyMeasurable)
        (integrableOn_const (hs := hmeas_lt)) ?_ ?_
      · intro m
        refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
        rw [Real.norm_eq_abs]
        calc |∑ k ∈ range m, shigaElemStep Φ m r ω k * Φ r ω k|
            ≤ ∑ k ∈ range m, |shigaElemStep Φ m r ω k * Φ r ω k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ range m, ((1 / 2 : ℝ) * (shigaElemStep Φ m r ω k) ^ 2 +
              (1 / 2 : ℝ) * (Φ r ω k) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by
              have h1 := abs_mul_le_half_weighted_sq (by norm_num : (0 : ℝ) < 1)
                (shigaElemStep Φ m r ω k) (Φ r ω k)
              rw [mul_one] at h1; exact h1
          _ = (1 / 2 : ℝ) * (∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2) +
              (1 / 2 : ℝ) * (∑ k ∈ range m, (Φ r ω k) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (D ω) ^ 2 := by
              have h1 := (shigaElemStep_sq_tsum_le hdom m hr.2).2.2
              have h2 := ((hdom r hr.2).1.sum_le_tsum (range m) fun _ _ ↦ sq_nonneg _).trans
                (hdom r hr.2).2
              linarith
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
        have hpair : Tendsto (fun m ↦ ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) * Φ r ω k)
            atTop (𝓝 0) :=
          tendsto_tsum_mul_zero_of_tendsto_tsum_sq (C := (D ω) ^ 2) (sq_nonneg _)
            (fun m ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
              (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
              (((shigaElemStep_sq_tsum_le hdom m hr.2).1.mul_left 2).add
                ((hdom r hr.2).1.mul_left 2)))
            (fun _ ↦ (hdom r hr.2).1) (fun _ ↦ (hdom r hr.2).2)
            (tendsto_tsum_sq_shigaElemStep_sub hcont hnorm hdom hr)
        have hshift : Tendsto (fun m ↦ (∑' k : ℕ, (Φ r ω k) ^ 2) +
            ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) * Φ r ω k)
            atTop (𝓝 (∑' k : ℕ, (Φ r ω k) ^ 2)) := by
          simpa only [add_zero] using tendsto_const_nhds.add hpair
        refine hshift.congr fun m ↦ ?_
        have hzero : ∀ k ∉ range m, shigaElemStep Φ m r ω k * Φ r ω k = 0 := fun k hk ↦ by
          rw [shigaElemStep_eq_zero_of_ge Φ (not_lt.1 (Finset.mem_range.not.1 hk)) r ω, zero_mul]
        have hprod_sum : Summable (fun k : ℕ ↦ shigaElemStep Φ m r ω k * Φ r ω k) :=
          summable_of_ne_finset_zero hzero
        have hrew_sub : (fun k : ℕ ↦ (shigaElemStep Φ m r ω k - Φ r ω k) * Φ r ω k) =
            fun k : ℕ ↦ shigaElemStep Φ m r ω k * Φ r ω k - (Φ r ω k) ^ 2 := by
          ext k; ring
        rw [hrew_sub, hprod_sum.tsum_sub (hdom r hr.2).1, tsum_eq_sum hzero]; ring
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' (hstep_ev.mono fun _ h ↦ h.symm))

end ProbabilityTheory.Shiga
