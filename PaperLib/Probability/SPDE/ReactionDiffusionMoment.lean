module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.SPDE.DirichletHeatMaximum
import PaperLib.Probability.SPDE.ReactionDiffusionDamped
import PaperLib.Probability.SPDE.RdL2Bridge

/-!
# Uniform $L^p(C([0,1]; \mathbb{R}^r))$ Moment Bounds for Dissipative 1D Reaction–Diffusion SPDEs

This module proves under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`) that
Cerrai's uniform supremum-moment a priori bound in `RDStateSpace r = PiLp 2 (fun _ : Fin r ↦
C(unitInterval, ℝ))` for locally state-Lipschitz dissipative polynomial reaction–diffusion systems
follows from Cerrai's spatial supremum-norm Burkholder–Davis–Gundy estimate at `α = 1 / 8`.

## Proof strategy (Cerrai, *Probab. Theory Relat. Fields* 125(2), 2003, Prop. 5.3 & Lem. 5.4)

1. **Progressive diffusion transfer and spatial BDG**: Reconstructing the strongly progressive
   Nemytskii diffusion process `Φ` via `IsStronglyProgressiveOn.comp_caratheodory` and
   `IsCylindricalHSWienerIntegral.congr_integrand_ae` feeds directly into the spatial BDG clause
   at exponent `q = max p_star (max p (m * p))` and `α = 1 / 8`.
2. **Damped variation of constants & coordinate-perturbation dissipation**: Subtracting the
   continuous stochastic convolution `Γ` gives `Y = X - Γ`, which solves the deterministic
   reaction–diffusion mild equation. Applying `damped_mild_variation_of_constants` with pathwise
   damping `lamD = max L(N) 1`, positivity/sub-Markovianity from `DirichletHeatMaximum.lean`, and
   `abs_rdNemytskii_add_damping_le` from `ReactionDiffusionDamped.lean` produces a damped integral
   Grönwall inequality for `M(t) = max_i ‖Y_i(t)‖`.
3. **`lamD`-independent Grönwall cancellation**: `damped_gronwall_cancel` eliminates `lamD`
   completely, yielding `‖X_t‖ ≤ K₁ (1 + ‖x₀‖ + (sup_{[0, T]} ‖Γ_s‖)^m)` independent of the local
   Lipschitz modulus `L(N)`, from which `L^p`-domination yields integrability and the uniform bound.

## Main results

- `PaperLib.ProbabilityTheory.cerrai_rd_uniform_moment_of_spatial_bdg`

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probab. Theory Relat. Fields* 125(2), 271–304 (2003), Prop. 5.3 & Lem. 5.4,
  DOI `10.1007/s00440-002-0230-6`.
- S. Cerrai, *Second Order PDE's in Finite and Infinite Dimension*, LNM 1762, Springer (2001),
  DOI `10.1007/b80743`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ProbabilityTheory

universe u

namespace PaperLib.ProbabilityTheory

private lemma nnreal_zero_le (a : ℝ≥0) : (0 : ℝ≥0) ≤ a := NNReal.coe_nonneg a

private lemma measurable_nat_floor : Measurable (fun x : ℝ ↦ Nat.floor x) := by
  refine measurable_to_countable' fun n ↦ ?_
  rcases n with _ | k
  · have heq : (fun x : ℝ ↦ Nat.floor x) ⁻¹' {0} = Iio (1 : ℝ) := by
      ext x; simp
    rw [heq]; exact measurableSet_Iio
  · have heq : (fun x : ℝ ↦ Nat.floor x) ⁻¹' {k + 1} = Ico ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) + 1) := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_Ico]
      constructor
      · intro h
        have hx : 0 ≤ x := by
          by_contra hlt
          have h0 : Nat.floor x = 0 := Nat.floor_of_nonpos (lt_of_not_ge hlt).le
          omega
        exact (Nat.floor_eq_iff hx).mp h
      · rintro ⟨h1, h2⟩
        exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg (k + 1)) h1)).mpr ⟨h1, h2⟩
    rw [heq]; exact measurableSet_Ico

private lemma measurable_sSup_norm_of_continuousOn_Ioi {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {T : ℝ≥0} {X : ℝ≥0 → Ω → E}
    (hX_meas : ∀ t : ℝ≥0, Measurable (fun ω ↦ ‖X t ω‖))
    (hX_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Ioi 0))
    (hX_bdd : ∀ ω, ∃ B : ℝ, ∀ t ≤ T, ‖X t ω‖ ≤ B) :
    Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ≥0) T)
  have : Countable D := hD_cnt.to_subtype
  refine measurable_of_Iic fun R ↦ ?_
  by_cases hR : 0 ≤ R
  · have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ⁻¹' Iic R =
        {ω | ‖X 0 ω‖ ≤ R} ∩ ⋂ d : D, {ω | ‖X d.1.1 ω‖ ≤ R} := by
      ext ω
      obtain ⟨B, hB⟩ := hX_bdd ω
      have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) :=
        ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
      simp only [mem_preimage, mem_Iic, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
      constructor
      · intro h
        exact ⟨(le_csSup hbdd ⟨0, nnreal_zero_le T, rfl⟩).trans h,
          fun d ↦ (le_csSup hbdd ⟨d.1.1, d.1.2.2, rfl⟩).trans h⟩
      · rintro ⟨h0, hD⟩
        refine csSup_le ⟨‖X 0 ω‖, ⟨0, nnreal_zero_le T, rfl⟩⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le (nnreal_zero_le t) with rfl | ht0
        · exact h0
        · have hcont_sub : Continuous (fun s : Ioc (0 : ℝ≥0) T ↦ ‖X s.1 ω‖) :=
            ((hX_cont ω).comp_continuous continuous_subtype_val fun s ↦ s.2.1).norm
          have hclosed : IsClosed {s : Ioc (0 : ℝ≥0) T | ‖X s.1 ω‖ ≤ R} :=
            isClosed_le hcont_sub continuous_const
          have hsub : D ⊆ {s : Ioc (0 : ℝ≥0) T | ‖X s.1 ω‖ ≤ R} := fun s hs ↦ hD ⟨s, hs⟩
          have hcl := hclosed.closure_subset_iff.mpr hsub
          rw [hD_dense.closure_eq] at hcl
          exact hcl (Set.mem_univ ⟨t, ht0, ht⟩)
    rw [heq]
    exact (measurableSet_le (hX_meas 0) measurable_const).inter
      (MeasurableSet.iInter fun d ↦ measurableSet_le (hX_meas d.1.1) measurable_const)
  · have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ⁻¹' Iic R = ∅ := by
      ext ω
      obtain ⟨B, hB⟩ := hX_bdd ω
      have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) :=
        ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
      have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) :=
        le_csSup_of_le hbdd ⟨0, nnreal_zero_le T, rfl⟩ (norm_nonneg _)
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact (lt_of_not_ge hR).trans_le hnn
    rw [heq]; exact MeasurableSet.empty

private lemma norm_rdState_coord_le {r : ℕ} (x : RDStateSpace r) (i : Fin r) :
    ‖x.ofLp i‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)

private lemma isStronglyProgressiveOn_of_continuousOn_Ioi {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Ioi 0))
    (T : ℝ≥0) : IsStronglyProgressiveOn ℱ T X := by
  intro t _
  let m : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  by_cases ht0 : t = 0
  · subst ht0
    have heq : (fun p : Iic (0 : ℝ≥0) × Ω ↦ X p.1 p.2) = fun p ↦ X 0 p.2 := by
      ext ⟨⟨s, hs⟩, ω⟩
      have hs0 : s = 0 := nonpos_iff_eq_zero.mp (Set.mem_Iic.mp hs)
      subst hs0; rfl
    rw [heq]
    exact (hX_adapt 0).comp_measurable (@measurable_snd (Iic (0 : ℝ≥0)) Ω _ (ℱ 0))
  · let q : ℕ → Iic t → Iic t := fun n s ↦
      if (s.1 : ℝ) = 0 then ⟨0, nnreal_zero_le t⟩
      else ⟨min t ((((Nat.floor ((2 : ℝ) ^ n * (s.1 : ℝ)) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)),
        min_le_left _ _⟩
    let u : ℕ → Iic t × Ω → E := fun n p ↦ X (q n p.1).1 p.2
    refine @stronglyMeasurable_of_tendsto (Iic t × Ω) E ℕ m _ _ atTop _ _ u _ (fun n ↦ ?_) ?_
    · have hq_meas : Measurable (q n) := by
        have hcoe : Measurable (fun s : Iic t ↦ (s.1 : ℝ)) :=
          (NNReal.continuous_coe.comp continuous_subtype_val).measurable
        have h0 : MeasurableSet {s : Iic t | (s.1 : ℝ) = 0} :=
          measurableSet_eq_fun hcoe measurable_const
        refine Measurable.ite h0 measurable_const ?_
        have hfl : Measurable (fun s : Iic t ↦ Nat.floor ((2 : ℝ) ^ n * (s.1 : ℝ))) :=
          measurable_nat_floor.comp (measurable_const.mul hcoe)
        have hcast : Measurable (fun s : Iic t ↦
            (((Nat.floor ((2 : ℝ) ^ n * (s.1 : ℝ)) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) :=
          (Continuous.div_const continuous_id ((2 : ℝ≥0) ^ n)).measurable.comp
            (measurable_from_nat.comp (hfl.add measurable_const))
        exact (measurable_const.min hcast).subtype_mk
      let R : Set (Iic t) := Set.range (q n)
      have hR_cnt : R.Countable := by
        let f0 : ℕ → Iic t :=
          fun k ↦ ⟨min t (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n), min_le_left _ _⟩
        refine ((Set.countable_singleton (⟨0, nnreal_zero_le t⟩ : Iic t)).union
          (Set.countable_range f0)).mono ?_
        rintro _ ⟨s, rfl⟩
        dsimp [q]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr ⟨Nat.floor ((2 : ℝ) ^ n * (s.1 : ℝ)), rfl⟩
      have : Countable R := hR_cnt.to_subtype
      let mR : MeasurableSpace R := ⊤
      have : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
      have hunc : StronglyMeasurable[mR.prod (ℱ t)]
          (Function.uncurry fun (r : R) (ω : Ω) ↦ X r.1.1 ω) :=
        @stronglyMeasurable_uncurry_of_countable _ _ _ mR _ _ (ℱ t) _ _
          fun r ↦ (hX_adapt r.1.1).mono (ℱ.mono r.1.2)
      have hpair : @Measurable (Iic t × Ω) (R × Ω) m (mR.prod (ℱ t))
          (fun p ↦ (⟨q n p.1, ⟨p.1, rfl⟩⟩, p.2)) := by
        refine @Measurable.prodMk (Iic t × Ω) m R Ω mR (ℱ t) _ _ ?_
          (@measurable_snd (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))
        intro S _
        have heq : (fun p : Iic t × Ω ↦ (⟨q n p.1, ⟨p.1, rfl⟩⟩ : R)) ⁻¹' S =
            (⋃ r : R, ⋃ (_ : r ∈ S), (q n) ⁻¹' {r.1}) ×ˢ Set.univ := by
          ext ⟨s, ω⟩
          simp only [mem_preimage, mem_prod, mem_iUnion, mem_singleton_iff, mem_univ, and_true]
          exact ⟨fun hs ↦ ⟨⟨q n s, ⟨s, rfl⟩⟩, hs, rfl⟩,
            fun ⟨r, hr, hqr⟩ ↦ by
              have : (⟨q n s, ⟨s, rfl⟩⟩ : R) = r := Subtype.ext hqr
              rwa [this]⟩
        rw [heq]
        refine MeasurableSet.prod ?_ MeasurableSet.univ
        exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
          hq_meas (measurableSet_singleton r.1)
      exact hunc.comp_measurable hpair
    · rw [tendsto_pi_nhds]; rintro ⟨⟨s, hs⟩, ω⟩
      by_cases hs0 : (s : ℝ) = 0
      · have hs_eq : s = 0 := NNReal.coe_eq_zero.mp hs0
        have hu_eq : ∀ n, u n (⟨s, hs⟩, ω) = X s ω := fun n ↦ by
          dsimp [u, q]; simp [hs_eq]
        simp_rw [hu_eq]; exact tendsto_const_nhds
      · have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg s) (Ne.symm hs0)
        have hq_tend : Tendsto (fun n ↦ (q n ⟨s, hs⟩).1) atTop (𝓝 s) := by
          rw [← NNReal.tendsto_coe]
          have hq_real (n : ℕ) : ((q n ⟨s, hs⟩).1 : ℝ) =
              min (t : ℝ) (((Nat.floor ((2 : ℝ) ^ n * (s : ℝ)) : ℝ) + 1) / (2 : ℝ) ^ n) := by
            dsimp [q]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs0)]; push_cast; rfl
          simp_rw [hq_real]
          have hsub_tend : Tendsto (fun n : ℕ ↦
              ((Nat.floor ((2 : ℝ) ^ n * (s : ℝ)) : ℝ) + 1) / (2 : ℝ) ^ n) atTop (𝓝 (s : ℝ)) := by
            have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
              simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
                (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
            have hdiff : Tendsto (fun n : ℕ ↦
                ((Nat.floor ((2 : ℝ) ^ n * (s : ℝ)) : ℝ) + 1) / (2 : ℝ) ^ n - (s : ℝ))
                atTop (𝓝 0) := by
              refine squeeze_zero_norm' ?_ hinv
              refine Eventually.of_forall fun n ↦ ?_
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              have hfl1 : (Nat.floor ((2 : ℝ) ^ n * (s : ℝ)) : ℝ) ≤ (2 : ℝ) ^ n * (s : ℝ) :=
                Nat.floor_le (by positivity)
              have hfl2 : (2 : ℝ) ^ n * (s : ℝ) < (Nat.floor ((2 : ℝ) ^ n * (s : ℝ)) : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              rw [Real.norm_eq_abs, abs_of_nonneg (by
                rw [sub_nonneg, le_div_iff₀ h2pos]; linarith)]
              rw [sub_le_iff_le_add, div_le_iff₀ h2pos]; field_simp [h2pos.ne']; linarith
            simpa using (hdiff.add_const (s : ℝ)).congr fun n ↦ by ring
          have hmin := (tendsto_const_nhds (x := (t : ℝ))).min hsub_tend
          rwa [min_eq_right (NNReal.coe_le_coe.mpr (Set.mem_Iic.mp hs))] at hmin
        have hcont_at : ContinuousAt (fun r : ℝ≥0 ↦ X r ω) s :=
          (hX_cont ω).continuousAt (Ioi_mem_nhds (NNReal.coe_pos.mp hs_pos))
        exact hcont_at.tendsto.comp hq_tend

private lemma continuous_rdSineCouplingVec {r : ℕ} (i : Fin r) (k : ℕ) :
    Continuous (fun u : RDStateSpace r ↦ rdSineCouplingVec u i k) := by
  have hr1 : (0 : ℕ) < 1 := zero_lt_one
  let lift : RDStateSpace r → RDStateSpace 1 := fun u ↦
    WithLp.toLp 2 fun _ ↦
      ⟨fun ξ ↦ u.ofLp i ξ * dirichletSineMode k ξ,
        (u.ofLp i).continuous.mul (continuous_dirichletSineMode k)⟩
  have hlift_cont : Continuous lift := by
    rw [continuous_iff_continuousAt]; intro u₀
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (Real.sqrt 2 + 1), by positivity, fun u hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hdiff : ‖lift u - lift u₀‖ ≤ Real.sqrt 2 * ‖u - u₀‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hcoord : ‖(lift u - lift u₀).ofLp 0‖ ≤ Real.sqrt 2 * ‖(u - u₀).ofLp i‖ := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ξ ↦ ?_
        have hsub : (lift u - lift u₀).ofLp 0 ξ =
            (u - u₀).ofLp i ξ * dirichletSineMode k ξ := by
          simp only [lift, WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply,
            ContinuousMap.coe_mk]; ring
        rw [hsub, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul (abs_dirichletSineMode_le k ξ)
          (ContinuousMap.norm_coe_le_norm ((u - u₀).ofLp i) ξ) (abs_nonneg _) (Real.sqrt_nonneg 2)
      have hcomp : ‖(u - u₀).ofLp i‖ ≤ ‖u - u₀‖ := norm_rdState_coord_le (u - u₀) i
      have htot := hcoord.trans (mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg 2))
      simpa [mul_pow, Real.sq_sqrt zero_le_two] using pow_le_pow_left₀ (norm_nonneg _) htot 2
    calc ‖lift u - lift u₀‖ ≤ Real.sqrt 2 * ‖u - u₀‖ := hdiff
      _ ≤ (Real.sqrt 2 + 1) * ‖u - u₀‖ := by nlinarith [norm_nonneg (u - u₀)]
      _ < (Real.sqrt 2 + 1) * (ε / (Real.sqrt 2 + 1)) :=
          mul_lt_mul_of_pos_left hu (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let e : ℕ ≃ ℕ := (Equiv.uniqueProd ℕ (Fin 1)).symm.trans (rdIdxEquiv hr1).symm
  let b := rdDirichletBasis hr1
  let b1 : HilbertBasis ℕ ℝ (RDL2Space 1) :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective) <| by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      exact b.dense_span.ge
  have he (j : ℕ) : rdIdxEquiv hr1 (e j) = (0, j) := by
    dsimp [e]; simp [Equiv.apply_symm_apply]
  have heq : (fun u : RDStateSpace r ↦ rdSineCouplingVec u i k) =
      fun u ↦ b1.repr (rdEmbedL2 1 (lift u)) := by
    ext u j
    rw [b1.repr_apply_apply]
    have hb1 : b1 j = rdDirichletBasis hr1 (e j) := by
      simp [b1, b, HilbertBasis.coe_mk]
    rw [hb1, rdDirichletBasis_apply, real_inner_comm (rdEmbedL2 1 (lift u)),
      inner_rdEmbedL2_rdDirichletMode, rdSineCouplingVec_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq 1 (lift u))] with ξ hξ
    rw [hξ, he j]; rfl
  rw [heq]
  exact (b1.repr.continuous.comp (rdEmbedL2 1).continuous).comp hlift_cont

private lemma measurable_rdStateSpace_of_eval {α : Type*} [MeasurableSpace α] {r : ℕ}
    {φ : α → RDStateSpace r}
    (hφ : ∀ (i : Fin r) (ξ : unitInterval), Measurable fun a ↦ (φ a).ofLp i ξ) :
    Measurable φ := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have : Countable D := hD_cnt.to_subtype
  have hdist_meas (x₀ : RDStateSpace r) : Measurable (fun a ↦ dist (φ a) x₀) := by
    have hcomp (i : Fin r) : Measurable (fun a ↦ ‖(φ a - x₀).ofLp i‖) := by
      refine measurable_of_Iic fun R ↦ ?_
      have heq : (fun a ↦ ‖(φ a - x₀).ofLp i‖) ⁻¹' Iic R =
          if 0 ≤ R then ⋂ q : D, {a | |(φ a).ofLp i q.1 - x₀.ofLp i q.1| ≤ R} else ∅ := by
        ext a; split_ifs with hR
        · simp only [mem_preimage, mem_Iic, mem_iInter, Set.mem_ofPred_eq]
          constructor
          · intro h q
            simpa [Real.norm_eq_abs] using
              (ContinuousMap.norm_coe_le_norm ((φ a - x₀).ofLp i) q.1).trans h
          · intro h
            refine (ContinuousMap.norm_le _ hR).mpr fun ξ ↦ ?_
            have hclosed : IsClosed {η : unitInterval | |((φ a - x₀).ofLp i) η| ≤ R} :=
              isClosed_le ((φ a - x₀).ofLp i).continuous.abs continuous_const
            have hsub : D ⊆ {η : unitInterval | |((φ a - x₀).ofLp i) η| ≤ R} :=
              fun η hη ↦ h ⟨η, hη⟩
            have := hclosed.closure_subset_iff.mpr hsub
            rw [hD_dense.closure_eq] at this
            simpa [Real.norm_eq_abs] using this (Set.mem_univ ξ)
        · simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
          exact (lt_of_not_ge hR).trans_le (norm_nonneg _)
      rw [heq]; split_ifs
      · exact MeasurableSet.iInter fun q ↦
          measurableSet_le (continuous_abs.measurable.comp ((hφ i q.1).sub measurable_const))
            measurable_const
      · exact MeasurableSet.empty
    have heq_dist : (fun a ↦ dist (φ a) x₀) =
        fun a ↦ Real.sqrt (∑ i : Fin r, ‖(φ a - x₀).ofLp i‖ ^ 2) := by
      ext a; rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    rw [heq_dist]
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ (hcomp i).pow_const 2)
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨E, hE_cnt, hE_dense⟩ := TopologicalSpace.exists_countable_dense (RDStateSpace r)
  have : Countable E := hE_cnt.to_subtype
  have hU_eq : U = ⋃ (c : E) (n : ℕ) (_ : Metric.ball c.1 (1 / ((n : ℝ) + 1)) ⊆ U),
      Metric.ball c.1 (1 / ((n : ℝ) + 1)) := by
    ext x; simp only [mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hrad : 1 / ((n : ℝ) + 1) < δ / 2 := by
        rw [div_lt_div_iff₀ hn_pos two_pos]
        have : 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
        linarith
      obtain ⟨c, hc_ball, hcE⟩ := hE_dense.inter_open_nonempty (Metric.ball x (1 / ((n : ℝ) + 1)))
        Metric.isOpen_ball ⟨x, Metric.mem_ball_self (by positivity)⟩
      refine ⟨⟨c, hcE⟩, n, fun y hy ↦ hball ?_, ?_⟩
      · rw [Metric.mem_ball] at hy hc_ball ⊢
        calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
          _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hy hc_ball
          _ < δ := by linarith
      · rw [Metric.mem_ball, dist_comm] at hc_ball
        exact hc_ball
    · rintro ⟨c, n, hsub, hx⟩; exact hsub hx
  rw [hU_eq, preimage_iUnion]
  refine MeasurableSet.iUnion fun c ↦ ?_
  rw [preimage_iUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_lt (hdist_meas c.1) measurable_const

/-! ### Step A: Progressive Diffusion Transfer and Spatial BDG Bound -/

private lemma rd_stochConv_bdg_bound {r : ℕ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ T q C_cerrai : ℝ}
    (hC₂ : 0 < C₂)
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsLocallyLipschitzRDCoeffs f g)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ} {X G_proc Γ : ℝ≥0 → Ω → RDStateSpace r}
    (hW : IsNormalCylindricalBrownian ℱ (Function.uncurry W) P)
    (hX_adapt : StronglyAdapted ℱ X)
    (hX_cont_pos : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Ioi 0))
    (hG_eq : ∀ (s : ℝ≥0) ω i ξ,
      0 < (s : ℝ) → (G_proc s ω).ofLp i ξ = rdNemytskiiEval g (s : ℝ) (X s ω) i ξ)
    (hΓ_conv : IsReactionDiffusionMildConv ℱ P W 0 G_proc Γ)
    (hbdg_app : ∀ {lam : ℝ}, 0 ≤ lam →
      ∀ {Φ Γ' : ℝ≥0 → Ω → RDStateSpace r} {M_Φ : Ω → ℝ} {τ : Ω → ℝ≥0},
        IsStronglyProgressiveOn ℱ T.toNNReal Φ →
        IsReactionDiffusionMildConv ℱ P W lam Φ Γ' →
        (∀ ω, τ ω ≤ T.toNNReal) →
        (∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
        (∀ ω, 0 ≤ M_Φ ω) →
        Integrable (fun ω ↦ M_Φ ω ^ q) P →
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ τ ω → ‖Φ s ω‖ ≤ M_Φ ω) →
        Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Γ' t ω‖) '' Iic (τ ω))) ^ q) P ∧
        ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Γ' t ω‖) '' Iic (τ ω))) ^ q ∂P ≤
          C_cerrai *
            (∫ s in Ioo 0 T, s ^ (-(2 * ((1 : ℝ) / 8) + 1 / 2)) *
              Real.exp (-2 * lam * s)) ^ (q / 2) *
            ∫ ω, M_Φ ω ^ q ∂P) :
    Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic T.toNNReal)) ^ q) P ∧
    ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic T.toNNReal)) ^ q ∂P ≤
      C_cerrai *
        (∫ s in Ioo 0 T, s ^ (-(2 * ((1 : ℝ) / 8) + 1 / 2)) *
          Real.exp (-2 * (0 : ℝ) * s)) ^ (q / 2) *
        (Real.sqrt r * C₂) ^ q := by
  rcases isDissipativePolyRDCoeffs_iff.mp hdiss with
    ⟨_, _, _, _, _, _, _, _, hg_meas, _, _, hg_cont, hg_bd, _, _, _, _⟩
  have hlip' := isLocallyLipschitzRDCoeffs_iff.mp hlip
  have hΓ' := isReactionDiffusionMildConv_iff.mp hΓ_conv
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  let G_op0 : ℝ≥0 → RDStateSpace r → RDStateSpace r := fun s v ↦
    if hs : 0 < (s : ℝ) then rdNemytskiiMap g (s : ℝ) (fun i ↦ hg_cont i (s : ℝ) hs) v else 0
  let G_op : ℝ≥0 → Ω → RDStateSpace r → RDStateSpace r := fun s _ v ↦ G_op0 s v
  let Φ : ℝ≥0 → Ω → RDStateSpace r := fun s ω ↦ G_op0 s (X s ω)
  have hΦ_eq_G (s : ℝ≥0) (hs : 0 < (s : ℝ)) (ω : Ω) : Φ s ω = G_proc s ω := by
    apply WithLp.ofLp_injective; ext i ξ
    dsimp [Φ, G_op0]
    simp only [hs, ↓reduceDIte, rdNemytskiiMap_apply]
    exact (hG_eq s ω i ξ hs).symm
  have hΦ_prog_all (T' : ℝ≥0) : IsStronglyProgressiveOn ℱ T' Φ := by
    have hX_prog : IsStronglyProgressiveOn ℱ T' X :=
      isStronglyProgressiveOn_of_continuousOn_Ioi hX_adapt hX_cont_pos T'
    refine IsStronglyProgressiveOn.comp_caratheodory (g := G_op) (u := X) ?_ ?_ hX_prog
    · intro v t _
      have hmeas_s : Measurable (fun s : ℝ≥0 ↦ G_op0 s v) := by
        refine measurable_rdStateSpace_of_eval fun i ξ ↦ ?_
        have heq : (fun s : ℝ≥0 ↦ (G_op0 s v).ofLp i ξ) =
            fun s : ℝ≥0 ↦ if 0 < (s : ℝ) then
              g i (s : ℝ) ξ (WithLp.toLp 2 fun j ↦ v.ofLp j ξ) else 0 := by
          ext s; dsimp [G_op0]; split_ifs with hs <;> simp [rdNemytskiiMap_apply]
        rw [heq]
        exact Measurable.ite (measurableSet_lt measurable_const NNReal.continuous_coe.measurable)
          ((hg_meas i).comp
            (NNReal.continuous_coe.measurable.prodMk (measurable_const.prodMk measurable_const)))
          measurable_const
      exact hmeas_s.stronglyMeasurable.comp_measurable
        (continuous_subtype_val.measurable.comp
          (@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t)))
    · intro s _ ω
      dsimp [G_op, G_op0]; split_ifs with hs
      · rw [continuous_iff_continuousAt]; intro v₀
        obtain ⟨N, hN⟩ := exists_nat_ge (‖v₀‖ + 1)
        obtain ⟨L, hL_nn, hlipN⟩ := hlip' N
        rw [Metric.continuousAt_iff]; intro ε hε
        refine ⟨min 1 (ε / (Real.sqrt r * L + 1)), lt_min one_pos (by positivity), fun v hv ↦ ?_⟩
        rw [dist_eq_norm] at hv ⊢
        have hv1 : ‖v - v₀‖ < 1 := hv.trans_le (min_le_left _ _)
        have hv0N : ‖v₀‖ ≤ (N : ℝ) := by linarith
        have hvN : ‖v‖ ≤ (N : ℝ) := by
          have : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (v - v₀) v₀
          linarith
        have hdiff : ‖rdNemytskiiMap g (s : ℝ) (fun i ↦ hg_cont i (s : ℝ) hs) v -
            rdNemytskiiMap g (s : ℝ) (fun i ↦ hg_cont i (s : ℝ) hs) v₀‖ ≤
            Real.sqrt r * L * ‖v - v₀‖ := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
          calc ∑ i : Fin r, ‖(rdNemytskiiMap g (s : ℝ) (fun i ↦ hg_cont i (s : ℝ) hs) v -
                  rdNemytskiiMap g (s : ℝ) (fun i ↦ hg_cont i (s : ℝ) hs) v₀).ofLp i‖ ^ 2
              ≤ ∑ _i : Fin r, (L * ‖v - v₀‖) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ξ ↦ ?_
                have hpt := (hlipN i (s : ℝ) ξ (WithLp.toLp 2 fun j ↦ v.ofLp j ξ)
                  (WithLp.toLp 2 fun j ↦ v₀.ofLp j ξ) hs
                  ((norm_rdState_slice_le v ξ).trans hvN)
                  ((norm_rdState_slice_le v₀ ξ).trans hv0N)).2
                have hsub : (WithLp.toLp 2 fun j : Fin r ↦ v.ofLp j ξ : EuclideanSpace ℝ (Fin r)) -
                    (WithLp.toLp 2 fun j ↦ v₀.ofLp j ξ) =
                    WithLp.toLp 2 fun j ↦ (v - v₀).ofLp j ξ := by ext j; rfl
                rw [hsub] at hpt
                rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply,
                  rdNemytskiiMap_apply, rdNemytskiiMap_apply, rdNemytskiiEval_apply,
                  rdNemytskiiEval_apply]
                exact hpt.trans (mul_le_mul_of_nonneg_left (norm_rdState_slice_le (v - v₀) ξ) hL_nn)
            _ = (r : ℝ) * L ^ 2 * ‖v - v₀‖ ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc]
        calc ‖rdNemytskiiMap g (s : ℝ) (fun i ↦ hg_cont i (s : ℝ) hs) v -
                rdNemytskiiMap g (s : ℝ) (fun i ↦ hg_cont i (s : ℝ) hs) v₀‖
            ≤ Real.sqrt r * L * ‖v - v₀‖ := hdiff
          _ ≤ (Real.sqrt r * L + 1) * ‖v - v₀‖ := by nlinarith [norm_nonneg (v - v₀)]
          _ < (Real.sqrt r * L + 1) * (ε / (Real.sqrt r * L + 1)) :=
              mul_lt_mul_of_pos_left (hv.trans_le (min_le_right _ _)) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      · exact continuous_const
  have hΦ_conv : IsReactionDiffusionMildConv ℱ P W 0 Φ Γ := by
    rw [isReactionDiffusionMildConv_iff]
    refine ⟨hΓ'.1, hΓ'.2.1, hΓ'.2.2.1, fun i t k ↦ ?_⟩
    obtain ⟨J, hae, hJ⟩ := hΓ'.2.2.2 i t k
    refine ⟨J, hae, hJ.congr_integrand_ae ?_ (fun _ _ _ ↦ (isHilbertSchmidt_innerSL _).smul _) ?_⟩
    · have hsc : IsStronglyProgressiveOn ℱ t (fun s _ ↦
          Real.exp (-(dirichletEigenvalue k + 0) * ((t : ℝ) - (s : ℝ)))) :=
        fun r _ ↦
          ((Real.continuous_exp.comp
            (continuous_const.mul
              (continuous_const.sub NNReal.continuous_coe))).stronglyMeasurable).comp_measurable
            (continuous_subtype_val.measurable.comp
              (@measurable_fst (Iic r) Ω Subtype.instMeasurableSpace (ℱ r)))
      have hop : IsStronglyProgressiveOn ℱ t (fun s ω ↦
          innerSL ℝ (rdSineCouplingVec (Φ s ω) i k)) :=
        (hΦ_prog_all t).comp_continuous
          ((innerSL ℝ).continuous.comp (continuous_rdSineCouplingVec i k))
      exact hsc.smul hop
    · refine Eventually.of_forall fun ω ↦ ?_
      have hae_ne0 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (t : ℝ))), s ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne0] with s hs hs0
      have hs_pos : 0 < (s.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal s hs.1]; exact lt_of_le_of_ne hs.1 (Ne.symm hs0)
      rw [hΦ_eq_G s.toNNReal hs_pos ω]
  have hΦ_bd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ T.toNNReal →
      ‖Φ s ω‖ ≤ Real.sqrt r * C₂ :=
    Eventually.of_forall fun ω s hs _ ↦ by
      dsimp [Φ, G_op0]; simp only [hs, ↓reduceDIte]
      exact norm_rdNemytskiiMap_le (fun i ↦ hg_cont i (s : ℝ) hs) hC₂.le
        fun i ξ ↦ by rw [rdNemytskiiEval_apply]; exact hg_bd i (s : ℝ) ξ _ hs
  have hres := hbdg_app le_rfl (Φ := Φ) (Γ' := Γ)
    (M_Φ := fun _ ↦ Real.sqrt r * C₂) (τ := fun _ ↦ T.toNNReal)
    (hΦ_prog_all T.toNNReal) hΦ_conv (fun _ ↦ le_rfl)
    (fun t _ ↦ by by_cases h : T.toNNReal ≤ t <;> simp [h])
    (fun _ ↦ by positivity) (integrable_const _) hΦ_bd
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  rw [integral_const, probReal_univ, one_smul] at h2
  exact h2

/-! ### Step C: Pathwise A Priori Bound Independent of Local Lipschitz Constant -/

private lemma rd_pathwise_apriori_bound {r : ℕ} (hr : 0 < r)
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ T : ℝ}
    (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hm : 1 ≤ m) (hC₅ : 0 < C₅) (hT : 0 < T)
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsLocallyLipschitzRDCoeffs f g)
    {x₀ : RDStateSpace r} {X Γ : ℝ≥0 → RDStateSpace r}
    (hX_cont_pos : ContinuousOn X (Ioi 0))
    (hX_duhamel : Continuous fun t : ℝ≥0 ↦ X t - rdHeatSemigroupMap r (t : ℝ) x₀)
    (hΓ_cont : Continuous Γ)
    (hX_bdd : ∃ B : ℝ, ∀ t ≤ T.toNNReal, ‖X t‖ ≤ B)
    {D : Set (Ioc (0 : ℝ≥0) T.toNNReal)} (hD_dense : Dense D)
    (hX0 : ∀ (i : Fin r) (ξ : unitInterval), (X 0).ofLp i ξ = x₀.ofLp i ξ)
    (hXD : ∀ d : D, ∀ (i : Fin r) (ξ : unitInterval),
      (X d.1.1).ofLp i ξ = rdHeatSemigroup r (d.1.1 : ℝ) x₀ i ξ +
        (∫ s in Ioo (0 : ℝ) (d.1.1 : ℝ), ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((d.1.1 : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            rdNemytskiiEval f s (X s.toNNReal) i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) +
        (Γ d.1.1).ofLp i ξ) :
    let K₀ : ℝ := C₅ + 3 * C₃ * Real.sqrt r
    let E_T : ℝ := (Real.exp (K₀ * T) - 1) / K₀
    let K₁ : ℝ := Real.sqrt r * Real.exp (K₀ * T) + Real.sqrt r * E_T * (6 * C₃ + C₄) + 1
    let G_sup : ℝ := sSup ((fun t : ℝ≥0 ↦ ‖Γ t‖) '' Iic T.toNNReal)
    sSup ((fun t : ℝ≥0 ↦ ‖X t‖) '' Iic T.toNNReal) ≤ K₁ * (1 + ‖x₀‖ + G_sup ^ m) := by
  intro K₀ E_T K₁ G_sup
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rcases isDissipativePolyRDCoeffs_iff.mp hdiss with
    ⟨_, _, _, _, _, _, hh_meas, hk_meas, _, _, _, _, _, hf_eq, hh_bd, hk_bd, _⟩
  have hlip' := isLocallyLipschitzRDCoeffs_iff.mp hlip
  have hK₀_pos : 0 < K₀ := by positivity
  have hE_T_nn : 0 ≤ E_T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hK₀_pos.le
  have hcomp_Iic : IsCompact (Iic T.toNNReal) := by
    rw [← Set.Icc_bot]; exact isCompact_Icc
  have hΓ_bdd : BddAbove ((fun t : ℝ≥0 ↦ ‖Γ t‖) '' Iic T.toNNReal) :=
    (hcomp_Iic.image hΓ_cont.norm).bddAbove
  have hG_sup_nn : 0 ≤ G_sup :=
    le_csSup_of_le hΓ_bdd ⟨0, nnreal_zero_le _, rfl⟩ (norm_nonneg _)
  have hΓ_le (t : ℝ≥0) (ht : t ≤ T.toNNReal) : ‖Γ t‖ ≤ G_sup :=
    le_csSup hΓ_bdd ⟨t, ht, rfl⟩
  obtain ⟨B_X, hB_X⟩ := hX_bdd
  have hB_X_nn : 0 ≤ B_X := (norm_nonneg (X 0)).trans (hB_X 0 (nnreal_zero_le _))
  let p_proj : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hcont_p : Continuous p_proj :=
    continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have hX_meas : Measurable (fun s : ℝ ↦ X s.toNNReal) := by
    have hcont_pos : ContinuousOn (fun s : ℝ ↦ X s.toNNReal) (Ioi 0) :=
      hX_cont_pos.comp continuous_real_toNNReal.continuousOn fun s hs ↦
        by simpa [Real.toNNReal_pos] using hs
    refine measurable_of_isOpen fun U hU ↦ ?_
    by_cases hU0 : X 0 ∈ U
    · have hpre : (fun s : ℝ ↦ X s.toNNReal) ⁻¹' U =
          (Ioi 0 ∩ (fun s : ℝ ↦ X s.toNNReal) ⁻¹' U) ∪ Iic 0 := by
        ext s; by_cases hs : 0 < s
        · simp [hs, not_le.mpr hs]
        · have hs' : s ≤ 0 := le_of_not_gt hs
          simp [hs, hs', Real.toNNReal_of_nonpos hs', hU0]
      rw [hpre]
      exact ((hcont_pos.isOpen_inter_preimage isOpen_Ioi hU).measurableSet).union measurableSet_Iic
    · have hpre : (fun s : ℝ ↦ X s.toNNReal) ⁻¹' U =
          Ioi 0 ∩ (fun s : ℝ ↦ X s.toNNReal) ⁻¹' U := by
        ext s; by_cases hs : 0 < s
        · simp [hs]
        · have hs' : s ≤ 0 := le_of_not_gt hs
          simp [hs, Real.toNNReal_of_nonpos hs', hU0]
      rw [hpre]
      exact (hcont_pos.isOpen_inter_preimage isOpen_Ioi hU).measurableSet
  have hslice_meas : Measurable (fun q : ℝ × ℝ ↦
      (WithLp.toLp 2 fun j : Fin r ↦ (X q.1.toNNReal).ofLp j (p_proj q.2) :
        EuclideanSpace ℝ (Fin r))) := by
    have heval : Continuous (fun p : RDStateSpace r × unitInterval ↦
        (WithLp.toLp 2 fun j : Fin r ↦ p.1.ofLp j p.2 : EuclideanSpace ℝ (Fin r))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        continuous_eval.comp
          (((PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ)) j).comp
            continuous_fst).prodMk continuous_snd))
    exact heval.measurable.comp
      ((hX_meas.comp measurable_fst).prodMk (hcont_p.measurable.comp measurable_snd))
  have hF_meas (i : Fin r) : Measurable (Function.uncurry fun s η : ℝ ↦
      rdNemytskiiEval f s (X s.toNNReal) i (p_proj η)) := by
    have hrew : (Function.uncurry fun s η : ℝ ↦
        rdNemytskiiEval f s (X s.toNNReal) i (p_proj η)) =
        fun q : ℝ × ℝ ↦
          h i q.1 (p_proj q.2) (WithLp.toLp 2 fun j ↦ (X q.1.toNNReal).ofLp j (p_proj q.2)) +
          k i q.1 (p_proj q.2) ((X q.1.toNNReal).ofLp i (p_proj q.2)) := by
      ext ⟨s, η⟩; simp only [Function.uncurry_apply_pair, rdNemytskiiEval_apply]
      exact hf_eq i s (p_proj η) _
    rw [hrew]
    have h1 := (hh_meas i).comp
      (measurable_fst.prodMk ((hcont_p.measurable.comp measurable_snd).prodMk hslice_meas))
    have h2 := (hk_meas i).comp
      (measurable_fst.prodMk ((hcont_p.measurable.comp measurable_snd).prodMk
        ((PiLp.continuous_apply 2 _ i).measurable.comp hslice_meas)))
    exact h1.add h2
  let M_F : ℝ := C₃ * (1 + B_X) + C₄ * (1 + B_X ^ m)
  have hM_F_nn : 0 ≤ M_F := by positivity
  have hF_bd (i : Fin r) (s : ℝ) (hs : s ∈ Ioo 0 T) (η : ℝ) (_ : η ∈ Ioo (0 : ℝ) 1) :
      |rdNemytskiiEval f s (X s.toNNReal) i (p_proj η)| ≤ M_F := by
    have hs_le : s.toNNReal ≤ T.toNNReal := Real.toNNReal_le_toNNReal hs.2.le
    have hσ_le : ‖(WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal).ofLp j (p_proj η) :
        EuclideanSpace ℝ (Fin r))‖ ≤ B_X :=
      (norm_rdState_slice_le (X s.toNNReal) (p_proj η)).trans (hB_X s.toNNReal hs_le)
    rw [rdNemytskiiEval_apply, hf_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hh_bd i s (p_proj η) _ hs.1).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC₃.le)
    · exact (hk_bd i s (p_proj η) _ hs.1).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right
          (pow_le_pow_left₀ (norm_nonneg _) hσ_le m) 1) hC₄.le)
  let Y : ℝ≥0 → RDStateSpace r := fun t ↦ X t - Γ t
  have hY_mild (i : Fin r) (t : ℝ) (ht : t ∈ Ioc 0 T) (ξ : unitInterval) :
      (Y t.toNNReal).ofLp i ξ =
        (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel t ξ (p_proj η) * x₀.ofLp i (p_proj η)) +
        ∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - s) ξ (p_proj η) *
            rdNemytskiiEval f s (X s.toNNReal) i (p_proj η) := by
    have hLHS_cont : ContinuousOn (fun u : ℝ ↦
        (X u.toNNReal - rdHeatSemigroupMap r u x₀ - Γ u.toNNReal).ofLp i ξ) (Ioc 0 T) := by
      have h1 : Continuous (fun u : ℝ≥0 ↦
          (X u - rdHeatSemigroupMap r (u : ℝ) x₀ - Γ u).ofLp i ξ) := by
        have hc : Continuous (fun u : ℝ≥0 ↦
            (X u - rdHeatSemigroupMap r (u : ℝ) x₀) - Γ u) := hX_duhamel.sub hΓ_cont
        exact (continuous_eval_const ξ).comp
          ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ)) i).comp hc)
      refine (h1.comp continuous_real_toNNReal).continuousOn.congr fun u hu ↦ ?_
      simp [Real.coe_toNNReal u hu.1.le]
    have hRHS_cont : ContinuousOn (fun u : ℝ ↦
        ∫ s in Ioo 0 u, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (u - s) ξ (p_proj η) *
            rdNemytskiiEval f s (X s.toNNReal) i (p_proj η)) (Ioc 0 T) :=
      continuousOn_duhamelDriftIntegral hT hM_F_nn ξ (hF_meas i) (hF_bd i)
    let t_nn : Ioc (0 : ℝ≥0) T.toNNReal :=
      ⟨t.toNNReal, Real.toNNReal_pos.mpr ht.1, Real.toNNReal_le_toNNReal ht.2⟩
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense t_nn)
    have hseq_real : Tendsto (fun n ↦ ((seq n).1 : ℝ)) atTop (𝓝 t) := by
      have h1 : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 t.toNNReal) :=
        continuous_subtype_val.continuousAt.tendsto.comp hseq_tend
      have h2 : Tendsto (fun n ↦ ((seq n).1 : ℝ)) atTop (𝓝 (t.toNNReal : ℝ)) :=
        NNReal.continuous_coe.continuousAt.tendsto.comp h1
      rwa [Real.coe_toNNReal t ht.1.le] at h2
    have hseq_in : ∀ n, ((seq n).1 : ℝ) ∈ Ioc 0 T := fun n ↦
      ⟨NNReal.coe_pos.mpr (seq n).2.1,
        (NNReal.coe_le_coe.mpr (seq n).2.2).trans_eq (Real.coe_toNNReal T hT.le)⟩
    have hseq_eq (n : ℕ) :
        (X ((seq n).1 : ℝ).toNNReal - rdHeatSemigroupMap r ((seq n).1 : ℝ) x₀ -
            Γ ((seq n).1 : ℝ).toNNReal).ofLp i ξ =
        ∫ s in Ioo 0 ((seq n).1 : ℝ), ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (((seq n).1 : ℝ) - s) ξ (p_proj η) *
            rdNemytskiiEval f s (X s.toNNReal) i (p_proj η) := by
      have hd := hXD ⟨seq n, hseq_mem n⟩ i ξ
      simp only [Real.toNNReal_coe, WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply,
        rdHeatSemigroupMap_apply]
      linarith
    have hlimL := (hLHS_cont t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_real
        (Eventually.of_forall hseq_in))
    have hlimR := (hRHS_cont t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_real
        (Eventually.of_forall hseq_in))
    have heq_t := tendsto_nhds_unique (hlimL.congr hseq_eq) hlimR
    have hS_t : rdHeatSemigroup r t x₀ i ξ =
        ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel t ξ (p_proj η) * x₀.ofLp i (p_proj η) := by
      simp [rdHeatSemigroup_def, ht.1, p_proj]
    simp only [Y, WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply,
      rdHeatSemigroupMap_apply] at heq_t ⊢
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (B_X + 2 * G_sup)
  obtain ⟨L, hL_nn, hlipN⟩ := hlip' N
  let lamD : ℝ := max L 1
  have hlamD_pos : 0 < lamD := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL_le_lamD : L ≤ lamD := le_max_left _ _
  let M_proc : ℝ → ℝ := fun s ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin r ↦ ‖(Y s.toNNReal).ofLp i‖
  have hM_nn (s : ℝ) : 0 ≤ M_proc s := by
    have : ‖(Y s.toNNReal).ofLp ⟨0, hr⟩‖ ≤ M_proc s :=
      Finset.le_sup' (fun i : Fin r ↦ ‖(Y s.toNNReal).ofLp i‖) (Finset.mem_univ _)
    exact (norm_nonneg _).trans this
  have hY_norm_le_M (s : ℝ) : ‖Y s.toNNReal‖ ≤ Real.sqrt r * M_proc s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (hM_nn s)) ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    calc ∑ i : Fin r, ‖(Y s.toNNReal).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin r, M_proc s ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (Finset.le_sup' (fun j : Fin r ↦ ‖(Y s.toNNReal).ofLp j‖) (Finset.mem_univ i)) 2
      _ = (r : ℝ) * M_proc s ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hM_bd (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 ≤ M_proc s ∧ M_proc s ≤ B_X + G_sup := by
    refine ⟨hM_nn s, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
    have h1 : ‖(Y s.toNNReal).ofLp i‖ ≤ ‖Y s.toNNReal‖ := norm_rdState_coord_le (Y s.toNNReal) i
    have hs_le : s.toNNReal ≤ T.toNNReal := Real.toNNReal_le_toNNReal hs.2
    exact h1.trans ((norm_sub_le _ _).trans (add_le_add (hB_X s.toNNReal hs_le)
      (hΓ_le s.toNNReal hs_le)))
  have hM_meas : AEStronglyMeasurable M_proc (volume.restrict (Ioc 0 T)) := by
    have hcont : ContinuousOn M_proc (Ioc 0 T) := by
      have hY_cont : ContinuousOn (fun s : ℝ ↦ Y s.toNNReal) (Ioc 0 T) :=
        (hX_cont_pos.comp continuous_real_toNNReal.continuousOn
          (fun s hs ↦ by simpa [Real.toNNReal_pos] using hs.1)).sub
          (hΓ_cont.comp continuous_real_toNNReal).continuousOn
      have hcomp_cont (i : Fin r) :
          ContinuousOn (fun s : ℝ ↦ ‖(Y s.toNNReal).ofLp i‖) (Ioc 0 T) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ C(unitInterval, ℝ)) i).norm).comp_continuousOn
          hY_cont
      have hsup_cont : ∀ (S : Finset (Fin r)) (hS : S.Nonempty),
          ContinuousOn (fun s : ℝ ↦ S.sup' hS fun i ↦ ‖(Y s.toNNReal).ofLp i‖) (Ioc 0 T) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro hS; exact absurd hS (by simp)
        | cons a s ha ih =>
          intro hS
          by_cases hs : s.Nonempty
          · have heq : (fun x : ℝ ↦ (Finset.cons a s ha).sup' hS fun i ↦ ‖(Y x.toNNReal).ofLp i‖) =
                fun x : ℝ ↦ ‖(Y x.toNNReal).ofLp a‖ ⊔
                  s.sup' hs fun i ↦ ‖(Y x.toNNReal).ofLp i‖ := by
              ext x; exact Finset.sup'_cons hs _
            rw [heq]; exact (hcomp_cont a).sup (ih hs)
          · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst hs_eq
            have heq : (fun x : ℝ ↦ (Finset.cons a ∅ ha).sup' hS fun i ↦ ‖(Y x.toNNReal).ofLp i‖) =
                fun x : ℝ ↦ ‖(Y x.toNNReal).ofLp a‖ := by
              ext x; simp
            rw [heq]; exact hcomp_cont a
      exact hsup_cont Finset.univ Finset.univ_nonempty
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  let A₁ : ℝ := 3 * C₃ * (1 + G_sup) + C₄ * (1 + G_sup ^ m)
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hgron_ineq (t : ℝ) (ht : t ∈ Ioc 0 T) :
      M_proc t ≤ Real.exp (-lamD * t) * ‖x₀‖ +
        ∫ s in Ioo 0 t, Real.exp (-lamD * (t - s)) * ((lamD + K₀) * M_proc s + A₁) := by
    refine Finset.sup'_le _ _ fun i _ ↦ (ContinuousMap.norm_le _ ?_).mpr fun ξ ↦ ?_
    · refine add_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
          mul_nonneg (Real.exp_nonneg _) (by nlinarith [hM_nn s, hA₁_nn]))
    · have hvoc := damped_mild_variation_of_constants hT hlamD_pos hM_F_nn (x₀_i := x₀.ofLp i)
        (F := fun s η ↦ rdNemytskiiEval f s (X s.toNNReal) i (p_proj η))
        (Y := fun s η ↦ (Y s.toNNReal).ofLp i (p_proj η))
        (hF_meas i) (hF_bd i)
        (fun u hu ζ ↦ by
          simpa [Set.projIcc_of_mem zero_le_one ζ.2, p_proj] using hY_mild i u hu ζ)
        t ht ξ
      have hpξ : p_proj (ξ : ℝ) = ξ := Set.projIcc_of_mem zero_le_one ξ.2
      rw [hpξ] at hvoc
      rw [Real.norm_eq_abs, hvoc]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hS_le : |∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel t ξ (p_proj η) * x₀.ofLp i (p_proj η)| ≤ ‖x₀‖ := by
          have h1 := abs_rdHeatSemigroupMap_le_norm r t x₀ i ξ
          simp only [rdHeatSemigroup_def, ht.1, ↓reduceIte] at h1
          exact h1.trans (norm_rdState_coord_le x₀ i)
        exact mul_le_mul_of_nonneg_left hS_le (Real.exp_nonneg _)
      · have : Fact (volume (Ioo (0 : ℝ) t) < ⊤) := ⟨by simp⟩
        have hrhs_int : IntegrableOn
            (fun s ↦ Real.exp (-lamD * (t - s)) * ((lamD + K₀) * M_proc s + A₁)) (Ioo 0 t) := by
          refine Integrable.mono' (integrable_const ((lamD + K₀) * (B_X + G_sup) + A₁))
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul
              (((hM_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioc_self.trans
                (Ioc_subset_Ioc_right ht.2)) le_rfl)).const_mul _).add
                aestronglyMeasurable_const)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
          have hnn : 0 ≤ (lamD + K₀) * M_proc s + A₁ := by nlinarith [hM_nn s]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnn]
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
            (by nlinarith [(hM_bd s hs').2]) hnn zero_le_one).trans_eq (one_mul _)
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hrhs_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hs_le : s.toNNReal ≤ T.toNNReal :=
          Real.toNNReal_le_toNNReal (hs.2.le.trans ht.2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        have hK_int : IntegrableOn (fun η : ℝ ↦ dirichletHeatKernel (t - s) ξ (p_proj η) *
            ((lamD + K₀) * M_proc s + A₁)) (Ioo (0 : ℝ) 1) :=
          ((((continuous_dirichletHeatKernel_of_pos hts).comp
            (continuous_const.prodMk hcont_p)).continuousOn.integrableOn_Icc (a := (0 : ℝ))
            (b := 1)).mono_set Ioo_subset_Icc_self).mul_const _
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le hK_int ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with η _
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (rdDirichletHeatKernel_nonneg hts ξ (p_proj η))]
          refine mul_le_mul_of_nonneg_left ?_ (rdDirichletHeatKernel_nonneg hts ξ (p_proj η))
          have hxN : ‖X s.toNNReal‖ ≤ (N : ℝ) := (hB_X s.toNNReal hs_le).trans (by linarith)
          have hxyN : ‖X s.toNNReal - Γ s.toNNReal‖ + ‖Γ s.toNNReal‖ ≤ (N : ℝ) := by
            have h1 := norm_sub_le (X s.toNNReal) (Γ s.toNNReal)
            have h2 := hB_X s.toNNReal hs_le
            have h3 := hΓ_le s.toNNReal hs_le
            linarith
          have hdamp := abs_rdNemytskii_add_damping_le hdiss hL_le_lamD
            (fun j u ζ σ σ' hu hσ hσ' ↦ (hlipN j u ζ σ σ' hu hσ hσ').1) hs.1 hxN hxyN i
            (p_proj η)
          have hyi_le : |(Y s.toNNReal).ofLp i (p_proj η)| ≤ M_proc s :=
            (ContinuousMap.norm_coe_le_norm ((Y s.toNNReal).ofLp i) (p_proj η)).trans
              (Finset.le_sup' (fun j : Fin r ↦ ‖(Y s.toNNReal).ofLp j‖) (Finset.mem_univ i))
          have hYn_le : ‖X s.toNNReal - Γ s.toNNReal‖ ≤ Real.sqrt r * M_proc s := hY_norm_le_M s
          have hΓs_le : ‖Γ s.toNNReal‖ ≤ G_sup := hΓ_le s.toNNReal hs_le
          have hΓpow : ‖Γ s.toNNReal‖ ^ m ≤ G_sup ^ m :=
            pow_le_pow_left₀ (norm_nonneg _) hΓs_le m
          have hterm1 : (lamD + C₅) * |(X s.toNNReal - Γ s.toNNReal).ofLp i (p_proj η)| ≤
              (lamD + C₅) * M_proc s :=
            mul_le_mul_of_nonneg_left hyi_le (by linarith)
          have hterm2 : 3 * C₃ * ‖X s.toNNReal - Γ s.toNNReal‖ ≤
              3 * C₃ * (Real.sqrt r * M_proc s) :=
            mul_le_mul_of_nonneg_left hYn_le (by positivity)
          have hterm3 : 3 * C₃ * (1 + ‖Γ s.toNNReal‖) ≤ 3 * C₃ * (1 + G_sup) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hterm4 : C₄ * (1 + ‖Γ s.toNNReal‖ ^ m) ≤ C₄ * (1 + G_sup ^ m) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₄.le
          have hsum_eq : (lamD + C₅) * M_proc s + 3 * C₃ * (Real.sqrt r * M_proc s) +
              3 * C₃ * (1 + G_sup) + C₄ * (1 + G_sup ^ m) = (lamD + K₀) * M_proc s + A₁ := by
            dsimp [K₀, A₁]; ring
          change |rdNemytskiiEval f s (X s.toNNReal) i (p_proj η) +
            lamD * (X s.toNNReal - Γ s.toNNReal).ofLp i (p_proj η)| ≤ _
          linarith [hdamp, hterm1, hterm2, hterm3, hterm4, hsum_eq]
        · rw [integral_mul_const]
          exact mul_le_of_le_one_left (by nlinarith [hM_nn s, hA₁_nn])
            (integral_rdDirichletHeatKernel_le_one hts ξ)
  have hM_bound := damped_gronwall_cancel hT hlamD_pos hK₀_pos (norm_nonneg x₀) hA₁_nn
    (add_nonneg hB_X_nn hG_sup_nn) hM_meas hM_bd hgron_ineq
  have hG_le_pow : G_sup ≤ 1 + G_sup ^ m := by
    rcases le_total G_sup 1 with hle | hge
    · linarith [pow_nonneg hG_sup_nn m]
    · have h1 : G_sup ^ 1 ≤ G_sup ^ m := pow_le_pow_right₀ hge hm
      linarith [pow_one G_sup]
  have hA₁_le : A₁ ≤ (6 * C₃ + C₄) * (1 + G_sup ^ m) := by
    dsimp [A₁]
    have h1 : 1 + G_sup ≤ 2 * (1 + G_sup ^ m) := by linarith [pow_nonneg hG_sup_nn m]
    nlinarith [h1, hC₃]
  have hX_le (t : ℝ≥0) (ht : t ≤ T.toNNReal) : ‖X t‖ ≤ K₁ * (1 + ‖x₀‖ + G_sup ^ m) := by
    rcases eq_or_lt_of_le (nnreal_zero_le t) with rfl | ht0
    · have hx_eq : X 0 = x₀ := by
        apply WithLp.ofLp_injective; ext i ξ; exact hX0 i ξ
      rw [hx_eq]
      have h1 : 1 ≤ Real.sqrt r * Real.exp (K₀ * T) := by
        have hr1 : (1 : ℝ) ≤ Real.sqrt r := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
        have he1 : 1 ≤ Real.exp (K₀ * T) := Real.one_le_exp (by positivity)
        nlinarith
      have hK₁_ge1 : 1 ≤ K₁ := by
        dsimp [K₁]
        have hpos : 0 ≤ Real.sqrt r * E_T * (6 * C₃ + C₄) := by positivity
        linarith
      nlinarith [norm_nonneg x₀, pow_nonneg hG_sup_nn m]
    · have ht_real : (t : ℝ) ∈ Ioc 0 T :=
        ⟨NNReal.coe_pos.mpr ht0, (NNReal.coe_le_coe.mpr ht).trans_eq (Real.coe_toNNReal T hT.le)⟩
      have hMt := hM_bound (t : ℝ) ht_real
      have hexp_le : Real.exp (K₀ * (t : ℝ)) ≤ Real.exp (K₀ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_real.2 hK₀_pos.le)
      have hEt_le : (Real.exp (K₀ * (t : ℝ)) - 1) / K₀ ≤ E_T :=
        div_le_div_of_nonneg_right (sub_le_sub_right hexp_le 1) hK₀_pos.le
      have hMt_le : M_proc (t : ℝ) ≤ Real.exp (K₀ * T) * ‖x₀‖ + E_T * A₁ :=
        hMt.trans (add_le_add (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg x₀))
          (mul_le_mul_of_nonneg_right hEt_le hA₁_nn))
      have hYt : ‖Y t‖ ≤ Real.sqrt r * (Real.exp (K₀ * T) * ‖x₀‖ + E_T * A₁) := by
        have h1 := hY_norm_le_M (t : ℝ)
        rw [Real.toNNReal_coe] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hMt_le (Real.sqrt_nonneg r))
      have hXt : ‖X t‖ ≤ ‖Y t‖ + ‖Γ t‖ := by
        simpa [Y] using norm_add_le (X t - Γ t) (Γ t)
      have hΓt : ‖Γ t‖ ≤ 1 + G_sup ^ m := (hΓ_le t ht).trans hG_le_pow
      calc ‖X t‖ ≤ ‖Y t‖ + ‖Γ t‖ := hXt
        _ ≤ Real.sqrt r * (Real.exp (K₀ * T) * ‖x₀‖ + E_T * A₁) + (1 + G_sup ^ m) :=
            add_le_add hYt hΓt
        _ ≤ Real.sqrt r * Real.exp (K₀ * T) * ‖x₀‖ +
            Real.sqrt r * E_T * ((6 * C₃ + C₄) * (1 + G_sup ^ m)) + (1 + G_sup ^ m) := by
            have := mul_le_mul_of_nonneg_left hA₁_le (mul_nonneg (Real.sqrt_nonneg r) hE_T_nn)
            linarith
        _ ≤ K₁ * (1 + ‖x₀‖ + G_sup ^ m) := by
            have h1 : 0 ≤ Real.sqrt r * Real.exp (K₀ * T) * (1 + G_sup ^ m) := by positivity
            have h2 : 0 ≤ Real.sqrt r * E_T * (6 * C₃ + C₄) * ‖x₀‖ := by positivity
            have h3 : 0 ≤ ‖x₀‖ := norm_nonneg x₀
            dsimp [K₁]; linarith
  exact csSup_le ⟨‖X 0‖, ⟨0, nnreal_zero_le _, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hX_le t ht)

/-! ### Main Reduction Theorem -/

public section

/-- **Uniform $L^p(C([0,1]; \mathbb{R}^r))$ Supremum-Moment Bound Reduced to Spatial BDG**
(Cerrai, 2003, Lem. 5.4 from Thm. 4.2, proved under standard Lean axioms): given the spatial BDG
and Sobolev maximal clause at `α = 1 / 8`, every locally Lipschitz dissipative polynomial
reaction–diffusion mild solution satisfies the uniform `L^p(H_0)` supremum-moment bound with a
constant `C_mom > 0` depending only on `(r, C₂, C₃, C₄, m, C₅, T, p)`. -/
theorem cerrai_rd_uniform_moment_of_spatial_bdg {r : ℕ} (hr : 0 < r)
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ T p : ℝ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hm : 1 ≤ m) (hC₅ : 0 < C₅)
    (hT : 0 < T) (hp : 1 ≤ p)
    (hbdg : ∃ p_star : ℝ, 2 ≤ p_star ∧
      ∀ (q : ℝ), p_star ≤ q → ∀ (T' : ℝ), 0 < T' →
        ∃ C_cerrai : ℝ, 0 < C_cerrai ∧
          ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
            {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ},
            IsNormalCylindricalBrownian ℱ (Function.uncurry W) P →
          ∀ {lam : ℝ}, 0 ≤ lam →
          ∀ {Φ Γ : ℝ≥0 → Ω → RDStateSpace r} {M_Φ : Ω → ℝ} {τ : Ω → ℝ≥0},
            IsStronglyProgressiveOn ℱ T'.toNNReal Φ →
            IsReactionDiffusionMildConv ℱ P W lam Φ Γ →
            (∀ ω, τ ω ≤ T'.toNNReal) →
            (∀ t ≤ T'.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
            (∀ ω, 0 ≤ M_Φ ω) →
            Integrable (fun ω ↦ M_Φ ω ^ q) P →
            (∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ τ ω → ‖Φ s ω‖ ≤ M_Φ ω) →
            Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω))) ^ q) P ∧
            ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic (τ ω))) ^ q ∂P ≤
              C_cerrai *
                (∫ s in Ioo 0 T', s ^ (-(2 * ((1 : ℝ) / 8) + 1 / 2)) *
                  Real.exp (-2 * lam * s)) ^ (q / 2) *
                ∫ ω, M_Φ ω ^ q ∂P) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
        {k : Fin r → ℝ → unitInterval → ℝ → ℝ},
        IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅ →
        IsLocallyLipschitzRDCoeffs f g →
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
          {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ} {x₀ : RDStateSpace r}
          {X : ℝ≥0 → Ω → RDStateSpace r},
          IsReactionDiffusionMildSolution ℱ P W f g x₀ X →
          Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p) P ∧
          ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p ∂P ≤
            C_mom * (1 + ‖x₀‖) ^ p := by
  obtain ⟨p_star, hp_star_ge2, hbdg_q⟩ := hbdg
  let q : ℝ := max p_star (max p ((m : ℝ) * p))
  have hq_pstar : p_star ≤ q := le_max_left _ _
  have hq_mp : (m : ℝ) * p ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C_cerrai, hC_cerrai_pos, hbdg_app⟩ := hbdg_q q hq_pstar T hT
  let K₀ : ℝ := C₅ + 3 * C₃ * Real.sqrt r
  have hK₀_pos : 0 < K₀ := by positivity
  let E_T : ℝ := (Real.exp (K₀ * T) - 1) / K₀
  have hE_T_nn : 0 ≤ E_T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hK₀_pos.le
  let K₁ : ℝ := Real.sqrt r * Real.exp (K₀ * T) + Real.sqrt r * E_T * (6 * C₃ + C₄) + 1
  have hK₁_pos : 0 < K₁ := by positivity
  let I_bdg : ℝ := ∫ s in Ioo 0 T,
    s ^ (-(2 * ((1 : ℝ) / 8) + 1 / 2)) * Real.exp (-2 * (0 : ℝ) * s)
  have hI_bdg_nn : 0 ≤ I_bdg :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_nonneg _)
  let B_G : ℝ := C_cerrai * I_bdg ^ (q / 2) * (Real.sqrt r * C₂) ^ q
  have hB_G_nn : 0 ≤ B_G := by positivity
  let C_mom : ℝ := (2 * K₁) ^ p * (2 + B_G) + 1
  refine ⟨C_mom, by positivity, ?_⟩
  intro f g h k hdiss hlip Ω mΩ ℱ P W x₀ X hX
  have hX' := isReactionDiffusionFeedbackSolution_iff.mp (isReactionDiffusionMildSolution_iff.mp hX)
  have : IsProbabilityMeasure P := hX'.1.isProbabilityMeasure
  have hX_adapt : StronglyAdapted ℱ X := hX'.2.1
  have hX_cont_pos : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Ioi 0) := hX'.2.2.2.1
  have hX_duhamel : ∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀ :=
    hX'.2.2.2.2.1
  have hX_bdd : ∀ ω (T' : ℝ≥0), ∃ B : ℝ, ∀ t ≤ T', ‖X t ω‖ ≤ B := hX'.2.2.2.2.2.1
  obtain ⟨G_proc, Γ, hG_eq, hΓ_conv, hX_mild⟩ := hX'.2.2.2.2.2.2
  have hΓ' := isReactionDiffusionMildConv_iff.mp hΓ_conv
  let G_sup : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic T.toNNReal)
  let X_sup : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)
  -- Step A: Spatial BDG bound for `Γ`.
  obtain ⟨hG_sup_int, hG_sup_bound⟩ :=
    rd_stochConv_bdg_bound hC₂ hdiss hlip hX'.1 hX_adapt hX_cont_pos hG_eq hΓ_conv (hbdg_app hX'.1)
  -- Step B: Simultaneous a.s. mild identity on `{0} ∪ D` for dense `D ⊆ Ioc 0 T.toNNReal`.
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ≥0) T.toNNReal)
  have : Countable D := hD_cnt.to_subtype
  have hΩ_mild : ∀ᵐ ω ∂P,
      (∀ (i : Fin r) (ξ : unitInterval), (X 0 ω).ofLp i ξ = x₀.ofLp i ξ) ∧
      (∀ d : D, ∀ (i : Fin r) (ξ : unitInterval),
        (X d.1.1 ω).ofLp i ξ = rdHeatSemigroup r (d.1.1 : ℝ) x₀ i ξ +
          (∫ s in Ioo (0 : ℝ) (d.1.1 : ℝ), ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel ((d.1.1 : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              rdNemytskiiEval f s (X s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) +
          (Γ d.1.1 ω).ofLp i ξ) := by
    have h0 : ∀ᵐ ω ∂P, ∀ (i : Fin r) (ξ : unitInterval), (X 0 ω).ofLp i ξ = x₀.ofLp i ξ := by
      filter_upwards [hX_mild 0] with ω hω i ξ
      simpa only [NNReal.coe_zero, rdHeatSemigroup_def, lt_irrefl, ↓reduceIte, Ioo_self,
        Measure.restrict_empty, integral_zero_measure, add_zero, hΓ'.2.2.1 ω, WithLp.ofLp_zero,
        Pi.zero_apply, ContinuousMap.zero_apply] using hω i ξ
    have hD : ∀ᵐ ω ∂P, ∀ d : D, ∀ (i : Fin r) (ξ : unitInterval),
        (X d.1.1 ω).ofLp i ξ = rdHeatSemigroup r (d.1.1 : ℝ) x₀ i ξ +
          (∫ s in Ioo (0 : ℝ) (d.1.1 : ℝ), ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel ((d.1.1 : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              rdNemytskiiEval f s (X s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) +
          (Γ d.1.1 ω).ofLp i ξ :=
      ae_all_iff.mpr fun d ↦ by
        filter_upwards [hX_mild d.1.1] with ω hω i ξ
        simpa only [Pi.zero_apply, WithLp.ofLp_zero, ContinuousMap.zero_apply, add_zero] using
          hω i ξ
    exact h0.and hD
  -- Step C: Pathwise a priori bound.
  have hpathwise : ∀ᵐ ω ∂P, X_sup ω ≤ K₁ * (1 + ‖x₀‖ + G_sup ω ^ m) := by
    filter_upwards [hΩ_mild] with ω ⟨hX0, hXD⟩
    exact rd_pathwise_apriori_bound hr hC₃ hC₄ hm hC₅ hT hdiss hlip (hX_cont_pos ω)
      (hX_duhamel ω) (hΓ'.2.1 ω) (hX_bdd ω T.toNNReal) hD_dense hX0 hXD
  -- Step D: Measurability of `X_sup`, `L^p`-domination, integrability, and final moment bound.
  have hX_sup_meas : Measurable X_sup :=
    measurable_sSup_norm_of_continuousOn_Ioi
      (fun t ↦ ((hX_adapt t).norm.mono (ℱ.le t)).measurable) hX_cont_pos
      (fun ω ↦ hX_bdd ω T.toNNReal)
  let dom : Ω → ℝ := fun ω ↦ (2 * K₁) ^ p * ((1 + ‖x₀‖) ^ p + 1 + G_sup ω ^ q)
  have hdom_int : Integrable dom P :=
    ((integrable_const ((1 + ‖x₀‖) ^ p + 1)).add hG_sup_int).const_mul ((2 * K₁) ^ p)
  have hX_sup_nn_all (ω : Ω) : 0 ≤ X_sup ω := by
    obtain ⟨B_X, hB_X⟩ := hX_bdd ω T.toNNReal
    exact le_csSup_of_le ⟨B_X, by rintro _ ⟨t, ht, rfl⟩; exact hB_X t ht⟩
      ⟨0, nnreal_zero_le _, rfl⟩ (norm_nonneg _)
  have hG_sup_nn_all (ω : Ω) : 0 ≤ G_sup ω := by
    have hcomp_Iic : IsCompact (Iic T.toNNReal) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    have hΓ_bdd : BddAbove ((fun t : ℝ≥0 ↦ ‖Γ t ω‖) '' Iic T.toNNReal) :=
      (hcomp_Iic.image (hΓ'.2.1 ω).norm).bddAbove
    exact le_csSup_of_le hΓ_bdd ⟨0, nnreal_zero_le _, rfl⟩ (norm_nonneg _)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpointwise_dom : ∀ᵐ ω ∂P, X_sup ω ^ p ≤ dom ω := by
    filter_upwards [hpathwise] with ω hω
    have hG_nn : 0 ≤ G_sup ω := hG_sup_nn_all ω
    have hX_nn : 0 ≤ X_sup ω := hX_sup_nn_all ω
    have hab : (1 + ‖x₀‖ + G_sup ω ^ m) ^ p ≤
        2 ^ p * ((1 + ‖x₀‖) ^ p + (G_sup ω ^ m) ^ p) := by
      have ha : 0 ≤ 1 + ‖x₀‖ := by positivity
      have hb : 0 ≤ G_sup ω ^ m := pow_nonneg hG_nn m
      have hmax : 1 + ‖x₀‖ + G_sup ω ^ m ≤ 2 * max (1 + ‖x₀‖) (G_sup ω ^ m) := by
        linarith [le_max_left (1 + ‖x₀‖) (G_sup ω ^ m), le_max_right (1 + ‖x₀‖) (G_sup ω ^ m)]
      calc (1 + ‖x₀‖ + G_sup ω ^ m) ^ p
          ≤ (2 * max (1 + ‖x₀‖) (G_sup ω ^ m)) ^ p :=
            Real.rpow_le_rpow (by positivity) hmax hp_pos.le
        _ = 2 ^ p * (max (1 + ‖x₀‖) (G_sup ω ^ m)) ^ p :=
            Real.mul_rpow zero_le_two (le_max_of_le_left ha)
        _ ≤ 2 ^ p * ((1 + ‖x₀‖) ^ p + (G_sup ω ^ m) ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
            rcases le_total (1 + ‖x₀‖) (G_sup ω ^ m) with hle | hge
            · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha p]
            · rw [max_eq_left hge]; linarith [Real.rpow_nonneg hb p]
    have hGmp : (G_sup ω ^ m) ^ p ≤ 1 + G_sup ω ^ q := by
      rw [← Real.rpow_natCast (G_sup ω) m, ← Real.rpow_mul hG_nn]
      rcases le_total (G_sup ω) 1 with hle | hge
      · have h1 : G_sup ω ^ ((m : ℝ) * p) ≤ 1 ^ ((m : ℝ) * p) :=
          Real.rpow_le_rpow hG_nn hle (by positivity)
        rw [Real.one_rpow] at h1
        linarith [Real.rpow_nonneg hG_nn q]
      · have h1 : G_sup ω ^ ((m : ℝ) * p) ≤ G_sup ω ^ q :=
          Real.rpow_le_rpow_of_exponent_le hge hq_mp
        linarith
    calc X_sup ω ^ p
        ≤ (K₁ * (1 + ‖x₀‖ + G_sup ω ^ m)) ^ p := Real.rpow_le_rpow hX_nn hω hp_pos.le
      _ = K₁ ^ p * (1 + ‖x₀‖ + G_sup ω ^ m) ^ p := Real.mul_rpow hK₁_pos.le (by positivity)
      _ ≤ K₁ ^ p * (2 ^ p * ((1 + ‖x₀‖) ^ p + (G_sup ω ^ m) ^ p)) :=
          mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hK₁_pos.le p)
      _ = (2 * K₁) ^ p * ((1 + ‖x₀‖) ^ p + (G_sup ω ^ m) ^ p) := by
          rw [Real.mul_rpow zero_le_two hK₁_pos.le]; ring
      _ ≤ (2 * K₁) ^ p * ((1 + ‖x₀‖) ^ p + (1 + G_sup ω ^ q)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hGmp _) (by positivity)
      _ = dom ω := by dsimp [dom]; ring
  have hX_pow_int : Integrable (fun ω ↦ X_sup ω ^ p) P := by
    refine Integrable.mono' hdom_int (hX_sup_meas.pow measurable_const).aestronglyMeasurable ?_
    filter_upwards [hpointwise_dom] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX_sup_nn_all ω) p)]
    exact hω
  refine ⟨hX_pow_int, ?_⟩
  have hint_le : ∫ ω, X_sup ω ^ p ∂P ≤ ∫ ω, dom ω ∂P :=
    integral_mono_ae hX_pow_int hdom_int hpointwise_dom
  have hdom_eval : ∫ ω, dom ω ∂P ≤ (2 * K₁) ^ p * ((1 + ‖x₀‖) ^ p + 1 + B_G) := by
    have h1 : ∫ ω, dom ω ∂P = (2 * K₁) ^ p * (((1 + ‖x₀‖) ^ p + 1) + ∫ ω, G_sup ω ^ q ∂P) := by
      dsimp [dom]
      rw [integral_const_mul, integral_add (integrable_const _) hG_sup_int, integral_const,
        probReal_univ, one_smul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hG_sup_bound _) (by positivity)
  have h1_le_pow : 1 ≤ (1 + ‖x₀‖) ^ p :=
    Real.one_le_rpow (by linarith [norm_nonneg x₀]) hp_pos.le
  calc ∫ ω, X_sup ω ^ p ∂P
      ≤ (2 * K₁) ^ p * ((1 + ‖x₀‖) ^ p + 1 + B_G) := hint_le.trans hdom_eval
    _ ≤ (2 * K₁) ^ p * ((2 + B_G) * (1 + ‖x₀‖) ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [h1_le_pow, hB_G_nn]
    _ ≤ C_mom * (1 + ‖x₀‖) ^ p := by
        dsimp [C_mom]
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x₀‖) p]

end

end PaperLib.ProbabilityTheory
