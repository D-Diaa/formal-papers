module

public import PaperLib.Analysis.ParabolicDirichlet.CylinderSchauder

import PaperLib.Analysis.ParabolicCauchyRegularity.InteriorSmoothing.Smoothing
import PaperLib.Analysis.PDE.ParabolicCauchyRegularity.SemigroupSmoothing
import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Backward
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.PDE.HeatKernel.UniformContinuous
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Interior Parabolic Schauder Compactness and Double-Penalized PDE Closure

Strict sub-slab `ParabolicC2HolderSpace` regularity, subsequence-free interior parabolic Schauder
compactness on unbounded Euclidean slabs `ℝ^ι × [a, t₁]`, and closure of the classical backward
Kolmogorov equation `SolvesBackwardDriftHeatAt b` under bounded iterated pointwise limits
`p_{k, m} → p_k → p_Q`.

## Main declarations

* `TauCeti.PDE.exists_parabolicC2Holder_of_backward_penalized_slab`.
* `TauCeti.PDE.downgradeHolderHalfL`, `TauCeti.PDE.downgradeParabolicC2HalfL`.
* `TauCeti.PDE.exists_parabolicC2Holder_half_of_pointwise_limit`.
* `TauCeti.PDE.solvesBackwardDriftHeatAt_of_parabolicC2Holder_eq_on_cylinder`.
* `TauCeti.PDE.solvesBackwardDriftHeatAt_of_double_penalized_limit_cylinder`.
* `TauCeti.PDE.solvesBackwardDriftHeatAt_of_double_penalized_limit`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BoundedContinuousFunction ContDiff NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Step A: Strict Sub-Slab `ParabolicC2HolderSpace` Regularity -/

section SubSlabRegularity

private lemma sum_single_fderiv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    (∑ i : ι, v i * ℓ (EuclideanSpace.single i 1)) = ℓ v := by
  have hv : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma sum_halfIdentity_fderiv_fderiv_eq_half_laplacian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} :
    (∑ i : ι, ∑ j : ι, ((1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j) *
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
    (1 / 2 : ℝ) * Δ g x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun ι ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [_root_.iteratedFDeriv_two_apply]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- **Strict sub-slab `ParabolicC2HolderSpace` membership for bounded classical backward penalized
solutions.** If `w : ℝ → EuclideanSpace ℝ ι → ℝ` is continuous and bounded on `[a, t₂] × ℝ^ι`,
uniformly continuous at terminal time `t₂`, and classically solves
`SolvesBackwardPenalizedAt b_glob V_glob w` on `(a, t₂) × ℝ^ι` with globally bounded spatially
Lipschitz, temporally `α`-Hölder coefficients (`0 ≤ V_glob`), then on every strict sub-slab
`[a, t₁]` (`a < t₁ < t₂`), `w` coincides with an element `U` of
`ParabolicC2HolderSpace (parabolicDriftExponent α) (EuclideanSpace ℝ ι) ℝ hat₁` solving
`euclideanBackwardParabolicOperatorL ... U = 0`. -/
theorem exists_parabolicC2Holder_of_backward_penalized_slab
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a t₁ t₂ α M L_g K_g K_bdd : ℝ}
    (hat₁ : a < t₁) (ht₁t₂ : t₁ < t₂)
    (hα₀ : 0 < α) (hM : 0 ≤ M) (hL_g : 0 ≤ L_g) (hK_g : 0 ≤ K_g)
    {b_glob : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V_glob w : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hb_norm : ∀ t x, ‖b_glob t x‖ ≤ M)
    (hb_sp : ∀ t x y, ‖b_glob t x - b_glob t y‖ ≤ L_g * ‖x - y‖)
    (hb_tm : ∀ t s x, ‖b_glob t x - b_glob s x‖ ≤ L_g * |t - s| ^ α)
    (hV_bounds : ∀ t x, 0 ≤ V_glob t x ∧ V_glob t x ≤ K_g)
    (hV_sp : ∀ t x y, |V_glob t x - V_glob t y| ≤ K_g * ‖x - y‖)
    (hV_tm : ∀ t s x, |V_glob t x - V_glob s x| ≤ K_g * |t - s| ^ α)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc a t₂ ×ˢ Set.univ))
    (hw_bdd : ∀ t ∈ Icc a t₂, ∀ x, |w t x| ≤ K_bdd)
    (hw_uc : UniformContinuous (fun x ↦ w t₂ x))
    (hw_pde : ∀ t ∈ Ioo a t₂, ∀ x, SolvesBackwardPenalizedAt b_glob V_glob w t x) :
    let γ := parabolicDriftExponent α
    ∃ (U : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁)
      (b_h : ι → HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ)
      (c_h : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ),
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁, U p = w p.1.time p.1.space) ∧
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁, ∀ i, b_h i p = b_glob p.1.time p.1.space i) ∧
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁, c_h p = -V_glob p.1.time p.1.space) ∧
      euclideanBackwardParabolicOperatorL (parabolicDriftExponent_lt_one α).le
        (halfIdentityHolder γ a t₁) b_h c_h U = 0 := by
  intro γ
  have hat₂ : a < t₂ := hat₁.trans ht₁t₂
  have hγ₀ : 0 < γ := parabolicDriftExponent_pos hα₀
  have hγ₁ : γ < 1 := parabolicDriftExponent_lt_one α
  have hb_coord : ∀ i : ι, ∃ bi : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₂) ℝ,
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₂, bi p = b_glob p.1.time p.1.space i) ∧
      ‖bi‖ ≤ 3 * M + 2 * L_g := fun i ↦
    exists_holderSpace_of_global_space_lip_time_holder hα₀ hM hL_g
      (fun t x ↦ (PiLp.norm_apply_le (b_glob t x) i).trans (hb_norm t x))
      (fun t x y ↦ (PiLp.norm_apply_le (b_glob t x - b_glob t y) i).trans (hb_sp t x y))
      (fun t s x ↦ (PiLp.norm_apply_le (b_glob t x - b_glob s x) i).trans (hb_tm t s x))
  choose b₂ hb₂_eq hb₂_norm using hb_coord
  obtain ⟨c₂, hc₂_eq, hc₂_norm⟩ :=
    exists_holderSpace_of_global_space_lip_time_holder (E := EuclideanSpace ℝ ι)
      (a := a) (b := t₂) hα₀ hK_g hK_g (f := fun t x ↦ -V_glob t x)
      (fun t x ↦ by
        rw [abs_neg, abs_of_nonneg (hV_bounds t x).1]
        exact (hV_bounds t x).2)
      (fun t x y ↦ by
        rw [show -V_glob t x - -V_glob t y = -(V_glob t x - V_glob t y) by ring, abs_neg]
        exact hV_sp t x y)
      (fun t s x ↦ by
        rw [show -V_glob t x - -V_glob s x = -(V_glob t x - V_glob s x) by ring, abs_neg]
        exact hV_tm t s x)
  let a₂ := halfIdentityHolder (ι := ι) γ a t₂
  have ha₂_par : IsUniformlyParabolic a₂ (1 / 2) (1 / 2) :=
    isUniformlyParabolic_halfIdentityHolder γ a t₂
  let g_bcf : EuclideanSpace ℝ ι →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ w t₂ x) hw_uc.continuous K_bdd
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hw_bdd t₂ (right_mem_Icc.2 hat₂.le) x)
  let g_buc : BoundedContinuousFunction.uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ :=
    ⟨g_bcf, (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).2 hw_uc⟩
  let ηseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hη_pos : ∀ n, 0 < ηseq n := fun n ↦ by positivity
  have hη_lim : Tendsto ηseq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hη_pos⟩
    simpa only [ηseq, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have h_approx_lim : Tendsto (fun n ↦ ‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖)
      atTop (𝓝 0) := by
    have h2 := tendsto_subtype_rng.1 ((tendsto_heatCauchyPotentialBUC g_buc).comp hη_lim)
    simpa only [Function.comp_def, coe_heatCauchyPotentialBUC] using
      tendsto_iff_norm_sub_tendsto_zero.1 h2
  let h_term : ℕ → CkHolderSpace 2 γ (EuclideanSpace ℝ ι) ℝ :=
    fun n ↦ PDE.heatCauchyPotentialBCFC2HolderL (hη_pos n) hγ₁.le g_bcf
  let U_seq : ℕ → ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₂ :=
    fun n ↦ (euclideanTerminalDataCLE hat₂ hγ₀ hγ₁ a₂ b₂ c₂
      (by norm_num : (0 : ℝ) < 1 / 2) ha₂_par.lower_bound).symm (0, h_term n)
  have hU_spec : ∀ n, euclideanBackwardParabolicOperatorL hγ₁.le a₂ b₂ c₂ (U_seq n) = 0 ∧
      (U_seq n).spatialTrace ⟨t₂, right_mem_Icc.2 hat₂.le⟩ = h_term n := fun n ↦
    (euclideanTerminalDataCLE_symm_eq_iff hat₂ hγ₀ hγ₁ a₂ b₂ c₂
      (by norm_num : (0 : ℝ) < 1 / 2) ha₂_par.lower_bound 0 (h_term n) (U_seq n)).mp rfl
  have hU_unif : ∀ n (p : slab (E := EuclideanSpace ℝ ι) a t₂),
      |U_seq n p - w p.1.time p.1.space| ≤ ‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖ := by
    intro n p
    set T := t₂ - a
    let d : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ x ↦
      U_seq n (slabMk x (projIcc a t₂ hat₂.le (t₂ - τ))) - w (t₂ - τ) x
    have hd_cont : ContinuousOn (Function.uncurry d) (Icc 0 T ×ˢ Set.univ) := by
      have hc1 : Continuous (fun q : ℝ × EuclideanSpace ℝ ι ↦
          U_seq n (slabMk q.2 (projIcc a t₂ hat₂.le (t₂ - q.1)))) :=
        (valueL (U_seq n)).continuous.comp (continuous_slabMk.comp (continuous_snd.prodMk
          ((continuous_projIcc (h := hat₂.le)).comp (continuous_const.sub continuous_fst))))
      have hmap : Continuous (fun q : ℝ × EuclideanSpace ℝ ι ↦ (t₂ - q.1, q.2)) :=
        (continuous_const.sub continuous_fst).prodMk continuous_snd
      have hc2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ w (t₂ - q.1) q.2)
          (Icc 0 T ×ˢ Set.univ) :=
        hw_cont.comp hmap.continuousOn fun q hq ↦
          ⟨⟨by linarith [show q.1 ≤ t₂ - a from hq.1.2], by linarith [hq.1.1]⟩, mem_univ q.2⟩
      exact hc1.continuousOn.sub hc2
    have hd_bdd_abs : ∀ τ ∈ Icc 0 T, ∀ x, |d τ x| ≤ ‖valueL (U_seq n)‖ + K_bdd := by
      intro τ hτ x
      have h1 : |U_seq n (slabMk x (projIcc a t₂ hat₂.le (t₂ - τ)))| ≤ ‖valueL (U_seq n)‖ := by
        simpa only [Real.norm_eq_abs, valueL_apply] using
          (valueL (U_seq n)).norm_coe_le_norm (slabMk x (projIcc a t₂ hat₂.le (t₂ - τ)))
      have h2 := hw_bdd (t₂ - τ) ⟨by linarith [show τ ≤ t₂ - a from hτ.2], by linarith [hτ.1]⟩ x
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hd_above : BddAbove (Function.uncurry d '' (Icc 0 T ×ˢ Set.univ)) :=
      ⟨‖valueL (U_seq n)‖ + K_bdd, by
        rintro _ ⟨⟨τ, x⟩, ⟨hτ, _⟩, rfl⟩
        exact (le_abs_self _).trans (hd_bdd_abs τ hτ x)⟩
    have hd_below : BddBelow (Function.uncurry d '' (Icc 0 T ×ˢ Set.univ)) :=
      ⟨-(‖valueL (U_seq n)‖ + K_bdd), by
        rintro _ ⟨⟨τ, x⟩, ⟨hτ, _⟩, rfl⟩
        exact neg_le_of_abs_le (hd_bdd_abs τ hτ x)⟩
    have hd_mp :=
      abs_le_exp_mul_mul_add_mul_of_abs_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le
        (ι := ι) (T := T)
        (a := fun _ _ ↦ Matrix.of fun i j ↦ (1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j)
        (b := fun τ x ↦ b_glob (t₂ - τ) x) (c := fun τ x ↦ -V_glob (t₂ - τ) x)
        (u := d) (Lam := Fintype.card ι) (β := M) (γ := 0)
        (M := ‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖) (F := 0)
        (fun _ _ x ξ ↦ by
          simpa only [a₂, halfIdentityHolder_apply] using
            ha₂_par.nonneg_quadraticForm (slabMk x ⟨a, left_mem_Icc.2 hat₂.le⟩) ξ)
        (fun _ _ x ↦ by
          have htr : (Matrix.of fun i j : ι ↦ (1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j).trace ≤
              (Fintype.card ι : ℝ) := by
            rw [Matrix.trace]
            calc ∑ i : ι, (Matrix.of fun i j ↦ (1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j).diag i
                = ∑ _ : ι, (1 / 2 : ℝ) := by simp [Matrix.one_apply]
              _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by norm_num
              _ = (Fintype.card ι : ℝ) := by simp
          exact htr.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
            (by nlinarith [sq_nonneg ‖x‖])))
        (fun τ _ x ↦ (hb_norm (t₂ - τ) x).trans
          (le_mul_of_one_le_right hM (by linarith [norm_nonneg x])))
        (fun τ _ x ↦ neg_nonpos.2 (hV_bounds (t₂ - τ) x).1)
        le_rfl hd_cont hd_above hd_below
        (fun τ hτ x ↦ by
          have ht_in : t₂ - τ ∈ Ioo a t₂ :=
            ⟨by linarith [show τ < t₂ - a from hτ.2], by linarith [hτ.1]⟩
          obtain ⟨_, _, hw_cd, _⟩ := hw_pde (t₂ - τ) ht_in x
          have hd_eq : d τ = (fun y ↦ U_seq n (slabMk y (projIcc a t₂ hat₂.le (t₂ - τ)))) +
              (-1 : ℝ) • w (t₂ - τ) := funext fun y ↦ by simp [d, sub_eq_add_neg]
          rw [hd_eq]
          exact ((U_seq n).contDiff_spatialSlice _).contDiffAt.add (hw_cd.const_smul (-1 : ℝ)))
        (fun τ hτ x ↦ by
          have ht_in : t₂ - τ ∈ Ioo a t₂ :=
            ⟨by linarith [show τ < t₂ - a from hτ.2], by linarith [hτ.1]⟩
          obtain ⟨w_t, hw_dt, _, _⟩ := hw_pde (t₂ - τ) ht_in x
          have hsub_d : HasDerivAt (fun σ : ℝ ↦ t₂ - σ) (0 - 1) τ :=
            (hasDerivAt_const τ t₂).fun_sub (hasDerivAt_id τ)
          have hdw : HasDerivAt (fun σ ↦ w (t₂ - σ) x) (-w_t) τ := by
            simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using hw_dt.comp τ hsub_d
          exact ((hasDerivAt_timeSlice_const_sub (U_seq n) x hτ).sub hdw).differentiableAt)
        (fun τ hτ x ↦ by
          have ht_in : t₂ - τ ∈ Ioo a t₂ :=
            ⟨by linarith [show τ < t₂ - a from hτ.2], by linarith [hτ.1]⟩
          obtain ⟨w_t, hw_dt, hw_cd, hw_eq⟩ := hw_pde (t₂ - τ) ht_in x
          have hproj : projIcc a t₂ hat₂.le (t₂ - τ) = ⟨t₂ - τ, ⟨ht_in.1.le, ht_in.2.le⟩⟩ :=
            projIcc_of_mem hat₂.le ⟨ht_in.1.le, ht_in.2.le⟩
          let q : slab (E := EuclideanSpace ℝ ι) a t₂ := slabMk x (projIcc a t₂ hat₂.le (t₂ - τ))
          have hdu := hasDerivAt_timeSlice_const_sub (U_seq n) x hτ
          have hsub_d : HasDerivAt (fun σ : ℝ ↦ t₂ - σ) (0 - 1) τ :=
            (hasDerivAt_const τ t₂).fun_sub (hasDerivAt_id τ)
          have hdw : HasDerivAt (fun σ ↦ w (t₂ - σ) x) (-w_t) τ := by
            simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using hw_dt.comp τ hsub_d
          have hderiv_d : deriv (fun σ ↦ d σ x) τ = -timeDerivL (U_seq n) q + w_t := by
            have hd_sub := hdu.sub hdw
            rw [sub_neg_eq_add] at hd_sub
            exact hd_sub.deriv
          have hd_slice : d τ = (fun y ↦ U_seq n (slabMk y (projIcc a t₂ hat₂.le (t₂ - τ)))) +
              (-1 : ℝ) • w (t₂ - τ) := funext fun y ↦ by simp [d, sub_eq_add_neg]
          have hcd_U : ContDiffAt ℝ 2
              (fun y ↦ U_seq n (slabMk y (projIcc a t₂ hat₂.le (t₂ - τ)))) x :=
            ((U_seq n).contDiff_spatialSlice (projIcc a t₂ hat₂.le (t₂ - τ))).contDiffAt
          have hsp_lin := sum_mul_fderiv_fderiv_add_fderiv_add_smul
            (A := Matrix.of fun i j : ι ↦ (1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j)
            hcd_U hw_cd (-1 : ℝ) (b_glob (t₂ - τ) x)
          rw [← hd_slice] at hsp_lin
          simp only [Matrix.of_apply] at hsp_lin
          have hU_op := congrArg (fun f : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₂) ℝ ↦
            f q) (hU_spec n).1
          rw [HolderSpace.zero_apply, euclideanBackwardParabolicOperatorL_apply] at hU_op
          have hU_sp1 : (∑ i, ∑ j, a₂ i j q *
              spatialSecondFDerivL (U_seq n) q (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) =
              ∑ i, ∑ j, ((1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j) *
                fderiv ℝ (fderiv ℝ fun y ↦ U_seq n (slabMk y (projIcc a t₂ hat₂.le (t₂ - τ)))) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            rw [(U_seq n).fderiv_fderiv_eq]
            simp only [a₂, halfIdentityHolder_apply, q]
          have hU_sp2 : (∑ i, b₂ i q * spatialFDerivL (U_seq n) q (EuclideanSpace.single i 1)) =
              fderiv ℝ (fun y ↦ U_seq n (slabMk y (projIcc a t₂ hat₂.le (t₂ - τ)))) x
                (b_glob (t₂ - τ) x) := by
            rw [(U_seq n).fderiv_eq]
            have hb_q : ∀ i, b₂ i q = b_glob (t₂ - τ) x i := fun i ↦ by simp [hb₂_eq, q, hproj]
            simp_rw [hb_q]
            exact sum_single_fderiv_eq _ _
          have hc_q : c₂ q = -V_glob (t₂ - τ) x := by simp [hc₂_eq, q, hproj]
          rw [hU_sp1, hU_sp2, hc_q] at hU_op
          have hw_lap := sum_halfIdentity_fderiv_fderiv_eq_half_laplacian (g := w (t₂ - τ)) (x := x)
          have hzero : deriv (fun σ ↦ d σ x) τ -
              (∑ i, ∑ j, ((1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j) *
                  fderiv ℝ (fderiv ℝ (d τ)) x (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1) +
                fderiv ℝ (d τ) x (b_glob (t₂ - τ) x) + -V_glob (t₂ - τ) x * d τ x) = 0 := by
            rw [hderiv_d, hsp_lin, hw_lap]
            dsimp only [d, q] at hU_op ⊢
            linarith
          simp only [Matrix.of_apply]
          rw [hzero, abs_zero])
        (fun x ↦ by
          dsimp only [d]
          rw [sub_zero, projIcc_of_mem hat₂.le (right_mem_Icc.2 hat₂.le)]
          have hUx : U_seq n (slabMk x ⟨t₂, right_mem_Icc.2 hat₂.le⟩) =
              heatCauchyPotentialBCF (ηseq n) g_bcf x := by
            rw [← spatialTrace_apply, (hU_spec n).2]
            dsimp only [h_term]
            rw [PDE.heatCauchyPotentialBCFC2HolderL_apply, ← heatCauchyPotentialBCF_apply]
          have hgx : g_bcf x = w t₂ x := by
            simp [g_bcf]
          rw [hUx, ← hgx]
          simpa only [Real.norm_eq_abs, _root_.sub_apply] using
            (heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf).norm_coe_le_norm x)
    set τ_p := t₂ - p.1.time
    have hp_in := mem_Icc.1 (mem_slab.1 p.2)
    have hτ_p_mem : τ_p ∈ Icc 0 T := ⟨sub_nonneg.2 hp_in.2, sub_le_sub_left hp_in.1 t₂⟩
    have hbound := hd_mp hτ_p_mem p.1.space
    have hp_eq : slabMk p.1.space (projIcc a t₂ hat₂.le (t₂ - τ_p)) = p := by
      rw [show t₂ - τ_p = p.1.time by ring, projIcc_of_mem hat₂.le (mem_slab.1 p.2)]
      exact Subtype.ext (ParabolicSpaceTime.ext (space_slabMk _ _) (time_slabMk _ _))
    dsimp only [d] at hbound
    rw [hp_eq, show t₂ - τ_p = p.1.time by ring,
      zero_mul, Real.exp_zero, one_mul, mul_zero, add_zero] at hbound
    exact hbound
  have ha_rev : a = a + t₂ - t₂ := by ring
  have hb_rev : t₂ = a + t₂ - a := by ring
  let R := slabTimeReverse (E := EuclideanSpace ℝ ι) (a + t₂) ha_rev hb_rev
  have hR_lip := R.isometry.lipschitzWith
  let aR : ι → ι → HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₂) ℝ :=
    fun i j ↦ HolderSpace.compLipschitzL _ hR_lip (a₂ i j)
  let bR : ι → HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₂) ℝ :=
    fun i ↦ HolderSpace.compLipschitzL _ hR_lip (b₂ i)
  let cR : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₂) ℝ :=
    HolderSpace.compLipschitzL _ hR_lip c₂
  set K_coeff : ℝ := max 1 (max (3 * M + 2 * L_g) (3 * K_g + 2 * K_g))
  have hop_R : ‖HolderSpace.compLipschitzL (α := γ) (Y := ℝ) _ hR_lip‖ ≤ 1 :=
    HolderSpace.norm_compLipschitzL_le_one hR_lip
  have haR_eq : aR = a₂ := by
    funext i j
    ext q
    simp [aR, a₂, halfIdentityHolder_apply]
  have haR_par : IsUniformlyParabolic aR (1 / 2) (1 / 2) := haR_eq ▸ ha₂_par
  have haR_K : ∀ i j, ‖aR i j‖ ≤ K_coeff := fun i j ↦ by
    have h1 := (HolderSpace.compLipschitzL _ hR_lip).le_of_opNorm_le hop_R (a₂ i j)
    linarith [norm_halfIdentityHolder_le γ a t₂ i j,
      le_max_left 1 (max (3 * M + 2 * L_g) (3 * K_g + 2 * K_g))]
  have hbR_K : ∀ i, ‖bR i‖ ≤ K_coeff := fun i ↦ by
    have h1 := (HolderSpace.compLipschitzL _ hR_lip).le_of_opNorm_le hop_R (b₂ i)
    linarith [hb₂_norm i,
      (le_max_left (3 * M + 2 * L_g) (3 * K_g + 2 * K_g)).trans (le_max_right 1 _)]
  have hcR_K : ‖cR‖ ≤ K_coeff := by
    have h1 := (HolderSpace.compLipschitzL _ hR_lip).le_of_opNorm_le hop_R c₂
    linarith [hc₂_norm,
      (le_max_right (3 * M + 2 * L_g) (3 * K_g + 2 * K_g)).trans (le_max_right 1 _)]
  set τ_sm : ℝ := min 1 (t₂ - t₁)
  have hτ_pos : 0 < τ_sm := lt_min one_pos (sub_pos.2 ht₁t₂)
  have hτ_lt_t₂ : a + τ_sm < t₂ := by linarith [min_le_right 1 (t₂ - t₁)]
  obtain ⟨C_sm, hC_sm_pos, hsm_est⟩ :=
    exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL (ι := ι)
      hγ₀ hγ₁ (lam := 1 / 2) (Lam := 1 / 2) (K := K_coeff) (by norm_num)
      (zero_le_one.trans (le_max_left _ _))
  obtain ⟨U_sub, hU_sub⟩ :
      ∃ U_sub : ℕ → ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁,
        ∀ n, U_sub n = restrictL le_rfl ht₁t₂.le hat₁ (U_seq n) :=
    ⟨fun n ↦ restrictL le_rfl ht₁t₂.le hat₁ (U_seq n), fun _ ↦ rfl⟩
  have hU_sub_bound : ∀ n m,
      ‖U_sub n - U_sub m‖ ≤ C_sm * (τ_sm ^ (-((2 + (γ : ℝ)) / (1 - (γ : ℝ)))) *
        (‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖ +
          ‖heatCauchyPotentialBCF (ηseq m) g_bcf - g_bcf‖)) := by
    intro n m
    obtain ⟨V_nm, hV_nm⟩ :
        ∃ V_nm, V_nm = timeReverseLIE (a + t₂) ha_rev hb_rev (U_seq n - U_seq m) := ⟨_, rfl⟩
    have hP_zero : euclideanParabolicOperatorL hγ₁.le aR bR cR V_nm = 0 := by
      rw [hV_nm]
      dsimp only [aR, bR, cR]
      rw [euclideanParabolicOperatorL_timeReverseLIE, map_sub, (hU_spec n).1, (hU_spec m).1,
        sub_self, map_zero, neg_zero]
    have hsm := hsm_est hτ_pos (min_le_left _ _) hτ_lt_t₂ aR bR cR haR_par haR_K hbR_K hcR_K V_nm
    rw [hP_zero, norm_zero, zero_add] at hsm
    have hc_le : a + τ_sm ≤ a + t₂ - t₁ := by linarith [min_le_right 1 (t₂ - t₁)]
    have hc'_eq : a + t₂ - t₁ = (a + t₂) - t₁ := rfl
    have hd'_eq : t₂ = (a + t₂) - a := hb_rev
    let get_hab {c d : ℝ} {hc : c < d}
        (_ : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hc) : c < d := hc
    obtain ⟨u_rev, hu_rev⟩ :
        ∃ u_rev, u_rev = timeReverseLIE (a + t₂) hc'_eq hd'_eq
          (restrictL le_rfl ht₁t₂.le hat₁ (U_seq n - U_seq m)) := ⟨_, rfl⟩
    let hrev_sub := get_hab u_rev
    have hU_sub_norm : ‖U_sub n - U_sub m‖ =
        ‖restrictL le_rfl ht₁t₂.le hat₁ (U_seq n - U_seq m)‖ :=
      congrArg norm (by rw [hU_sub n, hU_sub m, ← map_sub])
    have hiso : ‖restrictL le_rfl ht₁t₂.le hat₁ (U_seq n - U_seq m)‖ = ‖u_rev‖ := by
      rw [← (timeReverseLIE (a + t₂) hc'_eq hd'_eq).norm_map]
      exact congrArg norm hu_rev.symm
    have hrev_eq : u_rev =
        restrictL hc_le le_rfl hrev_sub
          (restrictL (le_add_of_nonneg_right hτ_pos.le) le_rfl hτ_lt_t₂ V_nm) := by
      ext q
      simp only [hu_rev, timeReverseLIE_apply, restrictL_apply, hV_nm]
      congr 1
      apply Subtype.ext
      refine ParabolicSpaceTime.ext ?_ ?_
      · simp
      · simp
    have hrev_norm := congrArg norm hrev_eq
    have hrestr_le := (restrictL hc_le le_rfl hrev_sub).le_of_opNorm_le
      (norm_restrictL_le hc_le le_rfl hrev_sub)
      (restrictL (le_add_of_nonneg_right hτ_pos.le) le_rfl hτ_lt_t₂ V_nm)
    rw [one_mul] at hrestr_le
    have hval_le : ‖valueL V_nm‖ ≤ ‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖ +
        ‖heatCauchyPotentialBCF (ηseq m) g_bcf - g_bcf‖ := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun q ↦ ?_
      rw [valueL_apply, Real.norm_eq_abs, hV_nm, timeReverseLIE_apply,
        ParabolicC2HolderSpace.sub_apply]
      calc |U_seq n (R q) - U_seq m (R q)|
          ≤ |U_seq n (R q) - w (R q).1.time (R q).1.space| +
            |w (R q).1.time (R q).1.space - U_seq m (R q)| := abs_sub_le _ _ _
        _ ≤ _ := by
            rw [abs_sub_comm (w _ _)]
            exact add_le_add (hU_unif n (R q)) (hU_unif m (R q))
    have hmul_val : C_sm * (τ_sm ^ (-((2 + (γ : ℝ)) / (1 - (γ : ℝ)))) * ‖valueL V_nm‖) ≤
        C_sm * (τ_sm ^ (-((2 + (γ : ℝ)) / (1 - (γ : ℝ)))) *
          (‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖ +
            ‖heatCauchyPotentialBCF (ηseq m) g_bcf - g_bcf‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hval_le (by positivity)) hC_sm_pos.le
    linarith
  have hcauchy : CauchySeq U_sub := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set K_f := C_sm * τ_sm ^ (-((2 + (γ : ℝ)) / (1 - (γ : ℝ)))) with hKf_def
    have hKf_pos : 0 < K_f := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (h_approx_lim.eventually (Metric.ball_mem_nhds 0 (div_pos hε (mul_pos zero_lt_two hKf_pos))))
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn' : ‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖ < ε / (2 * K_f) := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_norm] using hN n hn
    have hm' : ‖heatCauchyPotentialBCF (ηseq m) g_bcf - g_bcf‖ < ε / (2 * K_f) := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_norm] using hN m hm
    have hb_nm := hU_sub_bound n m
    have hstep1 : C_sm * (τ_sm ^ (-((2 + (γ : ℝ)) / (1 - (γ : ℝ)))) *
        (‖heatCauchyPotentialBCF (ηseq n) g_bcf - g_bcf‖ +
          ‖heatCauchyPotentialBCF (ηseq m) g_bcf - g_bcf‖)) <
        K_f * (ε / (2 * K_f) + ε / (2 * K_f)) := by
      rw [← mul_assoc, ← hKf_def]
      exact mul_lt_mul_of_pos_left (add_lt_add hn' hm') hKf_pos
    have hstep2 : K_f * (ε / (2 * K_f) + ε / (2 * K_f)) = ε := by
      rw [show ε / (2 * K_f) + ε / (2 * K_f) = 2 * (ε / (2 * K_f)) by ring,
        div_mul_eq_div_div, ← mul_assoc, mul_comm K_f 2, mul_assoc, mul_div_cancel₀ _ hKf_pos.ne']
      ring
    rw [dist_eq_norm]
    linarith
  obtain ⟨U, hU_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hinc : LipschitzWith 1
      (inclusion (slab_subset_slab (E := EuclideanSpace ℝ ι) (le_refl a) ht₁t₂.le)) :=
    LipschitzWith.inclusion _
  let b_sub : ι → HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ :=
    fun i ↦ HolderSpace.compLipschitzL _ hinc (b₂ i)
  let c_sub : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ :=
    HolderSpace.compLipschitzL _ hinc c₂
  refine ⟨U, b_sub, c_sub, fun p ↦ ?_, fun p i ↦ ?_, fun p ↦ ?_, ?_⟩
  · have hpt_lim1 : Tendsto (fun n ↦ U_sub n p) atTop (𝓝 (U p)) := by
      have hv := (valueL (α := γ) (E := EuclideanSpace ℝ ι) (F := ℝ) (hab := hat₁)).continuous
        |>.tendsto U |>.comp hU_tendsto
      simpa only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply, valueL_apply] using
        (BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto (valueL U) |>.comp hv
    have hpt_lim2 : Tendsto (fun n ↦ U_sub n p) atTop (𝓝 (w p.1.time p.1.space)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h_approx_lim.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
      simp only [Real.dist_eq, sub_zero, abs_norm] at hn
      rw [Real.dist_eq, hU_sub n, restrictL_apply]
      exact (hU_unif n (inclusion (slab_subset_slab (le_refl a) ht₁t₂.le) p)).trans_lt hn
    exact tendsto_nhds_unique hpt_lim1 hpt_lim2
  · simp [b_sub, hb₂_eq]
  · simp [c_sub, hc₂_eq]
  · have hop_seq : ∀ n, euclideanBackwardParabolicOperatorL hγ₁.le (halfIdentityHolder γ a t₁)
        b_sub c_sub (U_sub n) = 0 := fun n ↦ by
      ext p
      have h0 := congrArg (fun f : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₂) ℝ ↦
        f (inclusion (slab_subset_slab (le_refl a) ht₁t₂.le) p)) (hU_spec n).1
      rw [hU_sub n]
      simpa only [b_sub, c_sub, a₂, euclideanBackwardParabolicOperatorL_apply,
        timeDerivL_restrictL, spatialSecondFDerivL_restrictL, spatialFDerivL_restrictL,
        restrictL_apply, halfIdentityHolder_apply, HolderSpace.compLipschitzL_apply,
        HolderSpace.zero_apply] using h0
    have hop_lim := (euclideanBackwardParabolicOperatorL hγ₁.le
      (halfIdentityHolder γ a t₁) b_sub c_sub).continuous.tendsto U |>.comp hU_tendsto
    have hop_const : Tendsto (fun n ↦ euclideanBackwardParabolicOperatorL hγ₁.le
        (halfIdentityHolder γ a t₁) b_sub c_sub (U_sub n)) atTop (𝓝 0) := by
      simp_rw [hop_seq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hop_lim hop_const

end SubSlabRegularity

/-! ### 2. Unbounded-Domain Hölder Exponent Halving Operators -/

section ExponentHalving

section HolderDowngrade

variable {β : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma nnHolderNorm_half_le_interpolate (hβ : 0 < β) (f : HolderSpace β X Y) :
    (nnHolderNorm (β / 2) (f : X → Y) : ℝ) ≤
      ((nnHolderNorm β (f : X → Y) : ℝ) ^ (1 / 2 : ℝ)) *
        ((2 * ‖f.toBoundedContinuousFunction‖) ^ (1 / 2 : ℝ)) := by
  have h := HolderSpace.nnHolderNorm_le_interpolate (NNReal.half_le_self β) hβ.ne' f
  have hdiv : ((β / 2) / β : ℝ≥0) = (1 / 2 : ℝ≥0) := by rw [div_right_comm, div_self hβ.ne']
  have hsub : (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = (1 / 2 : ℝ≥0) := by
    ext
    rw [NNReal.coe_sub (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
    norm_num
  rw [hdiv, hsub] at h
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    coe_nnNorm] using NNReal.coe_le_coe.2 h

private lemma norm_half_holder_le_two_mul (hβ : 0 < β) (f : HolderSpace β X Y) :
    ‖f.toBoundedContinuousFunction‖ + (nnHolderNorm (β / 2) (f : X → Y) : ℝ) ≤ 2 * ‖f‖ := by
  set A : ℝ := (nnHolderNorm β (f : X → Y) : ℝ)
  set B : ℝ := 2 * ‖f.toBoundedContinuousFunction‖
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hB : 0 ≤ B := by positivity
  have hinterp := nnHolderNorm_half_le_interpolate hβ f
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hinterp
  have hamgm : √A * √B ≤ (A + B) / 2 := by
    nlinarith [sq_nonneg (√A - √B), Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hf_norm : ‖f‖ = ‖f.toBoundedContinuousFunction‖ + A := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
  dsimp only [B] at hamgm
  linarith [norm_nonneg f.toBoundedContinuousFunction]

/-- Continuous linear inclusion `HolderSpace β X Y →L[ℝ] HolderSpace (β / 2) X Y` (`0 < β`) on an
arbitrary (possibly unbounded) metric space `X`, bounded in operator norm by `2` via multiplicative
interpolation against the supremum norm. -/
def downgradeHolderHalfL (hβ : 0 < β) : HolderSpace β X Y →L[ℝ] HolderSpace (β / 2) X Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction (by
          have h₀ : HolderWith (2 * ‖f.toBoundedContinuousFunction‖₊) 0 (f : X → Y) :=
            holderWith_zero_of_nnnorm_le fun x ↦ by
              simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
                f.toBoundedContinuousFunction.nnNorm_coe_le_nnNorm x
          have hθ : (β / 2) / β + (1 - (β / 2) / β) = 1 :=
            add_tsub_cancel_of_le (div_le_one_of_le₀ (NNReal.half_le_self β) β.coe_nonneg)
          have hexp : β * ((β / 2) / β) + 0 * (1 - (β / 2) / β) = β / 2 := by
            rw [zero_mul, add_zero, mul_div_cancel₀ _ hβ.ne']
          have h := f.holderWith.interpolate h₀ hθ
          rw [hexp] at h
          simpa only [HolderSpace.coe_toBoundedContinuousFunction] using h.memHolder)
      map_add' := fun f g ↦ HolderSpace.ext fun x ↦ by simp
      map_smul' := fun c f ↦ HolderSpace.ext fun x ↦ by simp }
    2 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
        HolderSpace.coe_toBoundedContinuousFunction]
      exact norm_half_holder_le_two_mul hβ f

/-- Pointwise evaluation of `downgradeHolderHalfL`. -/
@[simp]
theorem downgradeHolderHalfL_apply (hβ : 0 < β) (f : HolderSpace β X Y) (x : X) :
    downgradeHolderHalfL hβ f x = f x := by
  unfold downgradeHolderHalfL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    HolderSpace.ofBoundedContinuousFunction_apply, HolderSpace.toBoundedContinuousFunction_apply]

/-- Underlying bounded continuous function of `downgradeHolderHalfL`. -/
@[simp]
theorem toBoundedContinuousFunction_downgradeHolderHalfL (hβ : 0 < β) (f : HolderSpace β X Y) :
    (downgradeHolderHalfL hβ f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  unfold downgradeHolderHalfL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]

/-- Operator-norm bound `‖downgradeHolderHalfL hβ‖ ≤ 2`. -/
theorem norm_downgradeHolderHalfL_le (hβ : 0 < β) :
    ‖downgradeHolderHalfL (X := X) (Y := Y) hβ‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

end HolderDowngrade

section ParabolicDowngrade

variable {β : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}

/-- Continuous linear exponent-halving inclusion
`ParabolicC2HolderSpace β E F hab →L[ℝ] ParabolicC2HolderSpace (β / 2) E F hab` (`0 < β`) on an
arbitrary closed slab `E × [a, b]`, of operator norm at most `2`. -/
def downgradeParabolicC2HalfL (hβ : 0 < β) :
    ParabolicC2HolderSpace β E F hab →L[ℝ] ParabolicC2HolderSpace (β / 2) E F hab :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ParabolicC2HolderSpace.mk (valueL u) (spatialFDerivL u)
          (downgradeHolderHalfL hβ (spatialSecondFDerivL u))
          (downgradeHolderHalfL hβ (timeDerivL u))
          u.hasSpatialFDerivAt
          (fun t x ↦ by
            simpa only [downgradeHolderHalfL_apply] using u.hasSpatialSecondFDerivAt t x)
          (fun x t ↦ by
            simpa only [downgradeHolderHalfL_apply] using u.hasTimeDerivWithinAt x t)
      map_add' := fun u v ↦ by
        ext p
        simp only [ParabolicC2HolderSpace.mk_apply, ParabolicC2HolderSpace.add_apply,
          valueL_apply]
      map_smul' := fun c u ↦ by
        ext p
        simp only [ParabolicC2HolderSpace.mk_apply, ParabolicC2HolderSpace.smul_apply,
          valueL_apply, RingHom.id_apply] }
    2 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq u,
        valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk, timeDerivL_mk]
      have h1 := (downgradeHolderHalfL hβ).le_of_opNorm_le
        (norm_downgradeHolderHalfL_le hβ) (spatialSecondFDerivL u)
      have h2 := (downgradeHolderHalfL hβ).le_of_opNorm_le
        (norm_downgradeHolderHalfL_le hβ) (timeDerivL u)
      linarith [norm_nonneg (valueL u), norm_nonneg (spatialFDerivL u)]

/-- Pointwise evaluation of `downgradeParabolicC2HalfL`. -/
theorem downgradeParabolicC2HalfL_apply (hβ : 0 < β)
    (u : ParabolicC2HolderSpace β E F hab) (p : slab (E := E) a b) :
    downgradeParabolicC2HalfL hβ u p = u p := by
  unfold downgradeParabolicC2HalfL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ParabolicC2HolderSpace.mk_apply, valueL_apply]

/-- Value projection of `downgradeParabolicC2HalfL`. -/
@[simp]
theorem valueL_downgradeParabolicC2HalfL (hβ : 0 < β) (u : ParabolicC2HolderSpace β E F hab) :
    valueL (downgradeParabolicC2HalfL hβ u) = valueL u := by
  unfold downgradeParabolicC2HalfL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, valueL_mk]

/-- Spatial gradient projection of `downgradeParabolicC2HalfL`. -/
@[simp]
theorem spatialFDerivL_downgradeParabolicC2HalfL (hβ : 0 < β)
    (u : ParabolicC2HolderSpace β E F hab) :
    spatialFDerivL (downgradeParabolicC2HalfL hβ u) = spatialFDerivL u := by
  unfold downgradeParabolicC2HalfL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, spatialFDerivL_mk]

/-- Spatial Hessian projection of `downgradeParabolicC2HalfL`. -/
@[simp]
theorem spatialSecondFDerivL_downgradeParabolicC2HalfL (hβ : 0 < β)
    (u : ParabolicC2HolderSpace β E F hab) :
    spatialSecondFDerivL (downgradeParabolicC2HalfL hβ u) =
      downgradeHolderHalfL hβ (spatialSecondFDerivL u) := by
  unfold downgradeParabolicC2HalfL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    spatialSecondFDerivL_mk]

/-- Time-derivative projection of `downgradeParabolicC2HalfL`. -/
@[simp]
theorem timeDerivL_downgradeParabolicC2HalfL (hβ : 0 < β)
    (u : ParabolicC2HolderSpace β E F hab) :
    timeDerivL (downgradeParabolicC2HalfL hβ u) = downgradeHolderHalfL hβ (timeDerivL u) := by
  unfold downgradeParabolicC2HalfL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, timeDerivL_mk]

/-- Operator-norm bound `‖downgradeParabolicC2HalfL hβ‖ ≤ 2`. -/
theorem norm_downgradeParabolicC2HalfL_le (hβ : 0 < β) :
    ‖downgradeParabolicC2HalfL (E := E) (F := F) (hab := hab) hβ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u ↦ ?_
  rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq u,
    valueL_downgradeParabolicC2HalfL, spatialFDerivL_downgradeParabolicC2HalfL,
    spatialSecondFDerivL_downgradeParabolicC2HalfL, timeDerivL_downgradeParabolicC2HalfL]
  have h1 := (downgradeHolderHalfL hβ).le_of_opNorm_le
    (norm_downgradeHolderHalfL_le hβ) (spatialSecondFDerivL u)
  have h2 := (downgradeHolderHalfL hβ).le_of_opNorm_le
    (norm_downgradeHolderHalfL_le hβ) (timeDerivL u)
  linarith [norm_nonneg (valueL u), norm_nonneg (spatialFDerivL u)]

end ParabolicDowngrade

end ExponentHalving

/-! ### 3. Step C: Compact-Support Pointwise-to-`ParabolicC2HolderSpace` Cauchy Convergence -/

section CompactSupportCauchy

private lemma tendsto_norm_downgradeParabolicC2HalfL_of_tendsto_valueL
    {β : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
    (hβ : 0 < β) {ι_f : Type*} {l : Filter ι_f}
    {d : ι_f → ParabolicC2HolderSpace β E F hab} {M : ℝ} (hM : 0 ≤ M)
    (hd_bdd : ∀ k, ‖d k‖ ≤ M) (hd_val : Tendsto (fun k ↦ ‖valueL (d k)‖) l (𝓝 0)) :
    Tendsto (fun k ↦ ‖downgradeParabolicC2HalfL hβ (d k)‖) l (𝓝 0) := by
  have hβ_pos : (0 : ℝ) < β := by exact_mod_cast hβ
  set M₁ : ℝ := M + 1
  have hM₁_pos : 0 < M₁ := by linarith
  have hd_semi_xx : ∀ k, (nnHolderNorm β
      ((spatialSecondFDerivL (d k)).toBoundedContinuousFunction : _ → _) : ℝ) ≤ M₁ := fun k ↦ by
    linarith [(spatialSecondFDerivL (d k)).nnHolderNorm_le,
      (norm_spatialSecondFDerivL_le (d k)).trans (hd_bdd k)]
  have hd_semi_t : ∀ k, (nnHolderNorm β
      ((timeDerivL (d k)).toBoundedContinuousFunction : _ → _) : ℝ) ≤ M₁ := fun k ↦ by
    linarith [(timeDerivL (d k)).nnHolderNorm_le, (norm_timeDerivL_le (d k)).trans (hd_bdd k)]
  have h_xx_sup : Tendsto
      (fun k ↦ ‖(spatialSecondFDerivL (d k)).toBoundedContinuousFunction‖) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set r : ℝ := (η / (4 * M₁)) ^ ((β : ℝ)⁻¹)
    have hr_pos : 0 < r := by positivity
    have hr_pow : 2 * M₁ * r ^ (β : ℝ) = η / 2 := by
      dsimp only [r]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one,
        div_mul_eq_div_div, mul_assoc, mul_div_cancel₀ _ hM₁_pos.ne']
      ring
    have hev := hd_val.eventually (Metric.ball_mem_nhds 0
      (div_pos (mul_pos (half_pos hη) (sq_pos_of_pos hr_pos)) (by norm_num : (0 : ℝ) < 32)))
    filter_upwards [hev] with k hk
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hinterp := norm_toBoundedContinuousFunction_spatialSecondFDerivL_le (d k) hr_pos
    have hterm1 : 32 * ‖valueL (d k)‖ / r ^ 2 < η / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hr_pos)]
      have hk' := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mp hk
      linarith
    have hterm2 : 2 * (nnHolderNorm β
        ((spatialSecondFDerivL (d k)).toBoundedContinuousFunction : _ → _) : ℝ) * r ^ (β : ℝ) ≤
        η / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith [hd_semi_xx k]) (by positivity)).trans_eq hr_pow
    linarith
  have h_x_sup : Tendsto (fun k ↦ ‖spatialFDerivL (d k)‖) l (𝓝 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ norm_spatialFDerivL_le (d k) one_pos) ?_
    simpa using ((hd_val.const_mul 2).div_const 1).add (h_xx_sup.mul_const 1)
  have h_t_sup : Tendsto (fun k ↦ ‖(timeDerivL (d k)).toBoundedContinuousFunction‖) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set r : ℝ := min (√((b - a) / 2)) ((η / (2 * M₁)) ^ ((β : ℝ)⁻¹))
    have hab_pos : 0 < b - a := sub_pos.2 hab
    have hr_pos : 0 < r := lt_min (Real.sqrt_pos.2 (half_pos hab_pos)) (by positivity)
    have hr_ab : 2 * r ^ 2 ≤ b - a := by
      have hsq : r ^ 2 ≤ (b - a) / 2 :=
        (pow_le_pow_left₀ hr_pos.le (min_le_left _ _) 2).trans_eq
          (Real.sq_sqrt (half_pos hab_pos).le)
      linarith
    have hr_pow : M₁ * r ^ (β : ℝ) ≤ η / 2 := by
      have hp := Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hβ_pos.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one] at hp
      exact (mul_le_mul_of_nonneg_left hp hM₁_pos.le).trans_eq
        (by rw [div_mul_eq_div_div, mul_div_cancel₀ _ hM₁_pos.ne'])
    have hev := hd_val.eventually (Metric.ball_mem_nhds 0
      (div_pos (mul_pos (half_pos hη) (sq_pos_of_pos hr_pos)) zero_lt_two))
    filter_upwards [hev] with k hk
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hinterp := norm_toBoundedContinuousFunction_timeDerivL_le (d k) hr_pos hr_ab
    have hterm1 : 2 * ‖valueL (d k)‖ / r ^ 2 < η / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hr_pos)]
      have hk' := (lt_div_iff₀ zero_lt_two).mp hk
      linarith
    have hterm2 : (nnHolderNorm β
        ((timeDerivL (d k)).toBoundedContinuousFunction : _ → _) : ℝ) * r ^ (β : ℝ) ≤ η / 2 :=
      (mul_le_mul_of_nonneg_right (hd_semi_t k) (by positivity)).trans hr_pow
    linarith
  have hcont_sq : ContinuousAt (fun s : ℝ ↦ M₁ ^ (1 / 2 : ℝ) * (2 * s) ^ (1 / 2 : ℝ)) 0 :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp
      (continuousAt_const.mul continuousAt_id))
  have h0_sq : M₁ ^ (1 / 2 : ℝ) * (2 * (0 : ℝ)) ^ (1 / 2 : ℝ) = 0 := by norm_num
  have h_xx_semi : Tendsto (fun k ↦ (nnHolderNorm (β / 2)
      ((downgradeHolderHalfL hβ (spatialSecondFDerivL (d k))).toBoundedContinuousFunction :
        _ → _) : ℝ)) l (𝓝 0) := by
    refine squeeze_zero
      (g := fun k ↦ M₁ ^ (1 / 2 : ℝ) *
        (2 * ‖(spatialSecondFDerivL (d k)).toBoundedContinuousFunction‖) ^ (1 / 2 : ℝ))
      (fun _ ↦ NNReal.coe_nonneg _) (fun k ↦ ?_)
      (by simpa only [h0_sq, Function.comp_def] using hcont_sq.tendsto.comp h_xx_sup)
    rw [toBoundedContinuousFunction_downgradeHolderHalfL,
      HolderSpace.coe_toBoundedContinuousFunction]
    refine (nnHolderNorm_half_le_interpolate hβ (spatialSecondFDerivL (d k))).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by positivity))
        (by positivity))
    simpa only [HolderSpace.coe_toBoundedContinuousFunction] using hd_semi_xx k
  have h_t_semi : Tendsto (fun k ↦ (nnHolderNorm (β / 2)
      ((downgradeHolderHalfL hβ (timeDerivL (d k))).toBoundedContinuousFunction :
        _ → _) : ℝ)) l (𝓝 0) := by
    refine squeeze_zero
      (g := fun k ↦ M₁ ^ (1 / 2 : ℝ) *
        (2 * ‖(timeDerivL (d k)).toBoundedContinuousFunction‖) ^ (1 / 2 : ℝ))
      (fun _ ↦ NNReal.coe_nonneg _) (fun k ↦ ?_)
      (by simpa only [h0_sq, Function.comp_def] using hcont_sq.tendsto.comp h_t_sup)
    rw [toBoundedContinuousFunction_downgradeHolderHalfL,
      HolderSpace.coe_toBoundedContinuousFunction]
    refine (nnHolderNorm_half_le_interpolate hβ (timeDerivL (d k))).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by positivity))
        (by positivity))
    simpa only [HolderSpace.coe_toBoundedContinuousFunction] using hd_semi_t k
  have hsum := ((hd_val.add h_x_sup).add (h_xx_sup.add h_xx_semi)).add (h_t_sup.add h_t_semi)
  simp only [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [ParabolicC2HolderSpace.norm_def (downgradeParabolicC2HalfL hβ (d k)),
    valueL_downgradeParabolicC2HalfL, spatialFDerivL_downgradeParabolicC2HalfL,
    spatialSecondFDerivL_downgradeParabolicC2HalfL, timeDerivL_downgradeParabolicC2HalfL,
    toBoundedContinuousFunction_downgradeHolderHalfL,
    toBoundedContinuousFunction_downgradeHolderHalfL]

private lemma cauchySeq_valueL_of_pointwise_compactSupport
    {ι : Type*} [Fintype ι] {β : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {a t₁ B R : ℝ} {hat₁ : a < t₁} (hB : 0 ≤ B)
    {x₀ : EuclideanSpace ℝ ι}
    {W : ℕ → ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ hat₁}
    {w : slab (E := EuclideanSpace ℝ ι) a t₁ → ℝ}
    (hW_bdd : ∀ n, ‖W n‖ ≤ B)
    (hW_supp : ∀ n (p : slab (E := EuclideanSpace ℝ ι) a t₁),
      p.1.space ∉ Metric.closedBall x₀ R → W n p = 0)
    (hW_pt : ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
      Tendsto (fun n ↦ W n p) atTop (𝓝 (w p))) :
    CauchySeq (fun n ↦ valueL (W n)) := by
  have hβ_pos : (0 : ℝ) < β := by exact_mod_cast hβ₀
  set L_H : ℝ := 24 * B + 1
  have hLH_pos : 0 < L_H := by positivity
  have hW_holder : ∀ n (p q : slab (E := EuclideanSpace ℝ ι) a t₁),
      |W n p - W n q| ≤ L_H * dist p q ^ (β : ℝ) := fun n p q ↦ by
    have hvh := W n |> norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hβ₁
    have hnorm_vh : ‖valueHolderL hβ₁ (W n)‖ ≤ L_H := by
      linarith [hW_bdd n, norm_nonneg (spatialFDerivHolderL hβ₁ (W n))]
    have hd := Real.dist_eq (valueHolderL hβ₁ (W n) p) (valueHolderL hβ₁ (W n) q) ▸
      (valueHolderL hβ₁ (W n)).holderWith_nnnorm.dist_le p q
    rw [valueHolderL_apply, valueHolderL_apply] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hnorm_vh (by positivity))
  let K_set : Set (slab (E := EuclideanSpace ℝ ι) a t₁) :=
    (fun xt : EuclideanSpace ℝ ι × ℝ ↦ slabMk xt.1 (projIcc a t₁ hat₁.le xt.2)) ''
      (Metric.closedBall x₀ R ×ˢ Icc a t₁)
  have hK_map_cont : Continuous (fun xt : EuclideanSpace ℝ ι × ℝ ↦
      slabMk xt.1 (projIcc a t₁ hat₁.le xt.2)) :=
    continuous_slabMk.comp (continuous_fst.prodMk
      ((continuous_projIcc (h := hat₁.le)).comp continuous_snd))
  have hK_comp : IsCompact K_set :=
    ((isCompact_closedBall x₀ R).prod isCompact_Icc).image hK_map_cont
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set δ : ℝ := (ε / (4 * L_H)) ^ ((β : ℝ)⁻¹)
  have hδ_pos : 0 < δ := by positivity
  have hδ_osc : L_H * δ ^ (β : ℝ) = ε / 4 := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one,
      div_mul_eq_div_div, mul_div_cancel₀ _ hLH_pos.ne']
  obtain ⟨F_pts, hF_cover⟩ := hK_comp.elim_finite_subcover
    (fun q : slab (E := EuclideanSpace ℝ ι) a t₁ ↦ Metric.ball q δ)
    (fun _ ↦ isOpen_ball)
    (fun q _ ↦ mem_iUnion.2 ⟨q, Metric.mem_ball_self hδ_pos⟩)
  have hF_cauchy : ∀ q ∈ F_pts, ∃ Nq : ℕ, ∀ n ≥ Nq, ∀ m ≥ Nq, |W n q - W m q| ≤ ε / 4 := by
    intro q _
    have hcq := (hW_pt q).cauchySeq
    rw [Metric.cauchySeq_iff] at hcq
    obtain ⟨Nq, hNq⟩ := hcq (ε / 4) (by positivity)
    exact ⟨Nq, fun n hn m hm ↦ (Real.dist_eq _ _ ▸ hNq n hn m hm).le⟩
  choose N_fn hN_fn using hF_cauchy
  let N_max : ℕ := F_pts.attach.sup fun q ↦ N_fn q.1 q.2
  refine ⟨N_max, fun n hn m hm ↦ ?_⟩
  rw [dist_eq_norm]
  have hsup : ‖valueL (W n) - valueL (W m)‖ ≤ 3 * (ε / 4) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [_root_.sub_apply, valueL_apply, valueL_apply, Real.norm_eq_abs]
    by_cases hp_in : p.1.space ∈ Metric.closedBall x₀ R
    · have hp_K : p ∈ K_set := by
        refine ⟨(p.1.space, p.1.time),
          ⟨hp_in, mem_slab.1 p.2⟩, ?_⟩
        dsimp only
        rw [projIcc_of_mem hat₁.le (mem_slab.1 p.2)]
        exact Subtype.ext (ParabolicSpaceTime.ext (space_slabMk _ _) (time_slabMk _ _))
      obtain ⟨q, hq_mem, hpq⟩ := mem_iUnion₂.1 (hF_cover hp_K)
      have hNq_le : N_fn q hq_mem ≤ N_max :=
        Finset.le_sup (f := fun z : {x // x ∈ F_pts} ↦ N_fn z.1 z.2)
          (Finset.mem_attach F_pts ⟨q, hq_mem⟩)
      have hmid := hN_fn q hq_mem n (hNq_le.trans hn) m (hNq_le.trans hm)
      have hpq_le : dist p q ≤ δ := (Metric.mem_ball.1 hpq).le
      have hosc_n : |W n p - W n q| ≤ ε / 4 :=
        (hW_holder n p q).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hpq_le hβ_pos.le)
            hLH_pos.le).trans_eq hδ_osc)
      have hosc_m : |W m q - W m p| ≤ ε / 4 := by
        rw [abs_sub_comm]
        exact (hW_holder m p q).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hpq_le hβ_pos.le)
            hLH_pos.le).trans_eq hδ_osc)
      calc |W n p - W m p|
          ≤ |W n p - W n q| + |W n q - W m q| + |W m q - W m p| := by
            linarith [abs_sub_le (W n p) (W n q) (W m p), abs_sub_le (W n q) (W m q) (W m p)]
        _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add hosc_n hmid) hosc_m
        _ = 3 * (ε / 4) := by ring
    · rw [hW_supp n p hp_in, hW_supp m p hp_in, sub_self, abs_zero]
      positivity
  linarith

/-- **Subsequence-free `ParabolicC2HolderSpace` compactness under pointwise convergence.**
If `W : ℕ → ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ hat₁` (`0 < β ≤ 1`) satisfies
`‖W n‖ ≤ B`, vanishes outside `closedBall x₀ R` in space, and converges pointwise to `w` everywhere
on `slab a t₁`, then `downgradeParabolicC2HalfL hβ₀ (W n)` converges in the Banach norm of
`ParabolicC2HolderSpace (β / 2) (EuclideanSpace ℝ ι) ℝ hat₁` to a limit `W_lim` satisfying
`‖W_lim‖ ≤ 2 * B` and `W_lim p = w p` for all `p`. -/
theorem exists_parabolicC2Holder_half_of_pointwise_limit
    {ι : Type*} [Fintype ι] {β : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {a t₁ B R : ℝ} {hat₁ : a < t₁} (hB : 0 ≤ B)
    {x₀ : EuclideanSpace ℝ ι}
    {W : ℕ → ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ hat₁}
    {w : slab (E := EuclideanSpace ℝ ι) a t₁ → ℝ}
    (hW_bdd : ∀ n, ‖W n‖ ≤ B)
    (hW_supp : ∀ n (p : slab (E := EuclideanSpace ℝ ι) a t₁),
      p.1.space ∉ Metric.closedBall x₀ R → W n p = 0)
    (hW_pt : ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
      Tendsto (fun n ↦ W n p) atTop (𝓝 (w p))) :
    ∃ W_lim : ParabolicC2HolderSpace (β / 2) (EuclideanSpace ℝ ι) ℝ hat₁,
      Tendsto (fun n ↦ downgradeParabolicC2HalfL hβ₀ (W n)) atTop (𝓝 W_lim) ∧
      ‖W_lim‖ ≤ 2 * B ∧
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
        p.1.space ∉ Metric.closedBall x₀ R → W_lim p = 0) ∧
      ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁, W_lim p = w p := by
  have hc_val : CauchySeq (fun n ↦ valueL (W n)) :=
    cauchySeq_valueL_of_pointwise_compactSupport hβ₀ hβ₁ hB hW_bdd hW_supp hW_pt
  obtain ⟨d_nm, hd_nm⟩ :
      ∃ d_nm : ℕ × ℕ → ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ hat₁,
        ∀ nm, d_nm nm = W nm.1 - W nm.2 :=
    ⟨fun nm ↦ W nm.1 - W nm.2, fun _ ↦ rfl⟩
  have hval_tendsto : Tendsto (fun nm : ℕ × ℕ ↦ ‖valueL (d_nm nm)‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    rw [Metric.cauchySeq_iff] at hc_val
    obtain ⟨N, hN⟩ := hc_val η hη
    refine Filter.mem_prod_iff.2 ⟨Ici N, Filter.mem_atTop N, Ici N, Filter.mem_atTop N, ?_⟩
    rintro ⟨n, m⟩ ⟨hn, hm⟩
    change dist ‖valueL (d_nm (n, m))‖ 0 < η
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hd_nm (n, m), map_sub,
      ← dist_eq_norm]
    exact hN n hn m hm
  have hdown_tendsto := tendsto_norm_downgradeParabolicC2HalfL_of_tendsto_valueL hβ₀
    (l := atTop ×ˢ atTop) (d := d_nm) (M := 2 * B) (by positivity)
    (fun nm ↦ by
      have hdn := congrArg norm (hd_nm nm)
      have hsub := norm_sub_le (W nm.1) (W nm.2)
      linarith [hW_bdd nm.1, hW_bdd nm.2])
    hval_tendsto
  have hc_down : CauchySeq (fun n ↦ downgradeParabolicC2HalfL hβ₀ (W n)) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hev := hdown_tendsto.eventually (Metric.ball_mem_nhds 0 hη)
    obtain ⟨S₁, hS₁, S₂, hS₂, hS_ball⟩ := Filter.mem_prod_iff.1 hev
    obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.1 hS₁
    obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.1 hS₂
    refine ⟨max N₁ N₂, fun n hn m hm ↦ ?_⟩
    have hball : dist ‖downgradeParabolicC2HalfL hβ₀ (d_nm (n, m))‖ 0 < η :=
      hS_ball ⟨hN₁ n ((le_max_left _ _).trans hn), hN₂ m ((le_max_right _ _).trans hm)⟩
    have heq_nm : ‖downgradeParabolicC2HalfL hβ₀ (d_nm (n, m))‖ =
        dist (downgradeParabolicC2HalfL hβ₀ (W n)) (downgradeParabolicC2HalfL hβ₀ (W m)) := by
      rw [dist_eq_norm]
      exact congrArg norm (by rw [hd_nm (n, m), map_sub])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), heq_nm] at hball
    exact hball
  obtain ⟨W_lim, hW_lim⟩ := cauchySeq_tendsto_of_complete hc_down
  have hW_eq : ∀ p, W_lim p = w p := fun p ↦ by
    have h1 : Tendsto (fun n ↦ downgradeParabolicC2HalfL hβ₀ (W n) p) atTop (𝓝 (W_lim p)) := by
      have hv := (valueL (α := β / 2) (E := EuclideanSpace ℝ ι) (F := ℝ) (hab := hat₁)).continuous
        |>.tendsto W_lim |>.comp hW_lim
      exact (BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto (valueL W_lim) |>.comp hv
    simp only [downgradeParabolicC2HalfL_apply] at h1
    exact tendsto_nhds_unique h1 (hW_pt p)
  have hW_norm : ‖W_lim‖ ≤ 2 * B := by
    refine le_of_tendsto (continuous_norm.tendsto W_lim |>.comp hW_lim)
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    have h1 := (downgradeParabolicC2HalfL hβ₀).le_of_opNorm_le
      (norm_downgradeParabolicC2HalfL_le hβ₀) (W n)
    linarith [hW_bdd n]
  have hW_lim_supp : ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
      p.1.space ∉ Metric.closedBall x₀ R → W_lim p = 0 := fun p hp ↦ by
    have h0 : Tendsto (fun n ↦ W n p) atTop (𝓝 0) := by
      simp_rw [hW_supp _ p hp]
      exact tendsto_const_nhds
    rw [hW_eq p]
    exact tendsto_nhds_unique (hW_pt p) h0
  exact ⟨W_lim, hW_lim, hW_norm, hW_lim_supp, hW_eq⟩

end CompactSupportCauchy

/-! ### 4. Reading Off Classical Backward Solutions & Double-Penalized Limit Closure -/

section DoublePenalizedClosure

/-- If `W : ParabolicC2HolderSpace δ (EuclideanSpace ℝ ι) ℝ hat₁` (`δ ≤ 1`) agrees with
`v : ℝ → EuclideanSpace ℝ ι → ℝ` on an open cylinder `Ioo (t₀ - r₁) (t₀ + r₁) ×ˢ ball x₀ r₁`
contained in `Ioo a t₁ ×ˢ univ` (`0 < r₁`) and satisfies
`euclideanBackwardParabolicOperatorL hδ (halfIdentityHolder δ a t₁) b_loc 0 W p = 0` at `(x₀, t₀)`
where `b_loc i` agrees with `b t₀ x₀ i`, then `SolvesBackwardDriftHeatAt b v t₀ x₀` holds. -/
theorem solvesBackwardDriftHeatAt_of_parabolicC2Holder_eq_on_cylinder
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ≥0} (hδ : δ ≤ 1) {a t₁ t₀ r₁ : ℝ} {hat₁ : a < t₁} (hr₁ : 0 < r₁)
    (ht₀_sub : Ioo (t₀ - r₁) (t₀ + r₁) ⊆ Ioo a t₁)
    {x₀ : EuclideanSpace ℝ ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (W : ParabolicC2HolderSpace δ (EuclideanSpace ℝ ι) ℝ hat₁)
    (b_loc : ι → HolderSpace δ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ)
    (hval_eq : ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
      p.1.time ∈ Ioo (t₀ - r₁) (t₀ + r₁) →
      p.1.space ∈ Metric.ball x₀ r₁ →
      W p = v p.1.time p.1.space)
    (hb_eq : ∀ i,
      b_loc i (slabMk x₀ ⟨t₀, ⟨(ht₀_sub ⟨by linarith, by linarith⟩).1.le,
        (ht₀_sub ⟨by linarith, by linarith⟩).2.le⟩⟩) = b t₀ x₀ i)
    (hpde : euclideanBackwardParabolicOperatorL hδ (halfIdentityHolder δ a t₁) b_loc 0 W
      (slabMk x₀ ⟨t₀, ⟨(ht₀_sub ⟨by linarith, by linarith⟩).1.le,
        (ht₀_sub ⟨by linarith, by linarith⟩).2.le⟩⟩) = 0) :
    SolvesBackwardDriftHeatAt b v t₀ x₀ := by
  have ht₀_in : t₀ ∈ Ioo a t₁ := ht₀_sub ⟨by linarith, by linarith⟩
  let t₀_sub : Icc a t₁ := ⟨t₀, ⟨ht₀_in.1.le, ht₀_in.2.le⟩⟩
  let p₀ : slab (E := EuclideanSpace ℝ ι) a t₁ := slabMk x₀ t₀_sub
  have hd_ext : HasDerivAt (timeExtension hat₁.le W x₀) (timeDerivL W p₀) t₀ :=
    (W.hasTimeDerivWithinAt x₀ t₀_sub).hasDerivAt (Icc_mem_nhds ht₀_in.1 ht₀_in.2)
  have hev_t : (fun s : ℝ ↦ v s x₀) =ᶠ[𝓝 t₀] timeExtension hat₁.le W x₀ := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - r₁ < t₀) (by linarith : t₀ < t₀ + r₁)] with
      s hs
    have hs_in : s ∈ Ioo a t₁ := ht₀_sub hs
    have hpr : projIcc a t₁ hat₁.le s = ⟨s, ⟨hs_in.1.le, hs_in.2.le⟩⟩ :=
      projIcc_of_mem hat₁.le ⟨hs_in.1.le, hs_in.2.le⟩
    rw [timeExtension_def]
    dsimp only
    rw [hpr, valueL_apply]
    have hval_s := hval_eq (slabMk x₀ ⟨s, ⟨hs_in.1.le, hs_in.2.le⟩⟩)
      ((time_slabMk _ _).symm ▸ hs) ((space_slabMk _ _).symm ▸ Metric.mem_ball_self hr₁)
    simp only [time_slabMk, space_slabMk] at hval_s
    exact hval_s.symm
  have hd_v : HasDerivAt (fun s ↦ v s x₀) (timeDerivL W p₀) t₀ :=
    hd_ext.congr_of_eventuallyEq hev_t
  have ht₀_r₁ : t₀ ∈ Ioo (t₀ - r₁) (t₀ + r₁) := ⟨by linarith, by linarith⟩
  have hev_ball : ∀ y ∈ Metric.ball x₀ r₁, v t₀ y = W (slabMk y t₀_sub) := fun y hy ↦ by
    have hv_y := hval_eq (slabMk y t₀_sub)
      ((time_slabMk y t₀_sub).symm ▸ ht₀_r₁) ((space_slabMk y t₀_sub).symm ▸ hy)
    simp only [time_slabMk, space_slabMk, t₀_sub] at hv_y
    exact hv_y.symm
  have hev_x : v t₀ =ᶠ[𝓝 x₀] fun y ↦ W (slabMk y t₀_sub) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr₁) hev_ball
  have hcd_v : ContDiffAt ℝ 2 (v t₀) x₀ :=
    (W.contDiff_spatialSlice t₀_sub).contDiffAt.congr_of_eventuallyEq hev_x
  have hfderiv_eq : fderiv ℝ (v t₀) x₀ = spatialFDerivL W p₀ :=
    hev_x.fderiv_eq.trans (W.fderiv_eq t₀_sub x₀)
  have hev_df : fderiv ℝ (v t₀) =ᶠ[𝓝 x₀] fderiv ℝ (fun y ↦ W (slabMk y t₀_sub)) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr₁] with y hy
    have hev_y : v t₀ =ᶠ[𝓝 y] fun z ↦ W (slabMk z t₀_sub) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hev_ball
    exact hev_y.fderiv_eq
  have hfderiv2_eq : fderiv ℝ (fderiv ℝ (v t₀)) x₀ = spatialSecondFDerivL W p₀ :=
    hev_df.fderiv_eq.trans (W.fderiv_fderiv_eq t₀_sub x₀)
  have hlap_eq : Δ (v t₀) x₀ =
      ∑ i : ι, spatialSecondFDerivL W p₀ (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (v t₀)
      (EuclideanSpace.basisFun ι ℝ)]
    dsimp only
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.iteratedFDeriv_two_apply, hfderiv2_eq]
    simp
  refine ⟨timeDerivL W p₀, hd_v, hcd_v, ?_⟩
  change euclideanBackwardParabolicOperatorL hδ (halfIdentityHolder δ a t₁) b_loc 0 W p₀ = 0 at hpde
  rw [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply, zero_mul, add_zero] at hpde
  have hsum_a : (∑ i : ι, ∑ j : ι, halfIdentityHolder δ a t₁ i j p₀ *
        spatialSecondFDerivL W p₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (1 / 2 : ℝ) * Δ (v t₀) x₀ := by
    rw [hlap_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [halfIdentityHolder_apply]
    · intro j _ hji
      simp [halfIdentityHolder_apply, hji.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hsum_b : (∑ i : ι, b_loc i p₀ * spatialFDerivL W p₀ (EuclideanSpace.single i 1)) =
      fderiv ℝ (v t₀) x₀ (b t₀ x₀) := by
    rw [hfderiv_eq]
    have hv_decomp : b t₀ x₀ = ∑ i : ι, b t₀ x₀ i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb_eq i, map_smul, smul_eq_mul]
  rw [hsum_a, hsum_b] at hpde
  linarith

private lemma backwardOperator_limit_zero_of_downgrade
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {a t₁ : ℝ} {hat₁ : a < t₁}
    {b_loc : ι → HolderSpace β (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ}
    {W : ℕ → ParabolicC2HolderSpace β (EuclideanSpace ℝ ι) ℝ hat₁}
    {W_lim : ParabolicC2HolderSpace (β / 2) (EuclideanSpace ℝ ι) ℝ hat₁}
    (hlim : Tendsto (fun n ↦ downgradeParabolicC2HalfL hβ₀ (W n)) atTop (𝓝 W_lim))
    {p : slab (E := EuclideanSpace ℝ ι) a t₁}
    (hpde : ∀ n, euclideanBackwardParabolicOperatorL hβ₁ (halfIdentityHolder β a t₁) b_loc 0
      (W n) p = 0) :
    euclideanBackwardParabolicOperatorL ((NNReal.half_le_self β).trans hβ₁)
      (halfIdentityHolder (β / 2) a t₁) (fun i ↦ downgradeHolderHalfL hβ₀ (b_loc i)) 0
      W_lim p = 0 := by
  have hβ_half : β / 2 ≤ 1 := (NNReal.half_le_self β).trans hβ₁
  let P_half := euclideanBackwardParabolicOperatorL (ht := hat₁) hβ_half
    (halfIdentityHolder (β / 2) a t₁) (fun i ↦ downgradeHolderHalfL hβ₀ (b_loc i)) 0
  have hpt_eq : ∀ n, P_half (downgradeParabolicC2HalfL hβ₀ (W n)) p =
      euclideanBackwardParabolicOperatorL hβ₁ (halfIdentityHolder β a t₁) b_loc 0 (W n) p := by
    intro n
    simp only [P_half, euclideanBackwardParabolicOperatorL_apply,
      timeDerivL_downgradeParabolicC2HalfL, spatialSecondFDerivL_downgradeParabolicC2HalfL,
      spatialFDerivL_downgradeParabolicC2HalfL, downgradeHolderHalfL_apply,
      downgradeParabolicC2HalfL_apply, halfIdentityHolder_apply, HolderSpace.zero_apply]
  have h1 : Tendsto (fun n ↦ P_half (downgradeParabolicC2HalfL hβ₀ (W n)) p) atTop
      (𝓝 (P_half W_lim p)) := by
    have hop := P_half.continuous.tendsto W_lim |>.comp hlim
    simpa only [Function.comp_def, HolderSpace.evalCLM_apply] using
      (HolderSpace.evalCLM (α := β / 2) (Y := ℝ) p).continuous.tendsto (P_half W_lim) |>.comp hop
  have h2 : Tendsto (fun n ↦ P_half (downgradeParabolicC2HalfL hβ₀ (W n)) p) atTop (𝓝 0) := by
    simp_rw [hpt_eq, hpde]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- **Cylinder-local double-penalized limit PDE closure (including intermediate `k ≥ k₀` limits).**
Given a closed cylinder `Icc (t₀ - r₀) (t₀ + r₀) ×ˢ closedBall x₀ r₀ ⊆ Q ∩ (Ioo a t₂ ×ˢ univ)`
(`0 < r₀`) on which `b_seq k = b` and `V_seq k m = 0` for all `k ≥ k₀` and `m : ℕ`, bounded
pointwise convergence `v k m → v_k k` (as `m → ∞`) and `v_k k → v_lim` (as `k → ∞`) inside `Q`
preserves the classical backward Kolmogorov PDE: for every `k ≥ k₀`,
`SolvesBackwardDriftHeatAt b (v_k k) t₀ x₀` holds, and `SolvesBackwardDriftHeatAt b v_lim t₀ x₀`
holds. -/
theorem solvesBackwardDriftHeatAt_of_double_penalized_limit_cylinder
    {ι : Type*} [Fintype ι] [Nonempty ι] {a t₂ α M L : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {v : ℕ → ℕ → ℝ → EuclideanSpace ℝ ι → ℝ} {v_k : ℕ → ℝ → EuclideanSpace ℝ ι → ℝ}
    {v_lim : ℝ → EuclideanSpace ℝ ι → ℝ}
    {b_seq : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V_seq : ℕ → ℕ → ℝ → EuclideanSpace ℝ ι → ℝ}
    {L_seq : ℕ → ℝ} {K_seq : ℕ → ℕ → ℝ} {K_bdd : ℝ} (hK_bdd : 0 ≤ K_bdd)
    (hL_seq : ∀ k, 0 ≤ L_seq k) (hK_seq : ∀ k m, 0 ≤ K_seq k m)
    (hb_norm : ∀ k t x, ‖b_seq k t x‖ ≤ M)
    (hb_space : ∀ k t x y, ‖b_seq k t x - b_seq k t y‖ ≤ L_seq k * ‖x - y‖)
    (hb_time : ∀ k t s x, ‖b_seq k t x - b_seq k s x‖ ≤ L_seq k * |t - s| ^ α)
    (hV_bounds : ∀ k m t x, 0 ≤ V_seq k m t x ∧ V_seq k m t x ≤ K_seq k m)
    (hV_space : ∀ k m t x y, |V_seq k m t x - V_seq k m t y| ≤ K_seq k m * ‖x - y‖)
    (hV_time : ∀ k m t s x, |V_seq k m t x - V_seq k m s x| ≤ K_seq k m * |t - s| ^ α)
    (hv_cont : ∀ k m, ContinuousOn (Function.uncurry (v k m)) (Icc a t₂ ×ˢ Set.univ))
    (hv_bdd : ∀ k m, ∀ t ∈ Icc a t₂, ∀ x, |v k m t x| ≤ K_bdd)
    (hv_uc : ∀ k m, UniformContinuous (fun x ↦ v k m t₂ x))
    (hv_pde : ∀ k m, ∀ t ∈ Ioo a t₂, ∀ x,
      SolvesBackwardPenalizedAt (b_seq k) (V_seq k m) (v k m) t x)
    (hconv_m : ∀ k, ∀ t ∈ Ioo a t₂, ∀ x, (t, x) ∈ Q →
      Tendsto (fun m ↦ v k m t x) atTop (𝓝 (v_k k t x)))
    (hconv_k : ∀ t ∈ Ioo a t₂, ∀ x, (t, x) ∈ Q →
      Tendsto (fun k ↦ v_k k t x) atTop (𝓝 (v_lim t x)))
    {t₀ r₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} {k₀ : ℕ}
    (hat₀ : a < t₀) (ht₀t₂ : t₀ < t₂) (hr₀ : 0 < r₀)
    (hcyl_sub : Icc (t₀ - r₀) (t₀ + r₀) ×ˢ Metric.closedBall x₀ r₀ ⊆
      Q ∩ (Ioo a t₂ ×ˢ Set.univ))
    (hagree : ∀ k ≥ k₀, ∀ m, ∀ t ∈ Icc (t₀ - r₀) (t₀ + r₀), ∀ x ∈ Metric.closedBall x₀ r₀,
      b_seq k t x = b t x ∧ V_seq k m t x = 0) :
    (∀ k ≥ k₀, SolvesBackwardDriftHeatAt b (v_k k) t₀ x₀) ∧
      SolvesBackwardDriftHeatAt b v_lim t₀ x₀ := by
  obtain ⟨_⟩ := ‹Nonempty ι›
  classical
  set t₁ : ℝ := (t₀ + t₂) / 2 with ht₁_def
  have hat₁ : a < t₁ := by linarith
  have ht₀t₁ : t₀ < t₁ := by linarith
  have ht₁t₂ : t₁ < t₂ := by linarith
  set r' : ℝ := min r₀ (min ((t₀ - a) / 2) ((t₁ - t₀) / 2))
  have hr'_pos : 0 < r' :=
    lt_min hr₀ (lt_min (half_pos (sub_pos.2 hat₀)) (half_pos (sub_pos.2 ht₀t₁)))
  have hr'_le : r' ≤ r₀ := min_le_left _ _
  have hr'_Ioo : Icc (t₀ - r') (t₀ + r') ⊆ Ioo a t₁ := fun t ht ↦ by
    have h1 : r' ≤ (t₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r' ≤ (t₁ - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcyl_r' : Icc (t₀ - r') (t₀ + r') ×ˢ Metric.closedBall x₀ r' ⊆ Q := fun q hq ↦
    (hcyl_sub ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      Metric.closedBall_subset_closedBall hr'_le hq.2⟩).1
  set γ : ℝ≥0 := parabolicDriftExponent α
  have hγ₀ : 0 < γ := parabolicDriftExponent_pos hb.1
  have hγ₁ : γ < 1 := parabolicDriftExponent_lt_one α
  obtain ⟨b_loc, hb_loc_norm, hb_loc_eq⟩ :=
    exists_global_drift_holderSpace_of_isParabolicDriftOn_cylinder (a := a) (t₁ := t₁)
      hb hr'_pos hcyl_r'
  have hM_b : 0 ≤ 3 * M + 4 * L := by
    linarith [hb.2.2.1, hb.2.2.2.1]
  obtain ⟨χ, r₁, C_cyl, hr₁_pos, hr₁_le, hC_cyl_pos, hχ_Icc, hχ_one, hχ_zero, hχ_est⟩ :=
    exists_cylinder_cutoff_parabolicC2Holder_bound hγ₀ hγ₁ hat₁ hr'_pos hM_b hr'_Ioo x₀
      b_loc hb_loc_norm
  -- Construct `U_{k, m}` on `slab a t₁` via Step A for every `(k, m)`.
  have hU_all : ∀ k m, ∃ (U : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁)
      (b_h : ι → HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ)
      (c_h : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ),
      (∀ p, U p = v k m p.1.time p.1.space) ∧
      (∀ p i, b_h i p = b_seq k p.1.time p.1.space i) ∧
      (∀ p, c_h p = -V_seq k m p.1.time p.1.space) ∧
      euclideanBackwardParabolicOperatorL hγ₁.le (halfIdentityHolder γ a t₁) b_h c_h U = 0 :=
    fun k m ↦ exists_parabolicC2Holder_of_backward_penalized_slab hat₁ ht₁t₂
      hb.1 hb.2.2.1 (hL_seq k) (hK_seq k m)
      (hb_norm k) (hb_space k) (hb_time k)
      (hV_bounds k m) (hV_space k m) (hV_time k m)
      (hv_cont k m) (hv_bdd k m) (hv_uc k m) (hv_pde k m)
  choose U_km b_km c_km hU_val hb_km_eq hc_km_eq hU_pde using hU_all
  obtain ⟨W_km, hW_km⟩ :
      ∃ W_km : ℕ → ℕ → ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁,
        ∀ k m, W_km k m =
          (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hγ₁.le χ (U_km k m) :=
    ⟨fun k m ↦ (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hγ₁.le χ (U_km k m),
      fun _ _ ↦ rfl⟩
  let U_open_r₁ : Set (slab (E := EuclideanSpace ℝ ι) a t₁) :=
    {p | p.1.time ∈ Ioo (t₀ - r₁) (t₀ + r₁) ∧ p.1.space ∈ Metric.ball x₀ r₁}
  have hU_open_r₁ : IsOpen U_open_r₁ :=
    (isOpen_Ioo.preimage (continuous_time.comp continuous_subtype_val)).inter
      (isOpen_ball.preimage (continuous_space.comp continuous_subtype_val))
  have hU_km_loc_pde : ∀ k ≥ k₀, ∀ m, ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
      p.1.time ∈ Ioo (t₀ - r') (t₀ + r') →
      p.1.space ∈ Metric.ball x₀ r' →
      euclideanBackwardParabolicOperatorL hγ₁.le (halfIdentityHolder γ a t₁) b_loc 0
        (U_km k m) p = 0 := by
    intro k hk m p hpt hpx
    have hpt_cl : p.1.time ∈ Icc (t₀ - r₀) (t₀ + r₀) :=
      ⟨by linarith [hpt.1], by linarith [hpt.2]⟩
    have hpx_cl : p.1.space ∈ Metric.closedBall x₀ r₀ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hr'_le hpx)
    have hag := hagree k hk m _ hpt_cl _ hpx_cl
    have hzero := congrArg (fun f : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ ↦ f p)
      (hU_pde k m)
    rw [HolderSpace.zero_apply, euclideanBackwardParabolicOperatorL_apply] at hzero
    rw [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply, zero_mul, add_zero]
    have hc0 : c_km k m p = 0 := by
      rw [hc_km_eq k m p, hag.2, neg_zero]
    have hb_eq_p : ∀ i, b_loc i p = b_km k m i p := fun i ↦ by
      rw [hb_loc_eq p ⟨hpt.1.le, hpt.2.le⟩ (Metric.ball_subset_closedBall hpx) i,
        hb_km_eq k m p i, hag.1]
    simp_rw [hb_eq_p]
    rw [hc0, zero_mul, add_zero] at hzero
    exact hzero
  have hW_km_bound : ∀ k ≥ k₀, ∀ m, ‖W_km k m‖ ≤ C_cyl * K_bdd := by
    intro k hk m
    have hnorm_eq := congrArg norm (hW_km k m)
    have hest := hχ_est (U_km k m) hK_bdd
      (fun p ↦ by
        rw [hU_val k m p]
        exact hv_bdd k m _ ((Icc_subset_Icc_right ht₁t₂.le) (mem_slab.1 p.2)) _)
      (hU_km_loc_pde k hk m)
    linarith
  have hW_km_inner_pde : ∀ k ≥ k₀, ∀ m, ∀ p ∈ U_open_r₁,
      euclideanBackwardParabolicOperatorL hγ₁.le (halfIdentityHolder γ a t₁) b_loc 0
        (W_km k m) p = 0 := by
    intro k hk m p hp
    have heq_on : EqOn (W_km k m) (U_km k m) U_open_r₁ := fun q hq ↦ by
      rw [hW_km k m, ContinuousLinearMap.compParabolicC2Holder₂_apply,
        hχ_one q ⟨hq.1.1.le, hq.1.2.le⟩ (Metric.ball_subset_closedBall hq.2),
        ContinuousLinearMap.mul_apply', one_mul]
    rw [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply, zero_mul, add_zero,
      eqOn_timeDerivL_of_eqOn hU_open_r₁ heq_on hp,
      eqOn_spatialSecondFDerivL_of_eqOn hU_open_r₁ heq_on hp,
      eqOn_spatialFDerivL_of_eqOn hU_open_r₁ heq_on hp]
    have hu := hU_km_loc_pde k hk m p
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ (Metric.ball_subset_ball hr₁_le hp.2)
    simpa only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply, zero_mul,
      add_zero] using hu
  -- Stage 1 (`m → ∞` for each `k ≥ k₀`): `W_km k m` converges in `ParabolicC2HolderSpace (γ / 2)`.
  have hStage1 : ∀ k ≥ k₀,
      ∃ W_k : ParabolicC2HolderSpace (γ / 2) (EuclideanSpace ℝ ι) ℝ hat₁,
        ‖W_k‖ ≤ 2 * (C_cyl * K_bdd) ∧
        (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
          p.1.space ∉ Metric.closedBall x₀ r' → W_k p = 0) ∧
        (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
          W_k p = χ p * v_k k p.1.time p.1.space) ∧
        ∀ p ∈ U_open_r₁,
          euclideanBackwardParabolicOperatorL ((NNReal.half_le_self γ).trans hγ₁.le)
            (halfIdentityHolder (γ / 2) a t₁) (fun i ↦ downgradeHolderHalfL hγ₀ (b_loc i)) 0
            W_k p = 0 := by
    intro k hk
    have hpt_m : ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
        Tendsto (fun m ↦ W_km k m p) atTop (𝓝 (χ p * v_k k p.1.time p.1.space)) := by
      intro p
      by_cases hp_in : p.1.time ∈ Icc (t₀ - r') (t₀ + r') ∧
          p.1.space ∈ Metric.closedBall x₀ r'
      · have hp_Q : (p.1.time, p.1.space) ∈ Q := hcyl_r' hp_in
        have hp_t : p.1.time ∈ Ioo a t₂ :=
          (Ioo_subset_Ioo_right ht₁t₂.le) (hr'_Ioo hp_in.1)
        have hvm := hconv_m k _ hp_t _ hp_Q
        have hm_eq : (fun m ↦ W_km k m p) = fun m ↦ χ p * v k m p.1.time p.1.space := by
          ext m
          rw [hW_km k m]
          simp [hU_val k m p]
        rw [hm_eq]
        exact hvm.const_mul (χ p)
      · rw [not_and_or] at hp_in
        have hχ0 : χ p = 0 := hχ_zero p hp_in
        have hm_zero : ∀ m, W_km k m p = 0 := fun m ↦ by
          rw [hW_km k m]
          simp [hχ0]
        simp_rw [hm_zero, hχ0, zero_mul]
        exact tendsto_const_nhds
    obtain ⟨W_k, hWk_lim, hWk_norm, hWk_supp, hWk_val⟩ :=
      exists_parabolicC2Holder_half_of_pointwise_limit hγ₀ hγ₁.le
        (mul_nonneg hC_cyl_pos.le hK_bdd) (hW_km_bound k hk)
        (fun m p hp ↦ by
          rw [hW_km k m]
          simp [hχ_zero p (Or.inr hp)]) hpt_m
    refine ⟨W_k, hWk_norm, hWk_supp, hWk_val, fun p hp ↦ ?_⟩
    exact backwardOperator_limit_zero_of_downgrade hγ₀ hγ₁.le hWk_lim
      (fun m ↦ hW_km_inner_pde k hk m p hp)
  have hγ_half_pos : 0 < γ / 2 := half_pos hγ₀
  have hγ_half_le1 : γ / 2 ≤ 1 := (NNReal.half_le_self γ).trans hγ₁.le
  have hr₁_Ioo : Ioo (t₀ - r₁) (t₀ + r₁) ⊆ Ioo a t₁ := fun t ht ↦
    hr'_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp₀_in_r₁ : (slabMk x₀ ⟨t₀, ⟨hat₀.le, ht₀t₁.le⟩⟩ :
      slab (E := EuclideanSpace ℝ ι) a t₁) ∈ U_open_r₁ := by
    change (slabMk x₀ ⟨t₀, ⟨hat₀.le, ht₀t₁.le⟩⟩ : slab (E := EuclideanSpace ℝ ι) a t₁).1.time ∈
        Ioo (t₀ - r₁) (t₀ + r₁) ∧
      (slabMk x₀ ⟨t₀, ⟨hat₀.le, ht₀t₁.le⟩⟩ : slab (E := EuclideanSpace ℝ ι) a t₁).1.space ∈
        Metric.ball x₀ r₁
    rw [time_slabMk, space_slabMk]
    exact ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr₁_pos⟩
  let q₀ : slab (E := EuclideanSpace ℝ ι) a t₁ :=
    slabMk x₀ ⟨t₀, ⟨(hr₁_Ioo ⟨by linarith, by linarith⟩).1.le,
      (hr₁_Ioo ⟨by linarith, by linarith⟩).2.le⟩⟩
  have hb_center : ∀ i, b_loc i q₀ = b t₀ x₀ i := fun i ↦ by
    have hqt : q₀.1.time ∈ Icc (t₀ - r') (t₀ + r') := by
      rw [show q₀.1.time = t₀ from time_slabMk _ _]
      exact ⟨by linarith, by linarith⟩
    have hqx : q₀.1.space ∈ Metric.closedBall x₀ r' := by
      rw [show q₀.1.space = x₀ from space_slabMk _ _]
      exact Metric.mem_closedBall_self hr'_pos.le
    simpa only [q₀, time_slabMk, space_slabMk] using hb_loc_eq q₀ hqt hqx i
  have h_interm : ∀ k ≥ k₀, SolvesBackwardDriftHeatAt b (v_k k) t₀ x₀ := by
    intro k hk
    obtain ⟨W_k, _, _, hWk_val, hWk_pde⟩ := hStage1 k hk
    refine solvesBackwardDriftHeatAt_of_parabolicC2Holder_eq_on_cylinder hγ_half_le1 hr₁_pos
      hr₁_Ioo W_k (fun i ↦ downgradeHolderHalfL hγ₀ (b_loc i))
      (fun p hpt hpx ↦ ?_) (fun i ↦ ?_) (hWk_pde _ hp₀_in_r₁)
    · rw [hWk_val p, hχ_one p ⟨hpt.1.le, hpt.2.le⟩ (Metric.ball_subset_closedBall hpx), one_mul]
    · rw [downgradeHolderHalfL_apply, hb_center i]
  -- Stage 2 (`k → ∞` along `n ↦ n + k₀`): `W_seq n` converges in `ParabolicC2HolderSpace (γ / 4)`.
  choose W_seq hW_seq_norm hW_seq_supp hW_seq_val hW_seq_pde using
    fun n : ℕ ↦ hStage1 (n + k₀) (Nat.le_add_left k₀ n)
  have hpt_k : ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
      Tendsto (fun n ↦ W_seq n p) atTop (𝓝 (χ p * v_lim p.1.time p.1.space)) := by
    intro p
    by_cases hp_in : p.1.time ∈ Icc (t₀ - r') (t₀ + r') ∧
        p.1.space ∈ Metric.closedBall x₀ r'
    · have hp_Q : (p.1.time, p.1.space) ∈ Q := hcyl_r' hp_in
      have hp_t : p.1.time ∈ Ioo a t₂ :=
        (Ioo_subset_Ioo_right ht₁t₂.le) (hr'_Ioo hp_in.1)
      have hvk := (hconv_k _ hp_t _ hp_Q).comp (tendsto_add_atTop_nat k₀)
      have hn_eq : (fun n ↦ W_seq n p) = fun n ↦ χ p * v_k (n + k₀) p.1.time p.1.space :=
        funext fun n ↦ hW_seq_val n p
      rw [hn_eq]
      simpa only [Function.comp_def] using hvk.const_mul (χ p)
    · rw [not_and_or] at hp_in
      have hχ0 : χ p = 0 := hχ_zero p hp_in
      have hn_zero : ∀ n, W_seq n p = 0 := fun n ↦ by
        rw [hW_seq_val n p, hχ0, zero_mul]
      simp_rw [hn_zero, hχ0, zero_mul]
      exact tendsto_const_nhds
  obtain ⟨W_lim, hW_lim_tendsto, _, _, hW_lim_val⟩ :=
    exists_parabolicC2Holder_half_of_pointwise_limit hγ_half_pos hγ_half_le1
      (by positivity : 0 ≤ 2 * (C_cyl * K_bdd)) hW_seq_norm hW_seq_supp hpt_k
  have hW_lim_pde := backwardOperator_limit_zero_of_downgrade hγ_half_pos hγ_half_le1
    hW_lim_tendsto (fun n ↦ hW_seq_pde n _ hp₀_in_r₁)
  have h_final : SolvesBackwardDriftHeatAt b v_lim t₀ x₀ := by
    refine solvesBackwardDriftHeatAt_of_parabolicC2Holder_eq_on_cylinder
      ((NNReal.half_le_self (γ / 2)).trans hγ_half_le1) hr₁_pos hr₁_Ioo W_lim
      (fun i ↦ downgradeHolderHalfL hγ_half_pos (downgradeHolderHalfL hγ₀ (b_loc i)))
      (fun p hpt hpx ↦ ?_) (fun i ↦ ?_) hW_lim_pde
    · rw [hW_lim_val p, hχ_one p ⟨hpt.1.le, hpt.2.le⟩ (Metric.ball_subset_closedBall hpx),
        one_mul]
    · rw [downgradeHolderHalfL_apply, downgradeHolderHalfL_apply, hb_center i]
  exact ⟨h_interm, h_final⟩

/-- **Double-penalized interior parabolic Schauder compactness and PDE closure.**
Suppose `Q ⊆ ℝ × EuclideanSpace ℝ ι` (`[Nonempty ι]`) is open, `a < t₂`, and
`IsParabolicDriftOn Q α M L b`, and `(v k m)` is a uniformly bounded (`|v k m| ≤ K_bdd`)
two-parameter family of classical global backward penalized solutions on `[a, t₂] × ℝ^ι` with
uniformly continuous terminal values at `t₂`, global Hölder–Lipschitz drifts `b_seq k`, and
nonnegative Hölder–Lipschitz potentials `V_seq k m` that locally agree with `(b, 0)` on cylinders
around each interior point of `Q ∩ ((a, t₂) × ℝ^ι)`. If `v k m → v_k k` pointwise on
`Q ∩ ((a, t₂) × ℝ^ι)` as `m → ∞` and `v_k k → v_lim` pointwise on `Q ∩ ((a, t₂) × ℝ^ι)` as
`k → ∞`, then `v_lim` solves the classical backward Kolmogorov PDE
`SolvesBackwardDriftHeatAt b v_lim t₀ x₀` at every `(t₀, x₀) ∈ Q` with `a < t₀ < t₂`. -/
theorem solvesBackwardDriftHeatAt_of_double_penalized_limit
    {ι : Type*} [Fintype ι] [Nonempty ι] {a t₂ : ℝ} (hat₂ : a < t₂)
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsOpen Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {v : ℕ → ℕ → ℝ → EuclideanSpace ℝ ι → ℝ} {v_k : ℕ → ℝ → EuclideanSpace ℝ ι → ℝ}
    {v_lim : ℝ → EuclideanSpace ℝ ι → ℝ}
    {b_seq : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V_seq : ℕ → ℕ → ℝ → EuclideanSpace ℝ ι → ℝ}
    {L_seq : ℕ → ℝ} {K_seq : ℕ → ℕ → ℝ} {K_bdd : ℝ} (hK_bdd : 0 ≤ K_bdd)
    (hL_seq : ∀ k, 0 ≤ L_seq k) (hK_seq : ∀ k m, 0 ≤ K_seq k m)
    (hb_norm : ∀ k t x, ‖b_seq k t x‖ ≤ M)
    (hb_space : ∀ k t x y, ‖b_seq k t x - b_seq k t y‖ ≤ L_seq k * ‖x - y‖)
    (hb_time : ∀ k t s x, ‖b_seq k t x - b_seq k s x‖ ≤ L_seq k * |t - s| ^ α)
    (hV_bounds : ∀ k m t x, 0 ≤ V_seq k m t x ∧ V_seq k m t x ≤ K_seq k m)
    (hV_space : ∀ k m t x y, |V_seq k m t x - V_seq k m t y| ≤ K_seq k m * ‖x - y‖)
    (hV_time : ∀ k m t s x, |V_seq k m t x - V_seq k m s x| ≤ K_seq k m * |t - s| ^ α)
    (hv_cont : ∀ k m, ContinuousOn (Function.uncurry (v k m)) (Icc a t₂ ×ˢ Set.univ))
    (hv_bdd : ∀ k m, ∀ t ∈ Icc a t₂, ∀ x, |v k m t x| ≤ K_bdd)
    (hv_uc : ∀ k m, UniformContinuous (fun x ↦ v k m t₂ x))
    (hv_pde : ∀ k m, ∀ t ∈ Ioo a t₂, ∀ x, ∃ v_t : ℝ,
      HasDerivAt (fun s ↦ v k m s x) v_t t ∧ ContDiffAt ℝ 2 (v k m t) x ∧
      v_t + (1 / 2 : ℝ) * Δ (v k m t) x + fderiv ℝ (v k m t) x (b_seq k t x) -
        V_seq k m t x * v k m t x = 0)
    (hloc : ∀ ⦃t₀ : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄,
      (t₀, x₀) ∈ Q → a < t₀ → t₀ < t₂ →
      ∃ r₀ > 0, ∃ k₀ : ℕ,
        Icc (t₀ - r₀) (t₀ + r₀) ×ˢ Metric.closedBall x₀ r₀ ⊆ Q ∩ (Ioo a t₂ ×ˢ Set.univ) ∧
        ∀ k ≥ k₀, ∀ m, ∀ t ∈ Icc (t₀ - r₀) (t₀ + r₀), ∀ x ∈ Metric.closedBall x₀ r₀,
          b_seq k t x = b t x ∧ V_seq k m t x = 0)
    (hconv_m : ∀ k, ∀ t ∈ Ioo a t₂, ∀ x, (t, x) ∈ Q →
      Tendsto (fun m ↦ v k m t x) atTop (𝓝 (v_k k t x)))
    (hconv_k : ∀ t ∈ Ioo a t₂, ∀ x, (t, x) ∈ Q →
      Tendsto (fun k ↦ v_k k t x) atTop (𝓝 (v_lim t x))) :
    ∀ ⦃t₀ : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄,
      (t₀, x₀) ∈ Q → a < t₀ → t₀ < t₂ → SolvesBackwardDriftHeatAt b v_lim t₀ x₀ := by
  intro t₀ x₀ ht₀x₀ hat₀ ht₀t₂
  obtain ⟨ε_Q, hε_Q_pos, hε_Q_sub⟩ :=
    Metric.isOpen_iff.mp (hQ.inter (isOpen_Ioo.prod isOpen_univ)) (t₀, x₀)
      ⟨ht₀x₀, ⟨hat₀, ht₀t₂⟩, mem_univ x₀⟩
  obtain ⟨r₀, hr₀_pos, k₀, hcyl_sub, hagree⟩ := hloc ht₀x₀ hat₀ ht₀t₂
  set r_eff : ℝ := min r₀ (min (ε_Q / 2) ((t₂ - a) / 2))
  have hr_eff_pos : 0 < r_eff :=
    lt_min hr₀_pos (lt_min (half_pos hε_Q_pos) (half_pos (sub_pos.2 hat₂)))
  have hr_eff_le_r₀ : r_eff ≤ r₀ := min_le_left _ _
  have hr_eff_lt_ε : r_eff < ε_Q :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε_Q_pos)
  have hcyl_eff : Icc (t₀ - r_eff) (t₀ + r_eff) ×ˢ Metric.closedBall x₀ r_eff ⊆
      Q ∩ (Ioo a t₂ ×ˢ Set.univ) := fun q hq ↦ by
    have hq_ball : q ∈ Metric.ball (t₀, x₀) ε_Q := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
      exact ⟨(abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩).trans_lt hr_eff_lt_ε,
        (Metric.mem_closedBall.1 hq.2).trans_lt hr_eff_lt_ε⟩
    exact ⟨(hε_Q_sub hq_ball).1, (hcyl_sub ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      Metric.closedBall_subset_closedBall hr_eff_le_r₀ hq.2⟩).2⟩
  have hagree_eff : ∀ k ≥ k₀, ∀ m, ∀ t ∈ Icc (t₀ - r_eff) (t₀ + r_eff),
      ∀ x ∈ Metric.closedBall x₀ r_eff, b_seq k t x = b t x ∧ V_seq k m t x = 0 :=
    fun k hk m t ht x hx ↦
      hagree k hk m t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
        (Metric.closedBall_subset_closedBall hr_eff_le_r₀ hx)
  exact (solvesBackwardDriftHeatAt_of_double_penalized_limit_cylinder
    hb hK_bdd hL_seq hK_seq hb_norm hb_space hb_time hV_bounds hV_space hV_time
    hv_cont hv_bdd hv_uc hv_pde hconv_m hconv_k hat₀ ht₀t₂ hr_eff_pos hcyl_eff hagree_eff).2

end DoublePenalizedClosure

end TauCeti.PDE
