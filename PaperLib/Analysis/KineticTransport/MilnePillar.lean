/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.HalfSpaceMilne

/-!
# Classical Wall-Reflection Interfaces and Half-Space Normal-Flux Conservation

Classical pointwise wall-reflection interfaces (`IsClassicalWallReflection`), specular and Maxwell
diffuse reflection instances, and the necessary zero-net-normal-flux conservation identity for
decaying classical solutions of half-space linear kinetic transport equations on
`[0, ∞) × S^{n-1}`, proved strictly under standard Lean axioms.

## Main definitions

- `KineticTransport.IsClassicalWallReflection`: pointwise continuous bounded-profile lift of a
  positivity-preserving, flux-conserving wall reflection operator `L²(S⁻_ν) →L[ℝ] L²(S⁺_ν)`.

## Main results

- `KineticTransport.isClassicalWallReflection_specular`: specular wall reflection satisfies
  `IsClassicalWallReflection`.
- `KineticTransport.isClassicalWallReflection_diffuse`: Maxwell diffuse wall reflection satisfies
  `IsClassicalWallReflection`.
- `KineticTransport.integral_Ioi_source_eq_neg_wall_flux_of_reflective_bvp`: any decaying classical
  solution of the reflective half-space transport boundary-value problem satisfies the exact
  interior-source / incoming-wall-flux balance identity.

## References

- A. Bensoussan, J.-L. Lions, and G. C. Papanicolaou, *Boundary Layers and Homogenization of
  Transport Processes*, Publ. RIMS **15** (1979), 53–157. DOI: `10.2977/prims/1195188427`.
- C. Bardos, R. Santos, and R. Sentis, *Diffusion Approximation and Computation of the Critical
  Size*, Trans. Amer. Math. Soc. **284** (1984), 617–649. DOI: `10.1090/s0002-9947-1984-0743736-0`.
- C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, New York, 1988.
  DOI: `10.1007/978-1-4612-1039-9`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace KineticTransport

/-! ### Classical Wall Reflection Interface and Necessary Zero-Net-Flux Identity -/

private theorem integrable_sphere_cont {n : ℕ} {f : UnitSphere n → ℝ} (hf : Continuous f) :
    Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integrable_sphere_hemispheres {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ν ≠ 0) {g : UnitSphere n → ℝ} {M : ℝ} (hbdd : ∀ v, |g v| ≤ M)
    (hin : ContinuousOn g (incomingHemisphere ν)) (hout : ContinuousOn g (outgoingHemisphere ν)) :
    Integrable g (sphereMeasure n) := by
  have hunion : incomingHemisphere ν ∪ outgoingHemisphere ν =ᵐ[sphereMeasure n] Set.univ := by
    rw [ae_eq_univ, show (incomingHemisphere ν ∪ outgoingHemisphere ν)ᶜ = equatorSet ν by
      ext v; simp only [mem_compl_iff, mem_union, mem_incomingHemisphere_iff,
        mem_outgoingHemisphere_iff, mem_equatorSet_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩]
    exact sphereMeasure_equator_eq_zero hν
  have hcont_u : ContinuousOn g (incomingHemisphere ν ∪ outgoingHemisphere ν) := by
    rw [continuousOn_open_iff ((isOpen_incomingHemisphere ν).union (isOpen_outgoingHemisphere ν))]
    intro s hs
    have h1 := (continuousOn_open_iff (isOpen_incomingHemisphere ν)).mp hin s hs
    have h2 := (continuousOn_open_iff (isOpen_outgoingHemisphere ν)).mp hout s hs
    rw [Set.union_inter_distrib_right]
    exact h1.union h2
  have haesm_u : AEStronglyMeasurable g
      ((sphereMeasure n).restrict (incomingHemisphere ν ∪ outgoingHemisphere ν)) :=
    hcont_u.aestronglyMeasurable
      ((measurableSet_incomingHemisphere ν).union (measurableSet_outgoingHemisphere ν))
  have haesm : AEStronglyMeasurable g (sphereMeasure n) := by
    rwa [Measure.restrict_congr_set hunion, Measure.restrict_univ] at haesm_u
  exact (integrable_const (max M 0)).mono' haesm (ae_of_all _ fun v ↦
    (Real.norm_eq_abs _).trans_le ((hbdd v).trans (le_max_left _ _)))

private theorem memLp_two_of_cont_bdd_in {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    {g : incomingHemisphere ν → ℝ} (hg : Continuous g) {M : ℝ} (hbdd : ∀ v, |g v| ≤ M) :
    MemLp g 2 (incomingMeasure ν) :=
  MemLp.of_bound hg.aestronglyMeasurable (max M 0) (ae_of_all _ fun v ↦
    (Real.norm_eq_abs _).trans_le ((hbdd v).trans (le_max_left _ _)))

private theorem memLp_two_of_cont_bdd_out {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    {h : outgoingHemisphere ν → ℝ} (hh : Continuous h) {M : ℝ} (hbdd : ∀ w, |h w| ≤ M) :
    MemLp h 2 (outgoingMeasure ν) :=
  MemLp.of_bound hh.aestronglyMeasurable (max M 0) (ae_of_all _ fun w ↦
    (Real.norm_eq_abs _).trans_le ((hbdd w).trans (le_max_left _ _)))

/-- Pointwise classical lift `P_pt : (outgoingHemisphere ν → ℝ) → incomingHemisphere ν → ℝ` of a
positivity-preserving, flux-conserving wall reflection operator
`P : L²(S⁻_ν) →L[ℝ] L²(S⁺_ν)`. -/
structure IsClassicalWallReflection {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν))
    (P_pt : (outgoingHemisphere ν → ℝ) → incomingHemisphere ν → ℝ) : Prop where
  /-- Normal-flux conservation of `P` on `L²`. -/
  flux : IsFluxConservingWallReflection ν P
  /-- Positivity preservation of `P` on `L²`. -/
  pos : IsPositivityPreservingWall ν P
  /-- Pointwise zero preservation `P_pt 0 = 0`. -/
  map_zero : P_pt (fun _ ↦ 0) = fun _ ↦ 0
  /-- Pointwise subtraction compatibility on bounded continuous outgoing profiles. -/
  map_sub : ∀ h₁ h₂ : outgoingHemisphere ν → ℝ,
    Continuous h₁ → (∃ M₁, ∀ w, |h₁ w| ≤ M₁) →
    Continuous h₂ → (∃ M₂, ∀ w, |h₂ w| ≤ M₂) →
    P_pt (fun w ↦ h₁ w - h₂ w) = fun v ↦ P_pt h₁ v - P_pt h₂ v
  /-- Continuity, boundedness, and `incomingMeasure ν`-a.e. agreement with `P` for bounded
  continuous outgoing profiles. -/
  regular : ∀ (h : outgoingHemisphere ν → ℝ) (h_Lp : Lp ℝ 2 (outgoingMeasure ν)),
    Continuous h → (∃ M, ∀ w, |h w| ≤ M) →
    (h_Lp : outgoingHemisphere ν → ℝ) =ᵐ[outgoingMeasure ν] h →
    Continuous (P_pt h) ∧ (∃ M', ∀ v, |P_pt h v| ≤ M') ∧
      (P h_Lp : incomingHemisphere ν → ℝ) =ᵐ[incomingMeasure ν] P_pt h

/-- Specular wall reflection satisfies `IsClassicalWallReflection` (`‖ν‖ = 1`). -/
theorem isClassicalWallReflection_specular {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    IsClassicalWallReflection ν (specularReflectionOp hν)
      (fun h v ↦ h (hemisphereReflectionEquiv hν v)) where
  flux := isFluxConservingWallReflection_specularReflectionOp hν
  pos := isPositivityPreservingWall_specularReflectionOp hν
  map_zero := rfl
  map_sub _ _ _ _ _ _ := rfl
  regular h h_Lp hh_cont hh_bdd hh_ae := by
    obtain ⟨M, hM⟩ := hh_bdd
    have hrefl_cont : Continuous (hemisphereReflectionEquiv hν) := by
      have hs : Continuous (sphereReflectionMap hν) := by
        rw [sphereReflectionMap_def hν]
        exact ((Submodule.span ℝ {ν})ᗮ.reflection).isometry_unitSphereEquiv.continuous
      exact Continuous.subtype_mk
        ((hs.comp continuous_subtype_val).congr fun v ↦
          (coe_hemisphereReflectionEquiv_apply hν v).symm) _
    refine ⟨hh_cont.comp hrefl_cont, ⟨M, fun v ↦ hM _⟩, ?_⟩
    exact (specularReflectionOp_ae_eq hν h_Lp).trans
      ((measurePreserving_hemisphereReflectionEquiv hν).quasiMeasurePreserving.ae_eq_comp hh_ae)

/-- Maxwell diffuse wall reflection satisfies `IsClassicalWallReflection` (`1 ≤ n`, `‖ν‖ = 1`). -/
theorem isClassicalWallReflection_diffuse {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    IsClassicalWallReflection ν (diffuseReflectionOp ν)
      (fun h _ ↦ (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ *
        ∫ w : outgoingHemisphere ν, |⟪w.1.1, ν⟫_ℝ| * h w ∂outgoingMeasure ν) where
  flux := isFluxConservingWallReflection_diffuseReflectionOp hn hν
  pos := isPositivityPreservingWall_diffuseReflectionOp hn hν
  map_zero := by funext _; simp
  map_sub h₁ h₂ hh₁ hm₁ hh₂ hm₂ := by
    obtain ⟨M₁, hM₁⟩ := hm₁; obtain ⟨M₂, hM₂⟩ := hm₂
    have hw_mem : MemLp (fun w : outgoingHemisphere ν ↦ |⟪w.1.1, ν⟫_ℝ|) 2 (outgoingMeasure ν) :=
      MemLp.of_bound
        (((continuous_subtype_val.comp continuous_subtype_val).inner
          continuous_const).abs.aestronglyMeasurable)
        1 (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact (abs_real_inner_le_norm w.1.1 ν).trans_eq
            (by rw [mem_sphere_zero_iff_norm.mp w.1.2, hν, mul_one]))
    have hi₁ : Integrable (fun w : outgoingHemisphere ν ↦ |⟪w.1.1, ν⟫_ℝ| * h₁ w)
        (outgoingMeasure ν) := hw_mem.integrable_mul (memLp_two_of_cont_bdd_out hh₁ hM₁)
    have hi₂ : Integrable (fun w : outgoingHemisphere ν ↦ |⟪w.1.1, ν⟫_ℝ| * h₂ w)
        (outgoingMeasure ν) := hw_mem.integrable_mul (memLp_two_of_cont_bdd_out hh₂ hM₂)
    funext _
    have hsub : (fun w : outgoingHemisphere ν ↦ |⟪w.1.1, ν⟫_ℝ| * (h₁ w - h₂ w)) =
        fun w ↦ |⟪w.1.1, ν⟫_ℝ| * h₁ w - |⟪w.1.1, ν⟫_ℝ| * h₂ w := funext fun _ ↦ by ring
    rw [hsub, integral_sub hi₁ hi₂, mul_sub]
  regular h h_Lp hh_cont hh_bdd hh_ae := by
    set c : ℝ := (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ *
      ∫ w : outgoingHemisphere ν, |⟪w.1.1, ν⟫_ℝ| * h w ∂outgoingMeasure ν
    refine ⟨continuous_const, ⟨|c|, fun _ ↦ le_rfl⟩, ?_⟩
    have hinner : ⟪normalWeightOut ν, h_Lp⟫_ℝ =
        ∫ w : outgoingHemisphere ν, |⟪w.1.1, ν⟫_ℝ| * h w ∂outgoingMeasure ν :=
      (inner_normalWeightOut_eq_integral ν h_Lp).trans
        (integral_congr_ae (hh_ae.mono fun w hw ↦ by dsimp only; rw [hw]))
    have hc_eq : (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * ⟪normalWeightOut ν, h_Lp⟫_ℝ = c := by
      rw [hinner]
    filter_upwards [Lp.coeFn_smul c (constIn ν 1), constIn_ae_eq ν 1] with v hsm h1
    rw [diffuseReflectionOp_apply, hc_eq, hsm, Pi.smul_apply, smul_eq_mul, h1, mul_one]

/-- **Necessity of zero net normal flux for decaying reflective half-space solutions (under standard
Lean axioms)**: if `u` is a classical solution of `c₀ ⟪v, ν⟫ ∂_r u + σ (u - T_ℓ u) = src` on
`[0, ∞) × S^{n-1}` satisfying the reflective boundary condition
`u(0, v) = P_pt (u 0) v + h_in v` on `S⁺_ν` and `u(r, ·) → 0` in `L¹(S^{n-1})` as `r → ∞`, then
`∫_{r > 0} (∫_{S^{n-1}} src(r, v) dσ(v)) dr = -c₀ ∫_{S⁺_ν} ⟪v, ν⟫ h_in(v) dσ(v)`. -/
theorem integral_Ioi_source_eq_neg_wall_flux_of_reflective_bvp {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (c₀ σ : ℝ)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    {P_pt : (outgoingHemisphere ν → ℝ) → incomingHemisphere ν → ℝ}
    (hwall : IsClassicalWallReflection ν P P_pt)
    {src : ℝ → UnitSphere n → ℝ} {C_s γ_s : ℝ}
    (hsrc_cont : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.univ))
    (hγs : 0 < γ_s)
    (hsrc_bdd : ∀ r ≥ 0, ∀ v : UnitSphere n, |src r v| ≤ C_s * Real.exp (-γ_s * r))
    {h_in : incomingHemisphere ν → ℝ} (hh_cont : Continuous h_in) {M_h : ℝ}
    (hh_bdd : ∀ v, |h_in v| ≤ M_h)
    {u : ℝ → UnitSphere n → ℝ}
    (hu : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src u)
    (hbc : ∀ v : incomingHemisphere ν, u 0 v.1 = P_pt (fun w ↦ u 0 w.1) v + h_in v)
    (hdecay : Tendsto (fun r ↦ ∫ v : UnitSphere n, |u r v| ∂sphereMeasure n) atTop (𝓝 0)) :
    ∫ r in Set.Ioi (0 : ℝ), (∫ v : UnitSphere n, src r v ∂sphereMeasure n) =
      -c₀ * ∫ v : incomingHemisphere ν, ⟪v.1.1, ν⟫_ℝ * h_in v ∂incomingMeasure ν := by
  have : NeZero n := ⟨by omega⟩
  have hnorm0 : ∫ w : UnitSphere n, ℓ ‖w.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1 :=
    hnorm
  have hν_ne : ν ≠ 0 := fun h ↦ by simp [h] at hν
  obtain ⟨M_u, hMu⟩ := hu.bdd
  obtain ⟨M_K, hMK⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2)).bddAbove_image hℓ.abs.continuousOn
  have hTu_bdd : ∀ r ≥ 0, ∀ v : UnitSphere n,
      |turnAngleFun ℓ (u r) v| ≤ sphereArea n * max M_K 0 * max M_u 0 := fun r hr v ↦ by
    rw [turnAngleFun_apply, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (max M_K 0 * max M_u 0))
      (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |ℓ ‖v.1 - w.1‖| ≤ max M_K 0 := (hMK (Set.mem_image_of_mem _
        ⟨norm_nonneg _, (norm_sub_le v.1 w.1).trans (by
          rw [mem_sphere_zero_iff_norm.mp v.2, mem_sphere_zero_iff_norm.mp w.2]; norm_num)⟩)).trans
        (le_max_left _ _)
      exact mul_le_mul h1 ((hMu r hr w).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · rw [integral_const, smul_eq_mul, ← sphereArea_def, mul_assoc]
  have hflux_bal := integral_Ioi_source_eq_neg_boundary_flux_of_zero_mean_collision hν c₀
    (col := fun r v ↦ σ * (u r v - turnAngleFun ℓ (u r) v)) (src := src)
    hu.cont_pos
    (fun r hr ↦ continuous_const.mul ((hu.cont_pos r hr).sub
      (continuous_turnAngleFun hℓ (integrable_sphere_cont (hu.cont_pos r hr)))))
    (fun r hr ↦ (hsrc_cont.comp_continuous (Continuous.prodMk continuous_const continuous_id)
      fun _ ↦ ⟨hr.le, trivial⟩ : Continuous (fun v ↦ src r v)))
    (fun r hr ↦ by
      rw [integral_const_mul,
        integral_sub_turnAngleFun_eq_zero hℓ hnorm0 (integrable_sphere_cont (hu.cont_pos r hr)),
        mul_zero])
    hMu
    (fun r₀ hr₀ ↦ ⟨r₀ / 2, half_pos hr₀,
      |σ| * (max M_u 0 + sphereArea n * max M_K 0 * max M_u 0), fun r hr v ↦ by
        have hr_pos : 0 < r := by linarith [(abs_lt.mp hr).1]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add ((hMu r hr_pos.le v).trans (le_max_left _ _))
            (hTu_bdd r hr_pos.le v))) (abs_nonneg σ)⟩)
    (B := fun r ↦ C_s * Real.exp (-γ_s * r))
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγs) 0).const_mul C_s)
    (fun r hr v ↦ hsrc_bdd r hr.le v)
    hu.contWithinAt_zero
    hu.ray_ode
    (c_inf := 0)
    (by simpa only [sub_zero] using hdecay)
  have hint_u0 : Integrable (fun v : UnitSphere n ↦ ⟪v.1, ν⟫_ℝ * u 0 v) (sphereMeasure n) :=
    integrable_sphere_hemispheres hν_ne (M := max M_u 0)
      (fun v ↦ by
        rw [abs_mul]
        have hvn : |⟪v.1, ν⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm v.1 ν).trans_eq
          (by rw [mem_sphere_zero_iff_norm.mp v.2, hν, mul_one])
        exact mul_le_of_le_one_left (le_max_right _ _) hvn |>.trans'
          (mul_le_mul_of_nonneg_left ((hMu 0 le_rfl v).trans (le_max_left _ _)) (abs_nonneg _)))
      ((continuous_subtype_val.inner continuous_const).continuousOn.mul hu.contOn_in)
      ((continuous_subtype_val.inner continuous_const).continuousOn.mul hu.contOn_out)
  let u_out : outgoingHemisphere ν → ℝ := fun w ↦ u 0 w.1
  have hu_out_cont : Continuous u_out :=
    hu.contOn_out.comp_continuous continuous_subtype_val fun w ↦ w.2
  have hu_out_bdd : ∀ w, |u_out w| ≤ M_u := fun w ↦ hMu 0 le_rfl w.1
  let hm_out := memLp_two_of_cont_bdd_out hu_out_cont hu_out_bdd
  let u_out_Lp : Lp ℝ 2 (outgoingMeasure ν) := hm_out.toLp u_out
  obtain ⟨hP_cont, ⟨M_P, hMP⟩, hP_ae⟩ :=
    hwall.regular u_out u_out_Lp hu_out_cont ⟨M_u, hu_out_bdd⟩ hm_out.coeFn_toLp
  have hout_eq : ∫ w : outgoingHemisphere ν, ⟪w.1.1, ν⟫_ℝ * u 0 w.1 ∂outgoingMeasure ν =
      -⟪normalWeightOut ν, u_out_Lp⟫_ℝ := by
    rw [inner_normalWeightOut_eq_integral, ← integral_neg]
    exact integral_congr_ae (hm_out.coeFn_toLp.mono fun w hw ↦ by
      dsimp only [u_out] at hw ⊢
      rw [hw, abs_of_neg (mem_outgoingHemisphere_iff.mp w.2)]; ring)
  have hw_in_mem : MemLp (fun v : incomingHemisphere ν ↦ ⟪v.1.1, ν⟫_ℝ) 2 (incomingMeasure ν) :=
    MemLp.of_bound
      (((continuous_subtype_val.comp continuous_subtype_val).inner
        continuous_const).aestronglyMeasurable)
      1 (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm v.1.1 ν).trans_eq
          (by rw [mem_sphere_zero_iff_norm.mp v.1.2, hν, mul_one]))
  have hin_P : Integrable (fun v : incomingHemisphere ν ↦ ⟪v.1.1, ν⟫_ℝ * P_pt u_out v)
      (incomingMeasure ν) := hw_in_mem.integrable_mul (memLp_two_of_cont_bdd_in hP_cont hMP)
  have hin_h : Integrable (fun v : incomingHemisphere ν ↦ ⟪v.1.1, ν⟫_ℝ * h_in v)
      (incomingMeasure ν) := hw_in_mem.integrable_mul (memLp_two_of_cont_bdd_in hh_cont hh_bdd)
  have hin_eq : ∫ v : incomingHemisphere ν, ⟪v.1.1, ν⟫_ℝ * u 0 v.1 ∂incomingMeasure ν =
      ⟪normalWeightOut ν, u_out_Lp⟫_ℝ +
        ∫ v : incomingHemisphere ν, ⟪v.1.1, ν⟫_ℝ * h_in v ∂incomingMeasure ν := by
    have hcongr : (fun v : incomingHemisphere ν ↦ ⟪v.1.1, ν⟫_ℝ * u 0 v.1) =
        fun v ↦ ⟪v.1.1, ν⟫_ℝ * P_pt u_out v + ⟪v.1.1, ν⟫_ℝ * h_in v := funext fun v ↦ by
      rw [hbc v]; ring
    have hP_int : ∫ v : incomingHemisphere ν, ⟪v.1.1, ν⟫_ℝ * P_pt u_out v ∂incomingMeasure ν =
        ⟪normalWeightOut ν, u_out_Lp⟫_ℝ := by
      rw [← (isFluxConservingWallReflection_iff ν P).mp hwall.flux u_out_Lp,
        inner_normalWeightIn_eq_integral]
      exact integral_congr_ae (hP_ae.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv])
    rw [hcongr, integral_add hin_P hin_h, hP_int]
  rw [hflux_bal, integral_sphere_eq_add_hemispheres hν_ne hint_u0, hin_eq, hout_eq]
  ring

end KineticTransport
