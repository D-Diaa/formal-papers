module

public import PaperLib.Analysis.NonlinearParabolicRegularity.DirichletReflection

/-!
# Orthogonal 90°-Corner Mixed Dirichlet–Neumann Reflection Regularity

Under standard Lean axioms, double reflection across an orthogonal 90° corner (`{x k₁ = c₁}`
natural Neumann,
`{x k₂ = c₂}` zero or unit Dirichlet trace, `k₁ ≠ k₂`): first reflects evenly in `k₁` to a
half-ball, then oddly in `k₂` to the full ball, yielding `C¹` regularity and a `1/2`-Hölder
gradient up to the corner with both boundary conditions satisfied simultaneously.

## Main declarations

* `TauCeti.PDE.exists_corner_c1_holder_of_quarterBall`: double 90°-corner reflection regularity
  on the quarter-ball `{x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}` with natural Neumann condition on
  `{x k₁ = c₁}` and zero `L²`-strip Dirichlet trace on `{x k₂ = c₂}`.
* `TauCeti.PDE.exists_corner_c1_holder_of_quarterBall_right`: right-side counterpart on
  `{x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}` with natural Neumann condition on `{x k₁ = c₁}` and
  unit `L²`-strip Dirichlet trace on `{x k₂ = c₂}`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace TauCeti.PDE

noncomputable section

/-! ### Double 90°-corner reflection (Neumann on `k₁`, Dirichlet on `k₂`) -/

section CornerReflection

variable {m : ℕ}

/-- **Double 90°-corner reflection regularity** on a quarter-ball
`Q = {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}` with `k₁ ≠ k₂`, natural Neumann condition on
`{x k₁ = c₁}`, and zero Dirichlet trace on `{x k₂ = c₂}`: first reflects evenly in `k₁` to the
half-ball `{c₂ < x k₂}`, then oddly in `k₂` to `ball x₀ R`, yielding a `C¹` representative `g` on
`ball x₀ (R / 4)` with `1/2`-Hölder gradient satisfying both `g = 0` on `{x k₂ = c₂}` and
`gradient g x k₁ = 0` on `{x k₁ = c₁}`. -/
public theorem exists_corner_c1_holder_of_quarterBall
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c₁ c₂ M lam Lam : ℝ} {Ka : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) {k₁ k₂ : Fin (m + 1)} (hk : k₁ ≠ k₂)
    (hx₀₁ : x₀ k₁ = c₁) (hx₀₂ : x₀ k₂ = c₂)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_ell : UniformlyEllipticOn (ball x₀ R) A lam Lam)
    (hA_hol : HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
      (fun x => matrixBilinearForm (A x)) (ball x₀ R))
    (hA_bd₁ : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k₁ → A x k₁ j = 0 ∧ A x j k₁ = 0)
    (hA_bd₂ : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k₂ → A x k₂ j = 0 ∧ A x j k₂ = 0)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}))
    (hh_bdd : ∀ᵐ x ∂volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}, |h x| ≤ M)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_lp : MemLp w 2 (volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}))
    (hG_lp : MemLp G 2 (volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}))
    (hweak : HasWeakFDerivOn volume
      ⟨{x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂},
        isOpen_ball.inter ((isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous))⟩
      w (fun x => innerSL ℝ (G x)))
    (hweak_pde : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ {x ∈ ball x₀ R | c₂ < x k₂} →
      ∫ x in {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂},
          matrixBilinearForm (A x) (gradient φ x) (G x) =
        ∫ x in {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}, h x * φ x)
    (htr : Tendsto (fun δ : ℝ =>
      δ⁻¹ * ∫ x in {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂} ∩ {x | x k₂ < c₂ + δ}, w x ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 g (ball x₀ (R / 4)) ∧
      w =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ c₂ < x k₂})] g ∧
      G =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ c₂ < x k₂})] gradient g ∧
      HolderOnWith K ((1 / 2 : ℝ).toNNReal) (gradient g) (ball x₀ (R / 4)) ∧
      (∀ x ∈ ball x₀ (R / 4), x k₂ = c₂ → g x = 0) ∧
      (∀ x ∈ ball x₀ (R / 4), x k₁ = c₁ → gradient g x k₁ = 0) := by
  let V : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | c₂ < x k₂}
  let Q : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}
  have hV_open : IsOpen V :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous)
  have hV_sub : V ⊆ ball x₀ R := fun _ h => h.1
  have hV_inv : ∀ x, coordReflect k₁ c₁ x ∈ V ↔ x ∈ V := fun x => by
    simp only [V, mem_ofPred_eq, coordReflect_mem_ball_iff hx₀₁, coordReflect_apply_coord,
      ite_eq_right hk.symm]
  have hVp_eq : {x ∈ V | c₁ < x k₁} = Q := by
    ext x; simp only [V, Q, mem_ofPred_eq]; tauto
  let A₁ := fun x => if c₁ ≤ x k₁ then A x else A (coordReflect k₁ c₁ x)
  let w₁ := fun x => if c₁ ≤ x k₁ then w x else w (coordReflect k₁ c₁ x)
  let G₁ := fun x => if c₁ ≤ x k₁ then G x else coordReflectLin k₁ (G (coordReflect k₁ c₁ x))
  let h₁ := fun x => if c₁ ≤ x k₁ then h x else h (coordReflect k₁ c₁ x)
  have hA₁_ell : UniformlyEllipticOn (ball x₀ R) A₁ lam Lam :=
    uniformlyEllipticOn_evenReflect hx₀₁ hA_ell
  have hA₁_hol : HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
      (fun x => matrixBilinearForm (A₁ x)) (ball x₀ R) :=
    holderOnWith_matrixBilinearForm_evenReflect hx₀₁ hA_hol
  have hA₁_meas_V : AEStronglyMeasurable (fun x => matrixBilinearForm (A₁ x))
      (volume.restrict V) :=
    ((hA₁_hol.continuousOn (by rw [Real.toNNReal_pos]; norm_num)).mono hV_sub).aestronglyMeasurable
      hV_open.measurableSet
  have hA₁_bd₂ : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k₂ → A₁ x k₂ j = 0 ∧ A₁ x j k₂ = 0 := by
    intro x hx j hj
    by_cases hxk : c₁ ≤ x k₁
    · simpa only [A₁, ite_eq_left hxk] using hA_bd₂ x hx j hj
    · simpa only [A₁, ite_eq_right hxk] using
        hA_bd₂ _ ((coordReflect_mem_ball_iff hx₀₁ x).2 hx) j hj
  have hw_lp' : MemLp w 2 (volume.restrict {x ∈ V | c₁ < x k₁}) := by rwa [hVp_eq]
  have hG_lp' : MemLp G 2 (volume.restrict {x ∈ V | c₁ < x k₁}) := by rwa [hVp_eq]
  have hh_meas' : AEStronglyMeasurable h (volume.restrict {x ∈ V | c₁ < x k₁}) := by rwa [hVp_eq]
  have hh_bdd' : ∀ᵐ x ∂volume.restrict {x ∈ V | c₁ < x k₁}, |h x| ≤ M := by rwa [hVp_eq]
  have hw₁_lp : MemLp w₁ 2 (volume.restrict V) :=
    memLp_piecewise_reflect hR k₁ hV_open hV_sub hV_inv (ContinuousLinearMap.id ℝ ℝ) hw_lp'
  have hG₁_lp : MemLp G₁ 2 (volume.restrict V) :=
    memLp_piecewise_reflect hR k₁ hV_open hV_sub hV_inv
      (coordReflectLin k₁).toContinuousLinearMap hG_lp'
  obtain ⟨hh₁_meas0, hh₁_bdd0⟩ :=
    ae_meas_and_bdd_piecewise_reflect hR k₁ (by norm_num : |(1 : ℝ)| = 1) hV_open hV_sub hV_inv
      hh_meas' hh_bdd'
  have hh₁_meas : AEStronglyMeasurable h₁ (volume.restrict V) := by simpa [h₁] using hh₁_meas0
  have hh₁_bdd : ∀ᵐ x ∂volume.restrict V, |h₁ x| ≤ M := by simpa [h₁] using hh₁_bdd0
  have hweak' : HasWeakFDerivOn volume
      ⟨{x ∈ V | c₁ < x k₁}, hV_open.inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous)⟩
      w (fun x => innerSL ℝ (G x)) := by
    have heq_o : (⟨{x ∈ V | c₁ < x k₁}, hV_open.inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous)⟩ :
        Opens (EuclideanSpace ℝ (Fin (m + 1)))) =
        ⟨Q, isOpen_ball.inter ((isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous))⟩ :=
      TopologicalSpace.Opens.ext hVp_eq
    rwa [heq_o]
  have hweak₁ := hasWeakFDerivOn_evenReflect_open hR k₁ hV_open hV_sub hV_inv hw_lp' hG_lp' hweak'
  have hpde₁ := weak_pde_evenReflect_open hR hM k₁ hx₀₁ hV_open hV_sub hV_inv hA_ell hA₁_meas_V
    hA_bd₁ hG_lp' hh_meas' hh_bdd' (fun φ hφ hφc hts => by
      simpa only [hVp_eq] using hweak_pde φ hφ hφc hts)
  have htr₁ : Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in V ∩ {x | x k₂ < c₂ + δ}, w₁ x ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun δ : ℝ => 2 * (δ⁻¹ * ∫ x in Q ∩ {x | x k₂ < c₂ + δ}, w x ^ 2))
        (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using htr.const_mul (2 : ℝ)
    refine h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ _ => ?_)
    let Vδ := V ∩ {x | x k₂ < c₂ + δ}
    have hVδ_open : IsOpen Vδ :=
      hV_open.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous continuous_const)
    have hVδ_sub : Vδ ⊆ ball x₀ R := inter_subset_left.trans hV_sub
    have hVδ_inv : ∀ x, coordReflect k₁ c₁ x ∈ Vδ ↔ x ∈ Vδ := fun x => by
      simp only [Vδ, mem_inter_iff, hV_inv x, mem_ofPred_eq, coordReflect_apply_coord,
        ite_eq_right hk.symm]
    have hVδp_eq : {x ∈ Vδ | c₁ < x k₁} = Q ∩ {x | x k₂ < c₂ + δ} := by
      ext x; simp only [Vδ, V, Q, mem_inter_iff, mem_ofPred_eq]; tauto
    have hint_δ : IntegrableOn (fun x => w₁ x ^ 2) Vδ volume :=
      IntegrableOn.mono_set (MemLp.integrable_sq hw₁_lp) inter_subset_left
    have hsp := setIntegral_open_eq_half_add_reflect hR k₁ hVδ_open hVδ_sub hVδ_inv hint_δ
    have hcongr : ∫ x in {x ∈ Vδ | c₁ < x k₁}, (w₁ x ^ 2 + w₁ (coordReflect k₁ c₁ x) ^ 2) =
        2 * ∫ x in Q ∩ {x | x k₂ < c₂ + δ}, w x ^ 2 := by
      rw [hVδp_eq, ← integral_const_mul]
      refine setIntegral_congr_fun
        ((isOpen_ball.inter ((isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous))).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous continuous_const)).measurableSet
        fun x hx => ?_
      have hrx : ¬ c₁ ≤ coordReflect k₁ c₁ x k₁ := by
        rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.1.2.1]
      simp only [w₁, ite_eq_left hx.1.2.1.le, ite_eq_right hrx, coordReflect_invol]
      ring
    dsimp only
    change _ = δ⁻¹ * ∫ x in Vδ, w₁ x ^ 2
    rw [hsp, hcongr]
    ring
  -- Step 2: Apply Odd Reflection (2B) in coordinate `k₂` across `c₂`.
  obtain ⟨g, K, hg_c1, hwg₁, hGg₁, hK, hg_odd₂, hg_dir₂⟩ :=
    PaperLib.Analysis.NonlinearParabolicRegularity.exists_odd_c1_holder_of_halfBall_dirichlet
      hR hM (show (0 : ℝ≥0) < (1 / 2 : ℝ).toNNReal by norm_num)
      (show (1 / 2 : ℝ).toNNReal < 1 by norm_num) k₂ hx₀₂ hA₁_ell hA₁_hol hA₁_bd₂
      hh₁_meas hh₁_bdd hw₁_lp hG₁_lp hweak₁ hpde₁ htr₁
  let Q4 : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ c₂ < x k₂}
  have hQ4_open : IsOpen Q4 :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous))
  have hQ4_sub : Q4 ⊆ {x ∈ ball x₀ (R / 4) | c₂ < x k₂} := fun _ h => ⟨h.1, h.2.2⟩
  have hwg_Q : w =ᵐ[volume.restrict Q4] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ4_sub hwg₁,
      ae_restrict_mem hQ4_open.measurableSet] with x h1 hx
    simpa only [w₁, ite_eq_left hx.2.1.le] using h1
  have hGg_Q : G =ᵐ[volume.restrict Q4] gradient g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ4_sub hGg₁,
      ae_restrict_mem hQ4_open.measurableSet] with x h1 hx
    simpa only [G₁, ite_eq_left hx.2.1.le] using h1
  -- Deduce `g (coordReflect k₁ c₁ x) = g x` on all of `ball x₀ (R / 4)`, hence `∂_{k₁} g = 0`.
  have hg_even₁ : ∀ x ∈ ball x₀ (R / 4), g (coordReflect k₁ c₁ x) = g x := by
    let V4 : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ (R / 4) | c₂ < x k₂}
    have hV4_open : IsOpen V4 :=
      isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous)
    have hV4_even : ∀ x ∈ V4, g (coordReflect k₁ c₁ x) = g x := by
      have hpre4 : coordReflect k₁ c₁ ⁻¹' V4 = V4 := by
        ext x
        simp only [mem_preimage, V4, mem_ofPred_eq, coordReflect_mem_ball_iff hx₀₁,
          coordReflect_apply_coord, ite_eq_right hk.symm]
      have hmp4 := (coordReflect_measurePreserving k₁ c₁).restrict_preimage_emb
        (coordReflect_measurableEmbedding k₁ c₁) V4
      rw [hpre4] at hmp4
      have hcomp_ae : (fun x => w₁ (coordReflect k₁ c₁ x)) =ᵐ[volume.restrict V4]
          fun x => g (coordReflect k₁ c₁ x) := hmp4.quasiMeasurePreserving.ae_eq_comp hwg₁
      have hw₁_symm : (fun x => w₁ (coordReflect k₁ c₁ x)) =ᵐ[volume.restrict V4] w₁ := by
        have h0 : volume {x ∈ ball x₀ (R / 4) | x k₁ = c₁} = 0 :=
          volume_ball_inter_coord_eq_zero (by linarith) k₁ c₁
        have hae_ne : ∀ᵐ x ∂volume.restrict V4, x k₁ ≠ c₁ := by
          rw [ae_restrict_iff' hV4_open.measurableSet, ae_iff]
          exact measure_mono_null (fun x hx => by
            simp only [mem_ofPred_eq, not_imp, not_not] at hx
            exact ⟨hx.1.1, hx.2⟩) h0
        filter_upwards [hae_ne] with x hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hrx : c₁ ≤ coordReflect k₁ c₁ x k₁ := by
            rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith
          simp only [w₁, ite_eq_left hrx, ite_eq_right (not_le.2 hlt)]
        · have hrx : ¬ c₁ ≤ coordReflect k₁ c₁ x k₁ := by
            rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith
          simp only [w₁, ite_eq_right hrx, ite_eq_left hgt.le, coordReflect_invol]
      have hg_ae : (fun x => g (coordReflect k₁ c₁ x)) =ᵐ[volume.restrict V4] g :=
        (hcomp_ae.symm.trans hw₁_symm).trans hwg₁
      have hV4_sub : V4 ⊆ ball x₀ (R / 4) := fun _ h => h.1
      have hcont_c : ContinuousOn (fun x => g (coordReflect k₁ c₁ x)) V4 :=
        (hg_c1.continuousOn.mono hV4_sub).comp (coordReflect_continuous k₁ c₁).continuousOn
          fun x hx => ⟨(coordReflect_mem_ball_iff hx₀₁ x).2 hx.1, by
            rw [coordReflect_apply_coord, ite_eq_right hk.symm]; exact hx.2⟩
      exact eqOn_of_ae_eq_of_continuousOn_open hV4_open hcont_c
        (hg_c1.continuousOn.mono hV4_sub) hg_ae
    intro x hx
    rcases lt_trichotomy (x k₂) c₂ with hlt | heq | hgt
    · have hρ₂x : coordReflect k₂ c₂ x ∈ V4 :=
        ⟨(coordReflect_mem_ball_iff hx₀₂ x).2 hx, by
          rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith⟩
      have hρ₁x : coordReflect k₁ c₁ x ∈ ball x₀ (R / 4) := (coordReflect_mem_ball_iff hx₀₁ x).2 hx
      have h1 := hg_odd₂ (coordReflect k₁ c₁ x) hρ₁x
      have h2 := hg_odd₂ x hx
      have h3 := hV4_even (coordReflect k₂ c₂ x) hρ₂x
      rw [coordReflect_comm hk.symm c₂ c₁ x] at h1
      linarith
    · have hρ₁x : coordReflect k₁ c₁ x ∈ ball x₀ (R / 4) := (coordReflect_mem_ball_iff hx₀₁ x).2 hx
      rw [hg_dir₂ _ hρ₁x (by rw [coordReflect_apply_coord, ite_eq_right hk.symm]; exact heq),
        hg_dir₂ x hx heq]
    · exact hV4_even x ⟨hx, hgt⟩
  have hg_neumann₁ : ∀ x ∈ ball x₀ (R / 4), x k₁ = c₁ → gradient g x k₁ = 0 := by
    intro x hx hxk
    have hev : (fun y => g (coordReflect k₁ c₁ y)) =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hg_even₁
    have hdiff : DifferentiableAt ℝ g x :=
      (hg_c1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
    have hrx : coordReflect k₁ c₁ x = x := coordReflect_self_of_eq k₁ hxk
    have h1 := gradient_comp_coordReflect k₁ c₁ (hrx.symm ▸ hdiff)
    rw [hrx] at h1
    have h2 : gradient (fun y => g (coordReflect k₁ c₁ y)) x = gradient g x := by
      rw [gradient, hev.fderiv_eq]; rfl
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v k₁) (h2.symm.trans h1)
    rw [coordReflectLin_apply_coord, ite_eq_left rfl] at h3
    linarith
  exact ⟨g, K, hg_c1, hwg_Q, hGg_Q, hK, hg_dir₂, hg_neumann₁⟩

/-- Right-side counterpart of **double 90°-corner reflection regularity** on
`Q⁻ = {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}` with Neumann condition on `{x k₁ = c₁}` and
Dirichlet value `1` on `{x k₂ = c₂}`. -/
public theorem exists_corner_c1_holder_of_quarterBall_right
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c₁ c₂ M lam Lam : ℝ} {Ka : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) {k₁ k₂ : Fin (m + 1)} (hk : k₁ ≠ k₂)
    (hx₀₁ : x₀ k₁ = c₁) (hx₀₂ : x₀ k₂ = c₂)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_ell : UniformlyEllipticOn (ball x₀ R) A lam Lam)
    (hA_hol : HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
      (fun x => matrixBilinearForm (A x)) (ball x₀ R))
    (hA_bd₁ : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k₁ → A x k₁ j = 0 ∧ A x j k₁ = 0)
    (hA_bd₂ : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k₂ → A x k₂ j = 0 ∧ A x j k₂ = 0)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}))
    (hh_bdd : ∀ᵐ x ∂volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}, |h x| ≤ M)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_lp : MemLp w 2 (volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}))
    (hG_lp : MemLp G 2 (volume.restrict {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}))
    (hweak : HasWeakFDerivOn volume
      ⟨{x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂},
        isOpen_ball.inter ((isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous continuous_const))⟩
      w (fun x => innerSL ℝ (G x)))
    (hweak_pde : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ {x ∈ ball x₀ R | x k₂ < c₂} →
      ∫ x in {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂},
          matrixBilinearForm (A x) (gradient φ x) (G x) =
        ∫ x in {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}, h x * φ x)
    (htr : Tendsto (fun δ : ℝ =>
      δ⁻¹ * ∫ x in {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂} ∩ {x | c₂ - δ < x k₂}, (w x - 1) ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 g (ball x₀ (R / 4)) ∧
      w =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ x k₂ < c₂})] g ∧
      G =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ x k₂ < c₂})] gradient g ∧
      HolderOnWith K ((1 / 2 : ℝ).toNNReal) (gradient g) (ball x₀ (R / 4)) ∧
      (∀ x ∈ ball x₀ (R / 4), x k₂ = c₂ → g x = 1) ∧
      (∀ x ∈ ball x₀ (R / 4), x k₁ = c₁ → gradient g x k₁ = 0) := by
  let Qp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | c₁ < x k₁ ∧ c₂ < x k₂}
  let Qm : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ ball x₀ R | c₁ < x k₁ ∧ x k₂ < c₂}
  have hQp_open : IsOpen Qp :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous))
  have hQm_open : IsOpen Qm :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous continuous_const))
  have hpre : coordReflect k₂ c₂ ⁻¹' Qm = Qp := by
    ext x
    simp only [mem_preimage, Qm, Qp, mem_ofPred_eq, coordReflect_mem_ball_iff hx₀₂,
      coordReflect_apply_coord, ite_true, ite_eq_right hk]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩
  have hmp := (coordReflect_measurePreserving k₂ c₂).restrict_preimage_emb
    (coordReflect_measurableEmbedding k₂ c₂) Qm
  rw [hpre] at hmp
  let A' := fun x => A (coordReflect k₂ c₂ x)
  let w' := fun x => w (coordReflect k₂ c₂ x) - 1
  let G' := fun x => coordReflectLin k₂ (G (coordReflect k₂ c₂ x))
  let h' := fun x => h (coordReflect k₂ c₂ x)
  have hA'_ell : UniformlyEllipticOn (ball x₀ R) A' lam Lam := by
    obtain ⟨hlo, hle, _⟩ := uniformlyEllipticOn_iff.1 hA_ell
    exact uniformlyEllipticOn_iff.2 ⟨hlo, hle, fun x hx =>
      let hx' := (coordReflect_mem_ball_iff hx₀₂ x).2 hx
      ⟨hA_ell.lower_bound hx', hA_ell.upper_bound hx'⟩⟩
  have hA'_hol : HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
      (fun x => matrixBilinearForm (A' x)) (ball x₀ R) := fun x hx y hy => by
    simpa only [coordReflect_edist] using
      hA_hol _ ((coordReflect_mem_ball_iff hx₀₂ x).2 hx) _
        ((coordReflect_mem_ball_iff hx₀₂ y).2 hy)
  have hA'_bd₁ : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k₁ → A' x k₁ j = 0 ∧ A' x j k₁ = 0 :=
    fun x hx => hA_bd₁ _ ((coordReflect_mem_ball_iff hx₀₂ x).2 hx)
  have hA'_bd₂ : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k₂ → A' x k₂ j = 0 ∧ A' x j k₂ = 0 :=
    fun x hx => hA_bd₂ _ ((coordReflect_mem_ball_iff hx₀₂ x).2 hx)
  have hvol_Qp : volume Qp < ⊤ :=
    (measure_mono (show Qp ⊆ ball x₀ R from fun _ h => h.1)).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict Qp) := ⟨by simpa using hvol_Qp⟩
  have hw'_lp : MemLp w' 2 (volume.restrict Qp) :=
    (hw_lp.comp_measurePreserving hmp).sub (memLp_const 1)
  have hG'_lp : MemLp G' 2 (volume.restrict Qp) :=
    (coordReflectLin k₂).toContinuousLinearMap.comp_memLp' (hG_lp.comp_measurePreserving hmp)
  have hweak' : HasWeakFDerivOn volume ⟨Qp, hQp_open⟩ w' (fun x => innerSL ℝ (G' x)) := by
    have h0 :=
      PaperLib.Analysis.NonlinearParabolicRegularity.hasWeakFDerivOn_comp_coordReflect_sub_const
        k₂ c₂ 1 hQm_open hweak
    have heq_o : (⟨coordReflect k₂ c₂ ⁻¹' Qm,
        hQm_open.preimage (coordReflect_continuous k₂ c₂)⟩ :
        Opens (EuclideanSpace ℝ (Fin (m + 1)))) = ⟨Qp, hQp_open⟩ :=
      TopologicalSpace.Opens.ext hpre
    rwa [heq_o] at h0
  have hpde' : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ {x ∈ ball x₀ R | c₂ < x k₂} →
      ∫ x in Qp, matrixBilinearForm (A' x) (gradient φ x) (G' x) = ∫ x in Qp, h' x * φ x := by
    intro φ hφ hφc hts
    let ψ := fun y => φ (coordReflect k₂ c₂ y)
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (coordReflect_contDiff k₂ c₂)
    have hψ_cs : HasCompactSupport ψ := by
      simpa only [ψ, Function.comp_def, coordReflectHomeo_apply] using
        hφc.comp_homeomorph (coordReflectHomeo k₂ c₂)
    have hψ_ts : tsupport ψ ⊆ {x ∈ ball x₀ R | x k₂ < c₂} := by
      intro y hy
      have hmem := hts (closure_minimal
        (s := Function.support (fun z => φ (coordReflect k₂ c₂ z)))
        (t := coordReflect k₂ c₂ ⁻¹' tsupport φ) (fun z hz => subset_tsupport φ hz)
        ((isClosed_tsupport φ).preimage (coordReflect_continuous k₂ c₂)) hy)
      refine ⟨(coordReflect_mem_ball_iff hx₀₂ y).1 hmem.1, ?_⟩
      have h2 := hmem.2
      rw [coordReflect_apply_coord, ite_eq_left rfl] at h2
      linarith
    have hL : ∫ x in Qp, matrixBilinearForm (A' x) (gradient φ x) (G' x) =
        ∫ y in Qm, matrixBilinearForm (A y) (gradient ψ y) (G y) := by
      rw [← (coordReflect_measurePreserving k₂ c₂).setIntegral_preimage_emb
        (coordReflect_measurableEmbedding k₂ c₂)
        (fun y => matrixBilinearForm (A y) (gradient ψ y) (G y)) Qm, hpre]
      refine setIntegral_congr_fun hQp_open.measurableSet fun x hx => ?_
      change matrixBilinearForm (A (coordReflect k₂ c₂ x)) (gradient φ x)
          (coordReflectLin k₂ (G (coordReflect k₂ c₂ x))) =
        matrixBilinearForm (A (coordReflect k₂ c₂ x))
          (gradient (fun y => φ (coordReflect k₂ c₂ y)) (coordReflect k₂ c₂ x))
          (G (coordReflect k₂ c₂ x))
      rw [gradient_comp_coordReflect k₂ c₂ (hφ.differentiable (by simp) _), coordReflect_invol]
      conv_lhs => rw [← coordReflectLin_invol k₂ (gradient φ x)]
      exact matrixBilinearForm_coordReflectLin
        (hA_bd₂ _ ((coordReflect_mem_ball_iff hx₀₂ x).2 hx.1)) _ _
    have hR : ∫ x in Qp, h' x * φ x = ∫ y in Qm, h y * ψ y := by
      rw [← (coordReflect_measurePreserving k₂ c₂).setIntegral_preimage_emb
        (coordReflect_measurableEmbedding k₂ c₂) (fun y => h y * ψ y) Qm, hpre]
      refine setIntegral_congr_fun hQp_open.measurableSet fun x _ => by
        simp [h', ψ, coordReflect_invol]
    rw [hL, hR]
    exact hweak_pde ψ hψ_cd hψ_cs hψ_ts
  have htr' : Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in Qp ∩ {x | x k₂ < c₂ + δ}, w' x ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine htr.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ _ => ?_)
    congr 1
    have hpre_δ : coordReflect k₂ c₂ ⁻¹' (Qm ∩ {x | c₂ - δ < x k₂}) =
        Qp ∩ {x | x k₂ < c₂ + δ} := by
      ext x
      simp only [mem_preimage, mem_inter_iff, Qm, Qp, mem_ofPred_eq,
        coordReflect_mem_ball_iff hx₀₂, coordReflect_apply_coord, ite_true, ite_eq_right hk]
      constructor <;> intro ⟨⟨h1, h2, h3⟩, h4⟩ <;> exact ⟨⟨h1, h2, by linarith⟩, by linarith⟩
    rw [← hpre_δ]
    exact ((coordReflect_measurePreserving k₂ c₂).setIntegral_preimage_emb
      (coordReflect_measurableEmbedding k₂ c₂) (fun y => (w y - 1) ^ 2)
      (Qm ∩ {x | c₂ - δ < x k₂})).symm
  obtain ⟨g', K, hg'_c1, hwg', hGg', hK', hg'_dir₂, hg'_neu₁⟩ :=
    exists_corner_c1_holder_of_quarterBall hR hM hk hx₀₁ hx₀₂ hA'_ell hA'_hol hA'_bd₁ hA'_bd₂
      (hh_meas.comp_measurePreserving hmp) (hmp.quasiMeasurePreserving.ae hh_bdd)
      hw'_lp hG'_lp hweak' hpde' htr'
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => g' (coordReflect k₂ c₂ x) + 1
  have hg_c1 : ContDiffOn ℝ 1 g (ball x₀ (R / 4)) :=
    (hg'_c1.comp ((coordReflect_contDiff k₂ c₂).of_le (by simp)).contDiffOn
      fun x hx => (coordReflect_mem_ball_iff hx₀₂ x).2 hx).add contDiffOn_const
  have hgrad_g : ∀ x ∈ ball x₀ (R / 4),
      gradient g x = coordReflectLin k₂ (gradient g' (coordReflect k₂ c₂ x)) := fun x hx => by
    have hdiff' : DifferentiableAt ℝ g' (coordReflect k₂ c₂ x) :=
      (hg'_c1.contDiffAt (isOpen_ball.mem_nhds
        ((coordReflect_mem_ball_iff hx₀₂ x).2 hx))).differentiableAt one_ne_zero
    have hadd : gradient g x = gradient (fun y => g' (coordReflect k₂ c₂ y)) x := by
      have hd := (hdiff'.comp x (coordReflect_hasFDerivAt k₂ c₂ x).differentiableAt).hasFDerivAt
      rw [gradient, gradient]
      congr 1
      exact (hd.add_const (1 : ℝ)).fderiv
    rw [hadd, gradient_comp_coordReflect k₂ c₂ hdiff']
  have hpre4 : coordReflect k₂ c₂ ⁻¹' {x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ c₂ < x k₂} =
      {x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ x k₂ < c₂} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, coordReflect_mem_ball_iff hx₀₂,
      coordReflect_apply_coord, ite_true, ite_eq_right hk]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩
  have hmp4 := (coordReflect_measurePreserving k₂ c₂).restrict_preimage_emb
    (coordReflect_measurableEmbedding k₂ c₂) {x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ c₂ < x k₂}
  rw [hpre4] at hmp4
  have hQm4_open : IsOpen {x ∈ ball x₀ (R / 4) | c₁ < x k₁ ∧ x k₂ < c₂} :=
    isOpen_ball.inter ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous continuous_const))
  refine ⟨g, K, hg_c1, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hmp4.quasiMeasurePreserving.ae_eq_comp hwg'] with x hx
    simp only [w', Function.comp_apply, coordReflect_invol] at hx
    simp only [g]; linarith
  · filter_upwards [hmp4.quasiMeasurePreserving.ae_eq_comp hGg',
      ae_restrict_mem hQm4_open.measurableSet] with x hx hxm
    simp only [G', Function.comp_apply, coordReflect_invol] at hx
    rw [hgrad_g x hxm.1, ← hx, coordReflectLin_invol]
  · intro x hx y hy
    rw [hgrad_g x hx, hgrad_g y hy, (coordReflectLin k₂).isometry.edist_eq,
      ← coordReflect_edist k₂ c₂ x y]
    exact hK' _ ((coordReflect_mem_ball_iff hx₀₂ x).2 hx) _
      ((coordReflect_mem_ball_iff hx₀₂ y).2 hy)
  · intro x hx hxk
    simp only [g, coordReflect_self_of_eq k₂ hxk, hg'_dir₂ x hx hxk, zero_add]
  · intro x hx hxk
    rw [hgrad_g x hx, coordReflectLin_apply_coord, ite_eq_right hk]
    exact hg'_neu₁ _ ((coordReflect_mem_ball_iff hx₀₂ x).2 hx)
      (by rw [coordReflect_apply_coord, ite_eq_right hk]; exact hxk)

end CornerReflection

end

end TauCeti.PDE
