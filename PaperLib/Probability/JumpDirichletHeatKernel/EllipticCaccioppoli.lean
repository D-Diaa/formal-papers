module

public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticWeakSol

/-!
# Elliptic De Giorgi and Logarithmic Caccioppoli Inequalities

Proves the nonlocal elliptic De Giorgi Caccioppoli inequality (`elliptic_degiorgi_caccioppoli`)
and logarithmic Caccioppoli inequality (`elliptic_log_caccioppoli`) for bounded elliptic weak
solutions `IsEllipticWeakSol hadm D u_fn g_fn M_u M_g` of $(-\Delta)^{\alpha/2} u = g$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section EllipticCaccioppoli

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Elliptic De Giorgi Caccioppoli inequality**: for $w = s u_{\mathrm{fn}} + c$
($s \in \{1, -1\}$)
with $(u_{\mathrm{fn}}, g_{\mathrm{fn}})$ solving `IsEllipticWeakSol` on $D$, any nested balls
$B(x_0, r) \subset B(x_0, \rho) \subseteq B(x_0, R_{\mathrm{ext}}) \subseteq D$, truncation
$v(x) = \max(w(x) - k, 0)$ bounded a.e. by $M_{\mathrm{ext}}$ on $B(x_0, R_{\mathrm{ext}})$ with
exterior tail $\int_{B(x_0, R_{\mathrm{ext}})^c} v(y)\,J(x, y)\,dy \le T_{\mathrm{ext}}$ for
$x \in B(x_0, r')$ ($r' = (r + \rho)/2$), and $\eta = \mathrm{jphRadialCut}(x_0, r, r')$,
we have $\eta v \in \mathcal{F}(B(x_0, 2r'))$ and
$$\mathcal{E}_{B(x_0, 2r')}(\eta v, \eta v) \le
\frac{C}{\Phi((\rho - r)/2)}\int_{B(x_0, \rho)} v^2 +
2\left(\frac{C_{\mathrm{tail}} M_{\mathrm{ext}}}{\Phi((\rho - r)/2)} + T_{\mathrm{ext}} + M_g\right)
\int_{B(x_0, \rho)} v.$$ -/
theorem elliptic_degiorgi_caccioppoli (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail C_cut : ℝ} (hC_tail : 0 < C_tail) (hC_cut : 0 < C_cut)
    (htail : ∀ x {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
      ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
        C_tail / stableLikeScale β α r)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    {D : Set (EuclideanSpace ℝ (Fin d))} {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {M_u M_g : ℝ} (hsol : IsEllipticWeakSol hadm D u_fn g_fn M_u M_g)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R_ext s c k M_ext T_ext : ℝ}
    (hs : s = 1 ∨ s = -1) (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ ≤ R_ext)
    (hball_D : Metric.ball x₀ ρ ⊆ D) (hM_ext : 0 ≤ M_ext) (hT_ext : 0 ≤ T_ext)
    (hv_ext : ∀ᵐ y ∂volume,
      y ∈ Metric.ball x₀ R_ext → max (s * u_fn y + c - k) 0 ≤ M_ext)
    (hTail_bd : ∀ x ∈ Metric.ball x₀ ((r + ρ) / 2),
      ∫ y in (Metric.ball x₀ R_ext)ᶜ,
        max (s * u_fn y + c - k) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_ext) :
    let r' : ℝ := (r + ρ) / 2
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (s * u_fn x + c - k) 0
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * v x
    g ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r')) ∧
    (∀ x, |g x| ≤ M_u + |c - k|) ∧
    (∀ x, x ∉ Metric.ball x₀ r' → g x = 0) ∧
    nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g g ≤
      ((2 * C_tail + 10 * C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Metric.ball x₀ ρ, v x ^ 2) +
        2 * (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g) *
          (∫ x in Metric.ball x₀ ρ, v x) := by
  intro r' η v g
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y,
      stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ρ : r' < ρ := by dsimp only [r']; linarith
  have hr'_pos : 0 < r' := hr.trans hr_r'
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  have hr'_sub : r' - r = (ρ - r) / 2 := by dsimp only [r']; ring
  have hρ_sub : ρ - r' = (ρ - r) / 2 := by dsimp only [r']; ring
  have hΦ_pos : 0 < stableLikeScale β α ((ρ - r) / 2) :=
    stableLikeScale_pos β α hstep_pos
  obtain ⟨hη_lip, hη_bd, hη_zero, hη2_lip, hη2_bd, hη2_zero⟩ :=
    radialCutoff_sq_props_ell x₀ hr_r'
  let M_v : ℝ := M_u + |c - k|
  have hMv_nn : 0 ≤ M_v := add_nonneg hsol.M_u_nonneg (abs_nonneg _)
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ le_max_right _ _
  have hv_bd : ∀ x, v x ≤ M_v := fun x ↦ by
    dsimp only [v, M_v]
    refine max_le ?_ hMv_nn
    calc s * u_fn x + c - k
        ≤ |s * u_fn x + (c - k)| := by linarith [le_abs_self (s * u_fn x + (c - k))]
      _ ≤ |s * u_fn x| + |c - k| := abs_add_le _ _
      _ = |s| * |u_fn x| + |c - k| := by rw [abs_mul]
      _ = |u_fn x| + |c - k| := by rw [hs_abs, one_mul]
      _ ≤ M_u + |c - k| := add_le_add (hsol.u_bound x) le_rfl
  let F_v : ℝ → ℝ := fun a ↦ max (s * a + c - k) 0
  have hFv_meas : Measurable F_v :=
    (((measurable_const.mul measurable_id).add measurable_const).sub measurable_const).max
      measurable_const
  have hFv_lip : ∀ a ∈ Icc (-M_u) M_u, ∀ b ∈ Icc (-M_u) M_u,
      |F_v a - F_v b| ≤ 1 * |a - b| := fun a _ b _ ↦ by
    dsimp only [F_v]
    calc |max (s * a + c - k) 0 - max (s * b + c - k) 0|
        ≤ |(s * a + c - k) - (s * b + c - k)| :=
          abs_max_sub_max_le_abs (s * a + c - k) (s * b + c - k) 0
      _ = |s * (a - b)| := by congr 1; ring
      _ = 1 * |a - b| := by rw [abs_mul, hs_abs]
  have hFv_bd : ∀ a ∈ Icc (-M_u) M_u, |F_v a| ≤ M_v := fun a ha ↦ by
    dsimp only [F_v]; rw [abs_of_nonneg (le_max_right _ _)]
    have ha_abs : |a| ≤ M_u := abs_le.mpr ha
    have hsa : |s * a| ≤ M_u := by rw [abs_mul, hs_abs, one_mul]; exact ha_abs
    exact max_le (by linarith [le_abs_self (s * a), le_abs_self (c - k)]) hMv_nn
  have hg_reg := cutoff_comp_mem_domain_of_bounded hadm hr'_pos hη_lip hη_bd hη_zero
    hsol.M_u_nonneg hsol.u_bound hsol.u_dom zero_le_one hMv_nn hFv_meas hFv_lip hFv_bd
  have hφ_reg := cutoff_comp_mem_domain_of_bounded hadm hr'_pos hη2_lip hη2_bd hη2_zero
    hsol.M_u_nonneg hsol.u_bound hsol.u_dom zero_le_one hMv_nn hFv_meas hFv_lip hFv_bd
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x ^ 2 * v x
  have hg_dom : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r')) :=
    ⟨hg_reg.2.1.1, hg_reg.2.1.2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))⟩
  have hg_bd : ∀ x, |g x| ≤ M_v := fun x ↦ by
    dsimp only [g]; rw [abs_mul, abs_of_nonneg (hη_bd x).1, abs_of_nonneg (hv_nn x)]
    exact (mul_le_mul_of_nonneg_right (hη_bd x).2 (hv_nn x)).trans
      ((one_mul _).le.trans (hv_bd x))
  have hg_zero : ∀ x, x ∉ Metric.ball x₀ r' → g x = 0 := hg_reg.2.2
  refine ⟨hg_dom, hg_bd, hg_zero, ?_⟩
  have hφ_zero_ρ : ∀ x, x ∉ Metric.ball x₀ ρ → φ x = 0 := fun x hx ↦
    hφ_reg.2.2 x fun hm ↦ hx (Metric.ball_subset_ball hr'_ρ.le hm)
  have hweak := hsol.weak_eq (hr.trans hr_r' |>.trans hr'_ρ) hball_D hφ_reg.1 hφ_reg.2.1
    hφ_zero_ρ
  have hweak_prod : ∫ q, (φ q.1 - φ q.2) * (u_fn q.1 - u_fn q.2) *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
      2 * ∫ x, φ x * g_fn x := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hφ_reg.2.1 hsol.u_dom,
      Set.univ_prod_univ, setIntegral_univ] at hweak
    linarith
  have hpair_prod : ∫ q, (s * u_fn q.1 + c - (s * u_fn q.2 + c)) * (φ q.1 - φ q.2) *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
      2 * ∫ x, φ x * (s * g_fn x) := by
    have hrew : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (s * u_fn q.1 + c - (s * u_fn q.2 + c)) * (φ q.1 - φ q.2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2) =
        fun q ↦ s * ((φ q.1 - φ q.2) * (u_fn q.1 - u_fn q.2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2) := by
      ext q; ring
    have hrew2 : (fun x ↦ φ x * (s * g_fn x)) = fun x ↦ s * (φ x * g_fn x) := by
      ext x; ring
    rw [hrew, integral_const_mul, hweak_prod, hrew2, integral_const_mul]
    ring
  let Bρ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ ρ
  let Br' : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r'
  let BR : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ R_ext
  have hBρ_fin : volume Bρ ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hBr'_sub_Bρ : Br' ⊆ Bρ := Metric.ball_subset_ball hr'_ρ.le
  have hBρ_sub_BR : Bρ ⊆ BR := Metric.ball_subset_ball hρR
  let F_lhs : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (s * u_fn q.1 + c - (s * u_fn q.2 + c)) * (φ q.1 - φ q.2) *
      stableLikeJumpKernel β α ψ κ q.1 q.2
  have hF_lhs_int : Integrable F_lhs (volume.prod volume) := by
    have hrew : F_lhs = fun q ↦ s * ((φ q.1 - φ q.2) * (u_fn q.1 - u_fn q.2) *
        stableLikeJumpKernel β α ψ κ q.1 q.2) := by ext q; dsimp only [F_lhs]; ring
    rw [hrew]
    exact (integrable_dirichlet_bilinear_prod hadm hφ_reg.2.1 hsol.u_dom).const_mul s
  have hsplit := integral_ball_split_symm (B := Bρ) Metric.isOpen_ball.measurableSet hF_lhs_int
    (fun x y ↦ by dsimp only [F_lhs]; rw [hJ_symm y x]; ring)
    (fun x hx y hy ↦ by dsimp only [F_lhs]; rw [hφ_zero_ρ x hx, hφ_zero_ρ y hy]; ring)
  have hBρBρ_eq : ∫ q in Bρ ×ˢ Bρ, F_lhs q ∂(volume.prod volume) =
      2 * (∫ x, φ x * (s * g_fn x)) -
        2 * ∫ q in Bρ ×ˢ Bρᶜ, F_lhs q ∂(volume.prod volume) := by
    linarith [hpair_prod, hsplit]
  have hv_m : Measurable v := hFv_meas.comp hsol.u_dom.1
  have hv_int_Bρ : IntegrableOn v Bρ volume :=
    (integrableOn_const hBρ_fin (C := M_v)).mono' hv_m.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hv_nn x)]; exact hv_bd x)
  have hv2_int_Bρ : IntegrableOn (fun x ↦ v x ^ 2) Bρ volume :=
    (integrableOn_const hBρ_fin (C := M_v ^ 2)).mono' (hv_m.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hv_nn x) (hv_bd x) 2)
  have hg_src : 2 * ∫ x, φ x * (s * g_fn x) ≤ 2 * M_g * ∫ x in Bρ, v x := by
    have hsplit_g : ∫ x, φ x * (s * g_fn x) = ∫ x in Bρ, φ x * (s * g_fn x) := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Bρ
      · exact (Set.indicator_of_mem hx (fun x ↦ φ x * (s * g_fn x))).symm
      · dsimp only; rw [Set.indicator_of_notMem hx, hφ_zero_ρ x hx, zero_mul]
    rw [hsplit_g]
    have hiL : IntegrableOn (fun x ↦ φ x * (s * g_fn x)) Bρ volume :=
      (integrableOn_const hBρ_fin (C := M_v * M_g)).mono'
        ((hφ_reg.2.1.1).mul (measurable_const.mul hsol.g_meas)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul s (g_fn x), hs_abs, one_mul,
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (hv_nn x))]
          exact mul_le_mul ((mul_le_of_le_one_left (hv_nn x) (hη2_bd x).2).trans (hv_bd x))
            (hsol.g_bound x) (abs_nonneg _) hMv_nn)
    have hle : ∫ x in Bρ, φ x * (s * g_fn x) ≤ ∫ x in Bρ, M_g * v x := by
      refine setIntegral_mono_on hiL (hv_int_Bρ.const_mul M_g)
        Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      have hφ_nn : 0 ≤ φ x := mul_nonneg (sq_nonneg _) (hv_nn x)
      have hφ_le_v : φ x ≤ v x := mul_le_of_le_one_left (hv_nn x) (hη2_bd x).2
      have hsg_le : s * g_fn x ≤ M_g := by
        calc s * g_fn x ≤ |s * g_fn x| := le_abs_self _
          _ = 1 * |g_fn x| := by rw [abs_mul, hs_abs]
          _ ≤ M_g := by rw [one_mul]; exact hsol.g_bound x
      calc φ x * (s * g_fn x) ≤ φ x * M_g := mul_le_mul_of_nonneg_left hsg_le hφ_nn
        _ ≤ v x * M_g := mul_le_mul_of_nonneg_right hφ_le_v hsol.M_g_nonneg
        _ = M_g * v x := mul_comm _ _
    rw [integral_const_mul] at hle
    linarith
  obtain ⟨hcut_int, hcut_le⟩ := integral_ball_cutoff_sq_bound (x₀ := x₀) (ρ := ρ)
    hadm hcut_e hη_lip hη_bd hstep_pos (hv_m.pow_const 2) (fun x _ ↦ sq_nonneg _)
    (fun x _ ↦ pow_le_pow_left₀ (hv_nn x) (hv_bd x) 2)
  have h1_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Bρ ×ˢ Bρ) (volume.prod volume) :=
    hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))
  have h2_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      v q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Bρ ×ˢ Bρ) (volume.prod volume) := by
    have hmp := Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hpre : Bρ ×ˢ Bρ = Prod.swap ⁻¹' (Bρ ×ˢ Bρ) := by ext ⟨x, y⟩; simp
    have hswap : IntegrableOn
        ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2) ∘ Prod.swap)
        (Bρ ×ˢ Bρ) (volume.prod volume) := by
      rw [hpre]
      exact (hmp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr h1_int
    refine hswap.congr_fun (fun q _ ↦ ?_)
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [hJ_symm q.2 q.1]; ring
  have h2_eq : ∫ q in Bρ ×ˢ Bρ,
        v q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) =
      ∫ q in Bρ ×ˢ Bρ,
        v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    have hmp := Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hpre : Bρ ×ˢ Bρ = Prod.swap ⁻¹' (Bρ ×ˢ Bρ) := by ext ⟨x, y⟩; simp
    calc ∫ q in Bρ ×ˢ Bρ,
          v q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume)
        = ∫ q in Bρ ×ˢ Bρ,
            (v (Prod.swap q).1 ^ 2 * (η (Prod.swap q).1 - η (Prod.swap q).2) ^ 2 *
              stableLikeJumpKernel β α ψ κ (Prod.swap q).1 (Prod.swap q).2)
            ∂(volume.prod volume) :=
          setIntegral_congr_fun
            (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
            fun q _ ↦ by dsimp only [Prod.swap]; rw [hJ_symm q.2 q.1]; ring
      _ = ∫ q in Bρ ×ˢ Bρ,
            v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
            ∂(volume.prod volume) := by
          conv_lhs => rw [hpre]
          exact hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
            (fun q ↦ v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
            (Bρ ×ˢ Bρ)
  have hcut_symm : ∫ q in Bρ ×ˢ Bρ,
        (v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
         v q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ∂(volume.prod volume) ≤
      (4 * C_cut / stableLikeScale β α ((ρ - r) / 2)) * ∫ x in Bρ, v x ^ 2 := by
    rw [integral_add h1_int h2_int, h2_eq]
    have hmono : ∫ q in Bρ ×ˢ Bρ,
          v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) ≤
        ∫ q in Bρ ×ˢ Set.univ,
          v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) :=
      setIntegral_mono_set hcut_int
        (ae_of_all _ fun q ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hJ_nn q.1 q.2))
        (Set.prod_mono Subset.rfl (subset_univ _)).eventuallySubset
    have hLr : ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2 = 1 := by
      rw [hr'_sub, inv_mul_cancel₀ hstep_pos.ne', one_pow]
    have hK_eq : C_cut * (1 + ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2) /
        stableLikeScale β α ((ρ - r) / 2) =
        2 * C_cut / stableLikeScale β α ((ρ - r) / 2) := by
      rw [hLr]; ring
    change ∫ q in Bρ ×ˢ Set.univ,
        v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) ≤
        C_cut * (1 + ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2) /
        stableLikeScale β α ((ρ - r) / 2) * ∫ x in Bρ, v x ^ 2 at hcut_le
    rw [hK_eq] at hcut_le
    have h4c : 4 * C_cut / stableLikeScale β α ((ρ - r) / 2) =
        2 * (2 * C_cut / stableLikeScale β α ((ρ - r) / 2)) := by ring
    rw [h4c]
    linarith
  have hdiag_lb : (∫ q in Bρ ×ˢ Bρ,
        (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) -
      (2 * C_cut / stableLikeScale β α ((ρ - r) / 2)) * (∫ x in Bρ, v x ^ 2) ≤
      ∫ q in Bρ ×ˢ Bρ, F_lhs q ∂(volume.prod volume) := by
    have hg_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (Bρ ×ˢ Bρ) (volume.prod volume) :=
      hg_reg.2.1.2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))
    have hsum_int : IntegrableOn
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * (v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 *
              stableLikeJumpKernel β α ψ κ q.1 q.2 +
            v q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (Bρ ×ˢ Bρ) (volume.prod volume) :=
      (h1_int.add h2_int).const_mul (1 / 2 : ℝ)
    have hdiff_int : IntegrableOn
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 -
          (1 / 2 : ℝ) * (v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 *
              stableLikeJumpKernel β α ψ κ q.1 q.2 +
            v q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (Bρ ×ˢ Bρ) (volume.prod volume) :=
      hg_int.sub hsum_int
    have hmono := setIntegral_mono_on hdiff_int hF_lhs_int.integrableOn
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun q _ ↦ by
      have hdg := degiorgi_pair_lower (s * u_fn q.1 + c) (s * u_fn q.2 + c) k (η q.1) (η q.2)
      have hmul := mul_le_mul_of_nonneg_right hdg (hJ_nn q.1 q.2)
      change _ ≤ F_lhs q
      dsimp only [F_lhs, g, v, φ] at hmul ⊢
      linarith
    change ∫ q in Bρ ×ˢ Bρ,
        ((g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 -
        (1 / 2 : ℝ) * (v q.1 ^ 2 * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 +
          v q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
        ∂(volume.prod volume) ≤
      ∫ q in Bρ ×ˢ Bρ, F_lhs q ∂(volume.prod volume) at hmono
    rw [integral_sub hg_int hsum_int, integral_const_mul] at hmono
    have h4c : 4 * C_cut / stableLikeScale β α ((ρ - r) / 2) =
        2 * (2 * C_cut / stableLikeScale β α ((ρ - r) / 2)) := by ring
    rw [h4c] at hcut_symm
    linarith
  -- Exterior term on `Bρ × Bρᶜ`.
  have hext_lb : -((M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext) *
        ∫ x in Bρ, v x) ≤
      ∫ q in Bρ ×ˢ Bρᶜ, F_lhs q ∂(volume.prod volume) := by
    have hdom_w : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (Bρ ×ˢ Bρᶜ) (volume.prod volume) := by
      have hsep := integrable_separated_mul_jumpKernel hadm hr'_ρ hMv_nn hMv_nn
        (hη2_lip.continuous.measurable.mul hv_m)
        (hv_m.indicator Metric.isOpen_ball.measurableSet.compl)
        (fun x ↦ by
          dsimp only [Pi.mul_apply]
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hv_nn x))]
          exact (mul_le_of_le_one_left (hv_nn x) (hη2_bd x).2).trans (hv_bd x))
        (fun y ↦ by
          by_cases hy : y ∈ Bρᶜ
          · rw [Set.indicator_of_mem hy, abs_of_nonneg (hv_nn y)]; exact hv_bd y
          · rw [Set.indicator_of_notMem hy, abs_zero]; exact hMv_nn)
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hη2_zero x hx, zero_mul])
        (fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _)
      refine hsep.integrableOn.congr_fun (fun q hq ↦ ?_)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
      dsimp only [Pi.mul_apply]
      rw [Set.indicator_of_mem hq.2]; ring
    have hpt_ext : ∀ q ∈ Bρ ×ˢ Bρᶜ,
        -(v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2) ≤ F_lhs q := by
      intro q hq
      have hy' : q.2 ∉ Br' := fun hm ↦ hq.2 (hBr'_sub_Bρ hm)
      have hF_eq : F_lhs q = (s * u_fn q.1 + c - (s * u_fn q.2 + c)) * (η q.1 ^ 2 * v q.1) *
          stableLikeJumpKernel β α ψ κ q.1 q.2 := by
        dsimp only [F_lhs, φ]; rw [hη2_zero q.2 hy', zero_mul, sub_zero]
      rw [hF_eq]
      have hpt : -(v q.2 * (η q.1 ^ 2 * v q.1)) ≤
          (s * u_fn q.1 + c - (s * u_fn q.2 + c)) * (η q.1 ^ 2 * v q.1) := by
        rcases le_or_gt (s * u_fn q.1 + c - k) 0 with h1 | h1
        · have hv1 : v q.1 = 0 := max_eq_right h1
          simp [hv1]
        · have hv1 : v q.1 = s * u_fn q.1 + c - k := max_eq_left h1.le
          have hsub : -(v q.2) ≤ s * u_fn q.1 + c - (s * u_fn q.2 + c) := by
            have hle : s * u_fn q.2 + c - k ≤ v q.2 := le_max_left _ _
            linarith
          have hnn : 0 ≤ η q.1 ^ 2 * v q.1 := mul_nonneg (sq_nonneg _) (hv_nn q.1)
          linarith [mul_le_mul_of_nonneg_right hsub hnn]
      have hmul := mul_le_mul_of_nonneg_right hpt (hJ_nn q.1 q.2)
      linarith
    have hneg_le : -(∫ q in Bρ ×ˢ Bρᶜ,
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume)) ≤
        ∫ q in Bρ ×ˢ Bρᶜ, F_lhs q ∂(volume.prod volume) := by
      rw [← integral_neg]
      exact setIntegral_mono_on hdom_w.neg hF_lhs_int.integrableOn
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl) hpt_ext
    have hsplit_c : Bρᶜ = (BR \ Bρ) ∪ BRᶜ := by
      ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
      by_cases hR : y ∈ BR <;> by_cases hρm : y ∈ Bρ
      · simp [hR, hρm]
      · simp [hR, hρm]
      · exact absurd (hBρ_sub_BR hρm) hR
      · simp [hR, hρm]
    have hprod_split : Bρ ×ˢ Bρᶜ = (Bρ ×ˢ (BR \ Bρ)) ∪ (Bρ ×ˢ BRᶜ) := by
      rw [hsplit_c, Set.prod_union]
    have hdisj_c : Disjoint (Bρ ×ˢ (BR \ Bρ)) (Bρ ×ˢ BRᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2.1
    have hpart1 : ∫ q in Bρ ×ˢ (BR \ Bρ),
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) ≤
        (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2)) * ∫ x in Bρ, v x := by
      have hdom1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2)
          ((volume.restrict Bρ).prod (volume.restrict (BR \ Bρ))) := by
        rw [Measure.prod_restrict]
        exact hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy ↦ hy.2)
      rw [← Measure.prod_restrict, integral_prod _ hdom1, ← integral_const_mul]
      refine setIntegral_mono_on hdom1.integral_prod_left (hv_int_Bρ.const_mul _)
        Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      by_cases hx' : x ∈ Br'
      · obtain ⟨ht_int, ht_le⟩ := htail x hstep_pos
        have hsub_y : BR \ Bρ ⊆ (Metric.ball x ((ρ - r) / 2))ᶜ := fun y hy hm ↦ by
          apply hy.2; rw [Metric.mem_ball] at hx' hm ⊢; linarith [dist_triangle y x x₀]
        have hmeas_y : Measurable (fun y ↦
            v y * (η x ^ 2 * v x) * stableLikeJumpKernel β α ψ κ x y) :=
          (hv_m.mul measurable_const).mul (hJ_meas.comp (measurable_const.prodMk measurable_id))
        have hv_ae : ∀ᵐ y ∂(volume.restrict (BR \ Bρ)),
            y ∈ Metric.ball x₀ R_ext → v y ≤ M_ext := ae_restrict_of_ae hv_ext
        have hstep1 : ∫ y in BR \ Bρ,
              v y * (η x ^ 2 * v x) * stableLikeJumpKernel β α ψ κ x y ≤
            ∫ y in BR \ Bρ, (M_ext * v x) * stableLikeJumpKernel β α ψ κ x y := by
          refine setIntegral_mono_ae_restrict
            (((ht_int.mono_set hsub_y).const_mul (M_v * M_v)).mono'
              hmeas_y.aestronglyMeasurable
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hv_nn y)
                  (mul_nonneg (sq_nonneg _) (hv_nn x))) (hJ_nn x y))]
                have hle1 : v y * (η x ^ 2 * v x) ≤ M_v * M_v :=
                  mul_le_mul (hv_bd y) ((mul_le_of_le_one_left (hv_nn x) (hη2_bd x).2).trans
                    (hv_bd x)) (mul_nonneg (sq_nonneg _) (hv_nn x)) hMv_nn
                exact mul_le_mul_of_nonneg_right hle1 (hJ_nn x y)))
            ((ht_int.mono_set hsub_y).const_mul (M_ext * v x)) ?_
          filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff
            Metric.isOpen_ball.measurableSet), hv_ae] with y hy hvm
          have hle1 : v y * (η x ^ 2 * v x) ≤ M_ext * v x :=
            mul_le_mul (hvm hy.1) (mul_le_of_le_one_left (hv_nn x) (hη2_bd x).2)
              (mul_nonneg (sq_nonneg _) (hv_nn x)) hM_ext
          exact mul_le_mul_of_nonneg_right hle1 (hJ_nn x y)
        rw [integral_const_mul] at hstep1
        have hinner := hstep1.trans (mul_le_mul_of_nonneg_left
          ((setIntegral_mono_set ht_int (ae_of_all _ fun y ↦ hJ_nn x y)
            hsub_y.eventuallySubset).trans ht_le)
          (mul_nonneg hM_ext (hv_nn x)))
        exact hinner.trans_eq (by ring)
      · have hzero : ∫ y in BR \ Bρ,
            v y * (η x ^ 2 * v x) * stableLikeJumpKernel β α ψ κ x y = 0 :=
          setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y _ ↦ by
            rw [hη2_zero x hx', zero_mul, mul_zero, zero_mul])
        rw [hzero]
        exact mul_nonneg (div_nonneg (mul_nonneg hM_ext hC_tail.le) hΦ_pos.le) (hv_nn x)
    have hpart2 : ∫ q in Bρ ×ˢ BRᶜ,
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) ≤
        T_ext * ∫ x in Bρ, v x := by
      have hdom2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2)
          ((volume.restrict Bρ).prod (volume.restrict BRᶜ)) := by
        rw [Measure.prod_restrict]
        exact hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy hm ↦ hy (hBρ_sub_BR hm))
      rw [← Measure.prod_restrict, integral_prod _ hdom2, ← integral_const_mul]
      refine setIntegral_mono_on hdom2.integral_prod_left (hv_int_Bρ.const_mul T_ext)
        Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      by_cases hx' : x ∈ Br'
      · have hpull : ∫ y in BRᶜ,
              v y * (η x ^ 2 * v x) * stableLikeJumpKernel β α ψ κ x y =
            (η x ^ 2 * v x) * ∫ y in BRᶜ, v y * stableLikeJumpKernel β α ψ κ x y := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet.compl fun y _ ↦ by ring
        rw [hpull]
        calc (η x ^ 2 * v x) * ∫ y in BRᶜ, v y * stableLikeJumpKernel β α ψ κ x y
            ≤ (η x ^ 2 * v x) * T_ext :=
              mul_le_mul_of_nonneg_left (hTail_bd x hx') (mul_nonneg (sq_nonneg _) (hv_nn x))
          _ ≤ v x * T_ext :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hv_nn x) (hη2_bd x).2) hT_ext
          _ = T_ext * v x := mul_comm _ _
      · have hzero : ∫ y in BRᶜ,
            v y * (η x ^ 2 * v x) * stableLikeJumpKernel β α ψ κ x y = 0 :=
          setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y _ ↦ by
            rw [hη2_zero x hx', zero_mul, mul_zero, zero_mul])
        rw [hzero]; exact mul_nonneg hT_ext (hv_nn x)
    have hsum_w : ∫ q in Bρ ×ˢ Bρᶜ,
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) =
        (∫ q in Bρ ×ˢ (BR \ Bρ),
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume)) +
        ∫ q in Bρ ×ˢ BRᶜ,
          v q.2 * (η q.1 ^ 2 * v q.1) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [hprod_split, setIntegral_union hdisj_c
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
        (hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy ↦ hy.2))
        (hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy hm ↦ hy (hBρ_sub_BR hm)))]
    linarith [hneg_le, hsum_w, hpart1, hpart2]
  have hdb := dirichletForm_doubleBall_le_split hadm htail hr'_ρ hg_reg.2.1 hg_zero hg_bd
  rw [hρ_sub] at hdb
  have hg2_le_v2 : ∫ x in Br', g x ^ 2 ≤ ∫ x in Bρ, v x ^ 2 := by
    calc ∫ x in Br', g x ^ 2 ≤ ∫ x in Br', v x ^ 2 := by
          refine setIntegral_mono_on
            ((hv2_int_Bρ.mono_set hBr'_sub_Bρ).mono'
              ((hη_lip.continuous.measurable.mul hv_m).pow_const 2).aestronglyMeasurable
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                dsimp only [g]; rw [mul_pow]
                exact mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2))
            (hv2_int_Bρ.mono_set hBr'_sub_Bρ) Metric.isOpen_ball.measurableSet fun x _ ↦ by
              dsimp only [g]; rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2
      _ ≤ ∫ x in Bρ, v x ^ 2 :=
          setIntegral_mono_set hv2_int_Bρ (ae_of_all _ fun _ ↦ sq_nonneg _)
            hBr'_sub_Bρ.eventuallySubset
  have htail_g : (2 * C_tail / stableLikeScale β α ((ρ - r) / 2)) * ∫ x in Br', g x ^ 2 ≤
      (2 * C_tail / stableLikeScale β α ((ρ - r) / 2)) * ∫ x in Bρ, v x ^ 2 :=
    mul_le_mul_of_nonneg_left hg2_le_v2 (div_nonneg (by positivity) hΦ_pos.le)
  have h_half_comb : (∫ q in Bρ ×ˢ Bρ,
        (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) ≤
      ((2 * C_cut + 8 * C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Bρ, v x ^ 2) +
        2 * (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g) *
          (∫ x in Bρ, v x) := by
    have hcut_pos : (0 : ℝ) ≤ (8 * C_cut / stableLikeScale β α ((ρ - r) / 2)) *
        ∫ x in Bρ, v x ^ 2 :=
      mul_nonneg (div_nonneg (by positivity) hΦ_pos.le)
        (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
    have h4c : ((2 * C_cut + 8 * C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Bρ, v x ^ 2) +
        2 * (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g) *
          (∫ x in Bρ, v x) =
      (2 * C_cut / stableLikeScale β α ((ρ - r) / 2)) * (∫ x in Bρ, v x ^ 2) +
        (8 * C_cut / stableLikeScale β α ((ρ - r) / 2)) * (∫ x in Bρ, v x ^ 2) +
        2 * ((M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext) *
          (∫ x in Bρ, v x)) + 2 * M_g * (∫ x in Bρ, v x) := by ring
    rw [h4c]; linarith [hBρBρ_eq, hg_src, hdiag_lb, hext_lb]
  have h_final : nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g g ≤
      ((2 * C_tail + 10 * C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Bρ, v x ^ 2) +
        2 * (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g) *
          (∫ x in Bρ, v x) := by
    have hrw : (2 * C_tail + 10 * C_cut) / stableLikeScale β α ((ρ - r) / 2) =
        2 * C_tail / stableLikeScale β α ((ρ - r) / 2) +
          (2 * C_cut + 8 * C_cut) / stableLikeScale β α ((ρ - r) / 2) := by ring
    rw [hrw]; linarith [hdb, htail_g, h_half_comb]
  exact h_final

/-- **Elliptic logarithmic Caccioppoli inequality**: for $w = s u_{\mathrm{fn}} + c$
($s \in \{1, -1\}$) nonnegative a.e. on $B(x_0, R_k) \subseteq D$, shifted positivity
$\bar w = \max(w + \varepsilon_0, \varepsilon_0)$ ($\varepsilon_0 > 0$), inner ball
$B(x_0, r_{\mathrm{in}}) \subset B(x_0, r_{\mathrm{cut}}) \subset B(x_0, R_k)$ with
exterior negative-part tail bound
$\int_{B(x_0, R_k)^c} \max(-w(y), 0)\,J(x, y)\,dy \le T_{\mathrm{neg}}$ on
$B(x_0, r_{\mathrm{cut}})$, we have
$$\frac{1}{16}\iint_{B(x_0, r_{\mathrm{in}}) \times B(x_0, r_{\mathrm{in}})}
(\log \bar w(x) - \log \bar w(y))^2\,J(x, y)\,dx\,dy \le
\left(\frac{8 C_{\mathrm{cut}}}{\Phi(r_{\mathrm{cut}} - r_{\mathrm{in}})} +
\frac{2 C_{\mathrm{tail}}}{\Phi(R_k - r_{\mathrm{cut}})} +
\frac{2(T_{\mathrm{neg}} + M_g)}{\varepsilon_0}\right)\,|B(x_0, r_{\mathrm{cut}})|.$$ -/
theorem elliptic_log_caccioppoli (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail C_cut : ℝ} (_hC_tail : 0 < C_tail) (_hC_cut : 0 < C_cut)
    (htail : ∀ x {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
      ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
        C_tail / stableLikeScale β α r)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    {D : Set (EuclideanSpace ℝ (Fin d))} {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {M_u M_g : ℝ} (hsol : IsEllipticWeakSol hadm D u_fn g_fn M_u M_g)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r_in r_cut R_k s c ε₀ T_neg : ℝ}
    (hs : s = 1 ∨ s = -1) (hr_in : 0 < r_in) (hrcut : r_in < r_cut) (hcRk : r_cut < R_k)
    (hball_D : Metric.ball x₀ r_cut ⊆ D) (hε₀ : 0 < ε₀) (_hT_neg : 0 ≤ T_neg)
    (hw_nn : ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ R_k → 0 ≤ s * u_fn x + c)
    (hTail_neg : ∀ x ∈ Metric.ball x₀ r_cut,
      ∫ y in (Metric.ball x₀ R_k)ᶜ,
        max (-(s * u_fn y + c)) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_neg) :
    let w_bar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (s * u_fn x + c + ε₀) ε₀
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ r_in ×ˢ Metric.ball x₀ r_in) (volume.prod volume) ∧
    (1 / 16 : ℝ) * ∫ q in Metric.ball x₀ r_in ×ˢ Metric.ball x₀ r_in,
        (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
      (8 * C_cut / stableLikeScale β α (r_cut - r_in) +
        2 * C_tail / stableLikeScale β α (R_k - r_cut) +
        2 * (T_neg + M_g) / ε₀) * volume.real (Metric.ball x₀ r_cut) := by
  intro w_bar
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y,
      stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  have hr_cut_pos : 0 < r_cut := hr_in.trans hrcut
  have hstep_pos : 0 < r_cut - r_in := sub_pos.mpr hrcut
  have hRk_step_pos : 0 < R_k - r_cut := sub_pos.mpr hcRk
  have hΦ_pos : 0 < stableLikeScale β α (r_cut - r_in) := stableLikeScale_pos β α hstep_pos
  have hΦ_Rk_pos : 0 < stableLikeScale β α (R_k - r_cut) :=
    stableLikeScale_pos β α hRk_step_pos
  let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r_in r_cut
  obtain ⟨hη_lip, hη_bd, hη_zero, hη2_lip, hη2_bd, hη2_zero⟩ :=
    radialCutoff_sq_props_ell x₀ hrcut
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  let F_log : ℝ → ℝ := fun a ↦ (max (s * a + c + ε₀) ε₀)⁻¹
  have hF_meas : Measurable F_log :=
    (((measurable_const.mul measurable_id).add measurable_const).add
      measurable_const |>.max measurable_const).inv
  have hF_lip : ∀ a ∈ Icc (-M_u) M_u, ∀ b ∈ Icc (-M_u) M_u,
      |F_log a - F_log b| ≤ ε₀⁻¹ ^ 2 * |a - b| := fun a _ b _ ↦ by
    dsimp only [F_log]
    have ha_pos : ε₀ ≤ max (s * a + c + ε₀) ε₀ := le_max_right _ _
    have hb_pos : ε₀ ≤ max (s * b + c + ε₀) ε₀ := le_max_right _ _
    have ha0 : 0 < max (s * a + c + ε₀) ε₀ := hε₀.trans_le ha_pos
    have hb0 : 0 < max (s * b + c + ε₀) ε₀ := hε₀.trans_le hb_pos
    rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_of_pos (mul_pos ha0 hb0)]
    have hnum : |max (s * b + c + ε₀) ε₀ - max (s * a + c + ε₀) ε₀| ≤ |a - b| := by
      calc |max (s * b + c + ε₀) ε₀ - max (s * a + c + ε₀) ε₀|
          ≤ |(s * b + c + ε₀) - (s * a + c + ε₀)| :=
            (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
        _ = |s * (b - a)| := by congr 1; ring
        _ = |a - b| := by rw [abs_mul, hs_abs, one_mul, abs_sub_comm]
    have hden : ε₀ ^ 2 ≤ max (s * a + c + ε₀) ε₀ * max (s * b + c + ε₀) ε₀ := by
      rw [sq]; exact mul_le_mul ha_pos hb_pos hε₀.le ha0.le
    calc |max (s * b + c + ε₀) ε₀ - max (s * a + c + ε₀) ε₀| /
          (max (s * a + c + ε₀) ε₀ * max (s * b + c + ε₀) ε₀)
        ≤ |a - b| / ε₀ ^ 2 := div_le_div₀ (abs_nonneg _) hnum (sq_pos_of_pos hε₀) hden
      _ = ε₀⁻¹ ^ 2 * |a - b| := by rw [inv_pow, div_eq_inv_mul]
  have hF_bd : ∀ a ∈ Icc (-M_u) M_u, |F_log a| ≤ ε₀⁻¹ := fun a _ ↦ by
    dsimp only [F_log]
    have ha_pos : ε₀ ≤ max (s * a + c + ε₀) ε₀ := le_max_right _ _
    rw [abs_of_nonneg (inv_nonneg.mpr (hε₀.le.trans ha_pos))]
    exact inv_anti₀ hε₀ ha_pos
  have hφ_reg := cutoff_comp_mem_domain_of_bounded hadm hr_cut_pos hη2_lip hη2_bd hη2_zero
    hsol.M_u_nonneg hsol.u_bound hsol.u_dom (sq_nonneg _) (inv_nonneg.mpr hε₀.le)
    hF_meas hF_lip hF_bd
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x ^ 2 / w_bar x
  have hφ_eq : φ = fun x ↦ η x ^ 2 * F_log (u_fn x) := by
    ext x; dsimp only [φ, F_log, w_bar]; rw [div_eq_mul_inv]
  have hφ_l2 : MemLp φ 2 volume := hφ_eq ▸ hφ_reg.1
  have hφ_dom : φ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    hφ_eq ▸ hφ_reg.2.1
  have hφ_zero : ∀ x, x ∉ Metric.ball x₀ r_cut → φ x = 0 := fun x hx ↦ by
    rw [hφ_eq]; exact hφ_reg.2.2 x hx
  have hwbar_ge : ∀ x, ε₀ ≤ w_bar x := fun x ↦ le_max_right _ _
  have hwbar_pos : ∀ x, 0 < w_bar x := fun x ↦ hε₀.trans_le (hwbar_ge x)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ div_nonneg (sq_nonneg _) (hwbar_pos x).le
  have hφ_bd : ∀ x, φ x ≤ ε₀⁻¹ := fun x ↦ by
    dsimp only [φ, η]; rw [div_eq_mul_inv]
    exact (mul_le_mul (hη2_bd x).2 (inv_anti₀ hε₀ (hwbar_ge x))
      (inv_nonneg.mpr (hwbar_pos x).le) zero_le_one).trans_eq (one_mul _)
  have hweak := hsol.weak_eq hr_cut_pos hball_D hφ_l2 hφ_dom hφ_zero
  let F_neg : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    -(s * u_fn q.1 + c - (s * u_fn q.2 + c)) * (φ q.1 - φ q.2) *
      stableLikeJumpKernel β α ψ κ q.1 q.2
  have hF_neg_int : Integrable F_neg (volume.prod volume) := by
    have hrew : F_neg = fun q ↦ (-s) * ((φ q.1 - φ q.2) * (u_fn q.1 - u_fn q.2) *
        stableLikeJumpKernel β α ψ κ q.1 q.2) := by ext q; dsimp only [F_neg]; ring
    rw [hrew]
    exact (integrable_dirichlet_bilinear_prod hadm hφ_dom hsol.u_dom).const_mul (-s)
  have hF_neg_eq : ∫ q, F_neg q ∂(volume.prod volume) = (-2 * s) * ∫ x, φ x * g_fn x := by
    have hrew : F_neg = fun q ↦ (-s) * ((φ q.1 - φ q.2) * (u_fn q.1 - u_fn q.2) *
        stableLikeJumpKernel β α ψ κ q.1 q.2) := by ext q; dsimp only [F_neg]; ring
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hφ_dom hsol.u_dom,
      Set.univ_prod_univ, setIntegral_univ] at hweak
    rw [hrew, integral_const_mul]
    calc (-s) * ∫ q, (φ q.1 - φ q.2) * (u_fn q.1 - u_fn q.2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)
        = (-2 * s) * ((1 / 2 : ℝ) * ∫ q, (φ q.1 - φ q.2) * (u_fn q.1 - u_fn q.2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) := by ring
      _ = (-2 * s) * ∫ x, φ x * g_fn x := by rw [hweak]
  let Bin : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r_in
  let Bcut : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r_cut
  let BRk : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ R_k
  have hBcut_fin : volume Bcut ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hBin_sub_Bcut : Bin ⊆ Bcut := Metric.ball_subset_ball hrcut.le
  have hBcut_sub_BRk : Bcut ⊆ BRk := Metric.ball_subset_ball hcRk.le
  have hφ_zero_Rk : ∀ x, x ∉ BRk → φ x = 0 :=
    fun x hx ↦ hφ_zero x fun hm ↦ hx (hBcut_sub_BRk hm)
  have hsplit := integral_ball_split_symm (B := BRk) Metric.isOpen_ball.measurableSet hF_neg_int
    (fun x y ↦ by dsimp only [F_neg]; rw [hJ_symm y x]; ring)
    (fun x hx y hy ↦ by dsimp only [F_neg]; rw [hφ_zero_Rk x hx, hφ_zero_Rk y hy]; ring)
  have hg_src : (-2 * s) * ∫ x, φ x * g_fn x ≤
      (2 * M_g / ε₀) * volume.real Bcut := by
    have hsplit_g : ∫ x, φ x * g_fn x = ∫ x in Bcut, φ x * g_fn x := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Bcut
      · exact (Set.indicator_of_mem hx (fun x ↦ φ x * g_fn x)).symm
      · dsimp only; rw [Set.indicator_of_notMem hx, hφ_zero x hx, zero_mul]
    rw [hsplit_g, ← integral_const_mul]
    have hiL : IntegrableOn (fun x ↦ (-2 * s) * (φ x * g_fn x)) Bcut volume :=
      (integrableOn_const hBcut_fin (C := 2 * (ε₀⁻¹ * M_g))).mono'
        ((measurable_const.mul (hφ_dom.1.mul hsol.g_meas))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, show |-2| = (2 : ℝ) by norm_num,
            hs_abs, mul_one, abs_of_nonneg (hφ_nn x)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hφ_bd x) (hsol.g_bound x)
            (abs_nonneg _) (inv_nonneg.mpr hε₀.le)) zero_le_two)
    have hle := setIntegral_mono_on hiL (integrableOn_const hBcut_fin (C := 2 * M_g / ε₀))
      Metric.isOpen_ball.measurableSet fun x _ ↦ by
        calc (-2 * s) * (φ x * g_fn x) ≤ |(-2 * s) * (φ x * g_fn x)| := le_abs_self _
          _ = 2 * (φ x * |g_fn x|) := by
              rw [abs_mul, abs_mul, abs_mul, show |-2| = (2 : ℝ) by norm_num, hs_abs, mul_one,
                abs_of_nonneg (hφ_nn x)]
          _ ≤ 2 * (ε₀⁻¹ * M_g) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hφ_bd x) (hsol.g_bound x) (abs_nonneg _)
                (inv_nonneg.mpr hε₀.le)) zero_le_two
          _ = 2 * M_g / ε₀ := by ring
    rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real Bcut)] at hle
    exact hle
  -- Exterior term `2 * ∫_{BRk × BRkᶜ} F_neg`.
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ s * u_fn x + c
  let M_w : ℝ := M_u + |c|
  have hMw_nn : 0 ≤ M_w := add_nonneg hsol.M_u_nonneg (abs_nonneg _)
  have hw_m : Measurable w := (measurable_const.mul hsol.u_dom.1).add measurable_const
  have hw_bd : ∀ x, |w x| ≤ M_w := fun x ↦ by
    dsimp only [w, M_w]
    calc |s * u_fn x + c| ≤ |s * u_fn x| + |c| := abs_add_le _ _
      _ = 1 * |u_fn x| + |c| := by rw [abs_mul, hs_abs]
      _ ≤ M_u + |c| := by linarith [hsol.u_bound x]
  have hext_lb : -((2 * (C_tail / stableLikeScale β α (R_k - r_cut) + T_neg / ε₀)) *
        volume.real Bcut) ≤
      2 * ∫ q in BRk ×ˢ BRkᶜ, F_neg q ∂(volume.prod volume) := by
    have hdom_w1 : IntegrableOn
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          max (-w q.2) 0 * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (BRk ×ˢ BRkᶜ) (volume.prod volume) := by
      have hsep := integrable_separated_mul_jumpKernel hadm hcRk (inv_nonneg.mpr hε₀.le) hMw_nn
        hφ_dom.1
        ((hw_m.neg.max measurable_const).indicator Metric.isOpen_ball.measurableSet.compl)
        (fun x ↦ by rw [abs_of_nonneg (hφ_nn x)]; exact hφ_bd x)
        (fun y ↦ by
          by_cases hy : y ∈ BRkᶜ
          · rw [Set.indicator_of_mem hy, abs_of_nonneg (le_max_right _ _)]
            have hny : -w y ≤ M_w := by linarith [neg_le_abs (w y), hw_bd y]
            exact max_le hny hMw_nn
          · rw [Set.indicator_of_notMem hy, abs_zero]; exact hMw_nn)
        hφ_zero
        (fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _)
      refine hsep.integrableOn.congr_fun (fun q hq ↦ ?_)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
      dsimp only
      rw [Set.indicator_of_mem (show q.2 ∈ (Metric.ball x₀ R_k)ᶜ from hq.2), Pi.neg_apply]
      ring
    have hdom_w2 : IntegrableOn
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (BRk ×ˢ BRkᶜ) (volume.prod volume) := by
      have hsep := integrable_separated_mul_jumpKernel hadm hcRk zero_le_one zero_le_one
        hη2_lip.continuous.measurable
        (measurable_const.indicator Metric.isOpen_ball.measurableSet.compl)
        (fun x ↦ by rw [abs_of_nonneg (hη2_bd x).1]; exact (hη2_bd x).2)
        (fun y ↦ by
          by_cases hy : y ∈ BRkᶜ
          · rw [Set.indicator_of_mem hy, abs_one]
          · rw [Set.indicator_of_notMem hy, abs_zero]; exact zero_le_one)
        hη2_zero
        (fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _)
      refine hsep.integrableOn.congr_fun (fun q hq ↦ ?_)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
      dsimp only
      rw [Set.indicator_of_mem (show q.2 ∈ (Metric.ball x₀ R_k)ᶜ from hq.2), mul_one]
    have hw_ae1 : ∀ᵐ q ∂((volume.prod volume).restrict (BRk ×ˢ BRkᶜ)), 0 ≤ w q.1 := by
      rw [← Measure.prod_restrict]
      exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict BRk)
        (ν := volume.restrict BRkᶜ)).ae
        (by
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
            ae_restrict_of_ae hw_nn] with x hx hfx
          exact hfx hx)
    have hpt_ext : ∀ᵐ q ∂((volume.prod volume).restrict (BRk ×ˢ BRkᶜ)),
        -(max (-w q.2) 0 * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) ≤ F_neg q := by
      filter_upwards [hw_ae1, ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl)] with q hw1 hq
      have hy' : q.2 ∉ Bcut := fun hm ↦ hq.2 (hBcut_sub_BRk hm)
      have hF_eq : F_neg q =
          (w q.2 - w q.1) * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
        dsimp only [F_neg, w]; rw [hφ_zero q.2 hy', sub_zero]; ring
      rw [hF_eq]
      have hwb1 : w_bar q.1 = w q.1 + ε₀ := by
        dsimp only [w_bar, w]; exact max_eq_left (by linarith)
      have h_pos1 : w q.1 * φ q.1 ≤ η q.1 ^ 2 := by
        dsimp only [φ]; rw [hwb1]
        have hpos : 0 < w q.1 + ε₀ := by linarith
        calc w q.1 * (η q.1 ^ 2 / (w q.1 + ε₀))
            = (w q.1 / (w q.1 + ε₀)) * η q.1 ^ 2 := by ring
          _ ≤ 1 * η q.1 ^ 2 :=
              mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr (by linarith)) (sq_nonneg _)
          _ = η q.1 ^ 2 := one_mul _
      have h_neg2 : -(max (-w q.2) 0 * φ q.1) ≤ w q.2 * φ q.1 := by
        have h1 : -(max (-w q.2) 0) ≤ w q.2 := by
          have : -w q.2 ≤ max (-w q.2) 0 := le_max_left _ _
          linarith
        calc -(max (-w q.2) 0 * φ q.1) = -(max (-w q.2) 0) * φ q.1 := by ring
          _ ≤ w q.2 * φ q.1 := mul_le_mul_of_nonneg_right h1 (hφ_nn q.1)
      have hcomb : -(max (-w q.2) 0 * φ q.1 + η q.1 ^ 2) ≤ (w q.2 - w q.1) * φ q.1 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb (hJ_nn q.1 q.2)
      linarith
    have hneg_le : -(∫ q in BRk ×ˢ BRkᶜ,
          (max (-w q.2) 0 * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
            η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume)) ≤
        ∫ q in BRk ×ˢ BRkᶜ, F_neg q ∂(volume.prod volume) := by
      rw [← integral_neg]
      exact setIntegral_mono_ae_restrict (hdom_w1.add hdom_w2).neg
        hF_neg_int.integrableOn hpt_ext
    have hset_eq : BRk ×ˢ BRkᶜ = Bcut ×ˢ BRkᶜ ∪ (BRk \ Bcut) ×ˢ BRkᶜ := by
      rw [← Set.union_prod, Set.union_sdiff_cancel hBcut_sub_BRk]
    have hdisj : Disjoint (Bcut ×ˢ BRkᶜ) ((BRk \ Bcut) ×ˢ BRkᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1
    have hmeas_c : MeasurableSet ((BRk \ Bcut) ×ˢ BRkᶜ) :=
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet).prod
        Metric.isOpen_ball.measurableSet.compl
    have hsub_eq1 : ∫ q in BRk ×ˢ BRkᶜ, max (-w q.2) 0 * φ q.1 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
        ∫ q in Bcut ×ˢ BRkᶜ,
          max (-w q.2) 0 * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) := by
      have hzero : ∫ q in (BRk \ Bcut) ×ˢ BRkᶜ,
            max (-w q.2) 0 * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2
            ∂(volume.prod volume) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
        rw [hφ_zero q.1 hq.1.2, mul_zero, zero_mul]
      rw [hset_eq, setIntegral_union hdisj hmeas_c
        (hdom_w1.mono_set (Set.prod_mono hBcut_sub_BRk Subset.rfl))
        (hdom_w1.mono_set (Set.prod_mono Set.sdiff_subset Subset.rfl)), hzero, add_zero]
    have hsub_eq2 : ∫ q in BRk ×ˢ BRkᶜ,
          η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
        ∫ q in Bcut ×ˢ BRkᶜ,
          η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
      have hzero : ∫ q in (BRk \ Bcut) ×ˢ BRkᶜ,
            η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
        rw [hη2_zero q.1 hq.1.2, zero_mul]
      rw [hset_eq, setIntegral_union hdisj hmeas_c
        (hdom_w2.mono_set (Set.prod_mono hBcut_sub_BRk Subset.rfl))
        (hdom_w2.mono_set (Set.prod_mono Set.sdiff_subset Subset.rfl)), hzero, add_zero]
    have hprod_int1 : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          max (-w q.2) 0 * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ((volume.restrict Bcut).prod (volume.restrict BRkᶜ)) := by
      rw [Measure.prod_restrict]
      exact hdom_w1.mono_set (Set.prod_mono hBcut_sub_BRk Subset.rfl)
    have hcut_bd1 : ∫ q in Bcut ×ˢ BRkᶜ,
          max (-w q.2) 0 * φ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) ≤
        (T_neg / ε₀) * volume.real Bcut := by
      rw [← Measure.prod_restrict, integral_prod _ hprod_int1]
      have hle := setIntegral_mono_on hprod_int1.integral_prod_left
        (integrableOn_const hBcut_fin (C := T_neg / ε₀))
        Metric.isOpen_ball.measurableSet fun x hx ↦ by
          have hpull : ∫ y in BRkᶜ,
                max (-w y) 0 * φ x * stableLikeJumpKernel β α ψ κ x y =
              φ x * ∫ y in BRkᶜ, max (-w y) 0 * stableLikeJumpKernel β α ψ κ x y := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet.compl fun y _ ↦ by ring
          rw [hpull]
          calc φ x * ∫ y in BRkᶜ, max (-w y) 0 * stableLikeJumpKernel β α ψ κ x y
              ≤ ε₀⁻¹ * T_neg := mul_le_mul (hφ_bd x) (hTail_neg x hx)
                (setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl fun y _ ↦
                  mul_nonneg (le_max_right _ _) (hJ_nn x y))
                (inv_nonneg.mpr hε₀.le)
            _ = T_neg / ε₀ := by ring
      rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real Bcut)] at hle
      exact hle
    have hprod_int2 : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ((volume.restrict Bcut).prod (volume.restrict BRkᶜ)) := by
      rw [Measure.prod_restrict]
      exact hdom_w2.mono_set (Set.prod_mono hBcut_sub_BRk Subset.rfl)
    have hcut_bd2 : ∫ q in Bcut ×ˢ BRkᶜ,
          η q.1 ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
        (C_tail / stableLikeScale β α (R_k - r_cut)) * volume.real Bcut := by
      rw [← Measure.prod_restrict, integral_prod _ hprod_int2]
      have hle := setIntegral_mono_on hprod_int2.integral_prod_left
        (integrableOn_const hBcut_fin (C := C_tail / stableLikeScale β α (R_k - r_cut)))
        Metric.isOpen_ball.measurableSet fun x hx ↦ by
          obtain ⟨ht_int, ht_le⟩ := htail x hRk_step_pos
          have hsub_y : BRkᶜ ⊆ (Metric.ball x (R_k - r_cut))ᶜ := fun y hy hm ↦ by
            apply hy; rw [Metric.mem_ball] at hx hm ⊢; linarith [dist_triangle y x x₀]
          have hpull : ∫ y in BRkᶜ, η x ^ 2 * stableLikeJumpKernel β α ψ κ x y =
              η x ^ 2 * ∫ y in BRkᶜ, stableLikeJumpKernel β α ψ κ x y := by
            rw [← integral_const_mul]
          rw [hpull]
          have hJ_int_le : ∫ y in BRkᶜ, stableLikeJumpKernel β α ψ κ x y ≤
              C_tail / stableLikeScale β α (R_k - r_cut) :=
            (setIntegral_mono_set ht_int (ae_of_all _ fun y ↦ hJ_nn x y)
              hsub_y.eventuallySubset).trans ht_le
          calc η x ^ 2 * ∫ y in BRkᶜ, stableLikeJumpKernel β α ψ κ x y
              ≤ 1 * (C_tail / stableLikeScale β α (R_k - r_cut)) :=
                mul_le_mul (hη2_bd x).2 hJ_int_le
                  (setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl fun y _ ↦ hJ_nn x y)
                  zero_le_one
            _ = C_tail / stableLikeScale β α (R_k - r_cut) := one_mul _
      rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real Bcut)] at hle
      exact hle
    rw [integral_add hdom_w1 hdom_w2, hsub_eq1, hsub_eq2] at hneg_le
    linarith
  -- Cutoff energy bound on `BRk × BRk`.
  obtain ⟨hcut_int, hcut_le⟩ := integral_ball_cutoff_sq_bound (x₀ := x₀) (ρ := r_cut)
    hadm hcut_e hη_lip hη_bd hstep_pos (measurable_const (a := (1 : ℝ)))
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  have hcut_symm : ∫ q in BRk ×ˢ BRk,
        (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
      (4 * C_cut / stableLikeScale β α (r_cut - r_in)) * volume.real Bcut := by
    have hF_eta_int : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (volume.prod volume) := by
      have hcd := cutoff_mem_dirichletDomain_univ hadm hη_lip hη_bd hη_zero
      rw [← integrableOn_univ]; simpa only [Set.univ_prod_univ] using hcd.2
    have hmono_univ : ∫ q in BRk ×ˢ BRk, (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
        ∫ q, (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
      (setIntegral_mono_set hF_eta_int.integrableOn
        (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))
        (subset_univ _).eventuallySubset).trans_eq setIntegral_univ
    have hsplit_eta := integral_ball_split_symm (B := Bcut) Metric.isOpen_ball.measurableSet
      hF_eta_int (fun x y ↦ by rw [hJ_symm y x]; ring)
      (fun x hx y hy ↦ by
        dsimp only [η]
        rw [hη_zero x hx, hη_zero y hy, sub_self, zero_pow two_ne_zero, zero_mul])
    have hhalf_le : ∫ q in Bcut ×ˢ Bcutᶜ,
          (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) +
        ∫ q in Bcut ×ˢ Bcut,
          (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
        ∫ q in Bcut ×ˢ Set.univ, (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
      have hdisj : Disjoint (Bcut ×ˢ Bcutᶜ) (Bcut ×ˢ Bcut) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      have hu : Bcut ×ˢ Bcutᶜ ∪ Bcut ×ˢ Bcut = Bcut ×ˢ Set.univ := by
        ext ⟨x, y⟩
        simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true]; tauto
      rw [← setIntegral_union hdisj
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
        hF_eta_int.integrableOn hF_eta_int.integrableOn, hu]
    have hcut_univ : ∫ q in Bcut ×ˢ Set.univ, (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
        (2 * C_cut / stableLikeScale β α (r_cut - r_in)) * volume.real Bcut := by
      have heq1 : ∫ q in Bcut ×ˢ Set.univ, 1 * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
          ∫ q in Bcut ×ˢ Set.univ, (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
        setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)
          fun _ _ ↦ by ring
      have heq2 : ∫ _ in Bcut, (1 : ℝ) = volume.real Bcut := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      have hLr : (((r_cut - r_in)⁻¹ : ℝ) * (r_cut - r_in)) ^ 2 = 1 := by
        rw [inv_mul_cancel₀ hstep_pos.ne', one_pow]
      change ∫ q in Bcut ×ˢ Set.univ, 1 * (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤ _ at hcut_le
      rw [heq1, heq2] at hcut_le; erw [hLr] at hcut_le
      have hring : C_cut * (1 + 1) / stableLikeScale β α (r_cut - r_in) * volume.real Bcut =
          2 * C_cut / stableLikeScale β α (r_cut - r_in) * volume.real Bcut := by ring
      rwa [hring] at hcut_le
    have hnn1 : 0 ≤ ∫ q in Bcut ×ˢ Bcut, (η q.1 - η q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
        fun q _ ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)
    have hnn2 : 0 ≤ ∫ q in Bcut ×ˢ Bcutᶜ, (η q.1 - η q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl)
        fun q _ ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)
    have h4c : 4 * C_cut / stableLikeScale β α (r_cut - r_in) * volume.real Bcut =
        2 * (2 * C_cut / stableLikeScale β α (r_cut - r_in) * volume.real Bcut) := by ring
    rw [h4c]; linarith
  -- Apply `log_pair_lower` a.e. on `BRk × BRk`.
  let G_log : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
  have hlog_dom_bound : ∀ x y, (Real.log (w_bar x) - Real.log (w_bar y)) ^ 2 ≤
      ε₀⁻¹ ^ 2 * (w x - w y) ^ 2 := fun x y ↦ by
    have hlin : |Real.log (w_bar x) - Real.log (w_bar y)| ≤ ε₀⁻¹ * |w x - w y| := by
      have h1 : |Real.log (w_bar x) - Real.log (w_bar y)| ≤ ε₀⁻¹ * |w_bar x - w_bar y| := by
        rcases le_total (w_bar x) (w_bar y) with hxy | hyx
        · have hlog := Real.log_le_sub_one_of_pos (div_pos (hwbar_pos y) (hwbar_pos x))
          have hsub : Real.log (w_bar y) - Real.log (w_bar x) ≤
              (w_bar y - w_bar x) / w_bar x := by
            rw [Real.log_div (hwbar_pos y).ne' (hwbar_pos x).ne'] at hlog
            have : w_bar y / w_bar x - 1 = (w_bar y - w_bar x) / w_bar x := by
              field_simp [(hwbar_pos x).ne']
            linarith
          have hnn : 0 ≤ Real.log (w_bar y) - Real.log (w_bar x) :=
            sub_nonneg.mpr (Real.log_le_log (hwbar_pos x) hxy)
          rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
          exact hsub.trans (by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hε₀ (hwbar_ge x)) (sub_nonneg.mpr hxy))
        · have hlog := Real.log_le_sub_one_of_pos (div_pos (hwbar_pos x) (hwbar_pos y))
          have hsub : Real.log (w_bar x) - Real.log (w_bar y) ≤
              (w_bar x - w_bar y) / w_bar y := by
            rw [Real.log_div (hwbar_pos x).ne' (hwbar_pos y).ne'] at hlog
            have : w_bar x / w_bar y - 1 = (w_bar x - w_bar y) / w_bar y := by
              field_simp [(hwbar_pos y).ne']
            linarith
          have hnn : 0 ≤ Real.log (w_bar x) - Real.log (w_bar y) :=
            sub_nonneg.mpr (Real.log_le_log (hwbar_pos y) hyx)
          rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hyx)]
          exact hsub.trans (by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hε₀ (hwbar_ge y)) (sub_nonneg.mpr hyx))
      have h2 : |w_bar x - w_bar y| ≤ |w x - w y| := by
        dsimp only [w_bar]
        calc |max (w x + ε₀) ε₀ - max (w y + ε₀) ε₀|
            ≤ |(w x + ε₀) - (w y + ε₀)| :=
              (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
          _ = |w x - w y| := by congr 1; ring
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε₀.le))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlin 2
    rwa [sq_abs, mul_pow, sq_abs] at hsq
  have hG_log_int_univ : Integrable G_log (volume.prod volume) := by
    have hm : Measurable G_log :=
      (((Real.measurable_log.comp (((measurable_const.mul hsol.u_dom.1).add
        measurable_const).add measurable_const |>.max measurable_const)).comp measurable_fst).sub
        ((Real.measurable_log.comp (((measurable_const.mul hsol.u_dom.1).add
        measurable_const).add measurable_const |>.max measurable_const)).comp
        measurable_snd)).pow_const 2 |>.mul hJ_meas
    refine ((integrableOn_univ.mp (Set.univ_prod_univ ▸ hsol.u_dom.2)).const_mul
      (ε₀⁻¹ ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))]
    calc G_log q ≤ (ε₀⁻¹ ^ 2 * (w q.1 - w q.2) ^ 2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 :=
          mul_le_mul_of_nonneg_right (hlog_dom_bound q.1 q.2) (hJ_nn q.1 q.2)
      _ = ε₀⁻¹ ^ 2 * ((u_fn q.1 - u_fn q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2) := by
          dsimp only [w]
          have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
          calc (ε₀⁻¹ ^ 2 * ((s * u_fn q.1 + c) - (s * u_fn q.2 + c)) ^ 2) *
                stableLikeJumpKernel β α ψ κ q.1 q.2
              = ε₀⁻¹ ^ 2 * (s ^ 2 * (u_fn q.1 - u_fn q.2) ^ 2 *
                  stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring
            _ = _ := by rw [hs2, one_mul]
  have hG_log_int : IntegrableOn G_log (Bin ×ˢ Bin) (volume.prod volume) :=
    hG_log_int_univ.integrableOn
  refine ⟨hG_log_int, ?_⟩
  let L_pair : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (1 / 16 : ℝ) * min (η q.1 ^ 2) (η q.2 ^ 2) * G_log q
  have hL_pair_int : IntegrableOn L_pair (BRk ×ˢ BRk) (volume.prod volume) := by
    have hm : Measurable L_pair :=
      (measurable_const.mul ((hη2_lip.continuous.measurable.comp measurable_fst).min
        (hη2_lip.continuous.measurable.comp measurable_snd))).mul
        (((Real.measurable_log.comp (((measurable_const.mul hsol.u_dom.1).add
          measurable_const).add measurable_const |>.max measurable_const)).comp
          measurable_fst).sub
          ((Real.measurable_log.comp (((measurable_const.mul hsol.u_dom.1).add
          measurable_const).add measurable_const |>.max measurable_const)).comp
          measurable_snd) |>.pow_const 2 |>.mul hJ_meas)
    refine (hG_log_int_univ.integrableOn.const_mul (1 / 16 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hmin_nn : 0 ≤ min (η q.1 ^ 2) (η q.2 ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
    have hmin_le : min (η q.1 ^ 2) (η q.2 ^ 2) ≤ 1 := (min_le_left _ _).trans (hη2_bd q.1).2
    have hG_nn : 0 ≤ G_log q := mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hmin_nn) hG_nn)]
    calc (1 / 16 : ℝ) * min (η q.1 ^ 2) (η q.2 ^ 2) * G_log q
        = (1 / 16 : ℝ) * (min (η q.1 ^ 2) (η q.2 ^ 2) * G_log q) := by ring
      _ ≤ (1 / 16 : ℝ) * (1 * G_log q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin_le hG_nn) (by norm_num)
      _ = (1 / 16 : ℝ) * G_log q := by rw [one_mul]
  have hBRk_ae1 : ∀ᵐ q ∂((volume.prod volume).restrict (BRk ×ˢ BRk)), 0 ≤ w q.1 := by
    rw [← Measure.prod_restrict]
    exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict BRk)
      (ν := volume.restrict BRk)).ae
      (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
          ae_restrict_of_ae hw_nn] with x hx hfx
        exact hfx hx)
  have hBRk_ae2 : ∀ᵐ q ∂((volume.prod volume).restrict (BRk ×ˢ BRk)), 0 ≤ w q.2 := by
    rw [← Measure.prod_restrict]
    exact (Measure.quasiMeasurePreserving_snd (μ := volume.restrict BRk)
      (ν := volume.restrict BRk)).ae
      (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
          ae_restrict_of_ae hw_nn] with x hx hfx
        exact hfx hx)
  have hF_eta_int_BRk : IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (BRk ×ˢ BRk) (volume.prod volume) := by
    have hcd := cutoff_mem_dirichletDomain_univ hadm hη_lip hη_bd hη_zero
    have hsub := hcd.2.mono_set (Set.prod_mono (subset_univ BRk) (subset_univ BRk))
    exact (hsub.const_mul 2).congr (ae_of_all _ fun q ↦ by ring)
  have hlog_lb : ∫ q in BRk ×ˢ BRk,
        (L_pair q - 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ∂(volume.prod volume) ≤
      ∫ q in BRk ×ˢ BRk, F_neg q ∂(volume.prod volume) := by
    refine setIntegral_mono_ae_restrict (hL_pair_int.sub hF_eta_int_BRk)
      hF_neg_int.integrableOn ?_
    filter_upwards [hBRk_ae1, hBRk_ae2] with q hw1 hw2
    have hwb1 : w_bar q.1 = w q.1 + ε₀ := max_eq_left (by linarith)
    have hwb2 : w_bar q.2 = w q.2 + ε₀ := max_eq_left (by linarith)
    have hlp := log_pair_lower (hwbar_pos q.1) (hwbar_pos q.2) (hη_bd q.1).1 (hη_bd q.2).1
    have hmul := mul_le_mul_of_nonneg_right hlp (hJ_nn q.1 q.2)
    have hdiff_w : w_bar q.1 - w_bar q.2 = w q.1 - w q.2 := by rw [hwb1, hwb2]; ring
    rw [hdiff_w] at hmul
    change L_pair q - 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
      F_neg q
    dsimp only [L_pair, G_log, F_neg, φ, w] at hmul ⊢
    linarith
  rw [integral_sub hL_pair_int hF_eta_int_BRk] at hlog_lb
  have hF_eta_eq : ∫ q in BRk ×ˢ BRk, 2 * (η q.1 - η q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
      2 * ∫ q in BRk ×ˢ BRk, (η q.1 - η q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet) fun q _ ↦ by ring
  have hBin_sub_BRk : Bin ⊆ BRk := hBin_sub_Bcut.trans hBcut_sub_BRk
  have hBin_le_L : (1 / 16 : ℝ) * ∫ q in Bin ×ˢ Bin, G_log q ∂(volume.prod volume) ≤
      ∫ q in BRk ×ˢ BRk, L_pair q ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    have hcongr : ∫ q in Bin ×ˢ Bin, (1 / 16 : ℝ) * G_log q ∂(volume.prod volume) =
        ∫ q in Bin ×ˢ Bin, L_pair q ∂(volume.prod volume) := by
      refine setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet) fun q hq ↦ ?_
      have h1 : η q.1 = 1 := by
        dsimp only [η]; rw [radialCutoff_eq_one hrcut]
        exact le_of_lt (by simpa [Bin, Metric.mem_ball, dist_eq_norm] using hq.1)
      have h2 : η q.2 = 1 := by
        dsimp only [η]; rw [radialCutoff_eq_one hrcut]
        exact le_of_lt (by simpa [Bin, Metric.mem_ball, dist_eq_norm] using hq.2)
      dsimp only [L_pair]; rw [h1, h2]; norm_num
    rw [hcongr]
    exact setIntegral_mono_set hL_pair_int (ae_of_all _ fun q ↦ mul_nonneg (mul_nonneg
      (by norm_num) (le_min (sq_nonneg _) (sq_nonneg _))) (mul_nonneg (sq_nonneg _)
      (hJ_nn q.1 q.2))) (Set.prod_mono hBin_sub_BRk hBin_sub_BRk).eventuallySubset
  have halg : (8 * C_cut / stableLikeScale β α (r_cut - r_in) +
        2 * C_tail / stableLikeScale β α (R_k - r_cut) +
        2 * (T_neg + M_g) / ε₀) * volume.real Bcut =
      2 * (4 * C_cut / stableLikeScale β α (r_cut - r_in) * volume.real Bcut) +
      2 * M_g / ε₀ * volume.real Bcut +
      2 * (C_tail / stableLikeScale β α (R_k - r_cut) + T_neg / ε₀) *
        volume.real Bcut := by ring
  change (1 / 16 : ℝ) * ∫ q in Bin ×ˢ Bin, G_log q ∂(volume.prod volume) ≤
    _ * volume.real Bcut
  rw [halg]
  linarith [hBin_le_L, hlog_lb, hF_eta_eq, hcut_symm, hsplit, hF_neg_eq, hg_src, hext_lb]

end EllipticCaccioppoli

end ProbabilityTheory
