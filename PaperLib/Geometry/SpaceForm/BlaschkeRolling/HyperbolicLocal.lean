module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.SpaceForm.LambdaBall

/-!
# Local $\lambda$-Convexity and Beltrami–Klein Support Geometry in Hyperbolic Space

Local and global $\lambda$-convexity definitions in constant-curvature hyperbolic spaces
`SpaceForm.HyperbolicSpace n c` ($c < 0$, $n \ge 2$, $\lambda > 0$), Lorentz-isometry invariance,
equivalence between local frontier containment and local body containment inside a supporting
hyperbolic $\lambda$-ball, the Beltrami–Klein homeomorphism onto the open Euclidean unit ball, and
local quadratic separation and unique Euclidean support points in Beltrami–Klein coordinates.

## Main declarations

* `SpaceForm.IsLocallyLambdaConvexHyperbolic`, `SpaceForm.isLocallyLambdaConvexHyperbolic_def`,
  `SpaceForm.isLocallyLambdaConvexHyperbolic_iff`: local $\lambda$-convexity in
  `HyperbolicSpace n c`.
* `SpaceForm.IsGloballyLambdaConvexHyperbolic`, `SpaceForm.isGloballyLambdaConvexHyperbolic_def`,
  `SpaceForm.isGloballyLambdaConvexHyperbolic_iff`,
  `SpaceForm.IsGloballyLambdaConvexHyperbolic.isLocallyLambdaConvex`: global $\lambda$-convexity
  and its implication to local $\lambda$-convexity for closed sets.
* `SpaceForm.exists_unit_orth_one`, `SpaceForm.lorentzForm_ofLorentz`,
  `SpaceForm.isLocallyLambdaConvexHyperbolic_ofLorentz_image`: orthogonal unit tangent vectors and
  Lorentz-isometry invariance of `TauCeti.lorentzForm` and `IsLocallyLambdaConvexHyperbolic`.
* `SpaceForm.hyperbolicKleinHomeomorph`, `SpaceForm.hyperbolicKleinHomeomorph_def`,
  `SpaceForm.coe_hyperbolicKleinHomeomorph`,
  `SpaceForm.coe_toHyperboloid_hyperbolicKleinHomeomorph_symm`:
  Beltrami–Klein homeomorphism `HyperbolicSpace n (-1) ≃ₜ Metric.ball 0 1`.
* `SpaceForm.isLocallyLambdaConvexHyperbolic_iff_local_body`,
  `SpaceForm.closure_interior_eq_hyperbolic`: equivalence of local frontier and local body
  containment, and regularity `closure (interior K) = K` of hyperbolic convex bodies.
* `SpaceForm.mem_hyperbolicLambdaBall_klein`, `SpaceForm.klein_normal_and_strict_local`,
  `SpaceForm.inner_le_zero_of_klein_local`, `SpaceForm.linear_support_mem_frontier_euc`,
  `SpaceForm.klein_frontier_mem_hyperbolic_frontier`, `SpaceForm.strict_support_unique_klein`,
  `SpaceForm.supportPoint_continuousAt_euc`, `SpaceForm.lorentz_parseval_polar`,
  `SpaceForm.polar_master_w0_identity`: Beltrami–Klein quadratic support geometry, unique
  Euclidean support points, and Lorentz-polar Parseval and height-comparison identities.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Local and Global $\lambda$-Convexity in Hyperbolic Space -/

section LambdaConvexDefs

variable {n : ℕ}

/-- A subset `K` of `HyperbolicSpace n c` ($c < 0$) is *locally $\lambda$-convex* if every boundary
point $p \in \partial K$ admits an admissible parameter `w` (`IsHyperbolicLambdaParam c lam w`)
whose $\lambda$-sphere passes through $p$ (`-lorentzForm p w = λ / √(-c)`) and whose closed
$\lambda$-ball `hyperbolicLambdaBall c lam w` contains $U \cap \partial K$ for some neighborhood
$U$ of $p$. -/
def IsLocallyLambdaConvexHyperbolic (c lam : ℝ) (K : Set (HyperbolicSpace n c)) : Prop :=
  ∀ p ∈ frontier K, ∃ w : ℝ × EuclideanSpace ℝ (Fin n), IsHyperbolicLambdaParam c lam w ∧
    ∃ U ∈ 𝓝 p, -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
        lam / Real.sqrt (-c) ∧ U ∩ frontier K ⊆ hyperbolicLambdaBall c lam w

theorem isLocallyLambdaConvexHyperbolic_def (c lam : ℝ) (K : Set (HyperbolicSpace n c)) :
    IsLocallyLambdaConvexHyperbolic c lam K =
      ∀ p ∈ frontier K, ∃ w : ℝ × EuclideanSpace ℝ (Fin n), IsHyperbolicLambdaParam c lam w ∧
        ∃ U ∈ 𝓝 p, -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
            lam / Real.sqrt (-c) ∧ U ∩ frontier K ⊆ hyperbolicLambdaBall c lam w := by rfl

@[simp, grind =]
theorem isLocallyLambdaConvexHyperbolic_iff {c lam : ℝ} {K : Set (HyperbolicSpace n c)} :
    IsLocallyLambdaConvexHyperbolic c lam K ↔
      ∀ p ∈ frontier K, ∃ w : ℝ × EuclideanSpace ℝ (Fin n), IsHyperbolicLambdaParam c lam w ∧
        ∃ U ∈ 𝓝 p, -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
            lam / Real.sqrt (-c) ∧ U ∩ frontier K ⊆ hyperbolicLambdaBall c lam w := by rfl

/-- A subset `K` of `HyperbolicSpace n c` ($c < 0$) is *globally $\lambda$-convex* if every
boundary point $p \in \partial K$ admits an admissible parameter `w`
(`IsHyperbolicLambdaParam c lam w`) whose $\lambda$-sphere passes through $p$ and whose closed
$\lambda$-ball `hyperbolicLambdaBall c lam w` contains all of $K$. -/
def IsGloballyLambdaConvexHyperbolic (c lam : ℝ) (K : Set (HyperbolicSpace n c)) : Prop :=
  ∀ p ∈ frontier K, ∃ w : ℝ × EuclideanSpace ℝ (Fin n), IsHyperbolicLambdaParam c lam w ∧
    -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
        lam / Real.sqrt (-c) ∧ K ⊆ hyperbolicLambdaBall c lam w

theorem isGloballyLambdaConvexHyperbolic_def (c lam : ℝ) (K : Set (HyperbolicSpace n c)) :
    IsGloballyLambdaConvexHyperbolic c lam K =
      ∀ p ∈ frontier K, ∃ w : ℝ × EuclideanSpace ℝ (Fin n), IsHyperbolicLambdaParam c lam w ∧
        -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
            lam / Real.sqrt (-c) ∧ K ⊆ hyperbolicLambdaBall c lam w := by rfl

@[simp, grind =]
theorem isGloballyLambdaConvexHyperbolic_iff {c lam : ℝ} {K : Set (HyperbolicSpace n c)} :
    IsGloballyLambdaConvexHyperbolic c lam K ↔
      ∀ p ∈ frontier K, ∃ w : ℝ × EuclideanSpace ℝ (Fin n), IsHyperbolicLambdaParam c lam w ∧
        -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
            lam / Real.sqrt (-c) ∧ K ⊆ hyperbolicLambdaBall c lam w := by rfl

/-- Every closed globally $\lambda$-convex set in `HyperbolicSpace n c` is locally
$\lambda$-convex. -/
theorem IsGloballyLambdaConvexHyperbolic.isLocallyLambdaConvex {c lam : ℝ}
    {K : Set (HyperbolicSpace n c)} (hK_closed : IsClosed K)
    (h : IsGloballyLambdaConvexHyperbolic c lam K) :
    IsLocallyLambdaConvexHyperbolic c lam K := fun p hp ↦
  let ⟨w, hw, hpw, hKw⟩ := h p hp
  ⟨w, hw, univ, univ_mem, hpw, by
    rw [univ_inter]; exact (frontier_subset_iff_isClosed.mpr hK_closed).trans hKw⟩

end LambdaConvexDefs

/-! ### Local Frontier Versus Local Body Containment -/

section LocalBodyEquiv

/-- In `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`, every vector `u` admits a unit vector orthogonal
to `u`. -/
theorem exists_unit_orth_one {n : ℕ} (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 ∧ ⟪e, u⟫ = 0 := by
  have hle : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hu).le
  have hne : (ℝ ∙ u) ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hle; simp at hle; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hne (Submodule.orthogonal_eq_bot_iff.mp hbot))
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  exact ⟨‖w‖⁻¹ • w, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne'],
    by rw [real_inner_smul_left, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]⟩

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.cosh u - Real.sinh u) (t * Real.sinh t) t :=
    fun t ↦ (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by simp only [id_eq]; ring)
  have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hd t).deriv]; have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0)) (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0; linarith

private lemma one_lt_cosh_of_pos {r : ℝ} (hr : 0 < r) : 1 < Real.cosh r := by
  nlinarith [Real.cosh_sq_sub_sinh_sq r, Real.sinh_pos_iff.mpr hr, Real.cosh_pos r]

private lemma isPreconnected_hyperbolic_ball_diff_lambdaBall {n : ℕ} {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ) (hρμ : ρ ≤ 1 / μ)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1) :
    IsPreconnected (Metric.ball (HyperbolicSpace.origin : HyperbolicSpace n (-1)) ρ \
      hyperbolicLambdaBall (-1) μ (μ, -u₀)) := by
  set B : Set (HyperbolicSpace n (-1)) := hyperbolicLambdaBall (-1) μ (μ, -u₀)
  set W : Set (HyperbolicSpace n (-1)) := Metric.ball HyperbolicSpace.origin ρ \ B
  have hmem_B : ∀ q : HyperbolicSpace n (-1), q ∈ B ↔
      μ * (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 +
        ⟪(q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2, u₀⟫ ≤ μ := fun q ↦ by
    rw [mem_hyperbolicLambdaBall, neg_neg, Real.sqrt_one, div_one, TauCeti.lorentzForm_apply,
      inner_neg_right]; ring_nf
  have hdist_orig : ∀ q : HyperbolicSpace n (-1),
      dist q HyperbolicSpace.origin =
        Real.arcosh (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := fun q ↦ by
    rw [HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one,
      div_one, dist_comm, HyperbolicSpace.origin_def, HyperboloidSpace.dist_origin_left,
      HyperbolicSpace.toHyperboloid_def]
  let mkPt : ℝ → EuclideanSpace ℝ (Fin n) → HyperbolicSpace n (-1) := fun r v ↦
    (HyperbolicSpace.homeomorphEuclidean n (-1)).symm (Real.sinh r • v)
  have hmk_val : ∀ r (v : EuclideanSpace ℝ (Fin n)), 0 ≤ r → ‖v‖ = 1 →
      ((mkPt r v).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
        (Real.cosh r, Real.sinh r • v) := fun r v hr hv ↦ by
    rw [show mkPt r v = _ from rfl, HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
    refine Prod.ext ?_ rfl
    rw [norm_smul, Real.norm_of_nonneg (Real.sinh_nonneg_iff.mpr hr), hv, mul_one,
      show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq r],
      Real.sqrt_sq (Real.cosh_pos r).le]
  have hmk_dist : ∀ r (v : EuclideanSpace ℝ (Fin n)), 0 ≤ r → ‖v‖ = 1 →
      dist (mkPt r v) HyperbolicSpace.origin = r := fun r v hr hv ↦ by
    rw [hdist_orig, hmk_val r v hr hv, Real.arcosh_cosh hr]
  have hray_W : ∀ r : ℝ, 0 < r → r < ρ → mkPt r u₀ ∈ W := fun r hr0 hrρ ↦
    ⟨by rw [Metric.mem_ball, hmk_dist r u₀ hr0.le hu₀]; exact hrρ,
     fun hB ↦ not_le_of_gt (α := ℝ) (by
       rw [hmk_val r u₀ hr0.le hu₀, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀]
       nlinarith [one_lt_cosh_of_pos hr0, Real.sinh_pos_iff.mpr hr0]) ((hmem_B _).mp hB)⟩
  let r₀ : ℝ := ρ / 2
  have hray_join : ∀ r : ℝ, 0 < r → r < ρ → JoinedIn W (mkPt r u₀) (mkPt r₀ u₀) :=
    fun r hr0 hrρ ↦ by
      let γ : unitInterval → HyperbolicSpace n (-1) :=
        fun t ↦ mkPt ((1 - (t : ℝ)) * r + (t : ℝ) * r₀) u₀
      refine ⟨⟨⟨γ, ((HyperbolicSpace.homeomorphEuclidean n (-1)).symm.continuous.comp
        (Real.continuous_sinh.smul continuous_const)).comp (by fun_prop)⟩, by simp [γ],
        by simp [γ]⟩,
        fun t ↦ hray_W _ (by dsimp only [r₀]; nlinarith [t.2.1, t.2.2])
          (by dsimp only [r₀]; nlinarith [t.2.1, t.2.2])⟩
  refine (IsPathConnected.isConnected ⟨mkPt r₀ u₀, hray_W r₀ (half_pos hρ) (half_lt_self hρ),
    fun w hw ↦ (?_ : JoinedIn W w (mkPt r₀ u₀)).symm⟩).isPreconnected
  set r : ℝ := dist w HyperbolicSpace.origin
  have hr_lt : r < ρ := Metric.mem_ball.mp hw.1
  have hr_pos : 0 < r := dist_pos.mpr fun h ↦ hw.2 ((hmem_B w).mpr (by
    rw [h, HyperbolicSpace.coe_toHyperboloid_origin]; simp))
  set x : EuclideanSpace ℝ (Fin n) := (w.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
  have htime : (w.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 = Real.cosh r := by
    have := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) w
      HyperbolicSpace.origin
    rw [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply] at this
    simpa using this.symm
  have hx_norm : ‖x‖ = Real.sinh r := by
    have hsq := w.val.time_sq; rw [← HyperbolicSpace.toHyperboloid_def, htime] at hsq
    exact (sq_eq_sq₀ (norm_nonneg x) (Real.sinh_nonneg_iff.mpr hr_pos.le)).mp
      (by linarith [Real.cosh_sq_sub_sinh_sq r])
  have hsinhr : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
  let vtan : EuclideanSpace ℝ (Fin n) := (Real.sinh r)⁻¹ • x
  have hvtan_norm : ‖vtan‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinhr.le), hx_norm,
      inv_mul_cancel₀ hsinhr.ne']
  have hx_eq : x = Real.sinh r • vtan := by
    simp only [vtan, smul_smul, mul_inv_cancel₀ hsinhr.ne', one_smul]
  have hw_eq : w = mkPt r vtan :=
    (HyperbolicSpace.homeomorphEuclidean n (-1)).injective (by
      simp only [mkPt, Homeomorph.apply_symm_apply, HyperbolicSpace.homeomorphEuclidean_apply]
      exact hx_eq)
  have hw_out : μ < μ * Real.cosh r + Real.sinh r * ⟪vtan, u₀⟫ := by
    have hnot := not_le.mp fun h ↦ hw.2 ((hmem_B w).mpr h)
    rwa [htime, show (w.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 = Real.sinh r • vtan from
      hx_eq, real_inner_smul_left] at hnot
  let a : ℝ := ⟪vtan, u₀⟫; let v₂ : EuclideanSpace ℝ (Fin n) := vtan - a • u₀
  have hv₂_u₀ : ⟪v₂, u₀⟫ = 0 := by simp [v₂, a, inner_sub_left, real_inner_smul_left, hu₀]
  have hpyth : a ^ 2 + ‖v₂‖ ^ 2 = 1 := by
    have h1 : ‖vtan‖ ^ 2 = ‖a • u₀ + v₂‖ ^ 2 := by congr 1; simp [v₂]
    rw [hvtan_norm, one_pow, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu₀, mul_one,
      sq_abs, real_inner_smul_left, real_inner_comm v₂ u₀, hv₂_u₀] at h1; linarith
  by_cases hv₂0 : v₂ = 0
  · rcases sq_eq_one_iff.mp (by rw [hv₂0, norm_zero] at hpyth; linarith : a ^ 2 = 1) with ha | ha
    · rw [hw_eq, show vtan = u₀ by have := sub_eq_zero.mp hv₂0; simpa [ha] using this]
      exact hray_join r hr_pos hr_lt
    · exfalso
      have h1 : Real.cosh r - 1 = 2 * Real.sinh (r / 2) ^ 2 := by
        have hc2 := Real.cosh_two_mul (r / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hc2
        linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
      have h2 : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
        have hs2 := Real.sinh_two_mul (r / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at hs2
      have h4 : Real.cosh r - 1 ≤ (r / 2) * Real.sinh r := by
        nlinarith [sinh_le_mul_cosh (half_pos hr_pos).le, Real.sinh_pos_iff.mpr (half_pos hr_pos)]
      have hμr : μ * r < 1 := (lt_div_iff₀' hμ).mp (lt_of_lt_of_le hr_lt hρμ)
      change μ < μ * Real.cosh r + Real.sinh r * a at hw_out; rw [ha] at hw_out; nlinarith
  · have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂0
    let e₂ : EuclideanSpace ℝ (Fin n) := ‖v₂‖⁻¹ • v₂
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₂_pos.le), inv_mul_cancel₀ hv₂_pos.ne']
    have he₂_u₀ : ⟪e₂, u₀⟫ = 0 := by rw [real_inner_smul_left, hv₂_u₀, mul_zero]
    have ha_le : |a| ≤ 1 := by nlinarith [sq_abs a, sq_nonneg ‖v₂‖]
    let θ : ℝ := Real.arccos a
    have hcosθ : Real.cos θ = a := Real.cos_arccos (abs_le.mp ha_le).1 (abs_le.mp ha_le).2
    have hsinθ : Real.sin θ = ‖v₂‖ := by
      rw [Real.sin_arccos, show 1 - a ^ 2 = ‖v₂‖ ^ 2 by linarith, Real.sqrt_sq hv₂_pos.le]
    let dir : ℝ → EuclideanSpace ℝ (Fin n) := fun φ ↦ Real.cos φ • u₀ + Real.sin φ • e₂
    have hdir_norm : ∀ φ, ‖dir φ‖ = 1 := fun φ ↦
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₀,
          he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm e₂ u₀, he₂_u₀]
        nlinarith [Real.cos_sq_add_sin_sq φ]
    let α : unitInterval → HyperbolicSpace n (-1) := fun t ↦ mkPt r (dir ((1 - (t : ℝ)) * θ))
    have hα_cont : Continuous α :=
      (HyperbolicSpace.homeomorphEuclidean n (-1)).symm.continuous.comp
        ((continuous_const_smul (Real.sinh r)).comp (by
          change Continuous (fun t : unitInterval ↦
            Real.cos ((1 - (t : ℝ)) * θ) • u₀ + Real.sin ((1 - (t : ℝ)) * θ) • e₂); fun_prop))
    have hα_src : α 0 = w := by
      change mkPt r (dir ((1 - (0 : ℝ)) * θ)) = w; rw [hw_eq]; congr 1
      simp only [sub_zero, one_mul, dir, hcosθ, hsinθ, e₂, smul_smul, mul_inv_cancel₀ hv₂_pos.ne',
        one_smul, v₂, add_sub_cancel]
    refine JoinedIn.trans ⟨⟨⟨α, hα_cont⟩, hα_src, by simp [α, dir]⟩, fun t ↦ ?_⟩
      (hray_join r hr_pos hr_lt)
    set φ : ℝ := (1 - (t : ℝ)) * θ
    refine ⟨by change dist (mkPt r (dir φ)) HyperbolicSpace.origin < ρ
               rw [hmk_dist r _ hr_pos.le (hdir_norm φ)]; exact hr_lt,
      fun hB ↦ not_le_of_gt (α := ℝ) ?_ ((hmem_B (α t)).mp hB)⟩
    have hval := hmk_val r _ hr_pos.le (hdir_norm φ)
    change ((α t).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) = _ at hval
    have hdir_in : ⟪dir φ, u₀⟫ = Real.cos φ := by
      simp [dir, inner_add_left, real_inner_smul_left, hu₀, he₂_u₀]
    rw [hval, real_inner_smul_left, hdir_in]
    have hcos_ge : a ≤ Real.cos φ := hcosθ ▸ Real.cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg (sub_nonneg.mpr t.2.2) (Real.arccos_nonneg _)) (Real.arccos_le_pi _)
      (mul_le_of_le_one_left (Real.arccos_nonneg _) (by linarith [t.2.1]))
    nlinarith

/-- Any linear equivalence preserving `TauCeti.minkowskiNormSq` also preserves the polarized
Lorentz bilinear form `TauCeti.lorentzForm`. -/
theorem lorentzForm_ofLorentz {n : ℕ}
    (L : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))
    (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
    (u v : ℝ × EuclideanSpace ℝ (Fin n)) :
    TauCeti.lorentzForm (L u) (L v) = TauCeti.lorentzForm u v := by
  have h1 := hq (u + v); have h2 := hq u; have h3 := hq v; rw [map_add] at h1
  have hf : ∀ a b : ℝ × EuclideanSpace ℝ (Fin n),
      TauCeti.minkowskiNormSq (a + b) =
        TauCeti.minkowskiNormSq a + TauCeti.minkowskiNormSq b - 2 * TauCeti.lorentzForm a b :=
    fun a b ↦ by
      simp only [TauCeti.minkowskiNormSq_def, TauCeti.lorentzForm_apply, Prod.fst_add, Prod.snd_add,
        norm_add_sq_real]; ring
  rw [hf, hf] at h1; linarith

/-- Orthochronous Lorentz isometries `HyperbolicSpace.ofLorentz` preserve local
$\lambda$-convexity in `HyperbolicSpace n (-1)`. -/
theorem isLocallyLambdaConvexHyperbolic_ofLorentz_image {n : ℕ} {μ : ℝ}
    (L : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))
    (hqL : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
    (hFL : MapsTo L (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin n))))
    {K : Set (HyperbolicSpace n (-1))} (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K) :
    IsLocallyLambdaConvexHyperbolic (-1) μ (HyperbolicSpace.ofLorentz L hqL hFL '' K) := by
  let Φ := HyperbolicSpace.ofLorentz (c := -1) L hqL hFL
  intro x' hx'
  rw [show Φ '' K = Φ.toHomeomorph '' K from rfl, ← Φ.toHomeomorph.image_frontier] at hx'
  rcases hx' with ⟨x, hx_fr, rfl⟩
  obtain ⟨wx, hwx, Ux, hUx, hxwx, hUxfr⟩ := hK_loc x hx_fr
  refine ⟨L wx, HyperbolicSpace.isHyperbolicLambdaParam_ofLorentz (by norm_num) L hqL hFL hwx,
    Φ '' Ux, Φ.toHomeomorph.isOpenMap.image_mem_nhds hUx, ?_, ?_⟩
  · change -TauCeti.lorentzForm ((Φ x).toHyperboloid : _) (L wx) = _
    rw [HyperbolicSpace.coe_toHyperboloid_ofLorentz, lorentzForm_ofLorentz L hqL]; exact hxwx
  · rintro y ⟨⟨u, huU, rfl⟩, hu_fr⟩
    rw [show Φ '' K = Φ.toHomeomorph '' K from rfl, ← Φ.toHomeomorph.image_frontier] at hu_fr
    rcases hu_fr with ⟨u', hu'_fr, hu_eq⟩
    rw [← HyperbolicSpace.ofLorentz_image_hyperbolicLambdaBall L hqL hFL wx]
    exact ⟨u, hUxfr ⟨huU, (Φ.injective hu_eq) ▸ hu'_fr⟩, rfl⟩

/-- Beltrami–Klein homeomorphism sending `HyperbolicSpace n (-1)` onto the open Euclidean unit
ball `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
def hyperbolicKleinHomeomorph (n : ℕ) :
    HyperbolicSpace n (-1) ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun p := (hyperboloidToKlein p.val).toBall
  invFun y := ⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩
  left_inv p := HyperbolicSpace.ext (by simp)
  right_inv y := by simp
  continuous_toFun := by
    have h1 : Continuous (fun x : HyperbolicSpace n (-1) ↦
        (hyperboloidToKlein x.val).toBall.1) := by
      have heq : (fun x : HyperbolicSpace n (-1) ↦ (hyperboloidToKlein x.val).toBall.1) =
          fun x ↦ ((x.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1)⁻¹ •
            (x.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 := by
        ext x i; simp [val_hyperboloidToKlein, HyperbolicSpace.toHyperboloid_def]
      rw [heq]
      refine ((continuous_fst.comp (HyperbolicSpace.continuous_coe_toHyperboloid n (-1))).inv₀
        fun x ↦ ?_).smul (continuous_snd.comp (HyperbolicSpace.continuous_coe_toHyperboloid n (-1)))
      rw [Function.comp_apply, HyperbolicSpace.toHyperboloid_def]
      exact x.val.time_pos.ne'
    exact h1.subtype_mk fun x ↦ (hyperboloidToKlein x.val).toBall.2
  continuous_invFun := by
    have h1 : (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        HyperbolicSpace.homeomorphEuclidean n (-1)
          ⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩) =
        fun (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
          (Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))⁻¹ •
            (y : EuclideanSpace ℝ (Fin n)) := by
      ext y i; simp [HyperbolicSpace.homeomorphEuclidean_apply, HyperbolicSpace.toHyperboloid_def]
    have h2 : Continuous (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        HyperbolicSpace.homeomorphEuclidean n (-1)
          ⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩) := by
      rw [h1]
      exact (Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun y ↦
        (Real.sqrt_pos.mpr (by
          have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1 := mem_ball_zero_iff.mp y.2
          nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin n))])).ne').smul continuous_subtype_val
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      (HyperbolicSpace.homeomorphEuclidean n (-1)).symm.continuous.comp h2

theorem hyperbolicKleinHomeomorph_def {n : ℕ} (p : HyperbolicSpace n (-1)) :
    hyperbolicKleinHomeomorph n p = (hyperboloidToKlein p.val).toBall := by rfl

@[simp, grind =]
theorem coe_hyperbolicKleinHomeomorph {n : ℕ} (p : HyperbolicSpace n (-1)) :
    (hyperbolicKleinHomeomorph n p : EuclideanSpace ℝ (Fin n)) =
      (hyperboloidToKlein p.val).toBall.1 := by rfl

@[simp, grind =]
theorem coe_toHyperboloid_hyperbolicKleinHomeomorph_symm {n : ℕ}
    (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (((hyperbolicKleinHomeomorph n).symm y).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      ((Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))⁻¹,
        (Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))⁻¹ •
          (y : EuclideanSpace ℝ (Fin n))) := by
  have hy_pos : 0 < 1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1 := mem_ball_zero_iff.mp y.2
    nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin n))]
  have h2 : (((hyperbolicKleinHomeomorph n).symm y).toHyperboloid :
      ℝ × EuclideanSpace ℝ (Fin n)).2 =
      (Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))⁻¹ •
        (y : EuclideanSpace ℝ (Fin n)) := by
    rw [HyperbolicSpace.toHyperboloid_def]; simp [hyperbolicKleinHomeomorph]
  refine Prod.ext ?_ h2
  have hsq := ((hyperbolicKleinHomeomorph n).symm y).val.time_sq
  rw [← HyperbolicSpace.toHyperboloid_def, h2, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt hy_pos.le] at hsq
  have h1 : 1 + (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)⁻¹ *
      ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 = (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)⁻¹ := by
    field_simp [hy_pos.ne']; ring
  rw [h1, ← Real.sq_sqrt hy_pos.le, ← inv_pow] at hsq
  have ht_pos := HyperbolicSpace.toHyperboloid_def _ ▸
    ((hyperbolicKleinHomeomorph n).symm y).val.time_pos
  exact (sq_eq_sq₀ ht_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hsq

/-- For a closed hyperbolically convex set `K` in `HyperbolicSpace n c` ($n \ge 2$, $c < 0$) and a
boundary point $p \in \partial K$ on the supporting hyperbolic $\lambda$-sphere defined by an
admissible parameter `w` ($\lambda > 0$), local containment of $\partial K$ inside
`hyperbolicLambdaBall c lam w` near $p$ is equivalent to local containment of `K` inside
`hyperbolicLambdaBall c lam w` near $p$. -/
theorem isLocallyLambdaConvexHyperbolic_iff_local_body {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ}
    (hc : c < 0) (hlam : 0 < lam) {K : Set (HyperbolicSpace n c)} (hK_closed : IsClosed K)
    (hK_conv : IsHyperbolicConvex K) {p : HyperbolicSpace n c} (hp : p ∈ frontier K)
    {w : ℝ × EuclideanSpace ℝ (Fin n)} (hw : IsHyperbolicLambdaParam c lam w)
    (hpw : -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
      lam / Real.sqrt (-c)) :
    (∃ U ∈ 𝓝 p, U ∩ frontier K ⊆ hyperbolicLambdaBall c lam w) ↔
      (∃ U ∈ 𝓝 p, U ∩ K ⊆ hyperbolicLambdaBall c lam w) := by
  set μ : ℝ := lam / Real.sqrt (-c)
  have hμ : 0 < μ := div_pos hlam (Real.sqrt_pos.mpr (neg_pos.mpr hc))
  refine ⟨?_, fun ⟨U, hU, hU_sub⟩ ↦ ⟨U, hU, fun x ⟨hxU, hxfr⟩ ↦
    hU_sub ⟨hxU, frontier_subset_iff_isClosed.mpr hK_closed hxfr⟩⟩⟩
  rintro ⟨U, hU, hU_sub⟩
  let Φ_u : HyperbolicSpace n c ≃ₜ HyperbolicSpace n (-1) := HyperbolicSpace.toUnitHyperbolic n c
  obtain ⟨L, hLq, hLF, hLp⟩ := HyperbolicSpace.exists_isometry_to_origin (Φ_u p)
  let Ψ := HyperbolicSpace.ofLorentz (c := -1) L hLq hLF
  let Φ : HyperbolicSpace n c ≃ₜ HyperbolicSpace n (-1) := Φ_u.trans Ψ.toHomeomorph
  set K' : Set (HyperbolicSpace n (-1)) := Φ '' K
  set U' : Set (HyperbolicSpace n (-1)) := Φ '' U
  set w' : ℝ × EuclideanSpace ℝ (Fin n) := L w
  have hK'_conv : IsHyperbolicConvex K' := by
    have h1 : IsHyperbolicConvex (Φ_u '' K) := isHyperbolicConvex_iff.mpr <| by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ r hr
      rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨sa, sb, hsa, hsb, hreq⟩
      refine ⟨Φ_u.symm r, isHyperbolicConvex_iff.mp hK_conv a ha b hb
        (mem_hyperbolicGeodesicSegment.mpr ⟨sa, sb, hsa, hsb, ?_⟩), Φ_u.apply_symm_apply r⟩
      simpa only [Φ_u, HyperbolicSpace.toHyperboloid_def, HyperbolicSpace.val_toUnitHyperbolic,
        HyperbolicSpace.val_toUnitHyperbolic_symm] using hreq
    have himg : Ψ '' (Φ_u '' K) = K' := by ext x; simp [K', Φ, Ψ]
    exact himg ▸ HyperbolicSpace.isHyperbolicConvex_ofLorentz_image L hLq hLF h1
  have hp'_fr : HyperbolicSpace.origin ∈ frontier K' := by
    rw [← hLp, show Ψ (Φ_u p) = Φ p from rfl, ← Φ.image_frontier]; exact ⟨p, hp, rfl⟩
  have hU'_nhds : U' ∈ 𝓝 (HyperbolicSpace.origin : HyperbolicSpace n (-1)) :=
    (show Φ p = HyperbolicSpace.origin from hLp) ▸ Φ.isOpenMap.image_mem_nhds hU
  have hw'_lorentz : ∀ q : HyperbolicSpace n c,
      TauCeti.lorentzForm ((Φ q).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w' =
        TauCeti.lorentzForm (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w := fun q ↦ by
    change TauCeti.lorentzForm ((Ψ (Φ_u q)).toHyperboloid : _) (L w) = _
    rw [HyperbolicSpace.coe_toHyperboloid_ofLorentz, lorentzForm_ofLorentz L hLq,
      HyperbolicSpace.toHyperboloid_def, HyperbolicSpace.toHyperboloid_def,
      HyperbolicSpace.val_toUnitHyperbolic]
  have hw'1 : w'.1 = μ := by
    have h1 := hw'_lorentz p
    rw [show Φ p = HyperbolicSpace.origin from hLp, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply] at h1
    simp only [inner_zero_left, zero_sub, one_mul] at h1; linarith
  let u₀ : EuclideanSpace ℝ (Fin n) := -w'.2
  have hu₀ : ‖u₀‖ = 1 := by
    have hmink : TauCeti.minkowskiNormSq w' = μ ^ 2 - 1 :=
      (hLq w).trans (isHyperbolicLambdaParam_iff.mp hw).1
    rw [TauCeti.minkowskiNormSq_def, hw'1] at hmink
    exact (sq_eq_sq₀ (norm_nonneg u₀) zero_le_one).mp (by simp only [u₀, norm_neg]; linarith)
  have hw'_eq : w' = (μ, -u₀) := Prod.ext hw'1 (by simp [u₀])
  set B' : Set (HyperbolicSpace n (-1)) := hyperbolicLambdaBall (-1) μ (μ, -u₀)
  have hU'_sub : U' ∩ frontier K' ⊆ B' := by
    rintro q' ⟨⟨u, huU, rfl⟩, hq'fr⟩
    rw [← Φ.image_frontier] at hq'fr
    rcases hq'fr with ⟨u', hu'fr, hu'eq⟩
    rcases Φ.injective hu'eq with rfl
    change Φ u' ∈ hyperbolicLambdaBall (-1) μ (μ, -u₀)
    rw [mem_hyperbolicLambdaBall, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one,
      ← hw'_eq, hw'_lorentz]
    exact mem_hyperbolicLambdaBall.mp (hU_sub ⟨huU, hu'fr⟩)
  obtain ⟨ρ₀, hρ₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hU'_nhds
  set ρ : ℝ := min ρ₀ (1 / μ)
  have hρ : 0 < ρ := lt_min hρ₀ (one_div_pos.mpr hμ)
  set W : Set (HyperbolicSpace n (-1)) := Metric.ball HyperbolicSpace.origin ρ \ B'
  have hW_cov : W ⊆ interior K' ∪ (closure K')ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure K'
    · left; by_contra hint
      exact hx.2 (hU'_sub ⟨hball_sub (Metric.ball_subset_ball (min_le_left _ _) hx.1), hcl, hint⟩)
    · exact Or.inr hcl
  rcases (isPreconnected_hyperbolic_ball_diff_lambdaBall hμ hρ (min_le_right _ _)
    hu₀).subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) hW_cov with hW_int | hW_compl
  · exfalso
    obtain ⟨v, hv_norm, hvu₀⟩ := exists_unit_orth_one hn u₀
    set r : ℝ := ρ / 2; have hr0 : 0 < r := half_pos hρ
    let q : ℝ → HyperbolicSpace n (-1) := fun sgn ↦
      (HyperbolicSpace.homeomorphEuclidean n (-1)).symm ((sgn * Real.sinh r) • v)
    have hq_val : ∀ sgn : ℝ, |sgn| = 1 →
        ((q sgn).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
          (Real.cosh r, (sgn * Real.sinh r) • v) := fun sgn hsgn ↦ by
      rw [show q sgn = _ from rfl, HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
      refine Prod.ext ?_ rfl
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul,
        abs_of_nonneg (Real.sinh_nonneg_iff.mpr hr0.le), hv_norm, mul_one,
        show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq r],
        Real.sqrt_sq (Real.cosh_pos r).le]
    have hq_W : ∀ sgn : ℝ, |sgn| = 1 → q sgn ∈ W := fun sgn hsgn ↦
      ⟨by rw [Metric.mem_ball, HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0),
            neg_neg, Real.sqrt_one, div_one, dist_comm, HyperbolicSpace.origin_def,
            HyperboloidSpace.dist_origin_left, ← HyperbolicSpace.toHyperboloid_def,
            hq_val sgn hsgn, Real.arcosh_cosh hr0.le]; exact half_lt_self hρ,
       fun hB ↦ by
         change q sgn ∈ hyperbolicLambdaBall (-1) μ (μ, -u₀) at hB
         rw [mem_hyperbolicLambdaBall, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one,
           hq_val sgn hsgn, TauCeti.lorentzForm_apply, inner_neg_right, real_inner_smul_left,
           hvu₀] at hB
         nlinarith [one_lt_cosh_of_pos hr0]⟩
    let κ := hyperbolicKleinHomeomorph n
    let K_K : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' (κ '' K')
    have hK_K_conv : Convex ℝ K_K :=
      (by ext z; simp [K_K, κ] :
        K_K = (fun x : HyperbolicSpace n (-1) ↦ (hyperboloidToKlein x.val).toBall.1) '' K')
        ▸ isHyperbolicConvex_iff_convex_klein.mp hK'_conv
    have hκ_int : ∀ x ∈ interior K', (κ x : EuclideanSpace ℝ (Fin n)) ∈ interior K_K :=
      fun x hx ↦ mem_interior.mpr ⟨Subtype.val '' (κ '' interior K'),
        image_mono (image_mono interior_subset),
        Metric.isOpen_ball.isOpenMap_subtype_val _ (κ.isOpenMap _ isOpen_interior),
        mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
    have hκ_q : ∀ sgn : ℝ, |sgn| = 1 →
        (κ (q sgn) : EuclideanSpace ℝ (Fin n)) = (sgn * Real.tanh r) • v := fun sgn hsgn ↦ by
      rw [coe_hyperbolicKleinHomeomorph, val_hyperboloidToKlein,
        ← HyperbolicSpace.toHyperboloid_def, hq_val sgn hsgn, smul_smul,
        Real.tanh_eq_sinh_div_cosh]
      congr 1; ring
    have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K_K :=
      (show (0 : EuclideanSpace ℝ (Fin n)) = (1 / 2 : ℝ) • (κ (q 1) : _) +
          (1 / 2 : ℝ) • (κ (q (-1)) : _) by
        rw [hκ_q 1 (by norm_num), hκ_q (-1) (by norm_num)]; module) ▸
      hK_K_conv.interior (hκ_int _ (hW_int (hq_W 1 (by norm_num))))
        (hκ_int _ (hW_int (hq_W (-1) (by norm_num)))) (by norm_num) (by norm_num) (by norm_num)
    exact hp'_fr.2 <| mem_interior.mpr
      ⟨(fun x ↦ (κ x : EuclideanSpace ℝ (Fin n))) ⁻¹' interior K_K,
        fun x hx ↦ by
          rcases interior_subset hx with ⟨_, ⟨y, hyK, rfl⟩, hyx⟩
          rwa [← κ.injective (Subtype.ext hyx)],
        isOpen_interior.preimage (continuous_subtype_val.comp κ.continuous), by
          change (κ HyperbolicSpace.origin : EuclideanSpace ℝ (Fin n)) ∈ interior K_K
          rwa [show (κ (HyperbolicSpace.origin : HyperbolicSpace n (-1)) :
              EuclideanSpace ℝ (Fin n)) = 0 by
            rw [coe_hyperbolicKleinHomeomorph, val_hyperboloidToKlein,
              ← HyperbolicSpace.toHyperboloid_def, HyperbolicSpace.coe_toHyperboloid_origin,
              inv_one, one_smul]]⟩
  · refine ⟨Φ ⁻¹' Metric.ball HyperbolicSpace.origin ρ,
      Φ.continuous.continuousAt.preimage_mem_nhds
        ((show Φ p = HyperbolicSpace.origin from hLp) ▸ Metric.ball_mem_nhds _ hρ),
      fun x ⟨hx_ball, hxK⟩ ↦ ?_⟩
    rw [mem_hyperbolicLambdaBall, show lam / Real.sqrt (-c) = μ from rfl, ← hw'_lorentz, hw'_eq]
    refine by_contra fun hxB ↦ hW_compl ⟨hx_ball, fun hB ↦ hxB ?_⟩ (subset_closure ⟨x, hxK, rfl⟩)
    change Φ x ∈ hyperbolicLambdaBall (-1) μ (μ, -u₀) at hB
    simpa [mem_hyperbolicLambdaBall] using hB

end LocalBodyEquiv

/-! ### Beltrami–Klein Regularity and Quadratic Support Lemmas -/

section BeltramiKleinSupport

/-- Every closed hyperbolically convex subset `K ⊆ HyperbolicSpace n (-1)` with nonempty interior
equals `closure (interior K)`. -/
theorem closure_interior_eq_hyperbolic {n : ℕ} {K : Set (HyperbolicSpace n (-1))}
    (hK_closed : IsClosed K) (hK_conv : IsHyperbolicConvex K) (hK_int : (interior K).Nonempty) :
    closure (interior K) = K := by
  let κ := hyperbolicKleinHomeomorph n
  let K_B : Set (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := κ '' K
  let K_E : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' K_B
  have hKE_eq : K_E = (fun p : HyperbolicSpace n (-1) ↦
      (hyperboloidToKlein p.val).toBall.1) '' K := by
    ext z; simp [K_E, K_B, κ]
  have hKE_conv : Convex ℝ K_E := hKE_eq ▸ isHyperbolicConvex_iff_convex_klein.mp hK_conv
  have hKB_int : (interior K_B).Nonempty := by
    rw [← κ.image_interior]; exact hK_int.image κ
  have hKE_int : (interior K_E).Nonempty := by
    rcases hKB_int with ⟨y, hy⟩
    exact ⟨(y : EuclideanSpace ℝ (Fin n)), mem_interior.mpr ⟨Subtype.val '' interior K_B,
      image_mono interior_subset, Metric.isOpen_ball.isOpenMap_subtype_val _ isOpen_interior,
      mem_image_of_mem _ hy⟩⟩
  have hcl_E : K_E ⊆ closure (interior K_E) := by
    have h := hKE_conv.closure_interior_eq_closure_of_nonempty_interior hKE_int
    exact subset_closure.trans h.symm.subset
  refine Subset.antisymm (closure_minimal interior_subset hK_closed) fun p hp ↦ ?_
  have hpE : (κ p : EuclideanSpace ℝ (Fin n)) ∈ closure (interior K_E) :=
    hcl_E (mem_image_of_mem Subtype.val (mem_image_of_mem κ hp))
  have h_sub_int : Subtype.val ⁻¹' interior K_E ⊆ interior K_B :=
    interior_maximal (fun y hy ↦ by
      rcases interior_subset hy with ⟨y', hy'B, hy'eq⟩
      rwa [← Subtype.ext hy'eq]) (isOpen_interior.preimage continuous_subtype_val)
  have hpB : κ p ∈ closure (interior K_B) := by
    rw [Metric.mem_closure_iff] at hpE ⊢
    intro ε hε
    obtain ⟨z, hz_int, hz_dist⟩ := hpE ε hε
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rcases interior_subset hz_int with ⟨y', _, rfl⟩; exact y'.2
    exact ⟨⟨z, hz_ball⟩, h_sub_int hz_int, hz_dist⟩
  rw [← κ.image_interior, ← κ.image_closure] at hpB
  rcases hpB with ⟨q, hq, hqp⟩
  rwa [← κ.injective hqp]

/-- Characterization of `hyperbolicLambdaBall (-1) μ w` in Beltrami–Klein coordinates. -/
theorem mem_hyperbolicLambdaBall_klein {n : ℕ} {μ : ℝ} {w : ℝ × EuclideanSpace ℝ (Fin n)}
    (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (hyperbolicKleinHomeomorph n).symm y ∈ hyperbolicLambdaBall (-1) μ w ↔
      w.1 - ⟪(y : EuclideanSpace ℝ (Fin n)), w.2⟫ ≤
        μ * Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  have hy_pos : 0 < Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
    Real.sqrt_pos.mpr (by
      have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1 := mem_ball_zero_iff.mp y.2
      nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin n))])
  rw [mem_hyperbolicLambdaBall, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one,
    coe_toHyperboloid_hyperbolicKleinHomeomorph_symm, TauCeti.lorentzForm_apply]
  dsimp only
  rw [real_inner_smul_left]
  have hlin : -((Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))⁻¹ *
      ⟪(y : EuclideanSpace ℝ (Fin n)), w.2⟫ -
      (Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))⁻¹ * w.1) =
      (w.1 - ⟪(y : EuclideanSpace ℝ (Fin n)), w.2⟫) /
        Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by ring
  rw [hlin, div_le_iff₀ hy_pos]

/-- Outward Beltrami–Klein normal identity and strict quadratic separation for a supporting
hyperbolic $\mu$-ball `hyperbolicLambdaBall (-1) μ w` passing through `q`. -/
theorem klein_normal_and_strict_local {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {w : ℝ × EuclideanSpace ℝ (Fin n)} (hw : IsHyperbolicLambdaParam (-1) μ w)
    {q : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hqw : -TauCeti.lorentzForm (((hyperbolicKleinHomeomorph n).symm q).toHyperboloid :
      ℝ × EuclideanSpace ℝ (Fin n)) w = μ) :
    let qn : ℝ := 1 - ‖(q : EuclideanSpace ℝ (Fin n))‖ ^ 2
    let v : EuclideanSpace ℝ (Fin n) :=
      -w.2 + (μ / Real.sqrt qn) • (q : EuclideanSpace ℝ (Fin n))
    0 < qn ∧ ⟪v, v⟫ - ⟪(q : EuclideanSpace ℝ (Fin n)), v⟫ ^ 2 = 1 ∧
      w.1 - ⟪(q : EuclideanSpace ℝ (Fin n)), w.2⟫ = μ * Real.sqrt qn ∧
      ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (hyperbolicKleinHomeomorph n).symm y ∈ hyperbolicLambdaBall (-1) μ w →
          ⟪(y : EuclideanSpace ℝ (Fin n)) - (q : EuclideanSpace ℝ (Fin n)), v⟫ +
            (μ / (2 * Real.sqrt qn)) *
              ‖(y : EuclideanSpace ℝ (Fin n)) - (q : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ 0 ∧
            ((y : EuclideanSpace ℝ (Fin n)) ≠ (q : EuclideanSpace ℝ (Fin n)) →
              0 < ‖(y : EuclideanSpace ℝ (Fin n)) - (q : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∧
              ⟪(y : EuclideanSpace ℝ (Fin n)) - (q : EuclideanSpace ℝ (Fin n)), v⟫ < 0) := by
  intro qn v
  have hqn : 0 < qn := by
    have hq : ‖(q : EuclideanSpace ℝ (Fin n))‖ < 1 := mem_ball_zero_iff.mp q.2
    dsimp only [qn]; nlinarith [norm_nonneg (q : EuclideanSpace ℝ (Fin n))]
  have hsq_qn : 0 < Real.sqrt qn := Real.sqrt_pos.mpr hqn
  have hqw_eq : w.1 - ⟪(q : EuclideanSpace ℝ (Fin n)), w.2⟫ = μ * Real.sqrt qn := by
    rw [coe_toHyperboloid_hyperbolicKleinHomeomorph_symm, TauCeti.lorentzForm_apply] at hqw
    dsimp only at hqw
    rw [real_inner_smul_left] at hqw
    have h1 : (w.1 - ⟪(q : EuclideanSpace ℝ (Fin n)), w.2⟫) / Real.sqrt qn = μ := by
      rw [show qn = 1 - ‖(q : EuclideanSpace ℝ (Fin n))‖ ^ 2 from rfl, div_eq_inv_mul]; linarith
    exact (div_eq_iff hsq_qn.ne').mp h1
  have hmink : w.1 ^ 2 - ‖w.2‖ ^ 2 = μ ^ 2 - 1 := by
    have h := (isHyperbolicLambdaParam_iff.mp hw).1
    rw [TauCeti.minkowskiNormSq_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one] at h
    exact h
  have hv_id : ⟪v, v⟫ - ⟪(q : EuclideanSpace ℝ (Fin n)), v⟫ ^ 2 = 1 := by
    let m : ℝ := μ / Real.sqrt qn
    have hm_qn : m * qn = μ * Real.sqrt qn := by
      have hsq : Real.sqrt qn * Real.sqrt qn = qn := Real.mul_self_sqrt hqn.le
      dsimp only [m]; field_simp [hsq_qn.ne']; linarith
    have hm_sq : m ^ 2 * qn = μ ^ 2 := by
      dsimp only [m]; rw [div_pow, Real.sq_sqrt hqn.le, div_mul_cancel₀ _ hqn.ne']
    have hqn_norm : ‖(q : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 - qn := by dsimp only [qn]; ring
    have hqw2 : ⟪(q : EuclideanSpace ℝ (Fin n)), w.2⟫ = w.1 - m * qn := by linarith
    have hqv : ⟪(q : EuclideanSpace ℝ (Fin n)), v⟫ = m - w.1 := by
      change ⟪(q : EuclideanSpace ℝ (Fin n)), -w.2 + m • (q : EuclideanSpace ℝ (Fin n))⟫ = m - w.1
      rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hqn_norm, hqw2]
      ring
    have hvv : ⟪v, v⟫ = ‖w.2‖ ^ 2 - 2 * m * (w.1 - m * qn) + m ^ 2 * (1 - qn) := by
      rw [real_inner_self_eq_norm_sq]
      change ‖-w.2 + m • (q : EuclideanSpace ℝ (Fin n))‖ ^ 2 = _
      rw [norm_add_sq_real, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_neg_left, real_inner_smul_right, real_inner_comm (q : EuclideanSpace ℝ (Fin n)) w.2,
        hqn_norm, hqw2]
      ring
    rw [hvv, hqv]
    linear_combination -hmink + hm_sq
  refine ⟨hqn, hv_id, hqw_eq, fun y hy ↦ ?_⟩
  have hy_in := (mem_hyperbolicLambdaBall_klein y).mp hy
  set d : EuclideanSpace ℝ (Fin n) :=
    (y : EuclideanSpace ℝ (Fin n)) - (q : EuclideanSpace ℝ (Fin n))
  have hyn_pos : 0 ≤ 1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    have hyb : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1 := mem_ball_zero_iff.mp y.2
    nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin n))]
  have hnorm_y : 1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      qn - 2 * ⟪(q : EuclideanSpace ℝ (Fin n)), d⟫ - ‖d‖ ^ 2 := by
    have hyq : (y : EuclideanSpace ℝ (Fin n)) = (q : EuclideanSpace ℝ (Fin n)) + d := by simp [d]
    rw [hyq, norm_add_sq_real]; dsimp only [qn]; ring
  have hsqrt_ub : Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) ≤
      Real.sqrt qn - (2 * ⟪(q : EuclideanSpace ℝ (Fin n)), d⟫ + ‖d‖ ^ 2) /
        (2 * Real.sqrt qn) := by
    have hrhs : Real.sqrt qn - (2 * ⟪(q : EuclideanSpace ℝ (Fin n)), d⟫ + ‖d‖ ^ 2) /
        (2 * Real.sqrt qn) = (qn + (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) /
          (2 * Real.sqrt qn) := by
      rw [hnorm_y]; field_simp [hsq_qn.ne']; linarith [Real.sq_sqrt hqn.le]
    rw [hrhs, le_div_iff₀ (by positivity)]
    have hsq_diff := sq_nonneg (Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) - Real.sqrt qn)
    nlinarith [Real.sq_sqrt hyn_pos, Real.sq_sqrt hqn.le]
  have hlin_id : ⟪d, v⟫ = (w.1 - ⟪(y : EuclideanSpace ℝ (Fin n)), w.2⟫) -
      (w.1 - ⟪(q : EuclideanSpace ℝ (Fin n)), w.2⟫) +
      (μ / Real.sqrt qn) * ⟪(q : EuclideanSpace ℝ (Fin n)), d⟫ := by
    dsimp only [v, d]
    simp only [inner_sub_left, inner_add_right, inner_neg_right, real_inner_smul_right]
    rw [real_inner_comm (q : EuclideanSpace ℝ (Fin n))]
    simp only [inner_sub_right]
    ring
  have hquad : ⟪d, v⟫ + (μ / (2 * Real.sqrt qn)) * ‖d‖ ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ub hμ.le
    have halg : μ * (Real.sqrt qn - (2 * ⟪(q : EuclideanSpace ℝ (Fin n)), d⟫ + ‖d‖ ^ 2) /
        (2 * Real.sqrt qn)) = μ * Real.sqrt qn -
        (μ / Real.sqrt qn) * ⟪(q : EuclideanSpace ℝ (Fin n)), d⟫ -
        (μ / (2 * Real.sqrt qn)) * ‖d‖ ^ 2 := by
      field_simp [hsq_qn.ne']; ring
    rw [halg] at hmul
    linarith [hy_in, hlin_id, hqw_eq]
  refine ⟨hquad, fun hne ↦ ?_⟩
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hcoef_pos : 0 < (μ / (2 * Real.sqrt qn)) * ‖d‖ ^ 2 := by positivity
  exact ⟨hd_pos, by linarith⟩

/-- Local containment of a Euclidean-convex subset `K_E ⊆ Metric.ball 0 1` in the Beltrami–Klein
image of `hyperbolicLambdaBall (-1) μ w` around `q` forces the outward normal `v` to be a global
Euclidean supporting normal of `K_E` at `q`. -/
theorem inner_le_zero_of_klein_local {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {K_E : Set (EuclideanSpace ℝ (Fin n))} (hKE_conv : Convex ℝ K_E)
    (hKE_ball : K_E ⊆ Metric.ball 0 1) {q : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hqK : (q : EuclideanSpace ℝ (Fin n)) ∈ K_E)
    {w : ℝ × EuclideanSpace ℝ (Fin n)} (hw : IsHyperbolicLambdaParam (-1) μ w)
    (hqw : -TauCeti.lorentzForm (((hyperbolicKleinHomeomorph n).symm q).toHyperboloid :
      ℝ × EuclideanSpace ℝ (Fin n)) w = μ)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V ∈ 𝓝 (q : EuclideanSpace ℝ (Fin n)))
    (hVK : ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (y : EuclideanSpace ℝ (Fin n)) ∈ V ∩ K_E →
        (hyperbolicKleinHomeomorph n).symm y ∈ hyperbolicLambdaBall (-1) μ w)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ K_E) :
    ⟪y - (q : EuclideanSpace ℝ (Fin n)),
      -w.2 + (μ / Real.sqrt (1 - ‖(q : EuclideanSpace ℝ (Fin n))‖ ^ 2)) •
        (q : EuclideanSpace ℝ (Fin n))⟫ ≤ 0 := by
  set v := -w.2 + (μ / Real.sqrt (1 - ‖(q : EuclideanSpace ℝ (Fin n))‖ ^ 2)) •
    (q : EuclideanSpace ℝ (Fin n))
  have hnorm_loc := (klein_normal_and_strict_local hμ hw hqw).2.2.2
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 - t) • (q : EuclideanSpace ℝ (Fin n)) + t • y ∈ V :=
    (show Continuous (fun t : ℝ ↦ (1 - t) • (q : EuclideanSpace ℝ (Fin n)) + t • y) by
      fun_prop).continuousAt.eventually (by simpa using hV)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
  by_contra hpos; push Not at hpos
  set qn := 1 - ‖(q : EuclideanSpace ℝ (Fin n))‖ ^ 2
  have hqn : 0 < qn := (klein_normal_and_strict_local hμ hw hqw).1
  let C : ℝ := (μ / (2 * Real.sqrt qn)) * ‖y - (q : EuclideanSpace ℝ (Fin n))‖ ^ 2 + 1
  have hC : 0 < C := by positivity
  let t : ℝ := min 1 (min (δ / 2) (⟪y - (q : EuclideanSpace ℝ (Fin n)), v⟫ / C))
  have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (half_pos hδ) (div_pos hpos hC))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  let zt : EuclideanSpace ℝ (Fin n) := (1 - t) • (q : EuclideanSpace ℝ (Fin n)) + t • y
  have hzt_K : zt ∈ K_E := hKE_conv hqK hy (by linarith) ht_pos.le (by ring)
  have hzt_V : zt ∈ V := hδ_sub (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ))
  have hzt_B := hVK ⟨zt, hKE_ball hzt_K⟩ ⟨hzt_V, hzt_K⟩
  have hquad := (hnorm_loc ⟨zt, hKE_ball hzt_K⟩ hzt_B).1
  have hzt_sub : zt - (q : EuclideanSpace ℝ (Fin n)) =
      t • (y - (q : EuclideanSpace ℝ (Fin n))) := by simp only [zt]; module
  change ⟪zt - (q : EuclideanSpace ℝ (Fin n)), v⟫ +
    (μ / (2 * Real.sqrt qn)) * ‖zt - (q : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ 0 at hquad
  rw [hzt_sub, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hquad
  have ht_bound : 0 ≤ ⟪y - (q : EuclideanSpace ℝ (Fin n)), v⟫ := hpos.le
  nlinarith [mul_pos ht_pos hpos,
    show 0 ≤ (μ / (2 * Real.sqrt qn)) * (t ^ 2 * ‖y - (q : EuclideanSpace ℝ (Fin n))‖ ^ 2) by
      positivity]

/-- Any maximizer on `K ⊆ EuclideanSpace ℝ (Fin n)` of a nonzero linear functional `⟪·, u⟫` lies
on `frontier K`. -/
theorem linear_support_mem_frontier_euc {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {u m : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hmK : m ∈ K) (hmax : ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪m, u⟫) :
    m ∈ frontier K := by
  refine ⟨subset_closure hmK, fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let y : EuclideanSpace ℝ (Fin n) := m + (δ / (2 * ‖u‖)) • u
  have hyK : y ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity),
      show δ / (2 * ‖u‖) * ‖u‖ = δ / 2 by field_simp [hu_pos.ne']]; linarith)
  have hy_val : ⟪y, u⟫ = ⟪m, u⟫ + (δ / (2 * ‖u‖)) * ‖u‖ ^ 2 := by
    rw [show y = m + (δ / (2 * ‖u‖)) • u from rfl, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  nlinarith [hmax y hyK, show (0 : ℝ) < (δ / (2 * ‖u‖)) * ‖u‖ ^ 2 by positivity]

/-- Every Euclidean frontier point of the Beltrami–Klein image of a compact subset
`K ⊆ HyperbolicSpace n (-1)` pulls back to a point of `frontier K`. -/
theorem klein_frontier_mem_hyperbolic_frontier {n : ℕ}
    {K : Set (HyperbolicSpace n (-1))} (hK_cpt : IsCompact K)
    {m : EuclideanSpace ℝ (Fin n)}
    (hm_fr : m ∈ frontier (Subtype.val '' (hyperbolicKleinHomeomorph n '' K))) :
    ∃ q : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (q : EuclideanSpace ℝ (Fin n)) = m ∧
        (hyperbolicKleinHomeomorph n).symm q ∈ frontier K := by
  let κ := hyperbolicKleinHomeomorph n
  set K_E : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' (κ '' K)
  have hKE_cpt : IsCompact K_E :=
    (hK_cpt.image κ.continuous).image continuous_subtype_val
  have hm_KE : m ∈ K_E := frontier_subset_iff_isClosed.mpr hKE_cpt.isClosed hm_fr
  rcases hm_KE with ⟨q, ⟨p, hpK, rfl⟩, rfl⟩
  refine ⟨κ p, rfl, ?_⟩
  rw [κ.symm_apply_apply]
  refine ⟨subset_closure hpK, fun hint ↦ hm_fr.2 ?_⟩
  have hopen : IsOpen (Subtype.val '' (κ '' interior K)) :=
    Metric.isOpen_ball.isOpenMap_subtype_val _ (κ.isOpenMap _ isOpen_interior)
  exact interior_maximal (image_mono (image_mono interior_subset)) hopen
    (mem_image_of_mem Subtype.val (mem_image_of_mem κ hint))

/-- In `HyperbolicSpace n (-1)` ($n \ge 2$, $\mu > 0$), if `K` is a compact locally $\mu$-convex
hyperbolically convex set, every nonzero Euclidean direction `u` has at most one maximizer of
`⟪·, u⟫` on the Beltrami–Klein image `Subtype.val '' (hyperbolicKleinHomeomorph n '' K)`. -/
theorem strict_support_unique_klein {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ)
    {K : Set (HyperbolicSpace n (-1))} (hK_cpt : IsCompact K) (hK_conv : IsHyperbolicConvex K)
    (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ Subtype.val '' (hyperbolicKleinHomeomorph n '' K))
    (hx₂ : x₂ ∈ Subtype.val '' (hyperbolicKleinHomeomorph n '' K))
    (hmax₁ : ∀ y ∈ Subtype.val '' (hyperbolicKleinHomeomorph n '' K), ⟪y, u⟫ ≤ ⟪x₁, u⟫)
    (hmax₂ : ∀ y ∈ Subtype.val '' (hyperbolicKleinHomeomorph n '' K), ⟪y, u⟫ ≤ ⟪x₂, u⟫) :
    x₁ = x₂ := by
  set K_E : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' (hyperbolicKleinHomeomorph n '' K)
  have hKE_conv : Convex ℝ K_E := by
    have heq : K_E = (fun p : HyperbolicSpace n (-1) ↦
        (hyperboloidToKlein p.val).toBall.1) '' K := by
      ext z; simp [K_E]
    exact heq ▸ isHyperbolicConvex_iff_convex_klein.mp hK_conv
  have hKE_ball : K_E ⊆ Metric.ball 0 1 := by rintro _ ⟨q, _, rfl⟩; exact q.2
  by_contra hne
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm_mem : m ∈ K_E := hKE_conv hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hm_fr : m ∈ frontier K_E :=
    linear_support_mem_frontier_euc hu hm_mem fun y hy ↦ by
      have heq : ⟪x₁, u⟫ = ⟪x₂, u⟫ := le_antisymm (hmax₂ x₁ hx₁) (hmax₁ x₂ hx₂)
      have hm_val : ⟪m, u⟫ = ⟪x₁, u⟫ := by
        simp only [m, inner_add_left, real_inner_smul_left]; linarith
      linarith [hmax₁ y hy]
  obtain ⟨qm, hqm_eq, hpm_fr⟩ := klein_frontier_mem_hyperbolic_frontier hK_cpt hm_fr
  obtain ⟨w, hw, U, hU, hpmw, hUfr⟩ := hK_loc _ hpm_fr
  obtain ⟨U_b, hU_b, hU_bK⟩ := (isLocallyLambdaConvexHyperbolic_iff_local_body hn
    (by norm_num) hμ hK_cpt.isClosed hK_conv hpm_fr hw hpmw).mp ⟨U, hU, hUfr⟩
  have hpmw' : -TauCeti.lorentzForm (((hyperbolicKleinHomeomorph n).symm qm).toHyperboloid :
      ℝ × EuclideanSpace ℝ (Fin n)) w = μ := by simpa using hpmw
  have hloc_quad := (klein_normal_and_strict_local hμ hw hpmw').2.2.2
  have hqm_nhds : (hyperbolicKleinHomeomorph n).symm ⁻¹' U_b ∈ 𝓝 qm :=
    (hyperbolicKleinHomeomorph n).symm.continuous.continuousAt.preimage_mem_nhds hU_b
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hqm_nhds
  let d : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (x₂ - x₁)
  have hd_ne : d ≠ 0 := fun hd0 ↦ hne (sub_eq_zero.mp (by simpa [d] using hd0)).symm
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let t : ℝ := min 1 (δ / (2 * ‖d‖))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_norm : t * ‖d‖ < δ := by
    have h2 : δ / (2 * ‖d‖) * ‖d‖ = δ / 2 := by field_simp [hd_pos.ne']
    nlinarith [min_le_right (1 : ℝ) (δ / (2 * ‖d‖))]
  have hpm_neg : ∀ s : ℝ, |s| = 1 →
      ⟪(m + (s * t) • d) - (qm : EuclideanSpace ℝ (Fin n)),
        -w.2 + (μ / Real.sqrt (1 - ‖(qm : EuclideanSpace ℝ (Fin n))‖ ^ 2)) •
          (qm : EuclideanSpace ℝ (Fin n))⟫ < 0 := fun s hs ↦ by
    have hK' : m + (s * t) • d ∈ K_E := by
      rw [show m + (s * t) • d = ((1 - s * t) / 2) • x₁ + ((1 + s * t) / 2) • x₂ by
        simp only [m, d]; module]
      have hst : |s * t| ≤ 1 := by rw [abs_mul, hs, one_mul, abs_of_pos ht_pos]; exact ht_le1
      exact hKE_conv hx₁ hx₂ (by linarith [(abs_le.mp hst).2]) (by linarith [(abs_le.mp hst).1])
        (by ring)
    let ys : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨m + (s * t) • d, hKE_ball hK'⟩
    have hys_U : (hyperbolicKleinHomeomorph n).symm ys ∈ U_b := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      change ‖(m + (s * t) • d) - (qm : EuclideanSpace ℝ (Fin n))‖ < δ
      rw [hqm_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
        abs_of_pos ht_pos]
      exact ht_norm)
    have hys_K : (hyperbolicKleinHomeomorph n).symm ys ∈ K := by
      rcases hK' with ⟨q', ⟨p', hp'K, rfl⟩, hq'eq⟩
      have hys_eq : ys = hyperbolicKleinHomeomorph n p' := Subtype.ext hq'eq.symm
      rw [hys_eq, (hyperbolicKleinHomeomorph n).symm_apply_apply]; exact hp'K
    have hys_ne : (ys : EuclideanSpace ℝ (Fin n)) ≠ (qm : EuclideanSpace ℝ (Fin n)) := by
      change m + (s * t) • d ≠ (qm : EuclideanSpace ℝ (Fin n))
      rw [hqm_eq]; intro heq
      have h0 : (s * t) • d = 0 := by simpa using congrArg (fun z ↦ z - m) heq
      rcases smul_eq_zero.mp h0 with hst0 | hd0
      · have : |s * t| = 0 := by rw [hst0, abs_zero]
        rw [abs_mul, hs, one_mul, abs_of_pos ht_pos] at this; linarith
      · exact hd_ne hd0
    exact (hloc_quad ys (hU_bK ⟨hys_U, hys_K⟩)).2 hys_ne |>.2
  have h1 := hpm_neg 1 (by norm_num)
  have h2 := hpm_neg (-1) (by norm_num)
  rw [hqm_eq, one_mul, add_sub_cancel_left, real_inner_smul_left] at h1
  rw [hqm_eq, neg_one_mul, neg_smul, add_sub_cancel_left, inner_neg_left,
    real_inner_smul_left] at h2
  linarith

/-- If every nonzero direction `u` has a unique support point `x u` on a compact convex body
`KB` in `EuclideanSpace ℝ (Fin n)`, then `x` is continuous at every `u₀ ≠ 0`. -/
theorem supportPoint_continuousAt_euc {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_cpt : IsCompact K) {KB : ConvexBody (EuclideanSpace ℝ (Fin n))} (hKB : (KB : Set _) = K)
    {x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ u, x u ∈ K) (hx_eq : ∀ u, ⟪x u, u⟫ = KB.innerSupportFun u)
    (hx_unique : ∀ {u y : EuclideanSpace ℝ (Fin n)}, u ≠ 0 → y ∈ K →
      (∀ w ∈ K, ⟪w, u⟫ ≤ ⟪y, u⟫) → y = x u)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ≠ 0) : ContinuousAt x u₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_contra hnot; push Not at hnot
  choose u hu_dist hx_dist using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨y, hyK, φ, hφ_mono, hy_tend⟩ := hK_cpt.tendsto_subseq (fun k ↦ hx_mem (u k))
  have hu_tend : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 u₀) := Metric.tendsto_atTop.mpr fun η hη ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hη
    ⟨N, fun k hk ↦ lt_trans (hu_dist (φ k)) (lt_of_le_of_lt (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1))
      hN)⟩
  have hmax_y : ∀ w ∈ K, ⟪w, u₀⟫ ≤ ⟪y, u₀⟫ := fun w hw ↦
    le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hu_tend) (hy_tend.inner hu_tend)
      (Eventually.of_forall fun k ↦
        (KB.inner_le_innerSupportFun (u (φ k)) (by rwa [← SetLike.mem_coe, hKB])).trans_eq
          (hx_eq (u (φ k))).symm)
  have hge : ε ≤ dist y (x u₀) :=
    ge_of_tendsto (hy_tend.dist tendsto_const_nhds) (Eventually.of_forall fun k ↦ hx_dist (φ k))
  rw [hx_unique hu₀ hyK hmax_y, dist_self] at hge; linarith

/-- Lorentz-polar Parseval inequality bounding the polar support height functional along any point
`(x0, x1)` in the open unit disk satisfying the Beltrami–Klein $\mu$-ball inequality. -/
theorem lorentz_parseval_polar {μ w0 w20 w21 x0 x1 θ : ℝ}
    (hw : w0 ^ 2 - w20 ^ 2 - w21 ^ 2 = μ ^ 2 - 1)
    (hx : x0 ^ 2 + x1 ^ 2 < 1)
    (hnonneg : 0 ≤ w0 - (x0 * w20 + x1 * w21))
    (hle : w0 - (x0 * w20 + x1 * w21) ≤ μ * Real.sqrt (1 - x0 ^ 2 - x1 ^ 2)) :
    let H : ℝ := x0 * Real.cos θ + x1 * Real.sin θ
    0 < 1 - H ^ 2 ∧
      w0 * H - Real.sqrt (1 - H ^ 2) - (w20 * Real.cos θ + w21 * Real.sin θ) ≤ 0 := by
  intro H
  set co := Real.cos θ; set si := Real.sin θ
  have hcs : co ^ 2 + si ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  set z : ℝ := Real.sqrt (1 - x0 ^ 2 - x1 ^ 2)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have hz_sq : z ^ 2 = 1 - x0 ^ 2 - x1 ^ 2 := Real.sq_sqrt (by linarith)
  have hQ_pos : 0 < 1 - H ^ 2 := by
    have hid : 1 - H ^ 2 = (1 - x0 ^ 2 - x1 ^ 2) + (-x0 * si + x1 * co) ^ 2 := by
      change 1 - (x0 * co + x1 * si) ^ 2 = _
      linear_combination -(x0 ^ 2 + x1 ^ 2) * hcs
    rw [hid]; nlinarith [sq_nonneg (-x0 * si + x1 * co)]
  refine ⟨hQ_pos, ?_⟩
  by_cases hneg : w0 * H - (w20 * co + w21 * si) ≤ 0
  · linarith [Real.sqrt_nonneg (1 - H ^ 2)]
  · push Not at hneg
    suffices hsq : (w0 * H - (w20 * co + w21 * si)) ^ 2 ≤ 1 - H ^ 2 by
      have h1 := (sq_le_sq₀ hneg.le (Real.sqrt_nonneg _)).mp
        (hsq.trans_eq (Real.sq_sqrt hQ_pos.le).symm)
      linarith
    set A : ℝ := (w0 - (x0 * w20 + x1 * w21)) / z
    have hA_sq : A ^ 2 ≤ μ ^ 2 := by
      have hA0 : 0 ≤ A := div_nonneg hnonneg hz_pos.le
      have hAle : A ≤ μ := (div_le_iff₀ hz_pos).mpr hle
      nlinarith
    set Hp : ℝ := -x0 * si + x1 * co
    set T : ℝ := w0 * Hp - w20 * (-si + x1 * H) - w21 * (co - x0 * H)
    have hparseval : (w0 * H - (w20 * co + w21 * si)) ^ 2 * (1 - x0 ^ 2 - x1 ^ 2) + T ^ 2 =
        (1 - H ^ 2) * ((1 - μ ^ 2) * (1 - x0 ^ 2 - x1 ^ 2) +
          (w0 - (x0 * w20 + x1 * w21)) ^ 2) := by
      dsimp only [T, Hp, H]
      linear_combination -(1 - (x0 * co + x1 * si) ^ 2) * (1 - x0 ^ 2 - x1 ^ 2) * hw +
        (w0 ^ 2 * (x0 ^ 2 + x1 ^ 2) - 2 * w0 * (x0 * w20 + x1 * w21) +
          w20 ^ 2 + w21 ^ 2 - (x0 * w21 - x1 * w20) ^ 2) * hcs
    have hAz : A ^ 2 * z ^ 2 = (w0 - (x0 * w20 + x1 * w21)) ^ 2 := by
      dsimp only [A]; rw [div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hz_pos).ne']
    have hparseval' : (w0 * H - (w20 * co + w21 * si)) ^ 2 * z ^ 2 + T ^ 2 =
        (1 - H ^ 2) * ((1 - μ ^ 2 + A ^ 2) * z ^ 2) := by
      rw [hz_sq]
      calc (w0 * H - (w20 * co + w21 * si)) ^ 2 * (1 - x0 ^ 2 - x1 ^ 2) + T ^ 2
          = (1 - H ^ 2) * ((1 - μ ^ 2) * (1 - x0 ^ 2 - x1 ^ 2) +
              (w0 - (x0 * w20 + x1 * w21)) ^ 2) := hparseval
        _ = (1 - H ^ 2) * ((1 - μ ^ 2 + A ^ 2) * (1 - x0 ^ 2 - x1 ^ 2)) := by
            rw [← hz_sq]; linear_combination (1 - H ^ 2) * (-hAz)
    have hmul_le : (w0 * H - (w20 * co + w21 * si)) ^ 2 * z ^ 2 ≤ (1 - H ^ 2) * z ^ 2 := by
      have h1 : (1 - μ ^ 2 + A ^ 2) * z ^ 2 ≤ 1 * z ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg z)
      have h2 := mul_le_mul_of_nonneg_left h1 hQ_pos.le
      nlinarith [sq_nonneg T]
    exact le_of_mul_le_mul_right hmul_le (sq_pos_of_pos hz_pos)

/-- Algebraic height-comparison identity expressing `(μ / z - H / sqH) - w1` in terms of the
Beltrami–Klein support deficit `D`, the polar height functional `G`, and its formal derivative
`dG`. -/
theorem polar_master_w0_identity {μ w1 w20 w21 x0 x1 θ z sqH : ℝ}
    (hz : z ≠ 0) (hz2 : z ^ 2 = 1 - x0 ^ 2 - x1 ^ 2)
    (hsqH : sqH ≠ 0) (hsqH2 : sqH ^ 2 = 1 - (x0 * Real.cos θ + x1 * Real.sin θ) ^ 2) :
    let H : ℝ := x0 * Real.cos θ + x1 * Real.sin θ
    let Hp : ℝ := -x0 * Real.sin θ + x1 * Real.cos θ
    let D : ℝ := μ * z - (w1 - (x0 * w20 + x1 * w21))
    let G : ℝ := w1 * H - sqH - (w20 * Real.cos θ + w21 * Real.sin θ)
    let dG : ℝ := (w1 + H / sqH) * Hp - (-w20 * Real.sin θ + w21 * Real.cos θ)
    (μ / z - H / sqH) - w1 = (D + H * G + Hp * dG) / z ^ 2 := by
  intro H Hp D G dG
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  dsimp only [D, G, dG, H, Hp]
  field_simp [hz, hsqH]
  linear_combination (-(x0 * Real.cos θ + x1 * Real.sin θ) - w1 * sqH) * hz2 +
    (x0 * Real.cos θ + x1 * Real.sin θ) * hsqH2 -
    ((w1 * sqH + (x0 * Real.cos θ + x1 * Real.sin θ)) * (x0 ^ 2 + x1 ^ 2) -
      (x0 * w20 + x1 * w21) * sqH) * hcs

end BeltramiKleinSupport

end SpaceForm

end
