module

public import PaperLib.Geometry.SpaceForm.BlaschkeRolling.HyperbolicPlanar

/-!
# Blaschke's Rolling Theorem in Hyperbolic Space Forms

Higher-dimensional slice reduction, curvature rescaling, Blaschke's rolling theorem, and
explicit examples and counterexamples in constant-curvature hyperbolic spaces
`SpaceForm.HyperbolicSpace n c` ($c < 0$, $n \ge 2$, $\lambda > 0$), proved uniformly across all
three hyperbolic $\lambda$-ball regimes (geodesic balls $\lambda > \sqrt{-c}$, horoballs
$\lambda = \sqrt{-c}$, and equidistant regions $0 < \lambda < \sqrt{-c}$).

## Main declarations

* `SpaceForm.subset_hyperbolicLambdaBall_of_isLocallyLambdaConvex`,
  `SpaceForm.blaschke_rolling_hyperbolic`,
  `SpaceForm.isLocallyLambdaConvexHyperbolic_iff_isGloballyLambdaConvex`.
* `SpaceForm.hyperbolic_geodesicBall_blaschke_witness`,
  `SpaceForm.hyperbolic_largeBall_not_isLocallyLambdaConvex`,
  `SpaceForm.hyperbolic_horoballLens_blaschke_witness`: explicit examples and counterexamples
  on `HyperbolicSpace 2 (-1)` for geodesic balls, balls of strictly larger radius, and horoball
  lenses.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace SpaceForm

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def vec2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma e2_norm_sq (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have := real_inner_self_eq_norm_sq v
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, ← sq] at this
  linarith

private lemma inner_vec2 (x : E2) (a b : ℝ) : ⟪x, vec2 a b⟫ = x 0 * a + x 1 * b := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, vec2, mul_comm]

private lemma norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [e2_norm_sq, vec2_zero, vec2_one]

/-! ### Higher-Dimensional Slice Reduction & Hyperbolic Blaschke Rolling Theorem -/

section HyperbolicBlaschkeTheorem

private lemma cosh_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Real.cosh a = Real.cosh b) : a = b := by
  have h1 := Real.cosh_le_cosh.mp h.le
  have h2 := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2; linarith

private lemma slice_lambdaParam_finTwo {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {e₁ e₂ : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    {E_emb : E2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hE_inner : ∀ (y : E2) (z : EuclideanSpace ℝ (Fin n)),
      ⟪E_emb y, z⟫ = y 0 * ⟪e₁, z⟫ + y 1 * ⟪e₂, z⟫)
    {ι : HyperbolicSpace 2 (-1) → HyperbolicSpace n (-1)}
    (hι_val : ∀ x : HyperbolicSpace 2 (-1),
      ((ι x).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
        ((x.toHyperboloid : ℝ × E2).1, E_emb (x.toHyperboloid : ℝ × E2).2))
    {x₂ : HyperbolicSpace 2 (-1)} {wx : ℝ × EuclideanSpace ℝ (Fin n)}
    (hwx : IsHyperbolicLambdaParam (-1) μ wx)
    (hxwx : -TauCeti.lorentzForm ((ι x₂).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) wx = μ) :
    ∃ w₂ : ℝ × E2, IsHyperbolicLambdaParam (-1) μ w₂ ∧
      -TauCeti.lorentzForm (x₂.toHyperboloid : ℝ × E2) w₂ = μ / Real.sqrt (-(-1 : ℝ)) ∧
      ∀ y : HyperbolicSpace 2 (-1), ι y ∈ hyperbolicLambdaBall (-1) μ wx →
        y ∈ hyperbolicLambdaBall (-1) μ w₂ := by
  let wp : ℝ × E2 := (wx.1, vec2 ⟪e₁, wx.2⟫ ⟪e₂, wx.2⟫)
  have hwp_lorentz : ∀ y : HyperbolicSpace 2 (-1),
      TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) wp =
        TauCeti.lorentzForm ((ι y).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) wx := fun y ↦ by
    rw [hι_val, TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply, hE_inner, inner_vec2]
  have hwp_norm : μ ^ 2 - 1 ≤ TauCeti.minkowskiNormSq wp := by
    have hm := (isHyperbolicLambdaParam_iff.mp hwx).1
    rw [TauCeti.minkowskiNormSq_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one,
      div_one] at hm
    rw [TauCeti.minkowskiNormSq_def, norm_vec2_sq]
    have hbessel : ⟪e₁, wx.2⟫ ^ 2 + ⟪e₂, wx.2⟫ ^ 2 ≤ ‖wx.2‖ ^ 2 := by
      have hrem : 0 ≤ ‖wx.2 - (⟪e₁, wx.2⟫ • e₁ + ⟪e₂, wx.2⟫ • e₂)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, he₁, he₂, mul_one, mul_one, real_inner_smul_left,
        real_inner_smul_right, he₁₂, mul_zero, mul_zero, mul_zero, add_zero, sq_abs, sq_abs,
        inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm wx.2 e₁, real_inner_comm wx.2 e₂] at hrem
      rw [real_inner_comm wx.2 e₁, real_inner_comm wx.2 e₂]
      nlinarith only [hrem]
    linarith only [hm, hbessel]
  let xh : ℝ × E2 := (x₂.toHyperboloid : ℝ × E2)
  have hxh_self : TauCeti.lorentzForm xh xh = -1 :=
    TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one x₂.toHyperboloid
  have hx1 : 0 < xh.1 := by
    dsimp only [xh]; rw [HyperbolicSpace.toHyperboloid_def]; exact x₂.val.time_pos
  have hx_sq : xh.1 ^ 2 - ‖xh.2‖ ^ 2 = 1 := by
    have h := HyperboloidSpace.minkowskiNormSq_eq_one x₂.val
    rw [TauCeti.minkowskiNormSq_def] at h; simpa [xh, HyperbolicSpace.toHyperboloid_def] using h
  let v : ℝ × E2 := wp - μ • xh
  have hx_wp : TauCeti.lorentzForm xh wp = -μ := by rw [hwp_lorentz x₂]; linarith only [hxwx]
  have hxv : TauCeti.lorentzForm xh v = 0 := by
    simp only [v, map_sub, map_smul, smul_eq_mul, hx_wp, hxh_self]; ring
  have hvv_eq : TauCeti.lorentzForm v v = μ ^ 2 - TauCeti.minkowskiNormSq wp := by
    have hwp_self : TauCeti.lorentzForm wp wp = -TauCeti.minkowskiNormSq wp :=
      TauCeti.lorentzForm_self wp
    have hwp_x : TauCeti.lorentzForm wp xh = -μ := (TauCeti.lorentzForm_comm wp xh).trans hx_wp
    simp only [v, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hwp_self, hwp_x, hx_wp,
      hxh_self]; ring
  have hvv_nn : 0 ≤ TauCeti.lorentzForm v v := by
    rw [TauCeti.lorentzForm_apply] at hxv ⊢
    have hv1 : xh.1 * v.1 = ⟪xh.2, v.2⟫ := by linarith only [hxv]
    have hcs : (xh.1 * v.1) ^ 2 ≤ ‖xh.2‖ ^ 2 * ‖v.2‖ ^ 2 := by
      rw [hv1, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm xh.2 v.2) 2).trans_eq (mul_pow _ _ _)
    have h1 : ‖v.2‖ ^ 2 ≤ xh.1 ^ 2 * (‖v.2‖ ^ 2 - v.1 ^ 2) := by nlinarith only [hx_sq, hcs]
    have h2 : 0 ≤ ‖v.2‖ ^ 2 - v.1 ^ 2 := by nlinarith only [h1, sq_nonneg ‖v.2‖, sq_pos_of_pos hx1]
    rw [real_inner_self_eq_norm_sq]; linarith only [h2]
  have hvv_le1 : TauCeti.lorentzForm v v ≤ 1 := by linarith only [hvv_eq, hwp_norm]
  have hex_t : ∃ t : ℝ × E2, TauCeti.lorentzForm xh t = 0 ∧ TauCeti.lorentzForm t t = 1 ∧
      ∃ a ∈ Icc (0 : ℝ) 1, v = a • t := by
    by_cases hvv0 : TauCeti.lorentzForm v v = 0
    · have hv0 : v = 0 := by
        rw [TauCeti.lorentzForm_apply] at hxv hvv0
        have hv1 : xh.1 * v.1 = ⟪xh.2, v.2⟫ := by linarith only [hxv]
        have hcs : (xh.1 * v.1) ^ 2 ≤ ‖xh.2‖ ^ 2 * ‖v.2‖ ^ 2 := by
          rw [hv1, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
            (abs_real_inner_le_norm xh.2 v.2) 2).trans_eq (mul_pow _ _ _)
        rw [real_inner_self_eq_norm_sq] at hvv0
        have hv2_0 : v.2 = 0 :=
          norm_eq_zero.mp (by nlinarith only [hx_sq, hcs, hvv0, norm_nonneg v.2])
        have hv1_0 : v.1 = 0 := by rw [hv2_0, norm_zero] at hvv0; nlinarith only [hvv0]
        exact Prod.ext hv1_0 hv2_0
      obtain ⟨u, hu_n, hu_o⟩ := exists_unit_orth_one (le_rfl : 2 ≤ 2) xh.2
      refine ⟨(0, u), ?_, ?_, 0, ⟨le_rfl, zero_le_one⟩, by rw [hv0, zero_smul]⟩
      · rw [TauCeti.lorentzForm_apply]; simp [real_inner_comm, hu_o]
      · rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, hu_n]; norm_num
    · have hvv_pos : 0 < TauCeti.lorentzForm v v := lt_of_le_of_ne hvv_nn (Ne.symm hvv0)
      let a := Real.sqrt (TauCeti.lorentzForm v v)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hvv_pos
      refine ⟨a⁻¹ • v, ?_, ?_, a, ⟨ha_pos.le, Real.sqrt_le_one.mpr hvv_le1⟩, by
        rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]⟩
      · rw [map_smul, smul_eq_mul, hxv, mul_zero]
      · simp only [map_smul, smul_apply, smul_eq_mul]
        have hsq : a ^ 2 = TauCeti.lorentzForm v v := Real.sq_sqrt hvv_pos.le
        rw [← hsq]; field_simp [ha_pos.ne']
  obtain ⟨t, hxt, htt, a, ⟨ha0, ha1⟩, hv_eq⟩ := hex_t
  let w₂ : ℝ × E2 := μ • xh + t
  have hw₂_param : IsHyperbolicLambdaParam (-1) μ w₂ := by
    rw [isHyperbolicLambdaParam_iff]; refine ⟨?_, fun hge ↦ ?_⟩
    · rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one]
      have h1 : TauCeti.lorentzForm w₂ w₂ = 1 - μ ^ 2 := by
        have htx : TauCeti.lorentzForm t xh = 0 := (TauCeti.lorentzForm_comm t xh).trans hxt
        simp only [w₂, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hxh_self, hxt, htx,
          htt]; ring
      rw [TauCeti.lorentzForm_self] at h1; linarith only [h1]
    · rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one] at hge
      rw [TauCeti.lorentzForm_apply] at hxt htt
      rw [real_inner_self_eq_norm_sq] at htt
      have ht1 : xh.1 * t.1 = ⟪xh.2, t.2⟫ := by linarith only [hxt]
      have hcs : (xh.1 * t.1) ^ 2 ≤ ‖xh.2‖ ^ 2 * ‖t.2‖ ^ 2 := by
        rw [ht1, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm xh.2 t.2) 2).trans_eq (mul_pow _ _ _)
      have ht1_lt : |t.1| < xh.1 := by
        have hsq_lt : t.1 ^ 2 < xh.1 ^ 2 := by nlinarith only [hx_sq, htt, hcs]
        exact (sq_lt_sq₀ (abs_nonneg _) hx1.le).mp (by rwa [sq_abs])
      change 0 < μ * xh.1 + t.1; nlinarith only [hge, hx1, (abs_lt.mp ht1_lt).1]
  have hx₂_w₂ : -TauCeti.lorentzForm (x₂.toHyperboloid : ℝ × E2) w₂ =
      μ / Real.sqrt (-(-1 : ℝ)) := by
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one]
    change -TauCeti.lorentzForm xh (μ • xh + t) = μ
    simp only [map_add, map_smul, smul_eq_mul, hxh_self, hxt]; ring
  refine ⟨w₂, hw₂_param, hx₂_w₂, fun y hyB ↦ ?_⟩
  have hy_wp : -TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) wp ≤ μ := by
    have h := mem_hyperbolicLambdaBall.mp hyB
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one] at h
    rwa [hwp_lorentz y]
  rw [mem_hyperbolicLambdaBall, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one]
  have hwp_decomp : wp = μ • xh + a • t := by rw [← hv_eq]; simp [v]
  have hyx : 1 ≤ -TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) xh :=
    TauCeti.Hyperboloid.one_le_neg_lorentzForm y.toHyperboloid x₂.toHyperboloid
  rw [hwp_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, neg_add] at hy_wp
  have hyt_nn : 0 ≤ a * TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) t := by
    nlinarith only [hy_wp, hyx, hμ]
  have hyt_ge : a * TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) t ≤
      TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) t := by
    rcases ha0.eq_or_lt with rfl | ha_pos
    · rw [zero_mul]; exact le_of_not_gt fun hlt ↦ by
        have h1 : -(μ * TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) xh) ≤ μ := by
          simpa using hy_wp
        have hyx_eq : -TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) xh = 1 := by
          nlinarith only [h1, hyx, hμ]
        have hy_eq : y = x₂ := by
          have hd := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) y x₂
          rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul, hyx_eq] at hd
          exact dist_eq_zero.mp
            (cosh_eq_of_nonneg dist_nonneg le_rfl (hd.trans Real.cosh_zero.symm))
        rw [hy_eq, hxt] at hlt; exact lt_irrefl _ hlt
    · have : 0 ≤ TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) t :=
        nonneg_of_mul_nonneg_right hyt_nn ha_pos
      nlinarith only [ha1, this]
  change -TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) (μ • xh + t) ≤ μ
  rw [map_add, map_smul, smul_eq_mul, neg_add]; linarith only [hy_wp, hyt_ge]

private lemma subset_hyperbolicLambdaBall_unit {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ)
    {K : Set (HyperbolicSpace n (-1))} (hK_body : IsHyperbolicConvexBody K)
    (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K)
    {p : HyperbolicSpace n (-1)} (hp_fr : p ∈ frontier K)
    {w : ℝ × EuclideanSpace ℝ (Fin n)} (hw : IsHyperbolicLambdaParam (-1) μ w)
    (hpw : -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w = μ)
    {U : Set (HyperbolicSpace n (-1))} (hU : U ∈ 𝓝 p)
    (hUfr : U ∩ frontier K ⊆ hyperbolicLambdaBall (-1) μ w) :
    K ⊆ hyperbolicLambdaBall (-1) μ w := by
  obtain ⟨hK_cpt, hK_conv, hK_int⟩ := isHyperbolicConvexBody_iff.mp hK_body
  rw [← closure_interior_eq_hyperbolic hK_cpt.isClosed hK_conv hK_int]
  refine closure_minimal (fun q₀ hq₀_int ↦ ?_) (isClosed_hyperbolicLambdaBall (-1) μ w)
  obtain ⟨L, hqL, hFL, hLp⟩ := HyperbolicSpace.exists_isometry_to_origin p
  let Φ := HyperbolicSpace.ofLorentz (c := -1) L hqL hFL
  let K' : Set (HyperbolicSpace n (-1)) := Φ '' K
  let q' : HyperbolicSpace n (-1) := Φ q₀
  let w' : ℝ × EuclideanSpace ℝ (Fin n) := L w
  have hw' : IsHyperbolicLambdaParam (-1) μ w' :=
    HyperbolicSpace.isHyperbolicLambdaParam_ofLorentz (by norm_num) L hqL hFL hw
  have hK'_cpt : IsCompact K' := hK_cpt.image Φ.continuous
  have hK'_conv : IsHyperbolicConvex K' :=
    HyperbolicSpace.isHyperbolicConvex_ofLorentz_image L hqL hFL hK_conv
  have hK'_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K' :=
    isLocallyLambdaConvexHyperbolic_ofLorentz_image L hqL hFL hK_loc
  have horig_fr : HyperbolicSpace.origin ∈ frontier K' := by
    rw [show K' = Φ.toHomeomorph '' K from rfl, ← Φ.toHomeomorph.image_frontier]
    exact ⟨p, hp_fr, hLp⟩
  have hq'_int : q' ∈ interior K' := by
    rw [show K' = Φ.toHomeomorph '' K from rfl, ← Φ.toHomeomorph.image_interior]
    exact ⟨q₀, hq₀_int, rfl⟩
  have horig_w' : -TauCeti.lorentzForm
      ((HyperbolicSpace.origin : HyperbolicSpace n (-1)).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin n)) w' = μ := by
    rw [← hLp]; change -TauCeti.lorentzForm ((Φ p).toHyperboloid : _) (L w) = μ
    rw [HyperbolicSpace.coe_toHyperboloid_ofLorentz, lorentzForm_ofLorentz L hqL]; exact hpw
  have hw'1 : w'.1 = μ := by
    rw [HyperbolicSpace.coe_toHyperboloid_origin, TauCeti.lorentzForm_apply] at horig_w'
    simpa using horig_w'
  have hw'2_norm : ‖w'.2‖ = 1 := by
    have hm := (isHyperbolicLambdaParam_iff.mp hw').1
    rw [TauCeti.minkowskiNormSq_def, hw'1, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one,
      div_one] at hm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hU'_loc : ∃ U' ∈ 𝓝 (HyperbolicSpace.origin : HyperbolicSpace n (-1)),
      U' ∩ frontier K' ⊆ hyperbolicLambdaBall (-1) μ w' := by
    refine ⟨Φ '' U, hLp ▸ Φ.toHomeomorph.isOpenMap.image_mem_nhds hU, ?_⟩
    rintro y ⟨⟨u, huU, rfl⟩, hu_fr⟩
    rw [show K' = Φ.toHomeomorph '' K from rfl, ← Φ.toHomeomorph.image_frontier] at hu_fr
    rcases hu_fr with ⟨u', hu'_fr, hu_eq⟩
    have huu' : u' = u := Φ.injective hu_eq
    rw [← HyperbolicSpace.ofLorentz_image_hyperbolicLambdaBall L hqL hFL w]
    exact ⟨u, hUfr ⟨huU, huu' ▸ hu'_fr⟩, rfl⟩
  suffices hq'_mem : q' ∈ hyperbolicLambdaBall (-1) μ w' by
    rw [mem_hyperbolicLambdaBall] at hq'_mem ⊢
    have heq : TauCeti.lorentzForm (q'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w' =
        TauCeti.lorentzForm (q₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w := by
      change TauCeti.lorentzForm ((Φ q₀).toHyperboloid : _) (L w) = _
      rw [HyperbolicSpace.coe_toHyperboloid_ofLorentz, lorentzForm_ofLorentz L hqL]
    rwa [heq] at hq'_mem
  let e₁ : EuclideanSpace ℝ (Fin n) := w'.2
  have he₁ : ‖e₁‖ = 1 := hw'2_norm
  let q_sp : EuclideanSpace ℝ (Fin n) := (q'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
  let v_perp : EuclideanSpace ℝ (Fin n) := q_sp - ⟪q_sp, e₁⟫ • e₁
  have hv_orth : ⟪v_perp, e₁⟫ = 0 := by
    simp only [v_perp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁,
      one_pow, mul_one, sub_self]
  have hex_e₂ : ∃ e₂ : EuclideanSpace ℝ (Fin n), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      q_sp = ⟪q_sp, e₁⟫ • e₁ + ⟪q_sp, e₂⟫ • e₂ := by
    by_cases hv0 : v_perp = 0
    · obtain ⟨e₂, he₂n, he₂o⟩ := exists_unit_orth_one hn e₁
      have he₁₂ : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂o
      refine ⟨e₂, he₂n, he₁₂, ?_⟩
      have hqeq : q_sp = ⟪q_sp, e₁⟫ • e₁ := sub_eq_zero.mp hv0
      have hqe2 : ⟪q_sp, e₂⟫ = 0 := by rw [hqeq, real_inner_smul_left, he₁₂, mul_zero]
      rw [hqe2, zero_smul, add_zero]; exact hqeq
    · have hvn : 0 < ‖v_perp‖ := norm_pos_iff.mpr hv0
      let e₂ : EuclideanSpace ℝ (Fin n) := ‖v_perp‖⁻¹ • v_perp
      have he₂n : ‖e₂‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
      have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
        rw [real_inner_smul_right, real_inner_comm, hv_orth, mul_zero]
      have hqe2 : ⟪q_sp, e₂⟫ = ‖v_perp‖ := by
        have h1 : q_sp = ⟪q_sp, e₁⟫ • e₁ + v_perp := by simp [v_perp]
        rw [h1, inner_add_left, real_inner_smul_left, he₁₂, mul_zero, zero_add,
          real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div,
          sq, mul_div_cancel_right₀ _ hvn.ne']
      refine ⟨e₂, he₂n, he₁₂, ?_⟩
      rw [hqe2, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]; simp [v_perp]
  obtain ⟨e₂, he₂, he₁₂, hq_sp_eq⟩ := hex_e₂
  let E_emb : E2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometry.mk
      { toFun := fun y ↦ y 0 • e₁ + y 1 • e₂
        map_add' := fun x y ↦ by
          change (x 0 + y 0) • e₁ + (x 1 + y 1) • e₂ = _
          rw [add_smul, add_smul]; abel
        map_smul' := fun r x ↦ by
          change (r * x 0) • e₁ + (r * x 1) • e₂ = r • (x 0 • e₁ + x 1 • e₂)
          rw [smul_add, smul_smul, smul_smul] }
      fun y ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖y 0 • e₁ + y 1 • e₂‖ ^ 2 = ‖y‖ ^ 2
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁, he₂,
          mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, he₁₂, mul_zero, mul_zero,
          mul_zero, add_zero, sq_abs, sq_abs, e2_norm_sq]
  have hE_inner : ∀ (y : E2) (z : EuclideanSpace ℝ (Fin n)),
      ⟪E_emb y, z⟫ = y 0 * ⟪e₁, z⟫ + y 1 * ⟪e₂, z⟫ := fun y z ↦ by
    change ⟪y 0 • e₁ + y 1 • e₂, z⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  let ι : HyperbolicSpace 2 (-1) → HyperbolicSpace n (-1) := fun x ↦
    ⟨HyperboloidSpace.ofHyperboloid
      ⟨((x.toHyperboloid : ℝ × E2).1, E_emb (x.toHyperboloid : ℝ × E2).2), by
        rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, E_emb.norm_map]
        exact ⟨HyperbolicSpace.toHyperboloid_def x ▸ x.val.time_pos, by
          have h := HyperboloidSpace.minkowskiNormSq_eq_one x.val
          rw [TauCeti.minkowskiNormSq_def] at h
          simpa [HyperbolicSpace.toHyperboloid_def] using h⟩⟩⟩
  have hι_val : ∀ x : HyperbolicSpace 2 (-1),
      ((ι x).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
        ((x.toHyperboloid : ℝ × E2).1, E_emb (x.toHyperboloid : ℝ × E2).2) := fun x ↦ by
    simp [ι, HyperbolicSpace.toHyperboloid_def]
  have hι_iso : Isometry ι := Isometry.of_dist_eq fun x y ↦ by
    have h1 := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) (ι x) (ι y)
    have h2 := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) x y
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul] at h1 h2
    rw [hι_val, hι_val, TauCeti.lorentzForm_apply, E_emb.inner_map_map,
      ← TauCeti.lorentzForm_apply] at h1
    exact cosh_eq_of_nonneg dist_nonneg dist_nonneg (h1.trans h2.symm)
  have hι_orig : ι HyperbolicSpace.origin = HyperbolicSpace.origin := by
    apply HyperbolicSpace.ext; apply HyperboloidSpace.ext
    rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def, hι_val,
      HyperbolicSpace.coe_toHyperboloid_origin, HyperbolicSpace.coe_toHyperboloid_origin,
      map_zero]
  let q₂ : HyperbolicSpace 2 (-1) :=
    ⟨HyperboloidSpace.ofHyperboloid
      ⟨((q'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1,
        vec2 ⟪q_sp, e₁⟫ ⟪q_sp, e₂⟫), by
        rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_vec2_sq]
        have hq_norm : ‖q_sp‖ ^ 2 = ⟪q_sp, e₁⟫ ^ 2 + ⟪q_sp, e₂⟫ ^ 2 := by
          have := E_emb.norm_map (vec2 ⟪q_sp, e₁⟫ ⟪q_sp, e₂⟫)
          change ‖⟪q_sp, e₁⟫ • e₁ + ⟪q_sp, e₂⟫ • e₂‖ = ‖vec2 ⟪q_sp, e₁⟫ ⟪q_sp, e₂⟫‖ at this
          rw [← hq_sp_eq] at this; rw [this, norm_vec2_sq]
        refine ⟨HyperbolicSpace.toHyperboloid_def q' ▸ q'.val.time_pos, ?_⟩
        have h := HyperboloidSpace.minkowskiNormSq_eq_one q'.val
        rw [TauCeti.minkowskiNormSq_def, ← HyperbolicSpace.toHyperboloid_def] at h
        change (q'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 ^ 2 - ‖q_sp‖ ^ 2 = 1 at h
        linarith only [h, hq_norm]⟩⟩
  have hq₂_val : (q₂.toHyperboloid : ℝ × E2) =
      ((q'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1, vec2 ⟪q_sp, e₁⟫ ⟪q_sp, e₂⟫) := by
    simp [q₂, HyperbolicSpace.toHyperboloid_def]
  have hι_q₂ : ι q₂ = q' := by
    apply HyperbolicSpace.ext; apply HyperboloidSpace.ext
    rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def, hι_val, hq₂_val]
    refine Prod.ext rfl ?_
    change ⟪q_sp, e₁⟫ • e₁ + ⟪q_sp, e₂⟫ • e₂ = q_sp; exact hq_sp_eq.symm
  let K₂ : Set (HyperbolicSpace 2 (-1)) := ι ⁻¹' K'
  have hK₂_closed : IsClosed K₂ := hK'_cpt.isClosed.preimage hι_iso.continuous
  have hK₂_cpt : IsCompact K₂ := by
    obtain ⟨R, hR⟩ := hK'_cpt.isBounded.subset_closedBall (HyperbolicSpace.origin)
    refine (isCompact_closedBall
      (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) R).of_isClosed_subset
      hK₂_closed fun x hx ↦ ?_
    rw [Metric.mem_closedBall, ← hι_iso.dist_eq x HyperbolicSpace.origin, hι_orig]
    exact hR hx
  have hK₂_conv : IsHyperbolicConvex K₂ := by
    rw [isHyperbolicConvex_iff]; intro x hx y hy r hr
    rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨a, b, ha, hb, hreq⟩
    refine isHyperbolicConvex_iff.mp hK'_conv (ι x) hx (ι y) hy
      (mem_hyperbolicGeodesicSegment.mpr ⟨a, b, ha, hb, ?_⟩)
    rw [hι_val, hι_val, hι_val]
    refine Prod.ext (by simpa using congrArg Prod.fst hreq) ?_
    have h2 := congrArg Prod.snd hreq; simp only [Prod.snd_add, Prod.smul_snd] at h2
    rw [h2, map_add, map_smul, map_smul]; rfl
  have hq₂_int : q₂ ∈ interior K₂ := by
    rw [mem_interior_iff_mem_nhds] at hq'_int ⊢
    exact hι_iso.continuous.continuousAt.preimage_mem_nhds (hι_q₂ ▸ hq'_int)
  have hK₂_fr_sub : ∀ x ∈ frontier K₂, ι x ∈ frontier K' := fun x hx ↦
    ⟨hK'_cpt.isClosed.closure_eq.symm ▸ (frontier_subset_iff_isClosed.mpr hK₂_closed hx),
      fun hint ↦ hx.2 (mem_interior_iff_mem_nhds.mpr
        (hι_iso.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hint)))⟩
  have horig_fr₂ : HyperbolicSpace.origin ∈ frontier K₂ :=
    ⟨hK₂_closed.closure_eq.symm ▸ (show ι HyperbolicSpace.origin ∈ K' from
      hι_orig.symm ▸ frontier_subset_iff_isClosed.mpr hK'_cpt.isClosed horig_fr),
      fun hint ↦ by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
        obtain ⟨U', hU', hU'fr⟩ := hU'_loc
        obtain ⟨U_b, hU_b, hU_bK⟩ := (isLocallyLambdaConvexHyperbolic_iff_local_body hn
          (by norm_num) hμ hK'_cpt.isClosed hK'_conv horig_fr hw'
          (by simpa using horig_w')).mp ⟨U', hU', hU'fr⟩
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hU_b
        let t := min (r / 2) (ρ / 2)
        have ht : 0 < t := lt_min (half_pos hr) (half_pos hρ)
        let x_out : HyperbolicSpace 2 (-1) :=
          ⟨HyperboloidSpace.ofHyperboloid
            ⟨(Real.cosh t, (-Real.sinh t) • vec2 1 0), by
              rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
              refine ⟨Real.cosh_pos t, ?_⟩
              rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.sinh_pos_iff.mpr ht),
                show ‖vec2 1 0‖ = 1 by
                  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_vec2_sq]; norm_num),
                mul_one]; linarith [Real.cosh_sq_sub_sinh_sq t]⟩⟩
        have hx_out_val : (x_out.toHyperboloid : ℝ × E2) =
            (Real.cosh t, (-Real.sinh t) • vec2 1 0) := by
          simp [x_out, HyperbolicSpace.toHyperboloid_def]
        have hdist_x : dist x_out HyperbolicSpace.origin = t := by
          have hc := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
            x_out HyperbolicSpace.origin
          rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
            HyperbolicSpace.coe_toHyperboloid_origin, TauCeti.lorentzForm_apply,
            inner_zero_right, mul_one, zero_sub, neg_neg, hx_out_val] at hc
          exact cosh_eq_of_nonneg dist_nonneg ht.le hc
        have hx_K₂ : x_out ∈ K₂ := hball (by
          rw [Metric.mem_ball, hdist_x]; linarith [min_le_left (r / 2) (ρ / 2)])
        have hx_B : ι x_out ∈ hyperbolicLambdaBall (-1) μ w' :=
          hU_bK ⟨hρ_sub (by
            rw [Metric.mem_ball, ← hι_orig, hι_iso.dist_eq, hdist_x]
            linarith [min_le_right (r / 2) (ρ / 2)]), hx_K₂⟩
        rw [mem_hyperbolicLambdaBall, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one,
          hι_val, hx_out_val, TauCeti.lorentzForm_apply, hw'1] at hx_B
        have hin_out : ⟪E_emb ((-Real.sinh t) • vec2 1 0), w'.2⟫ = -Real.sinh t := by
          rw [map_smul, real_inner_smul_left, hE_inner, vec2_zero, vec2_one, zero_mul, add_zero,
            one_mul, show w'.2 = e₁ from rfl, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
        change -(⟪E_emb ((-Real.sinh t) • vec2 1 0), w'.2⟫ - Real.cosh t * μ) ≤ μ at hx_B
        rw [hin_out] at hx_B
        nlinarith [Real.one_le_cosh t, Real.sinh_pos_iff.mpr ht]⟩
  have hK₂_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K₂ :=
    isLocallyLambdaConvexHyperbolic_iff.mpr fun x₂ hx₂ ↦ by
      obtain ⟨wx, hwx, Ux, hUx, hxwx, hUxfr⟩ :=
        isLocallyLambdaConvexHyperbolic_iff.mp hK'_loc (ι x₂) (hK₂_fr_sub x₂ hx₂)
      obtain ⟨Ub, hUb, hUbK⟩ := (isLocallyLambdaConvexHyperbolic_iff_local_body hn (by norm_num) hμ
        hK'_cpt.isClosed hK'_conv (hK₂_fr_sub x₂ hx₂) hwx hxwx).mp ⟨Ux, hUx, hUxfr⟩
      obtain ⟨w₂, hw₂, hx₂w₂, hsub_ball⟩ := slice_lambdaParam_finTwo hμ he₁ he₂ he₁₂ hE_inner
        hι_val hwx (by simpa using hxwx)
      refine ⟨w₂, hw₂, ι ⁻¹' Ub, hι_iso.continuous.continuousAt.preimage_mem_nhds hUb, hx₂w₂,
        fun y ⟨hyU, hy_fr⟩ ↦
          hsub_ball y (hUbK ⟨hyU, frontier_subset_iff_isClosed.mpr hK₂_closed hy_fr⟩)⟩
  let w₂ : ℝ × E2 := (μ, vec2 1 0)
  have hw₂ : IsHyperbolicLambdaParam (-1) μ w₂ := by
    rw [isHyperbolicLambdaParam_iff]; refine ⟨?_, fun _ ↦ hμ⟩
    rw [TauCeti.minkowskiNormSq_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one,
      norm_vec2_sq]; ring
  have hw₂_lorentz : ∀ y : HyperbolicSpace 2 (-1),
      TauCeti.lorentzForm (y.toHyperboloid : ℝ × E2) w₂ =
        TauCeti.lorentzForm ((ι y).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w' := fun y ↦ by
    rw [hι_val, TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply, hE_inner, inner_vec2, hw'1,
      show w'.2 = e₁ from rfl, real_inner_self_eq_norm_sq, he₁, one_pow,
      show ⟪e₂, e₁⟫ = 0 by rw [real_inner_comm]; exact he₁₂]
  obtain ⟨U', hU', hU'fr⟩ := hU'_loc
  have hsub₂ : K₂ ⊆ hyperbolicLambdaBall (-1) μ w₂ :=
    subset_hyperbolicLambdaBall_finTwo hμ hK₂_cpt hK₂_conv ⟨q₂, hq₂_int⟩ hK₂_loc horig_fr₂ hw₂
      (by rw [hw₂_lorentz, hι_orig]; exact horig_w')
      (hι_iso.continuous.continuousAt.preimage_mem_nhds (hι_orig ▸ hU'))
      fun y ⟨hyU, hy_fr⟩ ↦ by
        rw [mem_hyperbolicLambdaBall, hw₂_lorentz]
        exact mem_hyperbolicLambdaBall.mp (hU'fr ⟨hyU, hK₂_fr_sub y hy_fr⟩)
  have hq₂_mem : q₂ ∈ hyperbolicLambdaBall (-1) μ w₂ := hsub₂ (interior_subset hq₂_int)
  rw [mem_hyperbolicLambdaBall] at hq₂_mem ⊢
  rw [hw₂_lorentz, hι_q₂] at hq₂_mem; exact hq₂_mem

/-- **Hyperbolic Blaschke Rolling Containment Theorem**: for `2 ≤ n`, `c < 0`, `0 < lam`, if
`K ⊆ HyperbolicSpace n c` is a locally `λ`-convex hyperbolic convex body, then every locally
supporting hyperbolic `λ`-ball at a boundary point `p ∈ frontier K` contains all of `K`.
This holds uniformly across all three hyperbolic regimes: geodesic balls (`√(-c) < lam`),
horoballs (`lam = √(-c)`), and equidistant regions (`0 < lam < √(-c)`). -/
theorem subset_hyperbolicLambdaBall_of_isLocallyLambdaConvex {n : ℕ} (hn : 2 ≤ n)
    {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam) {K : Set (HyperbolicSpace n c)}
    (hK : IsHyperbolicConvexBody K) (hloc : IsLocallyLambdaConvexHyperbolic c lam K)
    {p : HyperbolicSpace n c} (hp : p ∈ frontier K) {w : ℝ × EuclideanSpace ℝ (Fin n)}
    (hw : IsHyperbolicLambdaParam c lam w)
    (hpw : -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w =
      lam / Real.sqrt (-c))
    {U : Set (HyperbolicSpace n c)} (hU : U ∈ 𝓝 p)
    (hUfr : U ∩ frontier K ⊆ hyperbolicLambdaBall c lam w) :
    K ⊆ hyperbolicLambdaBall c lam w := by
  obtain ⟨hK_cpt, hK_conv, hK_int⟩ := isHyperbolicConvexBody_iff.mp hK
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  let μ := lam / Real.sqrt (-c); have hμ : 0 < μ := div_pos hlam hs
  let e := HyperbolicSpace.toUnitHyperbolic n c
  have he_hyp : ∀ x : HyperbolicSpace n c,
      ((e x).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
        (x.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) := fun x ↦ by
    simp only [HyperbolicSpace.toHyperboloid_def, e, HyperbolicSpace.val_toUnitHyperbolic]
  have hparam : ∀ v : ℝ × EuclideanSpace ℝ (Fin n),
      IsHyperbolicLambdaParam c lam v ↔ IsHyperbolicLambdaParam (-1) μ v := fun v ↦ by
    simp only [isHyperbolicLambdaParam_iff, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one,
      div_one, μ, le_div_iff₀ hs, one_mul]
  have hball_eq : ∀ (v : ℝ × EuclideanSpace ℝ (Fin n)) (x : HyperbolicSpace n c),
      e x ∈ hyperbolicLambdaBall (-1) μ v ↔ x ∈ hyperbolicLambdaBall c lam v := fun v x ↦ by
    simp only [mem_hyperbolicLambdaBall, he_hyp, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one,
      div_one, μ]
  let K₁ : Set (HyperbolicSpace n (-1)) := e '' K
  have hK₁_body : IsHyperbolicConvexBody K₁ :=
    isHyperbolicConvexBody_iff.mpr
      ⟨hK_cpt.image e.continuous,
        isHyperbolicConvex_iff.mpr fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ r hr ↦ by
          rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨a, b, ha, hb, hreq⟩
          refine ⟨e.symm r, isHyperbolicConvex_iff.mp hK_conv x hx y hy
            (mem_hyperbolicGeodesicSegment.mpr ⟨a, b, ha, hb, ?_⟩), e.apply_symm_apply r⟩
          rw [← he_hyp (e.symm r), e.apply_symm_apply, ← he_hyp x, ← he_hyp y, hxe, hye]
          exact hreq,
        by rw [← e.image_interior]; exact hK_int.image e⟩
  have hK₁_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K₁ :=
    isLocallyLambdaConvexHyperbolic_iff.mpr fun x₁ hx₁ ↦ by
      rw [show K₁ = e '' K from rfl, ← e.image_frontier] at hx₁
      rcases hx₁ with ⟨x, hx_fr, rfl⟩
      obtain ⟨wx, hwx, Ux, hUx, hxwx, hUxfr⟩ := isLocallyLambdaConvexHyperbolic_iff.mp hloc x hx_fr
      refine ⟨wx, (hparam wx).mp hwx, e '' Ux, e.isOpenMap.image_mem_nhds hUx,
        by simpa [he_hyp, μ] using hxwx, ?_⟩
      rintro y ⟨⟨u, huU, rfl⟩, hu_fr⟩
      rw [show K₁ = e '' K from rfl, ← e.image_frontier] at hu_fr
      rcases hu_fr with ⟨u', hu'_fr, hu_eq⟩
      exact (hball_eq wx u).mpr (hUxfr ⟨huU, (e.injective hu_eq) ▸ hu'_fr⟩)
  have hsub₁ := subset_hyperbolicLambdaBall_unit hn hμ hK₁_body hK₁_loc
    (by rw [← e.image_frontier]; exact ⟨p, hp, rfl⟩) ((hparam w).mp hw)
    (by simpa [he_hyp, μ] using hpw) (e.isOpenMap.image_mem_nhds hU)
    (by
      rintro y ⟨⟨u, huU, rfl⟩, hu_fr⟩
      rw [show K₁ = e '' K from rfl, ← e.image_frontier] at hu_fr
      rcases hu_fr with ⟨u', hu'_fr, hu_eq⟩
      exact (hball_eq w u).mpr (hUfr ⟨huU, (e.injective hu_eq) ▸ hu'_fr⟩))
  intro x hx; exact (hball_eq w x).mp (hsub₁ ⟨x, hx, rfl⟩)

/-- **Hyperbolic Blaschke Rolling Theorem**: for `2 ≤ n`, `c < 0`, `0 < lam`, every locally
`λ`-convex hyperbolic convex body `K ⊆ HyperbolicSpace n c` is globally `λ`-convex. -/
theorem blaschke_rolling_hyperbolic {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam)
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (hloc : IsLocallyLambdaConvexHyperbolic c lam K) :
    IsGloballyLambdaConvexHyperbolic c lam K :=
  isGloballyLambdaConvexHyperbolic_iff.mpr fun p hp ↦ by
    obtain ⟨w, hw, U, hU, hpw, hUfr⟩ := isLocallyLambdaConvexHyperbolic_iff.mp hloc p hp
    exact ⟨w, hw, hpw, subset_hyperbolicLambdaBall_of_isLocallyLambdaConvex hn hc hlam hK hloc hp hw
      hpw hU hUfr⟩

/-- **Equivalence of local and global $\lambda$-convexity in `HyperbolicSpace n c`**: for `2 ≤ n`,
`c < 0`, `0 < lam`, and any hyperbolic convex body `K`, local and global `λ`-convexity coincide
across all three hyperbolic regimes (geodesic balls, horoballs, and equidistant regions). -/
theorem isLocallyLambdaConvexHyperbolic_iff_isGloballyLambdaConvex {n : ℕ} (hn : 2 ≤ n)
    {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam) {K : Set (HyperbolicSpace n c)}
    (hK : IsHyperbolicConvexBody K) :
    IsLocallyLambdaConvexHyperbolic c lam K ↔ IsGloballyLambdaConvexHyperbolic c lam K :=
  ⟨blaschke_rolling_hyperbolic hn hc hlam hK,
    IsGloballyLambdaConvexHyperbolic.isLocallyLambdaConvex
      (isHyperbolicConvexBody_iff.mp hK).1.isClosed⟩

end HyperbolicBlaschkeTheorem

/-! ### Examples and Counterexamples on `HyperbolicSpace 2 (-1)` -/

section HyperbolicBlaschkeWitnesses

/-- For `1 < lam`, a closed geodesic ball of radius `hyperbolicLambdaRadius (-1) lam` in
`HyperbolicSpace 2 (-1)` is a hyperbolic convex body that is both locally and globally
`λ`-convex. -/
theorem hyperbolic_geodesicBall_blaschke_witness {lam : ℝ} (hlam : 1 < lam)
    (z : HyperbolicSpace 2 (-1)) :
    IsHyperbolicConvexBody (Metric.closedBall z (hyperbolicLambdaRadius (-1) lam)) ∧
      IsLocallyLambdaConvexHyperbolic (-1) lam
        (Metric.closedBall z (hyperbolicLambdaRadius (-1) lam)) ∧
      IsGloballyLambdaConvexHyperbolic (-1) lam
        (Metric.closedBall z (hyperbolicLambdaRadius (-1) lam)) := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hlam' : Real.sqrt (-(-1 : ℝ)) < lam := by simpa using hlam
  have hR_pos : 0 < hyperbolicLambdaRadius (-1) lam := by
    rw [hyperbolicLambdaRadius_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one]
    have hlt : 1 / lam < 1 := by rw [div_lt_one (by linarith)]; exact hlam
    simpa [Real.artanh_zero] using Real.strictMonoOn_artanh
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1) 1)
      ⟨by linarith [div_pos zero_lt_one (by linarith : (0 : ℝ) < lam)], hlt⟩ (by positivity)
  obtain ⟨w, hw, hball_eq⟩ := closedBall_eq_hyperbolicLambdaBall hc hlam' z
  have hbody : IsHyperbolicConvexBody (Metric.closedBall z (hyperbolicLambdaRadius (-1) lam)) :=
    isHyperbolicConvexBody_iff.mpr
      ⟨isCompact_closedBall z _,
        hball_eq ▸ isHyperbolicConvex_hyperbolicLambdaBall hc (by linarith) w,
        ⟨z, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds z hR_pos)⟩⟩
  have hglob : IsGloballyLambdaConvexHyperbolic (-1) lam
      (Metric.closedBall z (hyperbolicLambdaRadius (-1) lam)) :=
    isGloballyLambdaConvexHyperbolic_iff.mpr fun p hp ↦ by
      rw [← hball_eq, frontier_hyperbolicLambdaBall hc (by linarith) hw] at hp
      exact ⟨w, hw, hp, hball_eq.symm.subset⟩
  exact ⟨hbody, hglob.isLocallyLambdaConvex isClosed_closedBall, hglob⟩

/-- For `1 < lam`, a closed geodesic ball of radius `2 * hyperbolicLambdaRadius (-1) lam` in
`HyperbolicSpace 2 (-1)` is a hyperbolic convex body that is not locally `λ`-convex,
demonstrating sharpness of the radius bound. -/
theorem hyperbolic_largeBall_not_isLocallyLambdaConvex {lam : ℝ} (hlam : 1 < lam) :
    IsHyperbolicConvexBody
        (Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1))
          (2 * hyperbolicLambdaRadius (-1) lam)) ∧
      ¬ IsLocallyLambdaConvexHyperbolic (-1) lam
        (Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1))
          (2 * hyperbolicLambdaRadius (-1) lam)) := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hlam' : Real.sqrt (-(-1 : ℝ)) < lam := by simpa using hlam
  set R := hyperbolicLambdaRadius (-1) lam
  have hR_pos : 0 < R := by
    rw [show R = Real.artanh (1 / lam) by simp [R, hyperbolicLambdaRadius_def]]
    have hlt : 1 / lam < 1 := by rw [div_lt_one (by linarith)]; exact hlam
    simpa [Real.artanh_zero] using Real.strictMonoOn_artanh
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1) 1)
      ⟨by linarith [div_pos zero_lt_one (by linarith : (0 : ℝ) < lam)], hlt⟩ (by positivity)
  have hconv : IsHyperbolicConvex
      (Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) (2 * R)) := by
    set lam₂ := 1 / Real.tanh (2 * R)
    have h2R_pos : 0 < 2 * R := by linarith
    have htanh_pos : 0 < Real.tanh (2 * R) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr h2R_pos) (Real.cosh_pos _)
    have htanh_lt1 : Real.tanh (2 * R) < 1 := Real.tanh_lt_one (2 * R)
    have hlam₂_gt1 : Real.sqrt (-(-1 : ℝ)) < lam₂ := by
      rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one]
      exact (one_lt_div htanh_pos).mpr htanh_lt1
    have hlam₂_pos : 0 < lam₂ := by positivity
    have hR₂ : hyperbolicLambdaRadius (-1) lam₂ = 2 * R := by
      rw [hyperbolicLambdaRadius_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one,
        show 1 / lam₂ = Real.tanh (2 * R) by simp [lam₂], Real.artanh_tanh]
    obtain ⟨w₂, _, hball₂⟩ := closedBall_eq_hyperbolicLambdaBall hc hlam₂_gt1
      (HyperbolicSpace.origin : HyperbolicSpace 2 (-1))
    rw [hR₂] at hball₂
    exact hball₂ ▸ isHyperbolicConvex_hyperbolicLambdaBall hc hlam₂_pos w₂
  have hbody : IsHyperbolicConvexBody
      (Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) (2 * R)) :=
    isHyperbolicConvexBody_iff.mpr
      ⟨isCompact_closedBall _ _, hconv,
        ⟨HyperbolicSpace.origin, mem_interior_iff_mem_nhds.mpr
          (Metric.closedBall_mem_nhds _ (by linarith))⟩⟩
  refine ⟨hbody, fun hloc ↦ ?_⟩
  have hglob := blaschke_rolling_hyperbolic le_rfl hc (by linarith) hbody hloc
  let u₁ : Metric.sphere (0 : E2) 1 := ⟨vec2 1 0, by
    rw [mem_sphere_zero_iff_norm]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_vec2_sq]; norm_num)⟩
  let u₂ : Metric.sphere (0 : E2) 1 := ⟨vec2 (-1) 0, by
    rw [mem_sphere_zero_iff_norm]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_vec2_sq]; norm_num)⟩
  let p₁ : HyperbolicSpace 2 (-1) := hyperbolicOriginExp (-1) (2 * R) u₁
  let p₂ : HyperbolicSpace 2 (-1) := hyperbolicOriginExp (-1) (2 * R) u₂
  have hp₁_dist : dist p₁ HyperbolicSpace.origin = 2 * R := by
    have hc1 := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p₁ HyperbolicSpace.origin
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
      coe_toHyperboloid_hyperbolicOriginExp, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg,
      show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul] at hc1
    exact cosh_eq_of_nonneg dist_nonneg (by linarith) hc1
  have hp₂_dist : dist p₂ HyperbolicSpace.origin = 2 * R := by
    have hc2 := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p₂ HyperbolicSpace.origin
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
      coe_toHyperboloid_hyperbolicOriginExp, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg,
      show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul] at hc2
    exact cosh_eq_of_nonneg dist_nonneg (by linarith) hc2
  have hp₁_fr : p₁ ∈ frontier
      (Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) (2 * R)) := by
    rw [isClosed_closedBall.frontier_eq]
    refine ⟨mem_closedBall.mpr hp₁_dist.le, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let p_out := hyperbolicOriginExp (-1) (2 * R + ε / 2) u₁
    have hd_out : dist p_out p₁ = ε / 2 := by
      have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p_out p₁
      rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
        coe_toHyperboloid_hyperbolicOriginExp, coe_toHyperboloid_hyperbolicOriginExp,
        show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul, one_mul,
        TauCeti.lorentzForm_apply, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u₁.2, one_pow, mul_one] at hch
      have hsub : Real.cosh (2 * R + ε / 2) * Real.cosh (2 * R) -
          Real.sinh (2 * R + ε / 2) * Real.sinh (2 * R) = Real.cosh (ε / 2) := by
        rw [← Real.cosh_sub]; ring_nf
      rw [show -(Real.sinh (2 * R + ε / 2) * Real.sinh (2 * R) -
        Real.cosh (2 * R + ε / 2) * Real.cosh (2 * R)) = Real.cosh (ε / 2) by linarith] at hch
      exact cosh_eq_of_nonneg dist_nonneg (half_pos hε).le hch
    have hp_out_mem : dist p_out HyperbolicSpace.origin ≤ 2 * R :=
      mem_closedBall.mp (hball (by rw [Metric.mem_ball, hd_out]; exact half_lt_self hε))
    have hc_out := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p_out HyperbolicSpace.origin
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
      coe_toHyperboloid_hyperbolicOriginExp, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg,
      show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul] at hc_out
    have hdist_out : dist p_out HyperbolicSpace.origin = 2 * R + ε / 2 :=
      cosh_eq_of_nonneg dist_nonneg (by linarith) hc_out
    linarith
  obtain ⟨w, hw, _, hsub⟩ := isGloballyLambdaConvexHyperbolic_iff.mp hglob p₁ hp₁_fr
  obtain ⟨z, hz_eq⟩ := hyperbolicLambdaBall_eq_closedBall hc hlam' hw
  rw [hz_eq] at hsub
  have hp₁_z : dist p₁ z ≤ R := mem_closedBall.mp (hsub (mem_closedBall.mpr hp₁_dist.le))
  have hp₂_z : dist p₂ z ≤ R := mem_closedBall.mp (hsub (mem_closedBall.mpr hp₂_dist.le))
  have hd12 : dist p₁ p₂ = 4 * R := by
    have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p₁ p₂
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
      coe_toHyperboloid_hyperbolicOriginExp, coe_toHyperboloid_hyperbolicOriginExp,
      show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
      TauCeti.lorentzForm_apply, real_inner_smul_left, real_inner_smul_right] at hch
    have hin : ⟪(u₁ : E2), (u₂ : E2)⟫ = -1 := by
      change ⟪vec2 1 0, vec2 (-1) 0⟫ = -1; rw [inner_vec2, vec2_zero, vec2_one]; ring
    rw [hin] at hch
    have hadd : Real.cosh (2 * R) * Real.cosh (2 * R) + Real.sinh (2 * R) * Real.sinh (2 * R) =
        Real.cosh (4 * R) := by
      rw [show 4 * R = 2 * R + 2 * R by ring, Real.cosh_add]
    rw [show -(Real.sinh (2 * R) * (Real.sinh (2 * R) * -1) -
      Real.cosh (2 * R) * Real.cosh (2 * R)) = Real.cosh (4 * R) by linarith] at hch
    exact cosh_eq_of_nonneg dist_nonneg (by linarith) hch
  linarith [dist_triangle_right p₁ p₂ z]

/-- In the horoball regime (`lam = 1 = √(-c)`), the compact intersection of two opposing horoballs
in `HyperbolicSpace 2 (-1)` is a hyperbolic convex body that is both locally and globally
`1`-convex. -/
theorem hyperbolic_horoballLens_blaschke_witness :
    let w₁ : ℝ × EuclideanSpace ℝ (Fin 2) := (1 / 2, WithLp.toLp 2 ![1 / 2, 0])
    let w₂ : ℝ × EuclideanSpace ℝ (Fin 2) := (1 / 2, WithLp.toLp 2 ![-1 / 2, 0])
    let K : Set (HyperbolicSpace 2 (-1)) :=
      hyperbolicLambdaBall (-1) 1 w₁ ∩ hyperbolicLambdaBall (-1) 1 w₂
    IsHyperbolicConvexBody K ∧ IsLocallyLambdaConvexHyperbolic (-1) 1 K ∧
      IsGloballyLambdaConvexHyperbolic (-1) 1 K := by
  intro w₁ w₂ K
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hw₁ : IsHyperbolicLambdaParam (-1) 1 w₁ := by
    rw [isHyperbolicLambdaParam_iff]; refine ⟨?_, fun _ ↦ by norm_num⟩
    rw [TauCeti.minkowskiNormSq_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one]
    change (1 / 2 : ℝ) ^ 2 - ‖vec2 (1 / 2) 0‖ ^ 2 = 1 ^ 2 - 1
    rw [norm_vec2_sq]; norm_num
  have hw₂ : IsHyperbolicLambdaParam (-1) 1 w₂ := by
    rw [isHyperbolicLambdaParam_iff]; refine ⟨?_, fun _ ↦ by norm_num⟩
    rw [TauCeti.minkowskiNormSq_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one]
    change (1 / 2 : ℝ) ^ 2 - ‖vec2 (-1 / 2) 0‖ ^ 2 = 1 ^ 2 - 1
    rw [norm_vec2_sq]; norm_num
  have hK_closed : IsClosed K :=
    (isClosed_hyperbolicLambdaBall (-1) 1 w₁).inter (isClosed_hyperbolicLambdaBall (-1) 1 w₂)
  have hK_cpt : IsCompact K := by
    refine (isCompact_closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1))
      (Real.arcosh 2)).of_isClosed_subset hK_closed fun p ⟨hp1, hp2⟩ ↦ ?_
    rw [mem_hyperbolicLambdaBall, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, div_one,
      TauCeti.lorentzForm_apply] at hp1 hp2
    have h1 : ⟪(p.toHyperboloid : ℝ × E2).2, w₁.2⟫ = (p.toHyperboloid : ℝ × E2).2 0 * (1 / 2) := by
      change ⟪_, vec2 (1 / 2) 0⟫ = _; rw [inner_vec2]; ring
    have h2 : ⟪(p.toHyperboloid : ℝ × E2).2, w₂.2⟫ = (p.toHyperboloid : ℝ × E2).2 0 * (-1 / 2) := by
      change ⟪_, vec2 (-1 / 2) 0⟫ = _; rw [inner_vec2]; ring
    have ht_le : (p.toHyperboloid : ℝ × E2).1 ≤ 2 := by
      rw [h1] at hp1; rw [h2] at hp2; change -( _ - _ * (1 / 2)) ≤ 1 at hp1
      change -( _ - _ * (1 / 2)) ≤ 1 at hp2; linarith
    rw [Metric.mem_closedBall]
    have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p HyperbolicSpace.origin
    rw [show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, one_mul,
      HyperbolicSpace.coe_toHyperboloid_origin, TauCeti.lorentzForm_apply, inner_zero_right,
      mul_one, zero_sub, neg_neg] at hch
    have hle := Real.cosh_le_cosh.mp
      (hch.trans_le (ht_le.trans_eq (Real.cosh_arcosh (by norm_num)).symm))
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg (by norm_num))] at hle
  have hK_conv : IsHyperbolicConvex K := isHyperbolicConvex_iff.mpr fun p hp q hq r hr ↦
    ⟨isHyperbolicConvex_iff.mp
       (isHyperbolicConvex_hyperbolicLambdaBall hc one_pos w₁) p hp.1 q hq.1 hr,
     isHyperbolicConvex_iff.mp
       (isHyperbolicConvex_hyperbolicLambdaBall hc one_pos w₂) p hp.2 q hq.2 hr⟩
  let U_int : Set (HyperbolicSpace 2 (-1)) :=
    {p | -TauCeti.lorentzForm (p.toHyperboloid : ℝ × E2) w₁ < 1 / Real.sqrt (-(-1 : ℝ))} ∩
    {p | -TauCeti.lorentzForm (p.toHyperboloid : ℝ × E2) w₂ < 1 / Real.sqrt (-(-1 : ℝ))}
  have hU_open : IsOpen U_int :=
    (isOpen_lt (TauCeti.lorentzForm.continuous₂.comp
      ((HyperbolicSpace.continuous_coe_toHyperboloid 2 (-1)).prodMk continuous_const)).neg
      continuous_const).inter
    (isOpen_lt (TauCeti.lorentzForm.continuous₂.comp
      ((HyperbolicSpace.continuous_coe_toHyperboloid 2 (-1)).prodMk continuous_const)).neg
      continuous_const)
  have hU_sub : U_int ⊆ K := fun p hp ↦
    ⟨mem_hyperbolicLambdaBall.mpr hp.1.le, mem_hyperbolicLambdaBall.mpr hp.2.le⟩
  have hK_int : (interior K).Nonempty := by
    refine ⟨HyperbolicSpace.origin, interior_maximal hU_sub hU_open ?_⟩
    simp only [U_int, Set.mem_inter_iff, Set.mem_ofPred_eq,
      HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_left, zero_sub, neg_neg, one_mul]
    norm_num [w₁, w₂]
  have hglob : IsGloballyLambdaConvexHyperbolic (-1) 1 K :=
    isGloballyLambdaConvexHyperbolic_iff.mpr fun p hp ↦ by
      have h1 : p ∈ hyperbolicLambdaBall (-1) 1 w₁ :=
        (frontier_subset_iff_isClosed.mpr hK_closed hp).1
      have h2 : p ∈ hyperbolicLambdaBall (-1) 1 w₂ :=
        (frontier_subset_iff_isClosed.mpr hK_closed hp).2
      rw [mem_hyperbolicLambdaBall] at h1 h2
      rcases h1.eq_or_lt with h1e | h1lt
      · exact ⟨w₁, hw₁, h1e, inter_subset_left⟩
      · rcases h2.eq_or_lt with h2e | h2lt
        · exact ⟨w₂, hw₂, h2e, inter_subset_right⟩
        · exact absurd (interior_maximal hU_sub hU_open ⟨h1lt, h2lt⟩) hp.2
  exact ⟨isHyperbolicConvexBody_iff.mpr ⟨hK_cpt, hK_conv, hK_int⟩,
    hglob.isLocallyLambdaConvex hK_closed, hglob⟩

end HyperbolicBlaschkeWitnesses

end SpaceForm

end
