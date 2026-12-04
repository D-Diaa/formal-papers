module

public import PaperLib.Probability.MetricGraphSkewDiffusion.SkewHeatKernel.Basic

/-!
# Chapman–Kolmogorov Semigroup Laws and Sharpness Witnesses for Skew and Walsh Diffusions

Half-line Dirichlet, Neumann, and cross-orthogonality convolutions, coordinate and point-carrier
Chapman–Kolmogorov identities for Walsh spider and one-dimensional skew Brownian transition
densities, operator semigroup composition on bounded measurable observables, and nontriviality and
sharpness witnesses.

## Main declarations

- `ProbabilityTheory.dirichletHalfLineKernel_chapman_kolmogorov`,
  `ProbabilityTheory.neumannHalfLineKernel_chapman_kolmogorov`,
  `ProbabilityTheory.dirichlet_neumann_cross_conv`
- `ProbabilityTheory.walshSpiderDensity_chapman_kolmogorov`,
  `ProbabilityTheory.walshGraphDensity_chapman_kolmogorov`,
  `ProbabilityTheory.skewHeatKernel_chapman_kolmogorov`
- `ProbabilityTheory.walshSpiderSemigroup_chapman_kolmogorov`,
  `ProbabilityTheory.skewBrownianSemigroup_chapman_kolmogorov`
- `ProbabilityTheory.exists_nontrivial_skewBrownianKernel_asymmetric`,
  `ProbabilityTheory.exists_skewHeatKernel_neg_and_not_isMarkovTransitionDensity`
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter PaperLib.ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

private lemma heatKernel1D_le_const (t z : ℝ) : heatKernel1D t z ≤ (√(2 * π * t))⁻¹ := by
  by_cases ht : 0 < t
  · rw [heatKernel1D_of_pos ht]; exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z))
        (by positivity)))
  · rw [heatKernel1D_of_nonpos (not_lt.mp ht)]; positivity

private lemma integrable_heatKernel1D_sub_mul (t s x b c : ℝ) :
    Integrable (fun z ↦ heatKernel1D t (x - z) * heatKernel1D s (b + c * z)) volume :=
  (((integrable_heatKernel1D t).comp_sub_left x).const_mul (√(2 * π * s))⁻¹).mono'
    (((measurable_heatKernel1D t).comp (by fun_prop)).mul
      ((measurable_heatKernel1D s).comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel1D_nonneg _ _),
        abs_of_nonneg (heatKernel1D_nonneg _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (heatKernel1D_le_const s _) (heatKernel1D_nonneg _ _))

private lemma integrable_heatKernel1D_add_mul (t s x b c : ℝ) :
    Integrable (fun z ↦ heatKernel1D t (x + z) * heatKernel1D s (b + c * z)) volume :=
  (integrable_heatKernel1D_sub_mul t s (-x) b c).congr (ae_of_all _ fun z ↦ by
    dsimp only; rw [show -x - z = -(x + z) by ring, heatKernel1D_neg])

private lemma integral_Ioi_add_neg {G : ℝ → ℝ} (hG : Integrable G volume) :
    ∫ z in Ioi (0 : ℝ), (G z + G (-z)) = ∫ z, G z := by
  rw [integral_add hG.integrableOn hG.comp_neg.integrableOn, integral_comp_neg_Ioi 0 G,
    neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hG]

/-- Chapman–Kolmogorov identity on $(0, +\infty)$ for `dirichletHalfLineKernel`. -/
theorem dirichletHalfLineKernel_chapman_kolmogorov {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    ∫ z in Ioi (0 : ℝ), dirichletHalfLineKernel t x z * dirichletHalfLineKernel s z y =
      dirichletHalfLineKernel (t + s) x y := by
  have h1 : Integrable (fun z ↦ heatKernel1D t (x - z) * heatKernel1D s (z - y)) volume := by
    simpa [sub_eq_add_neg, add_comm] using integrable_heatKernel1D_sub_mul t s x (-y) 1
  have h2 : Integrable (fun z ↦ heatKernel1D t (-x - z) * heatKernel1D s (z - y)) volume := by
    simpa [sub_eq_add_neg, add_comm] using integrable_heatKernel1D_sub_mul t s (-x) (-y) 1
  let H : ℝ → ℝ := fun z ↦ heatKernel1D t (x - z) * heatKernel1D s (z - y) -
    heatKernel1D t (-x - z) * heatKernel1D s (z - y)
  simp_rw [show ∀ z, dirichletHalfLineKernel t x z * dirichletHalfLineKernel s z y = H z + H (-z)
    from fun z ↦ by
      dsimp only [H]; simp only [dirichletHalfLineKernel_def]
      rw [show -x - z = -(x + z) by ring, show -x - -z = -(x - z) by ring,
        show -z - y = -(z + y) by ring, heatKernel1D_neg, heatKernel1D_neg, heatKernel1D_neg]
      ring_nf]
  rw [integral_Ioi_add_neg (G := H) (h1.sub h2)]; dsimp only [H]
  rw [integral_sub h1 h2, heatKernel1D_conv ht hs x y, heatKernel1D_conv ht hs (-x) y,
    show -x - y = -(x + y) by ring, heatKernel1D_neg, ← dirichletHalfLineKernel_def]

/-- Chapman–Kolmogorov identity on $(0, +\infty)$ for `neumannHalfLineKernel`. -/
theorem neumannHalfLineKernel_chapman_kolmogorov {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    ∫ z in Ioi (0 : ℝ), neumannHalfLineKernel t x z * neumannHalfLineKernel s z y =
      neumannHalfLineKernel (t + s) x y := by
  have h1 : Integrable (fun z ↦ heatKernel1D t (x - z) * heatKernel1D s (z - y)) volume := by
    simpa [sub_eq_add_neg, add_comm] using integrable_heatKernel1D_sub_mul t s x (-y) 1
  have h2 : Integrable (fun z ↦ heatKernel1D t (-x - z) * heatKernel1D s (z - y)) volume := by
    simpa [sub_eq_add_neg, add_comm] using integrable_heatKernel1D_sub_mul t s (-x) (-y) 1
  let K : ℝ → ℝ := fun z ↦ heatKernel1D t (x - z) * heatKernel1D s (z - y) +
    heatKernel1D t (-x - z) * heatKernel1D s (z - y)
  simp_rw [show ∀ z, neumannHalfLineKernel t x z * neumannHalfLineKernel s z y = K z + K (-z)
    from fun z ↦ by
      dsimp only [K]; simp only [neumannHalfLineKernel_def]
      rw [show -x - z = -(x + z) by ring, show -x - -z = -(x - z) by ring,
        show -z - y = -(z + y) by ring, heatKernel1D_neg, heatKernel1D_neg, heatKernel1D_neg]
      ring_nf]
  rw [integral_Ioi_add_neg (G := K) (h1.add h2)]; dsimp only [K]
  rw [integral_add h1 h2, heatKernel1D_conv ht hs x y, heatKernel1D_conv ht hs (-x) y,
    show -x - y = -(x + y) by ring, heatKernel1D_neg, ← neumannHalfLineKernel_def]

/-- Cross-orthogonality half-line identity
$\int_0^{+\infty} p_t^{\mathrm{D}}(x, z)\,\phi_s(z + y)\,dz +
\int_0^{+\infty} \phi_t(x + z)\,p_s^{\mathrm{N}}(z, y)\,dz = \phi_{t + s}(x + y)$. -/
theorem dirichlet_neumann_cross_conv {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    (∫ z in Ioi (0 : ℝ), dirichletHalfLineKernel t x z * heatKernel1D s (z + y)) +
    (∫ z in Ioi (0 : ℝ), heatKernel1D t (x + z) * neumannHalfLineKernel s z y) =
      heatKernel1D (t + s) (x + y) := by
  let G : ℝ → ℝ := fun z ↦ heatKernel1D t (x - z) * heatKernel1D s (z - (-y))
  have hG : Integrable G volume := by
    simpa [G, sub_eq_add_neg, add_comm] using integrable_heatKernel1D_sub_mul t s x y 1
  have ha1 : Integrable (fun z ↦ heatKernel1D t (x - z) * heatKernel1D s (z + y)) volume := by
    simpa [add_comm] using integrable_heatKernel1D_sub_mul t s x y 1
  have hb1 : Integrable (fun z ↦ heatKernel1D t (x + z) * heatKernel1D s (z + y)) volume := by
    simpa [add_comm] using integrable_heatKernel1D_add_mul t s x y 1
  have ha2 : Integrable (fun z ↦ heatKernel1D t (x + z) * heatKernel1D s (z - y)) volume := by
    simpa [sub_eq_add_neg, add_comm] using integrable_heatKernel1D_add_mul t s x (-y) 1
  rw [← integral_add (((ha1.sub hb1).congr (ae_of_all _ fun z ↦ by
      simp only [Pi.sub_apply, dirichletHalfLineKernel_def]; ring)).integrableOn)
    (((ha2.add hb1).congr (ae_of_all _ fun z ↦ by
      simp only [Pi.add_apply, neumannHalfLineKernel_def]; ring)).integrableOn)]
  simp_rw [show ∀ z, dirichletHalfLineKernel t x z * heatKernel1D s (z + y) +
      heatKernel1D t (x + z) * neumannHalfLineKernel s z y = G z + G (-z) from fun z ↦ by
    dsimp only [G]; simp only [dirichletHalfLineKernel_def, neumannHalfLineKernel_def]
    rw [show z - -y = z + y by ring, show -z - -y = -(z - y) by ring,
      show x - -z = x + z by ring, heatKernel1D_neg]; ring]
  rw [integral_Ioi_add_neg hG, heatKernel1D_conv ht hs x (-y), sub_neg_eq_add]

/-- Coordinate Chapman–Kolmogorov identity for `walshSpiderDensity`
($\sum_k p_k = 1$, $t, s > 0$). -/
theorem walshSpiderDensity_chapman_kolmogorov {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp_sum : ∑ k : ι, p k = 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (i : ι) (r : ℝ) (j : ι) (u : ℝ) :
    ∑ k : ι, ∫ z in Ioi (0 : ℝ),
      walshSpiderDensity p t i r k z * walshSpiderDensity p s k z j u =
        walshSpiderDensity p (t + s) i r j u := by
  classical
  have hd_sub : ∀ a, IntegrableOn (fun z ↦ heatKernel1D t (r - z) * heatKernel1D s (z + a))
      (Ioi 0) := fun a ↦ (by simpa [add_comm] using integrable_heatKernel1D_sub_mul t s r a 1 :
        Integrable _ volume).integrableOn
  have hd_add : ∀ a, IntegrableOn (fun z ↦ heatKernel1D t (r + z) * heatKernel1D s (z + a))
      (Ioi 0) := fun a ↦ (by simpa [add_comm] using integrable_heatKernel1D_add_mul t s r a 1 :
        Integrable _ volume).integrableOn
  have hdD_phi : IntegrableOn (fun z ↦ dirichletHalfLineKernel t r z * heatKernel1D s (z + u))
      (Ioi 0) := ((hd_sub u).sub (hd_add u)).congr_fun
        (fun z _ ↦ by simp only [Pi.sub_apply, dirichletHalfLineKernel_def]; ring) measurableSet_Ioi
  have hphi_dD : IntegrableOn (fun z ↦ heatKernel1D t (r + z) * dirichletHalfLineKernel s z u)
      (Ioi 0) := ((hd_add (-u)).sub (hd_add u)).congr_fun
        (fun z _ ↦ by
          simp only [Pi.sub_apply, dirichletHalfLineKernel_def]
          rw [← sub_eq_add_neg z u, mul_sub])
        measurableSet_Ioi
  have h1_sub : IntegrableOn (fun z ↦ heatKernel1D t (r - z) * dirichletHalfLineKernel s z u)
      (Ioi 0) := ((hd_sub (-u)).sub (hd_sub u)).congr_fun
        (fun z _ ↦ by
          simp only [Pi.sub_apply, dirichletHalfLineKernel_def]
          rw [← sub_eq_add_neg z u, mul_sub])
        measurableSet_Ioi
  have hdD_dD : IntegrableOn
      (fun z ↦ dirichletHalfLineKernel t r z * dirichletHalfLineKernel s z u) (Ioi 0) :=
    (h1_sub.sub hphi_dD).congr_fun
      (fun z _ ↦ by simp only [Pi.sub_apply, dirichletHalfLineKernel_def]; ring) measurableSet_Ioi
  let I₁ := ∫ z in Ioi (0 : ℝ), dirichletHalfLineKernel t r z * heatKernel1D s (z + u)
  let I₂ := ∫ z in Ioi (0 : ℝ), heatKernel1D t (r + z) * dirichletHalfLineKernel s z u
  let I₃ := ∫ z in Ioi (0 : ℝ), heatKernel1D t (r + z) * heatKernel1D s (z + u)
  have hgen : ∀ a b c d : ℝ,
      ∫ z in Ioi (0 : ℝ), (a * dirichletHalfLineKernel t r z + b * heatKernel1D t (r + z)) *
        (c * dirichletHalfLineKernel s z u + d * heatKernel1D s (z + u)) =
        (a * c) * dirichletHalfLineKernel (t + s) r u + (a * d) * I₁ +
          (b * c) * I₂ + (b * d) * I₃ := fun a b c d ↦ by
    have ha1 : IntegrableOn (fun z ↦
        (a * c) * (dirichletHalfLineKernel t r z * dirichletHalfLineKernel s z u) +
        (a * d) * (dirichletHalfLineKernel t r z * heatKernel1D s (z + u))) (Ioi 0) :=
      (hdD_dD.const_mul (a * c)).add (hdD_phi.const_mul (a * d))
    have ha2 : IntegrableOn (fun z ↦
        (b * c) * (heatKernel1D t (r + z) * dirichletHalfLineKernel s z u) +
        (b * d) * (heatKernel1D t (r + z) * heatKernel1D s (z + u))) (Ioi 0) :=
      (hphi_dD.const_mul (b * c)).add ((hd_add u).const_mul (b * d))
    simp_rw [show ∀ z, (a * dirichletHalfLineKernel t r z + b * heatKernel1D t (r + z)) *
        (c * dirichletHalfLineKernel s z u + d * heatKernel1D s (z + u)) =
        ((a * c) * (dirichletHalfLineKernel t r z * dirichletHalfLineKernel s z u) +
         (a * d) * (dirichletHalfLineKernel t r z * heatKernel1D s (z + u))) +
        ((b * c) * (heatKernel1D t (r + z) * dirichletHalfLineKernel s z u) +
         (b * d) * (heatKernel1D t (r + z) * heatKernel1D s (z + u))) from fun z ↦ by ring]
    rw [integral_add ha1 ha2, integral_add (hdD_dD.const_mul _) (hdD_phi.const_mul _),
      integral_add (hphi_dD.const_mul _) ((hd_add u).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      dirichletHalfLineKernel_chapman_kolmogorov ht hs r u]; dsimp [I₁, I₂, I₃]; ring
  have hterm : ∀ k : ι,
      ∫ z in Ioi (0 : ℝ), walshSpiderDensity p t i r k z * walshSpiderDensity p s k z j u =
        (if k = i then (if i = j then dirichletHalfLineKernel (t + s) r u else 0) else 0) +
        (if k = i then 2 * p j * I₁ else 0) + (if k = j then 2 * p j * I₂ else 0) +
        p k * (4 * p j * I₃) := fun k ↦ by
    simp_rw [show ∀ z, walshSpiderDensity p t i r k z * walshSpiderDensity p s k z j u =
        ((if i = k then 1 else 0) * dirichletHalfLineKernel t r z +
          (2 * p k) * heatKernel1D t (r + z)) *
        ((if k = j then 1 else 0) * dirichletHalfLineKernel s z u +
          (2 * p j) * heatKernel1D s (z + u)) from fun z ↦ by
      rw [walshSpiderDensity_def, walshSpiderDensity_def]; split_ifs <;> ring]
    rw [hgen]
    by_cases hik : k = i <;> by_cases hkj : k = j
    · subst hik; subst hkj; simp; ring
    · subst hik; simp [hkj]; ring
    · subst hkj; simp [hik, Ne.symm hik]; ring
    · simp [hik, Ne.symm hik, hkj]; ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul, hp_sum, one_mul]
  have hcomb : I₂ + 2 * I₃ =
      ∫ z in Ioi (0 : ℝ), heatKernel1D t (r + z) * neumannHalfLineKernel s z u := by
    dsimp only [I₂, I₃]; rw [← integral_const_mul, ← integral_add hphi_dD ((hd_add u).const_mul 2)]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
      rw [← dirichletHalfLineKernel_add_two_mul_heatKernel1D s z u]; ring
  rw [walshSpiderDensity_def, show (if i = j then dirichletHalfLineKernel (t + s) r u else 0) +
      2 * p j * I₁ + 2 * p j * I₂ + 4 * p j * I₃ =
    (if i = j then dirichletHalfLineKernel (t + s) r u else 0) +
      2 * p j * (I₁ + (I₂ + 2 * I₃)) by ring, hcomb, dirichlet_neumann_cross_conv ht hs r u]

/-- Point-carrier Chapman–Kolmogorov identity for `walshGraphDensity` ($\sum_k p_k = 1$). -/
theorem walshGraphDensity_chapman_kolmogorov {V BEdge ι : Type*} [Unique V] [IsEmpty BEdge]
    [Fintype ι] (G : MetricGraph V BEdge ι) {p : ι → ℝ} (hp_sum : ∑ k : ι, p k = 1)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : G.Point) :
    ∑ k : ι, ∫ z in Ioi (0 : ℝ),
      walshGraphDensity G p t x (G.rayMap k z) * walshGraphDensity G p s (G.rayMap k z) y =
        walshGraphDensity G p (t + s) x y := by
  cases y with
  | vertex _ => simp | edge e _ => exact (IsEmpty.false e).elim
  | ray j u =>
    rw [← G.rayMap_coe_Ioi j u]
    have hray : ∀ (i : ι) {r : ℝ}, 0 ≤ r →
        ∑ k : ι, ∫ z in Ioi (0 : ℝ), walshGraphDensity G p t (G.rayMap i r) (G.rayMap k z) *
          walshGraphDensity G p s (G.rayMap k z) (G.rayMap j u.1) =
        walshGraphDensity G p (t + s) (G.rayMap i r) (G.rayMap j u.1) := fun i {r} hr ↦ by
      rw [walshGraphDensity_rayMap_of_pos G p (t + s) i hr j u.2,
        ← walshSpiderDensity_chapman_kolmogorov hp_sum ht hs i r j u.1]
      exact Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        rw [walshGraphDensity_rayMap_of_pos G p t i hr k hz,
          walshGraphDensity_rayMap_of_pos G p s k hz.le j u.2]
    cases x with
    | vertex v =>
      rw [show MetricGraph.Point.vertex v = G.rayMap j 0 by
        rw [G.rayMap_zero, Unique.eq_default v, Unique.eq_default (G.rayOrigin j)]]
      exact hray j le_rfl
    | edge e _ => exact (IsEmpty.false e).elim
    | ray i r => rw [← G.rayMap_coe_Ioi i r]; exact hray i r.2.le

/-- Chapman–Kolmogorov identity on $\mathbb{R}$ for `skewHeatKernel` ($t, s > 0$). -/
theorem skewHeatKernel_chapman_kolmogorov (β : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    ∫ z, skewHeatKernel β t x z * skewHeatKernel β s z y = skewHeatKernel β (t + s) x y := by
  let p : Bool → ℝ := fun b ↦ if b then (1 + β) / 2 else (1 - β) / 2
  have hp_sum : ∑ k : Bool, p k = 1 := by simp [p]; ring
  have hint : Integrable (fun z ↦ skewHeatKernel β t x z * skewHeatKernel β s z y) volume := by
    refine ((integrable_skewHeatKernel_right β t x).norm.const_mul
      ((1 + |β|) * (3 * (√(2 * π * s))⁻¹))).mono'
      ((measurable_skewHeatKernel_right β t x).mul
        ((measurable_uncurry_skewHeatKernel β s).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ((abs_skewHeatKernel_le_dom β s z y).trans ?_) (abs_nonneg _)
    have h1 := heatKernel1D_le_const s (z - y); have h2 := heatKernel1D_le_const s (z + y)
    have h3 := heatKernel1D_le_const s y
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← integral_add_compl measurableSet_Ioi hint, compl_Ioi,
    ← integral_comp_neg_Ioi 0 (fun z ↦ skewHeatKernel β t x z * skewHeatKernel β s z y), neg_zero,
    setIntegral_congr_fun measurableSet_Ioi
      (f := fun z ↦ skewHeatKernel β t x z * skewHeatKernel β s z y) (g := fun z ↦
      walshSpiderDensity p t (decide (0 ≤ x)) |x| true z *
        walshSpiderDensity p s true z (decide (0 ≤ y)) |y|) (fun z (hz : 0 < z) ↦ by
        dsimp only
        rw [skewHeatKernel_eq_bool_walshSpiderDensity β t x z,
          skewHeatKernel_eq_bool_walshSpiderDensity β s z y,
          decide_eq_true hz.le, abs_of_pos hz]),
    setIntegral_congr_fun measurableSet_Ioi
      (f := fun z ↦ skewHeatKernel β t x (-z) * skewHeatKernel β s (-z) y) (g := fun z ↦
      walshSpiderDensity p t (decide (0 ≤ x)) |x| false z *
        walshSpiderDensity p s false z (decide (0 ≤ y)) |y|) (fun z (hz : 0 < z) ↦ by
        have hnz := neg_neg_of_pos hz; dsimp only
        rw [skewHeatKernel_eq_bool_walshSpiderDensity β t x (-z),
          skewHeatKernel_eq_bool_walshSpiderDensity β s (-z) y,
          decide_eq_false (not_le.mpr hnz), abs_of_neg hnz, neg_neg])]
  have hck := walshSpiderDensity_chapman_kolmogorov hp_sum ht hs (decide (0 ≤ x)) |x|
    (decide (0 ≤ y)) |y|
  rw [Fintype.sum_bool] at hck; rw [hck, ← skewHeatKernel_eq_bool_walshSpiderDensity β (t + s) x y]

private lemma integrable_prod_kernel_obs {μ ν : Measure ℝ} [SFinite ν]
    {K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {C M : ℝ}
    (hK₁ : Integrable K₁ μ) (hK₂_meas : Measurable (Function.uncurry K₂))
    (hK₂_int : ∀ z, Integrable (K₂ z) ν) (hK₂_bdd : ∀ z, ∫ u, |K₂ z u| ∂ν ≤ C)
    (hg_meas : AEStronglyMeasurable g ν) (hM : 0 ≤ M) (hg_bdd : ∀ᵐ u ∂ν, |g u| ≤ M) :
    Integrable (fun q : ℝ × ℝ ↦ K₁ q.1 * (K₂ q.1 q.2 * g q.2)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ K₁ q.1 * (K₂ q.1 q.2 * g q.2)) (μ.prod ν) :=
    hK₁.aestronglyMeasurable.comp_fst.mul (hK₂_meas.aestronglyMeasurable.mul hg_meas.comp_snd)
  rw [integrable_prod_iff hm]
  have hf_int : ∀ z, Integrable (fun u ↦ K₂ z u * g u) ν := fun z ↦
    ((hK₂_int z).norm.const_mul M).mono' ((hK₂_int z).aestronglyMeasurable.mul hg_meas)
      (hg_bdd.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  refine ⟨ae_of_all μ fun z ↦ (hf_int z).const_mul (K₁ z), ?_⟩; let C' := max C 0
  refine (hK₁.norm.const_mul (C' * M)).mono' hm.norm.integral_prod_right' (ae_of_all μ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hle : ∫ u, ‖K₂ z u * g u‖ ∂ν ≤ M * C' :=
    (integral_mono_ae (hf_int z).norm ((hK₂_int z).abs.const_mul M) (hg_bdd.mono fun u hu ↦ by
      change ‖K₂ z u * g u‖ ≤ M * |K₂ z u|; rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))).trans
      ((integral_const_mul M _).trans_le
        (mul_le_mul_of_nonneg_left ((hK₂_bdd z).trans (le_max_left C 0)) hM))
  calc ∫ u, ‖K₁ z * (K₂ z u * g u)‖ ∂ν
    _ = ‖K₁ z‖ * ∫ u, ‖K₂ z u * g u‖ ∂ν := by simp_rw [norm_mul]; exact integral_const_mul _ _
    _ ≤ ‖K₁ z‖ * (M * C') := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = C' * M * ‖K₁ z‖ := by ring

private lemma integral_swap_kernel_obs {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {C M : ℝ}
    (hK₁ : Integrable K₁ μ) (hK₂_meas : Measurable (Function.uncurry K₂))
    (hK₂_int : ∀ z, Integrable (K₂ z) ν) (hK₂_bdd : ∀ z, ∫ u, |K₂ z u| ∂ν ≤ C)
    (hg_meas : AEStronglyMeasurable g ν) (hg_bdd : ∀ᵐ u ∂ν, |g u| ≤ M) :
    ∫ z, K₁ z * (∫ u, K₂ z u * g u ∂ν) ∂μ = ∫ u, (∫ z, K₁ z * K₂ z u ∂μ) * g u ∂ν := by
  have hprod := integrable_prod_kernel_obs hK₁ hK₂_meas hK₂_int hK₂_bdd hg_meas
    (le_max_right M 0) (hg_bdd.mono fun _ hu ↦ hu.trans (le_max_left M 0))
  refine (integral_congr_ae (ae_of_all μ fun z ↦ (integral_const_mul (K₁ z) _).symm)).trans
    ((integral_integral_swap hprod).trans (integral_congr_ae (ae_of_all ν fun u ↦ ?_)))
  change ∫ z, K₁ z * (K₂ z u * g u) ∂μ = _
  rw [show (fun z ↦ K₁ z * (K₂ z u * g u)) = fun z ↦ (K₁ z * K₂ z u) * g u by
    ext z; ring, integral_mul_const]

private lemma measurable_uncurry_walshSpiderDensity {ι : Type*} (p : ι → ℝ) (t : ℝ) (k j : ι) :
    Measurable (Function.uncurry fun z u ↦ walshSpiderDensity p t k z j u) := by
  classical
  have mh := measurable_heatKernel1D t
  have ms : Measurable (fun q : ℝ × ℝ ↦ heatKernel1D t (q.1 - q.2)) :=
    mh.comp (measurable_fst.sub measurable_snd)
  have ma : Measurable (fun q : ℝ × ℝ ↦ heatKernel1D t (q.1 + q.2)) :=
    mh.comp (measurable_fst.add measurable_snd)
  change Measurable (fun q : ℝ × ℝ ↦ walshSpiderDensity p t k q.1 j q.2)
  simp_rw [walshSpiderDensity_def, dirichletHalfLineKernel_def]
  exact (Measurable.ite (by by_cases h : k = j <;> simp [h]) (ms.sub ma) measurable_const).add
    (ma.const_mul (2 * p j))

private lemma integrableOn_walshSpiderDensity_right {ι : Type*} (p : ι → ℝ) (t : ℝ)
    (k : ι) (z : ℝ) (j : ι) : IntegrableOn (fun u ↦ walshSpiderDensity p t k z j u) (Ioi 0) := by
  classical
  have hd : IntegrableOn (fun u ↦ if k = j then dirichletHalfLineKernel t z u else 0) (Ioi 0) := by
    split_ifs
    · simp_rw [dirichletHalfLineKernel_def]
      exact (((integrable_heatKernel1D t).comp_sub_left z).sub
        ((integrable_heatKernel1D t).comp_add_left z)).integrableOn
    · exact integrableOn_zero
  simp_rw [walshSpiderDensity_def]
  exact hd.add ((((integrable_heatKernel1D t).comp_add_left z).const_mul _).integrableOn)

private lemma integrableOn_walshGraphDensity_right {V BEdge ι : Type*} [IsEmpty BEdge]
    (G : MetricGraph V BEdge ι) (p : ι → ℝ) (t : ℝ) (x : G.Point) (k : ι) :
    IntegrableOn (fun z ↦ walshGraphDensity G p t x (G.rayMap k z)) (Ioi 0) := by
  classical
  cases x with
  | vertex v =>
    by_cases hv : v = G.rayOrigin k
    · exact (((integrable_heatKernel1D t).const_mul (2 * p k)).integrableOn).congr_fun
        (fun z hz ↦ by rw [G.rayMap_of_pos k hz, walshGraphDensity_def]; simp [hv])
        measurableSet_Ioi
    · exact integrableOn_zero.congr_fun
        (fun z hz ↦ by rw [G.rayMap_of_pos k hz, walshGraphDensity_def]; simp [hv])
        measurableSet_Ioi
  | edge e _ => exact (IsEmpty.false e).elim
  | ray i r =>
    by_cases hij : G.rayOrigin i = G.rayOrigin k
    · exact (integrableOn_walshSpiderDensity_right p t i r.1 k).congr_fun
        (fun z hz ↦ by
          rw [← G.rayMap_coe_Ioi i r,
            walshGraphDensity_rayMap_of_pos_of_rayOrigin_eq G p t hij r.2.le hz])
        measurableSet_Ioi
    · exact integrableOn_zero.congr_fun
        (fun z hz ↦ by
          rw [← G.rayMap_coe_Ioi i r,
            walshGraphDensity_rayMap_of_rayOrigin_ne G p t hij r.2.le hz])
        measurableSet_Ioi

/-- Semigroup composition law $Q_t^{(p)}(Q_s^{(p)} f) = Q_{t + s}^{(p)} f$ for
`walshSpiderSemigroup` on bounded raywise-measurable observables ($t, s > 0$). -/
theorem walshSpiderSemigroup_chapman_kolmogorov {V BEdge ι : Type*} [Unique V] [IsEmpty BEdge]
    [Fintype ι] (G : MetricGraph V BEdge ι) {p : ι → ℝ} (hp_sum : ∑ k : ι, p k = 1)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun u ↦ f (G.rayMap j u)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ u ∈ Ioi (0 : ℝ), |f (G.rayMap j u)| ≤ M) (x : G.Point) :
    walshSpiderSemigroup G p t (walshSpiderSemigroup G p s f) x =
      walshSpiderSemigroup G p (t + s) f x := by
  have hts : 0 < t + s := add_pos ht hs; set μ := volume.restrict (Ioi (0 : ℝ))
  have hbdd_K₂ : ∀ (k j : ι) (z : ℝ),
      ∫ u, |walshSpiderDensity p s k z j u| ∂μ ≤ 2 + 2 * |p j| := fun k j z ↦ by
    classical
    have hsub := (integrable_heatKernel1D s).comp_sub_left z
    have hadd := (integrable_heatKernel1D s).comp_add_left z
    have hdom_u : IntegrableOn
        (fun u ↦ heatKernel1D s (z - u) + (1 + 2 * |p j|) * heatKernel1D s (z + u)) (Ioi 0) :=
      hsub.integrableOn.add ((hadd.const_mul (1 + 2 * |p j|)).integrableOn)
    refine (integral_mono (integrableOn_walshSpiderDensity_right p s k z j).abs hdom_u
      fun u ↦ ?_).trans ?_
    · dsimp only; rw [walshSpiderDensity_def]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
        abs_of_nonneg (heatKernel1D_nonneg _ _)]
      split_ifs
      · have hd : |dirichletHalfLineKernel s z u| ≤
            heatKernel1D s (z - u) + heatKernel1D s (z + u) := by
          rw [dirichletHalfLineKernel_def]
          exact (abs_sub_le _ 0 _).trans (by
            rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (heatKernel1D_nonneg _ _),
              abs_of_nonneg (heatKernel1D_nonneg _ _)])
        linarith
      · rw [abs_zero]; linarith [heatKernel1D_nonneg s (z - u), heatKernel1D_nonneg s (z + u)]
    · rw [integral_add hsub.integrableOn ((hadd.const_mul _).integrableOn), integral_const_mul,
        integral_Ioi_heatKernel1D_sub hs z, integral_Ioi_heatKernel1D_add hs z]
      have h1 := TauCeti.Real.erf_le_one (z / √(2 * s))
      have h2 := TauCeti.Real.erfc_lt_two (z / √(2 * s)); nlinarith [abs_nonneg (p j)]
  rw [walshSpiderSemigroup_def G p t, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    walshSpiderSemigroup_def G p (t + s), ite_eq_left_iff.mpr fun h ↦ absurd hts h]
  have hprod : ∀ k j : ι, Integrable (fun q : ℝ × ℝ ↦
      walshGraphDensity G p t x (G.rayMap k q.1) *
        (walshSpiderDensity p s k q.1 j q.2 * f (G.rayMap j q.2))) (μ.prod μ) := fun k j ↦
    integrable_prod_kernel_obs (integrableOn_walshGraphDensity_right G p t x k)
      (measurable_uncurry_walshSpiderDensity p s k j)
      (fun z ↦ integrableOn_walshSpiderDensity_right p s k z j) (hbdd_K₂ k j)
      (hf_meas j) (le_max_right M 0)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hf_bdd j u hu).trans (le_max_left M 0))
  have hk_term : ∀ k : ι,
      ∫ z in Ioi (0 : ℝ), walshGraphDensity G p t x (G.rayMap k z) *
        walshSpiderSemigroup G p s f (G.rayMap k z) =
        ∑ j : ι, ∫ u in Ioi (0 : ℝ),
          (∫ z in Ioi (0 : ℝ), walshGraphDensity G p t x (G.rayMap k z) *
            walshSpiderDensity p s k z j u) * f (G.rayMap j u) := fun k ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun z ↦ ∑ j : ι,
      walshGraphDensity G p t x (G.rayMap k z) *
        ∫ u, walshSpiderDensity p s k z j u * f (G.rayMap j u) ∂μ) (fun z hz ↦ by
      rw [walshSpiderSemigroup_rayMap_of_pos G p hs f k hz.le, Finset.mul_sum])]
    exact (integral_finsetSum Finset.univ fun j _ ↦ (hprod k j).integral_prod_left.congr
      (ae_of_all μ fun z ↦ integral_const_mul (walshGraphDensity G p t x (G.rayMap k z)) _)).trans
      (Finset.sum_congr rfl fun j _ ↦ integral_swap_kernel_obs
        (integrableOn_walshGraphDensity_right G p t x k)
        (measurable_uncurry_walshSpiderDensity p s k j)
        (fun z ↦ integrableOn_walshSpiderDensity_right p s k z j) (hbdd_K₂ k j) (hf_meas j)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hf_bdd j u hu))
  simp_rw [hk_term]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_finsetSum Finset.univ fun k _ ↦ (hprod k j).swap.integral_prod_left.congr
    (ae_of_all μ fun u ↦ by
      dsimp only [Function.comp_apply, Prod.swap]
      rw [show (fun z ↦ walshGraphDensity G p t x (G.rayMap k z) *
        (walshSpiderDensity p s k z j u * f (G.rayMap j u))) =
        fun z ↦ (walshGraphDensity G p t x (G.rayMap k z) * walshSpiderDensity p s k z j u) *
          f (G.rayMap j u) by ext z; ring, integral_mul_const])]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  change (∑ k : ι, (∫ z, _ ∂μ) * _) = _
  rw [← Finset.sum_mul, ← walshGraphDensity_chapman_kolmogorov G hp_sum ht hs x (G.rayMap j u)]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
    by rw [walshGraphDensity_rayMap_of_pos G p s k hz.le j hu]

/-- Semigroup composition law $P_t^{(\beta)}(P_s^{(\beta)} f) = P_{t + s}^{(\beta)} f$ for
`skewBrownianSemigroup` on bounded measurable observables for all $t, s \ge 0$. -/
theorem skewBrownianSemigroup_chapman_kolmogorov (β : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {f : ℝ → ℝ} {M : ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ y, |f y| ≤ M) (x : ℝ) :
    skewBrownianSemigroup β t (skewBrownianSemigroup β s f) x =
      skewBrownianSemigroup β (t + s) f x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp [skewBrownianSemigroup_def]
  rw [skewBrownianSemigroup_of_pos ht_pos, skewBrownianSemigroup_of_pos (add_pos ht_pos hs_pos)]
  simp_rw [show ∀ z, skewBrownianSemigroup β s f z = ∫ y, skewHeatKernel β s z y * f y from
    fun z ↦ skewBrownianSemigroup_of_pos hs_pos β f z]
  have hbdd_K₂ : ∀ z : ℝ, ∫ y, |skewHeatKernel β s z y| ≤ 3 * (1 + |β|) := fun z ↦ by
    have hsub := (integrable_heatKernel1D s).comp_sub_left z
    have hadd := (integrable_heatKernel1D s).comp_add_left z
    have hid := integrable_heatKernel1D s
    have hsum12 : Integrable (fun y ↦ heatKernel1D s (z - y) + heatKernel1D s (z + y)) volume :=
      hsub.add hadd
    refine (integral_mono (integrable_skewHeatKernel_right β s z).abs
      ((hsum12.add hid).const_mul (1 + |β|))
      (fun y ↦ abs_skewHeatKernel_le_dom β s z y)).trans_eq ?_
    change ∫ y, (1 + |β|) * ((heatKernel1D s (z - y) + heatKernel1D s (z + y)) +
      heatKernel1D s y) = _
    rw [integral_const_mul, integral_add hsum12 hid, integral_add hsub hadd,
      integral_sub_left_eq_self (heatKernel1D s) volume z,
      integral_add_left_eq_self (heatKernel1D s) z, integral_heatKernel1D hs_pos]; ring
  rw [integral_swap_kernel_obs (integrable_skewHeatKernel_right β t x)
    (measurable_uncurry_skewHeatKernel β s) (integrable_skewHeatKernel_right β s)
    hbdd_K₂ hf_meas (ae_of_all _ hf_bdd)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    change (∫ z, _) * f y = _; rw [skewHeatKernel_chapman_kolmogorov β ht_pos hs_pos x y])

/-- Nontrivial positive witness on $(\mathbb{R}, \mathrm{Leb})$: at skewness $\beta = 1/2$ and
$t = 1$, `skewBrownianKernel` is Markov, `skewHeatKernel` is strictly positive, and spatial parity
is broken ($p_1^{(1/2)}(1, 1) \ne p_1^{(1/2)}(-1, -1)$). -/
theorem exists_nontrivial_skewBrownianKernel_asymmetric :
    ∃ (β : ℝ) (t : ℝ≥0), β ∈ Icc (-1 : ℝ) 1 ∧ t ≠ 0 ∧ IsMarkovKernel (skewBrownianKernel β t) ∧
      (∀ x y : ℝ, 0 < skewHeatKernel β t x y) ∧
      skewHeatKernel β t 1 1 ≠ skewHeatKernel β t (-1) (-1) := by
  refine ⟨1 / 2, 1, ⟨by norm_num, by norm_num⟩, one_ne_zero,
    isMarkovKernel_skewBrownianKernel ⟨by norm_num, by norm_num⟩ 1,
    fun x y ↦ skewHeatKernel_pos (by norm_num) zero_lt_one x y, ?_⟩
  change skewHeatKernel (1 / 2) (1 : ℝ) 1 1 ≠ skewHeatKernel (1 / 2) (1 : ℝ) (-1) (-1)
  rw [skewHeatKernel_of_pos_of_nonneg (1 / 2) 1 zero_lt_one zero_le_one,
    skewHeatKernel_of_neg_of_neg (1 / 2) 1 (by norm_num) (by norm_num),
    show (-1 : ℝ) - -1 = 0 by ring, show (1 : ℝ) - 1 = 0 by ring,
    show (-1 : ℝ) + -1 = -2 by ring, show (1 : ℝ) + 1 = 2 by ring, heatKernel1D_neg]
  have hp : 0 < heatKernel1D 1 2 := heatKernel1D_pos zero_lt_one 2; intro h; linarith

/-- Nontrivial negative witness on $\mathbb{R}$: outside $[-1, 1]$ (e.g. $\beta = 2$),
`skewHeatKernel` takes strictly negative values, so its flipped kernel fails
`IsMarkovTransitionDensity`. -/
theorem exists_skewHeatKernel_neg_and_not_isMarkovTransitionDensity :
    ∃ (β t x y : ℝ), 0 < t ∧ skewHeatKernel β t x y < 0 ∧
      ¬ IsMarkovTransitionDensity volume (fun v w ↦ skewHeatKernel β t w v) := by
  refine ⟨2, 1, 1, -1, zero_lt_one, ?_, ?_⟩
  · rw [skewHeatKernel_of_pos_of_neg 2 1 zero_lt_one (by norm_num)]
    linarith [heatKernel1D_pos (t := 1) zero_lt_one (1 - -1)]
  · intro hM; have hnn := hM.nonneg (-1) 1
    rw [skewHeatKernel_of_pos_of_neg 2 1 zero_lt_one (by norm_num)] at hnn
    linarith [heatKernel1D_pos (t := 1) zero_lt_one (1 - -1)]

end ProbabilityTheory
