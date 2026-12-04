module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.PDE.EricksenLeslie.ConformalBoost
public import PaperLib.Analysis.PDE.EricksenLeslie.HarmonicChirality
public import PaperLib.Analysis.PDE.EricksenLeslie.Hydrodynamics

import PaperLib.Analysis.PDE.EricksenLeslie.BrezisNirenbergDegree

/-!
# Canonical External Pillars for Ericksen–Leslie Dynamics on the Two-Sphere

Canonical `megatheorem` declarations for the published external PDE and geometric analysis
pillars underlying long-time Ericksen–Leslie liquid crystal dynamics on $(\mathbb{S}^2, dv_0)$,
together with the intrinsic $H^1(\mathbb{S}^2; \mathbb{S}^2)$ topological degree functional,
uniform tail local-energy smallness, Brezis–Nirenberg $H^1(\mathbb{S}^2; \mathbb{S}^2)$ degree
quantization and its Bogomol'nyi / Wood–Eells–Lemaire consequences (all proved under standard
Lean axioms), base-case and hypothesis-sharpness theorems, and the `@[megatheorem_corollary]`
consequences `exists_min_wirtinger_le_tension` and `huangLinWang_asymptotic_bubble_tree`.

## Main definitions

- `PaperLib.EricksenLeslie.sphereH1Degree`: intrinsic $H^1(\mathbb{S}^2; \mathbb{S}^2)$
  topological degree functional $\mathrm{deg}_{H^1}$.
- `PaperLib.EricksenLeslie.HasUniformSmallLocalEnergy`: uniform small local energy on
  $[T_\star, \infty)$ at scale $r_0$ with threshold $\eta$.
- `PaperLib.EricksenLeslie.HasStrongerLeslieDissipation`: stronger Leslie viscous dissipation
  inequalities of Huang, Lin & Wang (2014) and Wang & Wang (2014).

## Main results

- `sphereH1Degree_eq_of_sphereJacobianIntegral_eq`, `sphereH1Degree_sphereIdMap`,
  `sphereH1Degree_conformalBoost`, `sphereH1Degree_sphereReflMap`,
  `sphereH1Degree_const_northPole`, `memSphereH1_half_sphereIdMap_and_not_int_jacobian`,
  `not_forall_holEnergy_le_tension_without_smallness`,
  `hasCoerciveLeslieDissipation_of_stronger`, `hasStrongerLeslieDissipation_isotropicELParams`,
  `not_hasStrongerLeslieDissipation_zero`, `exists_coercive_not_hasStrongerLeslieDissipation`,
  `exists_bubble_tree_conformalBoost`, `not_bubble_tree_without_tension_tendsto`,
  `not_bubble_tree_without_unit_norm`, `exists_regular_seq_tendsto_hk_tension_zero`:
  degree evaluations, stronger-to-coercive dissipation bridge, bubble-tree base/sharpness
  witnesses, and regular-time sequence extraction (under standard Lean axioms).
- `brezisNirenberg_sphereH1_degree`, `sphereJacobianIntegral_eq_four_pi_mul_degree`,
  `sphereH1Degree_eq_iff`, `sphereDirichletEnergy_eq_two_mul_hol_sub_degree`,
  `sphereDirichletEnergy_eq_two_mul_antiHol_add_degree`,
  `four_pi_mul_abs_degree_le_dirichletEnergy`, `woodEellsLemaire_harmonic_quantization`,
  `exists_pos_nat_dirichletEnergy_eq_four_pi_mul`, `four_pi_le_dirichletEnergy_of_ne_zero`,
  `dirichletEnergy_eq_zero_of_lt_four_pi`: Brezis–Nirenberg $H^1(\mathbb{S}^2; \mathbb{S}^2)$
  degree quantization, Bogomol'nyi degree formulas, and Wood–Eells–Lemaire harmonic energy
  quantization (proved under standard Lean axioms).
- `topping_wirtinger_tension_rigidity`, `qingParker_sphere_bubble_tree`,
  `liTitiXin_global_weak_uniqueness`, `huangLinWang_parabolic_eps_smoothing`:
  canonical external analytic pillars (`@[megatheorem]`).
- `exists_min_wirtinger_le_tension`, `huangLinWang_asymptotic_bubble_tree`:
  `@[megatheorem_corollary]` consequences.

## References

- H. Brezis & L. Nirenberg, *Degree theory and BMO; part I: Compact manifolds without boundaries*,
  Selecta Math. (N.S.) **1** (1995), 197–263, `doi:10.1007/bf01671566`.
- W. Y. Ding & G. Tian, *Energy identity for a class of approximate harmonic maps from surfaces*,
  Comm. Anal. Geom. **3** (1995), 543–554, `doi:10.4310/cag.1995.v3.n4.a1`.
- J. Eells & L. Lemaire, *A report on harmonic maps*, Bull. London Math. Soc. **10** (1978), 1–68,
  `doi:10.1112/blms/10.1.1`.
- J. Eells & J. C. Wood, *Harmonic maps from surfaces to complex projective spaces*, Adv. Math.
  **49** (1983), 217–263, `doi:10.1016/0001-8708(83)90062-2`.
- J. R. Huang, F. H. Lin & C. Y. Wang, *Regularity and existence of global solutions to the
  Ericksen–Leslie system in $\mathbb{R}^2$*, Comm. Math. Phys. **331** (2014), 805–850,
  `doi:10.1007/s00220-014-2079-9`.
- J. K. Li, E. S. Titi & Z. P. Xin, *On the uniqueness of weak solutions to the Ericksen–Leslie
  liquid crystal model in $\mathbb{R}^2$*, Math. Models Methods Appl. Sci. **26** (2016), 803–822,
  `doi:10.1142/s0218202516500184`.
- F.-H. Lin, J. Lin & C. Wang, *Liquid crystal flows in two dimensions*, Arch. Ration. Mech. Anal.
  **197** (2010), 297–336, `doi:10.1007/s00205-009-0278-x`.
- F.-H. Lin & T. Rivière, *Energy quantization for harmonic maps*, Duke Math. J. **111** (2002),
  177–193, `doi:10.1215/s0012-7094-02-11116-8`.
- T. H. Parker, *Bubble tree convergence for harmonic maps*, J. Differential Geom. **44** (1996),
  595–633, `doi:10.4310/jdg/1214459224`.
- J. Qing, *On singularities of the heat flow for harmonic maps from surfaces into spheres*,
  Comm. Anal. Geom. **3** (1995), 297–315, `doi:10.4310/cag.1995.v3.n2.a4`.
- P. M. Topping, *Rigidity in the harmonic map heat flow*, J. Differential Geom. **45** (1997),
  593–610, `doi:10.4310/jdg/1214459844`.
- M. Wang & W. D. Wang, *Global existence of weak solution for the 2-D Ericksen–Leslie system*,
  Calc. Var. Partial Differential Equations **51** (2014), 915–962,
  `doi:10.1007/s00526-013-0700-y`.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

/-! ### Canonical carrier definitions -/

/-- Intrinsic $H^1(\mathbb{S}^2; \mathbb{S}^2)$ topological degree functional $\mathrm{deg}_{H^1}(d)
\in \mathbb{Z}$, returning the unique integer $q$ with $\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$ when
such an integer exists and $0$ otherwise. -/
@[expose] noncomputable def sphereH1Degree (d : Vec3 → Vec3) : ℤ :=
  @dite _ (∃ q : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional equation for `sphereH1Degree`. -/
lemma sphereH1Degree_def (d : Vec3 → Vec3) :
    sphereH1Degree d =
      @dite _ (∃ q : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- When $\mathcal{J}_{\mathbb{S}^2}(d) \notin 4\pi\mathbb{Z}$, `sphereH1Degree d` defaults
to $0$. -/
lemma sphereH1Degree_of_not_exists {d : Vec3 → Vec3}
    (h : ¬ ∃ q : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ)) :
    sphereH1Degree d = 0 := by simp [sphereH1Degree_def, h]

/-- Uniform small local energy on $[T_\star, \infty)$ at scale $r_0$ with threshold $\eta$:
$T_\star > 0$, $r_0 > 0$, and for every $t \ge T_\star$ and $x_0 \in \mathbb{S}^2$ the local
kinetic-plus-gradient energy on $\{z \in \mathbb{S}^2 : \|z - x_0\| < r_0\}$ is at most $\eta$. -/
@[expose] def HasUniformSmallLocalEnergy (u d : ℝ → Vec3 → Vec3) (Tstar r₀ η : ℝ) : Prop :=
  0 < Tstar ∧ 0 < r₀ ∧
  ∀ t ≥ Tstar, ∀ x₀ ∈ Metric.sphere (0 : Vec3) 1,
    (∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r₀},
      (‖u t z.1‖ ^ 2 + ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1‖ ^ 2) ∂sphereMeasure2) ≤ η

/-- Definitional equation for `HasUniformSmallLocalEnergy`. -/
lemma hasUniformSmallLocalEnergy_def (u d : ℝ → Vec3 → Vec3) (Tstar r₀ η : ℝ) :
    HasUniformSmallLocalEnergy u d Tstar r₀ η =
      (0 < Tstar ∧ 0 < r₀ ∧
        ∀ t ≥ Tstar, ∀ x₀ ∈ Metric.sphere (0 : Vec3) 1,
          (∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r₀},
            (‖u t z.1‖ ^ 2 + ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1‖ ^ 2)
              ∂sphereMeasure2) ≤ η) := rfl

/-- Characterization of `HasUniformSmallLocalEnergy`. -/
@[grind =] lemma hasUniformSmallLocalEnergy_iff (u d : ℝ → Vec3 → Vec3) (Tstar r₀ η : ℝ) :
    HasUniformSmallLocalEnergy u d Tstar r₀ η ↔
      0 < Tstar ∧ 0 < r₀ ∧
      ∀ t ≥ Tstar, ∀ x₀ ∈ Metric.sphere (0 : Vec3) 1,
        (∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r₀},
          (‖u t z.1‖ ^ 2 + ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1‖ ^ 2)
            ∂sphereMeasure2) ≤ η := Iff.rfl

/-- Stronger Leslie viscous dissipation inequalities of Huang, Lin & Wang (2014) and Wang & Wang
(2014) for $p = (\lambda_1, \lambda_2, \mu_1, \mu_2, \mu_3, \mu_4, \mu_5, \mu_6) \in \mathbb{R}^8$:
$\lambda_1 > 0$, $\mu_1 + \lambda_2^2 / \lambda_1 \ge 0$, $\mu_4 > 0$, and
$\mu_5 + \mu_6 \ge \lambda_2^2 / \lambda_1$. -/
@[expose] def HasStrongerLeslieDissipation (p : Fin 8 → ℝ) : Prop :=
  0 < p 0 ∧ 0 ≤ p 2 + (p 1) ^ 2 / p 0 ∧ 0 < p 5 ∧ (p 1) ^ 2 / p 0 ≤ p 6 + p 7

/-- Characterization of `HasStrongerLeslieDissipation`. -/
lemma hasStrongerLeslieDissipation_iff (p : Fin 8 → ℝ) :
    HasStrongerLeslieDissipation p ↔
      0 < p 0 ∧ 0 ≤ p 2 + (p 1) ^ 2 / p 0 ∧ 0 < p 5 ∧ (p 1) ^ 2 / p 0 ≤ p 6 + p 7 := Iff.rfl

/-! ### Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms) -/

/-- Whenever $\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$ for an integer $q \in \mathbb{Z}$, the
intrinsic $H^1$ degree satisfies $\mathrm{deg}_{H^1}(d) = q$. -/
theorem sphereH1Degree_eq_of_sphereJacobianIntegral_eq {d : Vec3 → Vec3} {q : ℤ}
    (hq : sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ)) : sphereH1Degree d = q := by
  have hex : ∃ m : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (m : ℝ) := ⟨q, hq⟩
  simp only [sphereH1Degree_def, hex, ↓reduceDIte]
  let m : ℤ := Classical.choose hex
  have hm : sphereJacobianIntegral d = 4 * Real.pi * (m : ℝ) := Classical.choose_spec hex
  exact Int.cast_injective
    (mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) (hm.symm.trans hq))

/-- The identity map $\omega_{\mathrm{id}}$ has intrinsic $H^1$ degree $1$. -/
@[simp, grind =] theorem sphereH1Degree_sphereIdMap : sphereH1Degree sphereIdMap = 1 :=
  sphereH1Degree_eq_of_sphereJacobianIntegral_eq (by simp [sphereJacobianIntegral_sphereIdMap])

/-- Every conformal Möbius boost $b_a$ has intrinsic $H^1$ degree $1$. -/
@[simp, grind =] theorem sphereH1Degree_conformalBoost (a : ℝ) :
    sphereH1Degree (conformalBoost a) = 1 :=
  sphereH1Degree_eq_of_sphereJacobianIntegral_eq (by simp [sphereJacobianIntegral_conformalBoost])

/-- The equatorial reflection $\omega_{\mathrm{refl}}$ has intrinsic $H^1$ degree $-1$. -/
@[simp, grind =] theorem sphereH1Degree_sphereReflMap : sphereH1Degree sphereReflMap = -1 :=
  sphereH1Degree_eq_of_sphereJacobianIntegral_eq (by simp [sphereJacobianIntegral_sphereReflMap])

/-- The constant north pole map $e_3$ has intrinsic $H^1$ degree $0$. -/
@[simp, grind =] theorem sphereH1Degree_const_northPole :
    sphereH1Degree (fun _ : Vec3 ↦ northPole) = 0 :=
  sphereH1Degree_eq_of_sphereJacobianIntegral_eq (by simp [sphereJacobianIntegral_const_northPole])

private lemma isWeakSphereGrad_const_smul {d : Vec3 → Vec3} (hd : MemSphereH1 d) (c : ℝ) :
    IsWeakSphereGrad (c • d) (fun i x ↦ c • weakSphereGrad d i x) := by
  rcases (isWeakSphereGrad_def d _).mp (isWeakSphereGrad_weakSphereGrad hd) with
    ⟨hL2, hG, htan, hibp⟩
  rw [isWeakSphereGrad_def]
  refine ⟨hL2.const_smul c, fun i ↦ (hG i).const_smul c, htan.mono fun z hz ↦ ?_,
    fun i α φ hφ ↦ ?_⟩
  · calc (∑ i : Fin 3, z.1 i • (c • weakSphereGrad d i z.1))
        = c • ∑ i : Fin 3, z.1 i • weakSphereGrad d i z.1 := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      _ = 0 := by rw [hz, smul_zero]
  · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    simp_rw [show ∀ z : Metric.sphere (0 : Vec3) 1,
        (c * weakSphereGrad d i z.1 α) * φ z.1 = c * (weakSphereGrad d i z.1 α * φ z.1) from
          fun _ ↦ mul_assoc _ _ _,
      show ∀ z : Metric.sphere (0 : Vec3) 1,
        (c * d z.1 α) * sphereGrad φ z.1 i = c * (d z.1 α * sphereGrad φ z.1 i) from
          fun _ ↦ mul_assoc _ _ _,
      show ∀ z : Metric.sphere (0 : Vec3) 1,
        z.1 i * (c * d z.1 α) * φ z.1 = c * (z.1 i * d z.1 α * φ z.1) from fun _ ↦ by ring]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hibp i α φ hφ]
    ring

/-- Sharpness of the unit-sphere target hypothesis `MemSphereMapH1` in
`brezisNirenberg_sphereH1_degree`: the ambient $H^1(\mathbb{S}^2; \mathbb{R}^3)$ map
$\frac{1}{2}\omega_{\mathrm{id}}$ satisfies `MemSphereH1` yet has
$\mathcal{J}_{\mathbb{S}^2}(\frac{1}{2}\omega_{\mathrm{id}}) = \frac{\pi}{2} \notin 4\pi\mathbb{Z}$.
-/
theorem memSphereH1_half_sphereIdMap_and_not_int_jacobian :
    MemSphereH1 ((1 / 2 : ℝ) • sphereIdMap) ∧
      ¬ ∃ q : ℤ,
        sphereJacobianIntegral ((1 / 2 : ℝ) • sphereIdMap) = 4 * Real.pi * (q : ℝ) := by
  have hd : MemSphereH1 sphereIdMap :=
    ((memSphereMapH1_def _).mp isSmoothSphereHarmonic_sphereIdMap.memSphereMapH1).1
  have hwg_smul : IsWeakSphereGrad ((1 / 2 : ℝ) • sphereIdMap)
      (fun i x ↦ (1 / 2 : ℝ) • weakSphereGrad sphereIdMap i x) :=
    isWeakSphereGrad_const_smul hd (1 / 2 : ℝ)
  have hf : MemSphereH1 ((1 / 2 : ℝ) • sphereIdMap) := (memSphereH1_def _).mpr ⟨_, hwg_smul⟩
  refine ⟨hf, ?_⟩
  have hae : ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2,
      ∀ i : Fin 3, weakSphereGrad ((1 / 2 : ℝ) • sphereIdMap) i z.1 =
        (1 / 2 : ℝ) • weakSphereGrad sphereIdMap i z.1 :=
    ae_all_iff.mpr fun i ↦
      isWeakSphereGrad_ae_eq (isWeakSphereGrad_weakSphereGrad hf) hwg_smul EventuallyEq.rfl i
  have hJ : sphereJacobianIntegral ((1 / 2 : ℝ) • sphereIdMap) =
      (1 / 8 : ℝ) * sphereJacobianIntegral sphereIdMap := by
    rw [sphereJacobianIntegral_def, sphereJacobianIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    dsimp only [Pi.smul_apply]
    rw [hz 0, hz 1, hz 2, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, crossProd3_apply_zero, crossProd3_apply_one,
      crossProd3_apply_two]
    ring
  rw [hJ, sphereJacobianIntegral_sphereIdMap]
  rintro ⟨q, hq⟩
  have hq8 : (8 * q : ℤ) = (1 : ℝ) := by
    push_cast
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hq8_int : 8 * q = 1 := by exact_mod_cast hq8
  omega

/-- Sharpness of the conformal energy smallness threshold `< ε₀` in
`topping_wirtinger_tension_rigidity`: for every $C \in \mathbb{R}$, the identity harmonic map
$\omega_{\mathrm{id}}$ has zero weak tension ($\|\tau\|_{L^2}^2 = 0$) yet strictly positive
holomorphic energy $E_\partial(\omega_{\mathrm{id}}) = 4\pi > 0$. -/
theorem not_forall_holEnergy_le_tension_without_smallness (C : ℝ) :
    ¬ (∀ d τ : Vec3 → Vec3, HasWeakSphereTension d τ →
        sphereHolEnergy d ≤ C * sphereL2NormSq τ) := by
  intro hall
  have hle := hall sphereIdMap (fun _ ↦ 0) hasWeakSphereTension_sphereIdMap_zero
  have h0 : sphereL2NormSq (fun _ : Vec3 ↦ (0 : Vec3)) = 0 := by
    rw [sphereL2NormSq_apply]; simp
  rw [sphereHolEnergy_sphereIdMap, h0, mul_zero] at hle
  linarith [Real.pi_pos]

/-- Every parameter tuple satisfying `HasStrongerLeslieDissipation p` satisfies
`HasCoerciveLeslieDissipation p (p 5 / 2)`. -/
theorem hasCoerciveLeslieDissipation_of_stronger {p : Fin 8 → ℝ}
    (hp : HasStrongerLeslieDissipation p) :
    HasCoerciveLeslieDissipation p (p 5 / 2) := by
  rcases (hasStrongerLeslieDissipation_iff p).mp hp with ⟨hp0, hp2, hp5, hp67⟩
  rw [hasCoerciveLeslieDissipation_def]
  refine ⟨hp0, half_pos hp5, fun d N hd hNd A _ _ ↦ ?_⟩
  dsimp only
  set Ad : Vec3 := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, A i j * d j
  set normASq := ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2
  have hperp_sq : ‖Ad - ⟪d, Ad⟫ • d‖ ^ 2 = ‖Ad‖ ^ 2 - ⟪d, Ad⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hd, one_pow, mul_one,
      real_inner_smul_right, real_inner_comm]
    ring
  have hinner_perp : ⟪N, Ad - ⟪d, Ad⟫ • d⟫ = ⟪N, Ad⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hNd, mul_zero, sub_zero]
  have hquad : ‖p 0 • N + p 1 • (Ad - ⟪d, Ad⟫ • d)‖ ^ 2 =
      p 0 ^ 2 * ‖N‖ ^ 2 + 2 * p 0 * p 1 * ⟪N, Ad⟫ +
        p 1 ^ 2 * (‖Ad‖ ^ 2 - ⟪d, Ad⟫ ^ 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      hinner_perp, hperp_sq]
    ring
  have hleft : (p 0)⁻¹ * ‖p 0 • N + p 1 • (Ad - ⟪d, Ad⟫ • d)‖ ^ 2 =
      p 0 * ‖N‖ ^ 2 + 2 * p 1 * ⟪N, Ad⟫ + (p 1 ^ 2 / p 0) * (‖Ad‖ ^ 2 - ⟪d, Ad⟫ ^ 2) := by
    rw [hquad]
    have hp0_ne : p 0 ≠ 0 := hp0.ne'
    field_simp
  have h1 : 0 ≤ (p 2 + p 1 ^ 2 / p 0) * ⟪d, Ad⟫ ^ 2 := mul_nonneg hp2 (sq_nonneg _)
  have h2 : 0 ≤ (p 6 + p 7 - p 1 ^ 2 / p 0) * ‖Ad‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hp67) (sq_nonneg _)
  linarith

/-- Positive witness: `isotropicELParams` satisfies `HasStrongerLeslieDissipation`. -/
theorem hasStrongerLeslieDissipation_isotropicELParams :
    HasStrongerLeslieDissipation isotropicELParams := by
  rw [hasStrongerLeslieDissipation_iff]
  simp only [isotropicELParams_apply]
  norm_num

/-- Negative witness: `0` violates `HasStrongerLeslieDissipation`. -/
theorem not_hasStrongerLeslieDissipation_zero :
    ¬ HasStrongerLeslieDissipation (0 : Fin 8 → ℝ) := fun h ↦
  lt_irrefl (0 : ℝ) h.1

/-- Strictness witness: there exists a thermodynamically compatible parameter tuple
$p \in \mathbb{R}^8$ satisfying `HasCoerciveLeslieDissipation p (1 / 6)` while violating
`HasStrongerLeslieDissipation p`. -/
theorem exists_coercive_not_hasStrongerLeslieDissipation :
    ∃ p : Fin 8 → ℝ, IsThermodynamicallyCompatible p ∧
      HasCoerciveLeslieDissipation p (1 / 6) ∧ ¬ HasStrongerLeslieDissipation p := by
  let p : Fin 8 → ℝ := ![1, 0, -1, -(1 / 2 : ℝ), 1 / 2, 1, 0, 0]
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [isThermodynamicallyCompatible_iff]
    dsimp [p]
    norm_num
  · rw [hasCoerciveLeslieDissipation_def]
    refine ⟨by norm_num [p], by norm_num, fun d N hd _ A _ htr ↦ ?_⟩
    set Ad : Vec3 := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, A i j * d j
    set normASq := ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2
    have hnorm_d : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by
      have h1 : ‖d‖ ^ 2 = 1 := by rw [hd, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
    have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by simpa [Fin.sum_univ_three] using htr
    have hinner_dAd : ⟪d, Ad⟫ = ∑ i : Fin 3, ∑ j : Fin 3, A i j * (d i * d j) := by
      rw [PiLp.inner_apply]
      simp only [Ad, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      ring
    let B : Fin 3 → Fin 3 → ℝ := fun i j ↦ 3 * d i * d j - if i = j then (1 : ℝ) else 0
    have hAB : (∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j) = 3 * ⟪d, Ad⟫ := by
      rw [hinner_dAd]
      simp only [B, Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
      linear_combination -htr'
    have hBB : (∑ i : Fin 3, ∑ j : Fin 3, B i j ^ 2) = 6 := by
      simp only [B, Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
      linear_combination 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + 1) * hnorm_d - 6 * hnorm_d
    have hsq_nonneg :
        0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (A i j - (⟪d, Ad⟫ / 2) * B i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hid :
        (∑ i : Fin 3, ∑ j : Fin 3, (A i j - (⟪d, Ad⟫ / 2) * B i j) ^ 2) =
        normASq - (3 / 2 : ℝ) * ⟪d, Ad⟫ ^ 2 := by
      have hexp :
          (∑ i : Fin 3, ∑ j : Fin 3, (A i j - (⟪d, Ad⟫ / 2) * B i j) ^ 2) =
          (∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2) -
            ⟪d, Ad⟫ * (∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j) +
            (⟪d, Ad⟫ / 2) ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, B i j ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      rw [hexp, hAB, hBB]
      change normASq - ⟪d, Ad⟫ * (3 * ⟪d, Ad⟫) + (⟪d, Ad⟫ / 2) ^ 2 * 6 =
        normASq - (3 / 2 : ℝ) * ⟪d, Ad⟫ ^ 2
      ring
    have hbound : (3 / 2 : ℝ) * ⟪d, Ad⟫ ^ 2 ≤ normASq := by linarith
    dsimp [p]
    norm_num
    linarith [hbound]
  · intro h
    have h2 : 0 ≤ p 2 + (p 1) ^ 2 / p 0 := h.2.1
    dsimp [p] at h2
    norm_num at h2

private lemma integrable_of_continuous_sphere {f : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hf : Continuous f) : Integrable f sphereMeasure2 :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma eq_zero_on_sphere_of_L2_eq_zero {f : Vec3 → Vec3}
    (hf : ContinuousOn f ({(0 : Vec3)}ᶜ : Set Vec3)) (h0 : sphereL2NormSq f = 0)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) : f z = 0 := by
  have hc : Continuous (fun w : Metric.sphere (0 : Vec3) 1 ↦ ‖f w.1‖ ^ 2) :=
    (hf.comp_continuous continuous_subtype_val fun w ↦ sphere_subset_compl_zero w.2).norm.pow 2
  rw [sphereL2NormSq_apply] at h0
  have hae : (fun w : Metric.sphere (0 : Vec3) 1 ↦ ‖f w.1‖ ^ 2) =ᵐ[sphereMeasure2] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_of_continuous_sphere hc)).mp h0
  have heq : (fun w : Metric.sphere (0 : Vec3) 1 ↦ ‖f w.1‖ ^ 2) = 0 :=
    (hc.ae_eq_iff_eq sphereMeasure2 continuous_const).mp hae
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun heq ⟨z, hz⟩))

private lemma sphereTension_eq_of_eq_on_sphere {f₁ f₂ : Vec3 → Vec3}
    (hf₁ : ContDiffOn ℝ 2 f₁ ({(0 : Vec3)}ᶜ : Set Vec3))
    (hf₂ : ContDiffOn ℝ 2 f₂ ({(0 : Vec3)}ᶜ : Set Vec3))
    (heq : ∀ y ∈ Metric.sphere (0 : Vec3) 1, f₁ y = f₂ y)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereTension f₁ z = sphereTension f₂ z := by
  have hW_open : IsOpen ({(0 : Vec3)}ᶜ : Set Vec3) := isClosed_singleton.isOpen_compl
  have hlap : sphereVecLaplacian f₁ z = sphereVecLaplacian f₂ z := by
    ext α
    rw [sphereVecLaplacian_apply, sphereVecLaplacian_apply]
    exact sphereLaplacian_eq_of_eq_on_sphere hW_open sphere_subset_compl_zero
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hf₁ (Set.mapsTo_univ _ _))
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hf₂ (Set.mapsTo_univ _ _))
      (fun y hy ↦ congrArg (fun v : Vec3 ↦ v α) (heq y hy)) hz
  have hgn : sphereVecGradNormSq f₁ z = sphereVecGradNormSq f₂ z := by
    rw [sphereVecGradNormSq_apply, sphereVecGradNormSq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sphereVecGrad_eq_of_eq_on_sphere hW_open sphere_subset_compl_zero
      (hf₁.of_le (by norm_num)) (hf₂.of_le (by norm_num)) heq hz i]
  rw [sphereTension_apply, sphereTension_apply, hlap, hgn, heq z hz]

/-- Explicit $K = 1$ bubble-tree realization for `qingParker_sphere_bubble_tree` (under standard
Lean axioms): the conformal boost sequence $d_n := b_n$ satisfies all hypotheses with $M = 4\pi$
and zero tension, and admits the explicit bubble-tree decomposition $(d_\infty = e_3,\,
\omega_1 = \omega_{\mathrm{id}})$. -/
theorem exists_bubble_tree_conformalBoost :
    (∀ n : ℕ, ContDiffOn ℝ ∞ (conformalBoost (n : ℝ)) ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
    (∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖conformalBoost (n : ℝ) z‖ = 1) ∧
    (∀ n : ℕ, sphereDirichletEnergy (conformalBoost (n : ℝ)) ≤ 4 * Real.pi) ∧
    Tendsto (fun n : ℕ ↦ sphereL2NormSq (sphereTension (conformalBoost (n : ℝ)))) atTop (𝓝 0) ∧
    ∃ (φ : ℕ → ℕ) (dInf : Vec3 → Vec3) (K : ℕ) (bubbles : Fin K → Vec3 → Vec3),
      StrictMono φ ∧
      IsSmoothSphereHarmonic dInf ∧
      (∀ j, IsSmoothSphereHarmonic (bubbles j) ∧ 0 < sphereDirichletEnergy (bubbles j)) ∧
      TendstoWeakSphereH1 (fun k ↦ conformalBoost ((φ k : ℕ) : ℝ)) dInf atTop ∧
      Tendsto (fun k ↦ sphereL2NormSq (fun x ↦ conformalBoost ((φ k : ℕ) : ℝ) x - dInf x))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ sphereDirichletEnergy (conformalBoost ((φ k : ℕ) : ℝ))) atTop
        (𝓝 (sphereDirichletEnergy dInf + ∑ j, sphereDirichletEnergy (bubbles j))) ∧
      Tendsto (fun k ↦ sphereJacobianIntegral (conformalBoost ((φ k : ℕ) : ℝ))) atTop
        (𝓝 (sphereJacobianIntegral dInf + ∑ j, sphereJacobianIntegral (bubbles j))) := by
  have hten : ∀ n : ℕ, sphereL2NormSq (sphereTension (conformalBoost (n : ℝ))) = 0 := fun n ↦ by
    rw [sphereL2NormSq_apply]
    exact integral_eq_zero_of_ae (.of_forall fun z ↦ by
      dsimp only; rw [sphereTension_conformalBoost (n : ℝ) z.2]; simp)
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨fun n ↦ contDiffOn_conformalBoost (n : ℝ),
    fun n _ hz ↦ norm_conformalBoost_eq_one (n : ℝ) hz,
    fun n ↦ (sphereDirichletEnergy_conformalBoost (n : ℝ)).le,
    by simp_rw [hten]; exact tendsto_const_nhds,
    id, (fun _ ↦ northPole), 1, (fun _ ↦ sphereIdMap), strictMono_id,
    isSmoothSphereHarmonic_const_northPole,
    fun _ ↦ ⟨isSmoothSphereHarmonic_sphereIdMap, by
      rw [sphereDirichletEnergy_sphereIdMap]; positivity⟩,
    ?_, tendsto_L2_conformalBoost_northPole.comp ht, ?_, ?_⟩
  · have hw := (tendstoWeakSphereH1_def conformalBoost (fun _ ↦ northPole) atTop).mp
      tendstoWeakSphereH1_conformalBoost_northPole
    exact (tendstoWeakSphereH1_def _ _ _).mpr
      ⟨fun Ψ hΨ ↦ (hw.1 Ψ hΨ).comp ht, fun i Ψ hΨ ↦ (hw.2 i Ψ hΨ).comp ht⟩
  · simp_rw [id_eq, sphereDirichletEnergy_conformalBoost, sphereDirichletEnergy_const_northPole,
      sphereDirichletEnergy_sphereIdMap]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, zero_add]
    exact tendsto_const_nhds
  · simp_rw [id_eq, sphereJacobianIntegral_conformalBoost, sphereJacobianIntegral_const_northPole,
      sphereJacobianIntegral_sphereIdMap]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, zero_add]
    exact tendsto_const_nhds

/-- Sharpness of the vanishing-tension hypothesis $\|\tau_{\mathbb{S}^2}(d_n)\|_{L^2} \to 0$
in `qingParker_sphere_bubble_tree` (under standard Lean axioms): the constant sequence of smooth
unit-sphere maps $d_n(y) = (\sin y_3, 0, \cos y_3)$ has uniformly bounded Dirichlet energy yet
admits no subsequence converging in $L^2(\mathbb{S}^2)$ to a smooth harmonic map. -/
theorem not_bubble_tree_without_tension_tendsto :
    ∃ (dSeq : ℕ → Vec3 → Vec3) (M : ℝ),
      (∀ n : ℕ, ContDiffOn ℝ ∞ (dSeq n) ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
      (∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖dSeq n z‖ = 1) ∧
      (∀ n : ℕ, sphereDirichletEnergy (dSeq n) ≤ M) ∧
      ¬ ∃ (φ : ℕ → ℕ) (dInf : Vec3 → Vec3),
          StrictMono φ ∧ IsSmoothSphereHarmonic dInf ∧
          Tendsto (fun k ↦ sphereL2NormSq (fun x ↦ dSeq (φ k) x - dInf x)) atTop (𝓝 0) := by
  let d₀ : Vec3 → Vec3 := fun y ↦ WithLp.toLp 2 ![Real.sin (y 2), 0, Real.cos (y 2)]
  have hcd : ContDiffOn ℝ ∞ d₀ ({(0 : Vec3)}ᶜ : Set Vec3) := by
    have heq : d₀ = fun y : Vec3 ↦
        Real.sin (y 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          Real.cos (y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext y; ext i; fin_cases i <;> simp [d₀]
    rw [heq]
    have hproj : ContDiff ℝ ∞ (fun y : Vec3 ↦ y 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    exact ((Real.contDiff_sin.comp hproj).smul contDiff_const).add
      ((Real.contDiff_cos.comp hproj).smul contDiff_const) |>.contDiffOn
  have hnorm : ∀ z : Vec3, ‖d₀ z‖ = 1 := fun z ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [d₀, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hten_ne : sphereTension d₀ northPole ≠ 0 := by
    have hcp_comp : ∀ (g g' : ℝ → ℝ), (∀ t : ℝ, HasDerivAt g (g' t) t) → ∀ (i : Fin 3) (x : Vec3),
        coordPartialDeriv i (fun y : Vec3 ↦ g (y 2)) x = if i = 2 then g' (x 2) else 0 := by
      intro g g' hg i x
      have hfd := (hg (x 2)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      rw [coordPartialDeriv_apply,
        show (fun y : Vec3 ↦ g (y 2)) = g ∘ EuclideanSpace.proj (𝕜 := ℝ) 2 from rfl, hfd.fderiv]
      fin_cases i <;> simp
    have hgrad_np : ∀ (g g' : ℝ → ℝ), (∀ t : ℝ, HasDerivAt g (g' t) t) → ∀ i : Fin 3,
        sphereGrad (fun y : Vec3 ↦ g (y 2)) northPole i = 0 := fun g g' hg i ↦ by
      rw [sphereGrad_apply]
      simp only [hcp_comp g g' hg, Fin.sum_univ_three, northPole_apply]
      fin_cases i <;> simp
    have hlap_np : ∀ (g g' : ℝ → ℝ), (∀ t : ℝ, HasDerivAt g (g' t) t) →
        sphereLaplacian (fun y : Vec3 ↦ g (y 2)) northPole = -2 * g' 1 := fun g g' hg ↦ by
      have h0 : coordPartialDeriv 0 (fun y : Vec3 ↦ g (y 2)) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [hcp_comp g g' hg]
      have h1 : coordPartialDeriv 1 (fun y : Vec3 ↦ g (y 2)) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [hcp_comp g g' hg]
      rw [sphereLaplacian_apply]
      simp [Fin.sum_univ_three, h0, h1, hcp_comp g g' hg]
    have hnorm_sq : sphereVecGradNormSq d₀ northPole = 0 := by
      rw [sphereVecGradNormSq_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hv : sphereVecGrad i d₀ northPole = 0 := by
        ext α
        fin_cases α
        · rw [sphereVecGrad_apply]
          change (sphereGrad (fun y : Vec3 ↦ Real.sin (y 2)) northPole) i = 0
          exact hgrad_np Real.sin Real.cos Real.hasDerivAt_sin i
        · simp [sphereVecGrad_apply, d₀]
        · rw [sphereVecGrad_apply]
          change (sphereGrad (fun y : Vec3 ↦ Real.cos (y 2)) northPole) i = 0
          exact hgrad_np Real.cos (fun t ↦ -Real.sin t) Real.hasDerivAt_cos i
      simp [hv]
    intro h0
    have hc0 := congrArg (fun v : Vec3 ↦ v 0) h0
    have hc2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [sphereTension_apply, hnorm_sq, zero_smul, add_zero, sphereVecLaplacian_apply,
      show (fun y : Vec3 ↦ d₀ y 0) = fun y ↦ Real.sin (y 2) from rfl,
      hlap_np Real.sin Real.cos Real.hasDerivAt_sin] at hc0
    rw [sphereTension_apply, hnorm_sq, zero_smul, add_zero, sphereVecLaplacian_apply,
      show (fun y : Vec3 ↦ d₀ y 2) = fun y ↦ Real.cos (y 2) from rfl,
      hlap_np Real.cos (fun t ↦ -Real.sin t) Real.hasDerivAt_cos] at hc2
    simp only [PiLp.zero_apply] at hc0 hc2
    have hsc := Real.sin_sq_add_cos_sq 1
    nlinarith
  refine ⟨fun _ ↦ d₀, sphereDirichletEnergy d₀, fun _ ↦ hcd, fun _ z _ ↦ hnorm z,
    fun _ ↦ le_rfl, ?_⟩
  rintro ⟨φ, dInf, -, hdInf, hL2⟩
  have hL2_0 : sphereL2NormSq (fun x ↦ d₀ x - dInf x) = 0 :=
    (tendsto_nhds_unique hL2 tendsto_const_nhds).symm
  have hdInf' := (isSmoothSphereHarmonic_def _).mp hdInf
  have heq_sph : ∀ z ∈ Metric.sphere (0 : Vec3) 1, d₀ z = dInf z := fun z hz ↦
    sub_eq_zero.mp (eq_zero_on_sphere_of_L2_eq_zero
      (hcd.continuousOn.sub hdInf'.1.continuousOn) hL2_0 hz)
  have hten_eq := sphereTension_eq_of_eq_on_sphere (hcd.of_le (by norm_num))
    (hdInf'.1.of_le (by norm_num)) heq_sph northPole_mem_sphere
  exact hten_ne (hten_eq.trans (hdInf'.2.2 northPole northPole_mem_sphere))

/-- Sharpness of the unit-sphere target constraint $\|d_n(z)\| = 1$ in
`qingParker_sphere_bubble_tree` (under standard Lean axioms): the zero sequence $d_n \equiv 0$
satisfies smoothness, bounded energy, and zero tension, yet admits no $L^2(\mathbb{S}^2)$
harmonic sphere-map limit. -/
theorem not_bubble_tree_without_unit_norm :
    ∃ (dSeq : ℕ → Vec3 → Vec3) (M : ℝ),
      (∀ n : ℕ, ContDiffOn ℝ ∞ (dSeq n) ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
      (∀ n : ℕ, sphereDirichletEnergy (dSeq n) ≤ M) ∧
      Tendsto (fun n ↦ sphereL2NormSq (sphereTension (dSeq n))) atTop (𝓝 0) ∧
      ¬ ∃ (φ : ℕ → ℕ) (dInf : Vec3 → Vec3),
          StrictMono φ ∧ IsSmoothSphereHarmonic dInf ∧
          Tendsto (fun k ↦ sphereL2NormSq (fun x ↦ dSeq (φ k) x - dInf x)) atTop (𝓝 0) := by
  have hten : sphereL2NormSq (sphereTension (fun _ : Vec3 ↦ (0 : Vec3))) = 0 := by
    rw [sphereL2NormSq_apply]
    exact integral_eq_zero_of_ae (.of_forall fun z ↦ by
      have hcp0 : ∀ i : Fin 3, coordPartialDeriv i (fun _ : Vec3 ↦ (0 : ℝ)) = 0 := fun i ↦
        funext fun x ↦ coordPartialDeriv_const i 0 x
      have hlap : sphereLaplacian (fun _ : Vec3 ↦ (0 : ℝ)) z.1 = 0 := by
        rw [sphereLaplacian_apply]; simp [hcp0, show (0 : Vec3 → ℝ) = fun _ ↦ 0 from rfl,
          coordPartialDeriv_const]
      have hgrad : ∀ i : Fin 3, sphereVecGrad i (fun _ : Vec3 ↦ (0 : Vec3)) z.1 = 0 := fun i ↦ by
        ext α; simp [sphereVecGrad_apply, sphereGrad_const]
      have htenz : sphereTension (fun _ : Vec3 ↦ (0 : Vec3)) z.1 = 0 := by
        ext α; simp [sphereTension_apply, sphereVecLaplacian_apply, sphereVecGradNormSq_apply,
          hlap, hgrad]
      dsimp only; rw [htenz]; simp)
  have hE0 : sphereDirichletEnergy (fun _ : Vec3 ↦ (0 : Vec3)) = 0 := by
    rw [sphereDirichletEnergy_def]
    have hae : ∀ i : Fin 3, (fun z : Metric.sphere (0 : Vec3) 1 ↦
        weakSphereGrad (fun _ : Vec3 ↦ (0 : Vec3)) i z.1) =ᵐ[sphereMeasure2] fun _ ↦ 0 := fun i ↦
      (weakSphereGrad_ae_eq_sphereVecGrad isOpen_univ (Set.subset_univ _)
        contDiffOn_const i).mono fun z hz ↦ by
          rw [hz]; ext α; simp [sphereVecGrad_apply, sphereGrad_const]
    have hint : (∫ z : Metric.sphere (0 : Vec3) 1,
        ∑ i : Fin 3, ‖weakSphereGrad (fun _ : Vec3 ↦ (0 : Vec3)) i z.1‖ ^ 2 ∂sphereMeasure2) =
        0 := integral_eq_zero_of_ae ((ae_all_iff.mpr hae).mono fun z hz ↦ by simp [hz])
    rw [hint, mul_zero]
  refine ⟨fun _ _ ↦ 0, 0, fun _ ↦ contDiffOn_const, fun _ ↦ hE0.le,
    by simp_rw [hten]; exact tendsto_const_nhds, ?_⟩
  rintro ⟨φ, dInf, -, hdInf, hL2⟩
  have hdInf' := (isSmoothSphereHarmonic_def _).mp hdInf
  have hnorm4pi : sphereL2NormSq (fun x ↦ (0 : Vec3) - dInf x) = 4 * Real.pi := by
    rw [sphereL2NormSq_apply]
    have h1 : (∫ z : Metric.sphere (0 : Vec3) 1, ‖(0 : Vec3) - dInf z.1‖ ^ 2 ∂sphereMeasure2) =
        ∫ _ : Metric.sphere (0 : Vec3) 1, (1 : ℝ) ∂sphereMeasure2 :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only; rw [zero_sub, norm_neg, hdInf'.2.1 z.1 z.2, one_pow])
    rw [h1, integral_sphereMeasure2_const, mul_one]
  have h4pi0 : 4 * Real.pi = 0 := tendsto_nhds_unique (hnorm4pi ▸ tendsto_const_nhds) hL2
  linarith [Real.pi_pos]

/-- Under standard Lean axioms, every global weak Ericksen–Leslie solution $(u, d, P, \mathcal{S})$
on $\mathbb{S}^2$ admits a strictly increasing regular-time sequence $s_n \to +\infty$ avoiding
$\mathcal{S}$ along which $\|u(s_n)\|_{H^1(\mathbb{S}^2)}^2 \to 0$ and
$\|\tau_{\mathbb{S}^2}(d(s_n))\|_{L^2(\mathbb{S}^2)}^2 \to 0$. -/
theorem exists_regular_seq_tendsto_hk_tension_zero {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) :
    ∃ sSeq : ℕ → ℝ,
      StrictMono sSeq ∧
      (∀ n, sSeq n ∈ Set.Ioi 0 \ (S : Set ℝ)) ∧
      Tendsto sSeq atTop atTop ∧
      Tendsto (fun n ↦ sphereHkNormSq 1 (u (sSeq n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sphereL2NormSq (sphereTension (d (sSeq n)))) atTop (𝓝 0) := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  let f : ℝ → ℝ := fun t ↦ sphereHkNormSq 1 (u t) + sphereL2NormSq (sphereTension (d t))
  have hf_int : IntegrableOn f (Set.Ioi 0 \ (S : Set ℝ)) volume := hsol'.2.2.2.1.1
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦
    add_nonneg (sphereHkNormSq_nonneg 1 (u t)) (sphereL2NormSq_nonneg _)
  let T₀ : ℝ := (insert (0 : ℝ) S).max' (Finset.insert_nonempty 0 S) + 1
  have hT₀_pos : 0 < T₀ := by
    have h0 : (0 : ℝ) ≤ (insert (0 : ℝ) S).max' (Finset.insert_nonempty 0 S) :=
      Finset.le_max' _ 0 (Finset.mem_insert_self 0 S)
    linarith
  have hIci_sub : Set.Ici T₀ ⊆ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := fun t ht ↦ by
    refine ⟨lt_of_lt_of_le hT₀_pos ht, fun hS ↦ ?_⟩
    have hle : t ≤ (insert (0 : ℝ) S).max' (Finset.insert_nonempty 0 S) :=
      Finset.le_max' _ t (Finset.mem_insert_of_mem hS)
    linarith [Set.mem_Ici.mp ht]
  let a : ℕ → ℝ := fun n ↦ T₀ + 2 * (n : ℝ)
  let b : ℕ → ℝ := fun n ↦ T₀ + 2 * (n : ℝ) + 1
  have hab_sub : ∀ n : ℕ, Set.Icc (a n) (b n) ⊆ Set.Ici T₀ := fun n t ht ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hta : a n ≤ t := ht.1
    dsimp only [a] at hta
    change T₀ ≤ t
    linarith
  have hf_Ici : IntegrableOn f (Set.Ici T₀) volume := hf_int.mono_set hIci_sub
  have hf_Icc : ∀ n : ℕ, IntegrableOn f (Set.Icc (a n) (b n)) volume := fun n ↦
    hf_Ici.mono_set (hab_sub n)
  let g : ℕ → ℝ → ℝ := fun n ↦ (Set.Icc (a n) (b n)).indicator f
  have hg_int : ∀ n : ℕ, Integrable (g n) volume := fun n ↦
    (integrable_indicator_iff measurableSet_Icc).mpr (hf_Icc n)
  have hdom_int : Integrable ((Set.Ici T₀).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr hf_Ici
  have hg_pt : ∀ t : ℝ, Tendsto (fun n ↦ g n t) atTop (𝓝 0) := fun t ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((t - T₀) / 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop N] with n hn
    have hna : t < a n := by
      have hn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp only [a]; linarith
    exact (Set.indicator_of_notMem (fun (ht : t ∈ Set.Icc (a n) (b n)) ↦
      not_lt_of_ge ht.1 hna) f).symm
  have hI_lim : Tendsto (fun n ↦ ∫ t in Set.Icc (a n) (b n), f t) atTop (𝓝 0) := by
    have hconv := tendsto_integral_of_dominated_convergence ((Set.Ici T₀).indicator f)
      (fun n ↦ (hg_int n).aestronglyMeasurable) hdom_int
      (fun n ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        by_cases ht : t ∈ Set.Icc (a n) (b n)
        · simp only [g, Set.indicator_of_mem ht, Set.indicator_of_mem (hab_sub n ht)]
          exact le_of_eq (abs_of_nonneg (hf_nn t))
        · simp only [g, Set.indicator_of_notMem ht, abs_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ hf_nn _) t)
      (.of_forall hg_pt)
    simp only [integral_zero] at hconv
    exact hconv.congr fun n ↦ integral_indicator measurableSet_Icc
  have hex_slice : ∀ n : ℕ, ∃ s ∈ Set.Icc (a n) (b n),
      f s ≤ ∫ t in Set.Icc (a n) (b n), f t := fun n ↦ by
    set J : ℝ := ∫ t in Set.Icc (a n) (b n), f t
    by_contra hno
    push Not at hno
    have hsub_int : IntegrableOn (fun t ↦ f t - J) (Set.Icc (a n) (b n)) volume :=
      (hf_Icc n).sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hvol_eq : volume (Set.Icc (a n) (b n)) = 1 := by
      rw [Real.volume_Icc]
      have hba : b n - a n = 1 := by dsimp only [a, b]; ring
      rw [hba, ENNReal.ofReal_one]
    have hpos_int : 0 < ∫ t in Set.Icc (a n) (b n), (f t - J) := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ sub_nonneg.mpr (hno t ht).le)
        hsub_int).mpr ?_
      have hsup : Function.support (fun t ↦ f t - J) ∩ Set.Icc (a n) (b n) =
          Set.Icc (a n) (b n) := by
        ext t; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        intro ht; exact sub_ne_zero.mpr (hno t ht).ne'
      rw [hsup, hvol_eq]
      exact zero_lt_one
    have hcalc : (∫ t in Set.Icc (a n) (b n), (f t - J)) = 0 := by
      rw [integral_sub (hf_Icc n) (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real, hvol_eq, ENNReal.toReal_one, one_mul]
      ring
    linarith
  choose sSeq hsSeq_mem hsSeq_le using hex_slice
  have hf_lim : Tendsto (fun n ↦ f (sSeq n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ hf_nn (sSeq n)) hsSeq_le hI_lim
  have hs_mono : StrictMono sSeq := fun m n hmn ↦ by
    have hm_le : sSeq m ≤ b m := (hsSeq_mem m).2
    have hn_ge : a n ≤ sSeq n := (hsSeq_mem n).1
    have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    have hba : b m < a n := by dsimp only [a, b]; linarith
    linarith
  have hs_top : Tendsto sSeq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show T₀ + 2 * (n : ℝ) ≤ sSeq n from (hsSeq_mem n).1)
      (tendsto_atTop_add_const_left atTop T₀ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  refine ⟨sSeq, hs_mono, fun n ↦ hIci_sub (hab_sub n (hsSeq_mem n)), hs_top, ?_, ?_⟩
  · exact squeeze_zero (fun n ↦ sphereHkNormSq_nonneg 1 (u (sSeq n)))
      (fun n ↦ le_add_of_nonneg_right (sphereL2NormSq_nonneg _)) hf_lim
  · exact squeeze_zero (fun n ↦ sphereL2NormSq_nonneg _)
      (fun n ↦ le_add_of_nonneg_left (sphereHkNormSq_nonneg 1 (u (sSeq n)))) hf_lim

/-! ### Brezis–Nirenberg $H^1(\mathbb{S}^2; \mathbb{S}^2)$ degree quantization (proved) -/

/-- **Brezis–Nirenberg $H^1(\mathbb{S}^2; \mathbb{S}^2)$ degree quantization**
(Schoen & Uhlenbeck, *J. Differential Geom.* 18 (1983), §4, p. 267; Brezis & Nirenberg,
*Selecta Math. (N.S.)* 1(2) (1995), Theorem I.1, pp. 200–208): every Sobolev sphere map
$d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$ has pullback Jacobian integral
$\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$ for a unique integer $q \in \mathbb{Z}$.
-/
theorem brezisNirenberg_sphereH1_degree {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    ∃! q : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ) :=
  brezisNirenberg_sphereH1_degree_proof hd

/-! ### Canonical external analytic pillars (`megatheorem`) -/

/-- **Topping's tension-field Łojasiewicz–Wirtinger rigidity on $\mathbb{S}^2$**
(Topping, *J. Differential Geom.* 45(3) (1997), Lemma 1, pp. 596–599; Hélein,
*C. R. Acad. Sci. Paris Sér. I Math.* 312 (1991), pp. 591–596):
there exist universal constants $\varepsilon_0 > 0$ and $C > 0$ such that for every
$d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$ admitting a weak spherical tension $\tau \in
L^2(\mathbb{S}^2)$, $E_\partial(d) < \varepsilon_0 \implies E_\partial(d) \le C \|\tau\|_{L^2}^2$
and $E_{\bar{\partial}}(d) < \varepsilon_0 \implies E_{\bar{\partial}}(d) \le C \|\tau\|_{L^2}^2$.
-/
megatheorem topping_wirtinger_tension_rigidity :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ d τ : Vec3 → Vec3, HasWeakSphereTension d τ →
        (sphereHolEnergy d < ε₀ → sphereHolEnergy d ≤ C * sphereL2NormSq τ) ∧
        (sphereAntiHolEnergy d < ε₀ → sphereAntiHolEnergy d ≤ C * sphereL2NormSq τ)

/-- **Approximate harmonic-map bubble-tree compactness on $\mathbb{S}^2$**
(J. Qing, *Comm. Anal. Geom.* **3** (1995), no. 2, Theorem 1.1, pp. 297–315;
W. Y. Ding & G. Tian, *Comm. Anal. Geom.* **3** (1995), no. 4, Theorem 1.1, pp. 543–554;
T. H. Parker, *J. Differential Geom.* **44** (1996), no. 3, Theorem 2.2 & §3, pp. 595–633;
F.-H. Lin & T. Rivière, *Duke Math. J.* **111** (2002), no. 1, 177–193):
every sequence $\{d_n\}_{n \in \mathbb{N}}$ of smooth maps $\mathbb{S}^2 \to \mathbb{S}^2$ with
uniformly bounded Dirichlet energy $E(d_n) \le M$ and vanishing tension
$\|\tau_{\mathbb{S}^2}(d_n)\|_{L^2(\mathbb{S}^2)}^2 \to 0$ admits a strictly increasing
subsequence $d_{\varphi(k)}$, a smooth harmonic body map $d_\infty : \mathbb{S}^2 \to \mathbb{S}^2$,
and finitely many nontrivial smooth harmonic bubbles $\{\omega_j\}_{j=1}^K$ with weak $H^1$,
strong $L^2$, no-neck Dirichlet energy, and pullback Jacobian identities.
-/
megatheorem qingParker_sphere_bubble_tree {dSeq : ℕ → Vec3 → Vec3} {M : ℝ}
    (hd_cd : ∀ n : ℕ, ContDiffOn ℝ ∞ (dSeq n) ({(0 : Vec3)}ᶜ : Set Vec3))
    (hd_sph : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖dSeq n z‖ = 1)
    (hd_E : ∀ n : ℕ, sphereDirichletEnergy (dSeq n) ≤ M)
    (hd_ten : Tendsto (fun n ↦ sphereL2NormSq (sphereTension (dSeq n))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (dInf : Vec3 → Vec3) (K : ℕ) (bubbles : Fin K → Vec3 → Vec3),
      StrictMono φ ∧
      IsSmoothSphereHarmonic dInf ∧
      (∀ j, IsSmoothSphereHarmonic (bubbles j) ∧ 0 < sphereDirichletEnergy (bubbles j)) ∧
      TendstoWeakSphereH1 (fun k ↦ dSeq (φ k)) dInf atTop ∧
      Tendsto (fun k ↦ sphereL2NormSq (fun x ↦ dSeq (φ k) x - dInf x)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ sphereDirichletEnergy (dSeq (φ k))) atTop
        (𝓝 (sphereDirichletEnergy dInf + ∑ j, sphereDirichletEnergy (bubbles j))) ∧
      Tendsto (fun k ↦ sphereJacobianIntegral (dSeq (φ k))) atTop
        (𝓝 (sphereJacobianIntegral dInf + ∑ j, sphereJacobianIntegral (bubbles j)))

/-- **Uniqueness of global weak Ericksen–Leslie solutions on $\mathbb{S}^2$**
(Li, Titi & Xin, *Math. Models Methods Appl. Sci.* 26(4) (2016), Theorem 1.1, pp. 803–822;
Wang & Wang, *Calc. Var. Partial Differential Equations* 51(3–4) (2014), Theorem 1.1, pp. 915–962;
Huang, Lin & Wang, *Comm. Math. Phys.* 331(2) (2014), Theorem 1.2):
any two global weak Ericksen–Leslie solutions on $\mathbb{S}^2$ for the same parameters $(p,
\alpha_0)$ and initial data $(u_0, d_0)$ have identical singular sets $\mathcal{S}_1 =
\mathcal{S}_2$ and coincide $dv_0$-almost everywhere on $\mathbb{S}^2$ at every time $t \ge 0$.
-/
megatheorem liTitiXin_global_weak_uniqueness {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u₁ d₁ u₂ d₂ : ℝ → Vec3 → Vec3} {P₁ P₂ : ℝ → Vec3 → ℝ}
    {S₁ S₂ : Finset ℝ}
    (hsol₁ : IsGlobalWeakELSolution p α₀ u₀ d₀ u₁ d₁ P₁ S₁)
    (hsol₂ : IsGlobalWeakELSolution p α₀ u₀ d₀ u₂ d₂ P₂ S₂) :
    S₁ = S₂ ∧ ∀ t ≥ 0,
      (fun z : Metric.sphere (0 : Vec3) 1 ↦ u₁ t z.1) =ᵐ[sphereMeasure2] (fun z ↦ u₂ t z.1) ∧
      (fun z : Metric.sphere (0 : Vec3) 1 ↦ d₁ t z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ t z.1)

/-- **Parabolic $\varepsilon$-regularity and higher-order tail smoothing on $\mathbb{S}^2$**
(Huang, Lin & Wang, *Comm. Math. Phys.* 331(2) (2014), Lemma 4.1 & Theorem 1.1, pp. 805–850):
every thermodynamically compatible, $\alpha_0$-coercive Leslie parameter tuple $p \in \mathbb{R}^8$
admits a regularity threshold $\varepsilon_{\mathrm{reg}} > 0$ such that uniform small local energy
on $[T_\star, \infty)$ at scale $r_0 > 0$ with threshold $\varepsilon_{\mathrm{reg}}$ forces all
singular times strictly below $T_\star + 1$ and yields uniform intrinsic Killing
$C^k(\mathbb{S}^2) \times C^{k+1}(\mathbb{S}^2)$ bounds on $[T_\star + 1, \infty)$ for every
$k \in \mathbb{N}$.
-/
megatheorem huangLinWang_parabolic_eps_smoothing {p : Fin 8 → ℝ} {α₀ : ℝ}
    (hp : IsThermodynamicallyCompatible p) (hcoerc : HasCoerciveLeslieDissipation p α₀) :
    ∃ εReg > 0,
      ∀ (u₀ d₀ : Vec3 → Vec3) (u d : ℝ → Vec3 → Vec3) (P : ℝ → Vec3 → ℝ) (S : Finset ℝ),
        IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S →
        ∀ (Tstar r₀ : ℝ), HasUniformSmallLocalEnergy u d Tstar r₀ εReg →
          (∀ T ∈ S, T < Tstar + 1) ∧
          ∀ k : ℕ, ∃ M ≥ 0, ∀ t ≥ Tstar + 1,
            sphereCkNorm k (u t) + sphereCkNorm (k + 1) (d t) ≤ M

/-! ### Degree-quantization and Wood–Eells–Lemaire consequences (standard Lean axioms) -/

/-- Every $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$ satisfies
$\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi\,\mathrm{deg}_{H^1}(d)$. -/
theorem sphereJacobianIntegral_eq_four_pi_mul_degree {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    sphereJacobianIntegral d = 4 * Real.pi * (sphereH1Degree d : ℝ) := by
  obtain ⟨q, hq, -⟩ := brezisNirenberg_sphereH1_degree hd
  rwa [sphereH1Degree_eq_of_sphereJacobianIntegral_eq hq]

/-- For every $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$, $\mathrm{deg}_{H^1}(d) = q$ iff
$\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$. -/
theorem sphereH1Degree_eq_iff {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) (q : ℤ) :
    sphereH1Degree d = q ↔ sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ) :=
  ⟨fun h ↦ h ▸ sphereJacobianIntegral_eq_four_pi_mul_degree hd,
    sphereH1Degree_eq_of_sphereJacobianIntegral_eq⟩

/-- Bogomol'nyi holomorphic degree formula
$E(d) = 2 E_\partial(d) - 4\pi\,\mathrm{deg}_{H^1}(d)$ for $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$.
-/
theorem sphereDirichletEnergy_eq_two_mul_hol_sub_degree {d : Vec3 → Vec3}
    (hd : MemSphereMapH1 d) :
    sphereDirichletEnergy d = 2 * sphereHolEnergy d - 4 * Real.pi * (sphereH1Degree d : ℝ) := by
  linarith [sphereDirichletEnergy_eq_hol_add_antiHol hd,
    sphereJacobianIntegral_eq_hol_sub_antiHol hd,
    sphereJacobianIntegral_eq_four_pi_mul_degree hd]

/-- Bogomol'nyi anti-holomorphic degree formula
$E(d) = 2 E_{\bar{\partial}}(d) + 4\pi\,\mathrm{deg}_{H^1}(d)$ for
$d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
theorem sphereDirichletEnergy_eq_two_mul_antiHol_add_degree {d : Vec3 → Vec3}
    (hd : MemSphereMapH1 d) :
    sphereDirichletEnergy d =
      2 * sphereAntiHolEnergy d + 4 * Real.pi * (sphereH1Degree d : ℝ) := by
  linarith [sphereDirichletEnergy_eq_hol_add_antiHol hd,
    sphereJacobianIntegral_eq_hol_sub_antiHol hd,
    sphereJacobianIntegral_eq_four_pi_mul_degree hd]

/-- Bogomol'nyi topological energy lower bound $4\pi |\mathrm{deg}_{H^1}(d)| \le E(d)$ for
$d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
theorem four_pi_mul_abs_degree_le_dirichletEnergy {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    4 * Real.pi * |(sphereH1Degree d : ℝ)| ≤ sphereDirichletEnergy d := by
  have hle := abs_sphereJacobianIntegral_le_dirichlet hd
  rwa [sphereJacobianIntegral_eq_four_pi_mul_degree hd, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)] at hle

/-- **Wood–Eells–Lemaire harmonic energy quantization on $\mathbb{S}^2$**: combining harmonic
chirality (`isSmoothSphereHarmonic_chirality`) with Brezis–Nirenberg degree quantization
(`brezisNirenberg_sphereH1_degree`), every smooth harmonic map $d : \mathbb{S}^2 \to \mathbb{S}^2$
admits an integer $q \in \mathbb{Z}$ with $\mathcal{J}_{\mathbb{S}^2}(d) = 4\pi q$,
$E(d) = 4\pi |q|$, $q \ge 0 \implies E_{\bar{\partial}}(d) = 0$, and
$q \le 0 \implies E_\partial(d) = 0$. -/
theorem woodEellsLemaire_harmonic_quantization {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d) :
    ∃ q : ℤ, sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ) ∧
      sphereDirichletEnergy d = 4 * Real.pi * |(q : ℝ)| ∧
      (0 ≤ q → sphereAntiHolEnergy d = 0) ∧
      (q ≤ 0 → sphereHolEnergy d = 0) := by
  have hd_map := hd.memSphereMapH1
  let q : ℤ := sphereH1Degree d
  have hJ : sphereJacobianIntegral d = 4 * Real.pi * (q : ℝ) :=
    sphereJacobianIntegral_eq_four_pi_mul_degree hd_map
  have hsum := sphereDirichletEnergy_eq_hol_add_antiHol hd_map
  have hdiff := sphereJacobianIntegral_eq_hol_sub_antiHol hd_map
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  rcases isSmoothSphereHarmonic_chirality hd with hahol | hhol
  · have hq_real_nn : (0 : ℝ) ≤ (q : ℝ) := by nlinarith [sphereHolEnergy_nonneg d]
    have hq_nn : 0 ≤ q := by exact_mod_cast hq_real_nn
    refine ⟨q, hJ, ?_, fun _ ↦ hahol, fun hq_le ↦ ?_⟩
    · rw [abs_of_nonneg hq_real_nn]; linarith
    · have hq0 : q = 0 := le_antisymm hq_le hq_nn
      have hqr0 : (q : ℝ) = 0 := by exact_mod_cast hq0
      rw [hqr0, mul_zero] at hJ; linarith
  · have hq_real_np : (q : ℝ) ≤ 0 := by nlinarith [sphereAntiHolEnergy_nonneg d]
    have hq_np : q ≤ 0 := by exact_mod_cast hq_real_np
    refine ⟨q, hJ, ?_, fun hq_ge ↦ ?_, fun _ ↦ hhol⟩
    · rw [abs_of_nonpos hq_real_np]; linarith
    · have hq0 : q = 0 := le_antisymm hq_np hq_ge
      have hqr0 : (q : ℝ) = 0 := by exact_mod_cast hq0
      rw [hqr0, mul_zero] at hJ; linarith

/-- Every smooth spherical harmonic map $d$ with $E(d) \ne 0$ satisfies $E(d) = 4\pi m$ for a
positive integer $m \ge 1$. -/
theorem exists_pos_nat_dirichletEnergy_eq_four_pi_mul {d : Vec3 → Vec3}
    (hd : IsSmoothSphereHarmonic d) (hE : sphereDirichletEnergy d ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ sphereDirichletEnergy d = 4 * Real.pi * (m : ℝ) := by
  obtain ⟨q, -, hEd, -, -⟩ := woodEellsLemaire_harmonic_quantization hd
  let m : ℕ := q.natAbs
  have hcast : |(q : ℝ)| = (m : ℝ) := by simp [m]
  rw [hcast] at hEd
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun hm0 ↦ hE ?_
    rw [hEd, hm0]; simp
  exact ⟨m, hm_pos, hEd⟩

/-- Every nontrivial smooth spherical harmonic map $d$ ($E(d) \ne 0$) satisfies the sharp $4\pi$
Dirichlet energy gap $4\pi \le E(d)$. -/
theorem four_pi_le_dirichletEnergy_of_ne_zero {d : Vec3 → Vec3}
    (hd : IsSmoothSphereHarmonic d) (hE : sphereDirichletEnergy d ≠ 0) :
    4 * Real.pi ≤ sphereDirichletEnergy d := by
  obtain ⟨m, hm_pos, hEd⟩ := exists_pos_nat_dirichletEnergy_eq_four_pi_mul hd hE
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  nlinarith [Real.pi_pos]

/-- Every smooth spherical harmonic map $d$ with $E(d) < 4\pi$ has $E(d) = 0$. -/
theorem dirichletEnergy_eq_zero_of_lt_four_pi {d : Vec3 → Vec3}
    (hd : IsSmoothSphereHarmonic d) (hlt : sphereDirichletEnergy d < 4 * Real.pi) :
    sphereDirichletEnergy d = 0 := by
  by_contra hne
  linarith [four_pi_le_dirichletEnergy_of_ne_zero hd hne]

/-! ### Megatheorem corollaries (`@[megatheorem_corollary]`) -/

/-- Unified minimum-Wirtinger tension bound: there exist universal constants $\varepsilon_0 > 0$
and $C > 0$ such that $\min\{E_\partial(d), E_{\bar{\partial}}(d)\} < \varepsilon_0$ implies
$\min\{E_\partial(d), E_{\bar{\partial}}(d)\} \le C \|\tau\|_{L^2}^2$ for every weak spherical
tension pair $(d, \tau)$. -/
@[megatheorem_corollary]
theorem exists_min_wirtinger_le_tension :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ d τ : Vec3 → Vec3, HasWeakSphereTension d τ →
        min (sphereHolEnergy d) (sphereAntiHolEnergy d) < ε₀ →
        min (sphereHolEnergy d) (sphereAntiHolEnergy d) ≤ C * sphereL2NormSq τ := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ := topping_wirtinger_tension_rigidity
  refine ⟨ε₀, hε₀, C, hC, fun d τ hτ hlt ↦ ?_⟩
  rcases le_total (sphereHolEnergy d) (sphereAntiHolEnergy d) with hle | hle
  · rw [min_eq_left hle] at hlt ⊢; exact (h d τ hτ).1 hlt
  · rw [min_eq_right hle] at hlt ⊢; exact (h d τ hτ).2 hlt

/-- **Asymptotic harmonic-map bubble-tree decomposition on $\mathbb{S}^2$ as $t \to +\infty$**
for global weak Ericksen–Leslie solutions under Parodi compatibility and $\alpha_0$-coercive
Leslie dissipation, proved by combining regular-time dissipation sequence extraction
(`exists_regular_seq_tendsto_hk_tension_zero`) with `qingParker_sphere_bubble_tree`
(cf. Huang, Lin & Wang, *Comm. Math. Phys.* **331** (2014), no. 2, Theorem 1.3 on $\mathbb{R}^2$
under stronger Leslie dissipation, and Lin, Lin & Wang, *Arch. Ration. Mech. Anal.* **197**
(2010), 297–336 on bounded planar domains for the simplified system). -/
@[megatheorem_corollary]
theorem huangLinWang_asymptotic_bubble_tree {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) :
    ∃ (tSeq : ℕ → ℝ) (dInf : Vec3 → Vec3) (K : ℕ) (bubbles : Fin K → Vec3 → Vec3),
      IsAsymptoticBubbleTree u d S tSeq dInf K bubbles := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hcl' := (isClassicalELSolution_def ..).mp hsol'.2.2.2.1.2
  obtain ⟨M, -, hM⟩ := hsol'.2.2.1.2
  obtain ⟨sSeq, hs_mono, hs_reg, hs_top, hu_lim, hten_lim⟩ :=
    exists_regular_seq_tendsto_hk_tension_zero hsol
  have hd_cd : ∀ n : ℕ, ContDiffOn ℝ ∞ (d (sSeq n)) ({(0 : Vec3)}ᶜ : Set Vec3) := fun n ↦
    hcl'.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨hs_reg n, hx⟩
  have hd_sph : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖d (sSeq n) z‖ = 1 := fun n ↦
    hcl'.2.2.2.2.2.2.1 (sSeq n) (hs_reg n)
  have hd_E : ∀ n : ℕ, sphereDirichletEnergy (d (sSeq n)) ≤ M := fun n ↦ by
    linarith [hM (sSeq n) (hs_reg n).1.le, sphereL2NormSq_nonneg (u (sSeq n))]
  obtain ⟨φ, dInf, K, bubbles, hφ_mono, hdInf_harm, hbub, hw, hL2, hE, hJ⟩ :=
    qingParker_sphere_bubble_tree hd_cd hd_sph hd_E hten_lim
  refine ⟨fun k ↦ sSeq (φ k), dInf, K, bubbles, ?_⟩
  rw [isAsymptoticBubbleTree_def]
  exact ⟨hs_mono.comp hφ_mono, fun k ↦ hs_reg (φ k), hs_top.comp hφ_mono.tendsto_atTop,
    hdInf_harm, hbub, hu_lim.comp hφ_mono.tendsto_atTop, hw, hL2, hE, hJ⟩

end PaperLib.EricksenLeslie

end
