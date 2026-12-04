module

public import PaperLib.Geometry.Riemannian.PositiveMassPenrose

import PaperLib.Geometry.CurvatureFlow.CurvatureMoments

/-!
# 3-Dimensional Asymptotically Schwarzschild Spaces and Circular-Domain Estimates

standard Lean axioms Layer 3 foundations for $3$-dimensional asymptotically Schwarzschild
coordinate metrics
and Riemannian ends, Huisken--Yau circular domains $\mathcal{B}_\sigma(B_1, B_2, B_3)$,
coordinate-sphere area and radius comparison estimates, radial maximum-principle barrier algebra,
quotient-ODE Poincaré algebra with exponential decay, and Huisken--Yau CMC uniqueness transfer.
(Measure-theoretic mean-curvature variance identities and general scalar Grönwall ODE comparison
live in `PaperLib.Geometry.CurvatureFlow.CurvatureMoments`.)

All geometric objects are built directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib.Geometry.Riemannian.{AsymptoticFlatness,PositiveMassPenrose}` carriers
(`EuclideanSpace ℝ (Fin 3)`, `PaperLib.Geometry.Riemannian.schwarzschildFactor`,
`PaperLib.Geometry.Riemannian.isotropicSchwarzschildMetric`,
`PaperLib.Geometry.Riemannian.schwarzschildExteriorChart`,
and `PaperLib.Geometry.Riemannian.pulledBackMetricCoeff`).

## Main declarations

- Asymptotically Schwarzschild coordinate metrics and ends:
  `TauCeti.Manifold.asymptoticSchwarzschildConstant`,
  `TauCeti.Manifold.schwarzschildMetricPerturbation`,
  `TauCeti.Manifold.IsAsymptoticallySchwarzschildMetric`,
  `TauCeti.Manifold.isAsymptoticallySchwarzschildMetric_exact`,
  `TauCeti.Manifold.not_isAsymptoticallySchwarzschildMetric_euclidean`,
  `TauCeti.Manifold.not_isAsymptoticallySchwarzschildMetric_discontinuous`,
  `TauCeti.Manifold.IsAsymptoticallySchwarzschildEnd`,
  `TauCeti.Manifold.IsAsymptoticallySchwarzschildEnd.metric`,
  `TauCeti.Manifold.IsAsymptoticallySchwarzschildEnd.radius_pos`,
  `TauCeti.Manifold.IsAsymptoticallySchwarzschildEnd.mass_pos`,
  `TauCeti.Manifold.pulledBackMetricCoeff_schwarzschildExteriorChart`,
  `TauCeti.Manifold.isAsymptoticallySchwarzschildEnd_schwarzschild`,
  `TauCeti.Manifold.not_isAsymptoticallySchwarzschildEnd_euclidean`.
- Huisken--Yau circular domains:
  `TauCeti.Manifold.InCircularDomain`,
  `TauCeti.Manifold.InCircularDomain.radius_ge_tenth_sigma`,
  `TauCeti.Manifold.InCircularDomain.radius_ge_tenth_max`,
  `TauCeti.Manifold.inCircularDomain_sphere`,
  `TauCeti.Manifold.not_inCircularDomain_of_sigma_lt_one`,
  `TauCeti.Manifold.not_inCircularDomain_shifted_sphere`,
  `TauCeti.Manifold.not_inCircularDomain_of_neg_norm`.
- Area/radius comparison and radial maximum barrier algebra:
  `TauCeti.Manifold.abs_r0_sub_sigma_le_of_area_sq_diff`,
  `TauCeti.Manifold.abs_r0_sub_sigma_le_of_area_approx`,
  `TauCeti.Manifold.radial_max_product_expansion`,
  `TauCeti.Manifold.radial_max_product_lower_bound`,
  `TauCeti.Manifold.radial_max_barrier_le_of_constants`,
  `TauCeti.Manifold.radial_max_barrier_le`.
- Quotient-ODE Poincaré algebra and exponential decay:
  `TauCeti.Manifold.quotient_h0_h_poincare_eq`,
  `TauCeti.Manifold.quotient_h0_h_poincare_algebra`,
  `TauCeti.Manifold.quotient_h0_h_decay_ineq`,
  `TauCeti.Manifold.quotient_h0_h_exp_decay`.
- Huisken--Yau CMC uniqueness and center-of-mass transfer:
  `TauCeti.Manifold.cmc_uniqueness_transfer`,
  `TauCeti.Manifold.cmc_foliation_centerOfMass_tendsto`.
-/

public section

open Bundle Filter Manifold Metric PaperLib.Geometry.Riemannian Set Topology
open scoped ContDiff Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Asymptotically Schwarzschild constants and coordinate metrics -/

section AsymptoticallySchwarzschildMetric

/-- The uniform parameter $C_0 = \max(1, m, C_1, C_2, C_3, C_4, C_5)$ governing the decay bounds
of a $3$-dimensional asymptotically Schwarzschild metric. -/
def asymptoticSchwarzschildConstant (m C₁ C₂ C₃ C₄ C₅ : ℝ) : ℝ :=
  max 1 (max m (max C₁ (max C₂ (max C₃ (max C₄ C₅)))))

/-- Definitional expansion of `asymptoticSchwarzschildConstant`. -/
theorem asymptoticSchwarzschildConstant_def (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ =
      max 1 (max m (max C₁ (max C₂ (max C₃ (max C₄ C₅))))) := by rfl

/-- The uniform asymptotically Schwarzschild constant $C_0$ is at least $1$. -/
theorem one_le_asymptoticSchwarzschildConstant (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    1 ≤ asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ := le_max_left _ _

/-- The mass parameter $m$ is bounded above by the uniform constant $C_0$. -/
theorem le_asymptoticSchwarzschildConstant_mass (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    m ≤ asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ := by
  simp [asymptoticSchwarzschildConstant, le_max_iff]

/-- The $C^0$ decay constant $C_1$ is bounded above by the uniform constant $C_0$. -/
theorem le_asymptoticSchwarzschildConstant_c₁ (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    C₁ ≤ asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ := by
  simp [asymptoticSchwarzschildConstant, le_max_iff]

/-- The $C^1$ decay constant $C_2$ is bounded above by the uniform constant $C_0$. -/
theorem le_asymptoticSchwarzschildConstant_c₂ (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    C₂ ≤ asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ := by
  simp [asymptoticSchwarzschildConstant, le_max_iff]

/-- The $C^2$ decay constant $C_3$ is bounded above by the uniform constant $C_0$. -/
theorem le_asymptoticSchwarzschildConstant_c₃ (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    C₃ ≤ asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ := by
  simp [asymptoticSchwarzschildConstant, le_max_iff]

/-- The $C^3$ decay constant $C_4$ is bounded above by the uniform constant $C_0$. -/
theorem le_asymptoticSchwarzschildConstant_c₄ (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    C₄ ≤ asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ := by
  simp [asymptoticSchwarzschildConstant, le_max_iff]

/-- The $C^4$ decay constant $C_5$ is bounded above by the uniform constant $C_0$. -/
theorem le_asymptoticSchwarzschildConstant_c₅ (m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    C₅ ≤ asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅ := by
  simp [asymptoticSchwarzschildConstant, le_max_iff]

/-- The perturbation component
$P_{\alpha\beta}(x) = g_{\alpha\beta}(x) - (1 + m / (2\|x\|))^4 \delta_{\alpha\beta}$
relative to the isotropic spatial Schwarzschild metric of mass $m$. -/
def schwarzschildMetricPerturbation (m : ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) : ℝ :=
  g x α β - schwarzschildFactor m x ^ 4 * (if α = β then 1 else 0)

/-- Definitional expansion of `schwarzschildMetricPerturbation`. -/
theorem schwarzschildMetricPerturbation_def (m : ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    schwarzschildMetricPerturbation m g x α β =
      g x α β - schwarzschildFactor m x ^ 4 * (if α = β then 1 else 0) := by rfl

@[simp, grind =]
theorem schwarzschildMetricPerturbation_exact (m : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    schwarzschildMetricPerturbation m
      (fun y ↦ Matrix.of fun a b ↦ if a = b then schwarzschildFactor m y ^ 4 else 0)
      x α β = 0 := by
  rw [schwarzschildMetricPerturbation_def, Matrix.of_apply]
  split_ifs <;> ring

/-- Symmetry of the Schwarzschild metric perturbation $P_{\alpha\beta}(x) = P_{\beta\alpha}(x)$
whenever the coordinate metric $g(x)$ is symmetric. -/
theorem schwarzschildMetricPerturbation_symm {m : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (h : (g x).IsSymm) (α β : Fin 3) :
    schwarzschildMetricPerturbation m g x α β = schwarzschildMetricPerturbation m g x β α := by
  rw [schwarzschildMetricPerturbation_def, schwarzschildMetricPerturbation_def,
    show g x α β = g x β α from congrFun (congrFun h β) α]
  by_cases hab : α = β <;> simp [hab, eq_comm]

/-- Explicit Schwarzschild perturbation of the flat Euclidean coordinate metric
$g \equiv I_3$. -/
theorem schwarzschildMetricPerturbation_euclidean (m : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    schwarzschildMetricPerturbation m (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) x α β =
      (1 - schwarzschildFactor m x ^ 4) * (if α = β then 1 else 0) := by
  rw [schwarzschildMetricPerturbation_def, Matrix.one_apply]; split_ifs <;> ring

/-- A coordinate metric $g : \mathbb{R}^3 \to M_3(\mathbb{R})$ is **asymptotically Schwarzschild**
of mass $m > 0$ outside radius $R > 0$ with decay constants $C_1, \dots, C_5$ if on
$\{x \in \mathbb{R}^3 : \|x\| > R\}$, $g(x)$ is symmetric, each perturbation component
$P_{\alpha\beta}$ is $C^4$, $|P_{\alpha\beta}(x)| \le C_1 / \|x\|^2$, and
$\|D^l P_{\alpha\beta}(x)\| \le C_{l+1} / \|x\|^{l+2}$ for $1 \le l \le 4$. -/
def IsAsymptoticallySchwarzschildMetric (R m C₁ C₂ C₃ C₄ C₅ : ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  0 < R ∧ 0 < m ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → (g x).IsSymm) ∧
    (∀ α β : Fin 3,
      ContDiffOn ℝ 4 (fun y ↦ schwarzschildMetricPerturbation m g y α β)
        {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖}) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → ∀ α β : Fin 3,
      |schwarzschildMetricPerturbation m g x α β| ≤ C₁ / ‖x‖ ^ 2) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → ∀ α β : Fin 3, ∀ l : ℕ, 1 ≤ l → l ≤ 4 →
      ‖iteratedFDeriv ℝ l (fun y ↦ schwarzschildMetricPerturbation m g y α β) x‖ ≤
        (match l with
          | 1 => C₂
          | 2 => C₃
          | 3 => C₄
          | _ => C₅) / ‖x‖ ^ (l + 2))

@[simp, grind =]
theorem isAsymptoticallySchwarzschildMetric_iff (R m C₁ C₂ C₃ C₄ C₅ : ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅ g ↔
      0 < R ∧ 0 < m ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → (g x).IsSymm) ∧
        (∀ α β : Fin 3,
          ContDiffOn ℝ 4 (fun y ↦ schwarzschildMetricPerturbation m g y α β)
            {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖}) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → ∀ α β : Fin 3,
          |schwarzschildMetricPerturbation m g x α β| ≤ C₁ / ‖x‖ ^ 2) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → ∀ α β : Fin 3, ∀ l : ℕ, 1 ≤ l → l ≤ 4 →
          ‖iteratedFDeriv ℝ l (fun y ↦ schwarzschildMetricPerturbation m g y α β) x‖ ≤
            (match l with
              | 1 => C₂
              | 2 => C₃
              | 3 => C₄
              | _ => C₅) / ‖x‖ ^ (l + 2)) := Iff.rfl

/-- Positivity of the exterior radius $R$ for an asymptotically Schwarzschild coordinate metric. -/
theorem IsAsymptoticallySchwarzschildMetric.radius_pos {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅ g) : 0 < R := h.1

/-- Positivity of the mass $m$ for an asymptotically Schwarzschild coordinate metric. -/
theorem IsAsymptoticallySchwarzschildMetric.mass_pos {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅ g) : 0 < m := h.2.1

/-- $C^4$ regularity of each metric perturbation component outside radius $R$. -/
theorem IsAsymptoticallySchwarzschildMetric.contDiffOn {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅ g) (α β : Fin 3) :
    ContDiffOn ℝ 4 (fun y ↦ schwarzschildMetricPerturbation m g y α β)
      {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} := h.2.2.2.1 α β

/-- Monotonicity of `IsAsymptoticallySchwarzschildMetric` under enlarging radius and constants. -/
theorem IsAsymptoticallySchwarzschildMetric.mono {R R' m C₁ C₂ C₃ C₄ C₅ C₁' C₂' C₃' C₄' C₅' : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅ g)
    (hR : R ≤ R') (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') (h₃ : C₃ ≤ C₃')
    (h₄ : C₄ ≤ C₄') (h₅ : C₅ ≤ C₅') :
    IsAsymptoticallySchwarzschildMetric R' m C₁' C₂' C₃' C₄' C₅' g := by
  refine ⟨h.1.trans_le hR, h.2.1, fun x hx ↦ h.2.2.1 x (hR.trans_lt hx),
    fun α β ↦ (h.2.2.2.1 α β).mono fun x hx ↦ hR.trans_lt hx,
    fun x hx α β ↦ (h.2.2.2.2.1 x (hR.trans_lt hx) α β).trans
      (div_le_div_of_nonneg_right h₁ (sq_nonneg _)),
    fun x hx α β l hl₁ hl₄ ↦ (h.2.2.2.2.2 x (hR.trans_lt hx) α β l hl₁ hl₄).trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (norm_nonneg x) _)
  rcases l with _ | _ | _ | _ | l
  · omega
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

/-- Replacing $C_1, \dots, C_5$ by the uniform constant $C_0$. -/
theorem IsAsymptoticallySchwarzschildMetric.toUniformConstant {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅ g) :
    let C₀ := asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅
    IsAsymptoticallySchwarzschildMetric R m C₀ C₀ C₀ C₀ C₀ g :=
  h.mono le_rfl
    (le_asymptoticSchwarzschildConstant_c₁ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₂ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₃ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₄ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₅ m C₁ C₂ C₃ C₄ C₅)

/-- **Positive witness (exact isotropic Schwarzschild coordinate metric).** -/
theorem isAsymptoticallySchwarzschildMetric_exact {R m : ℝ} (hR : 0 < R) (hm : 0 < m) :
    IsAsymptoticallySchwarzschildMetric R m 0 0 0 0 0
      (fun x ↦ Matrix.of fun α β ↦ if α = β then schwarzschildFactor m x ^ 4 else 0) := by
  refine ⟨hR, hm, fun x _ ↦ ?_, fun α β ↦ ?_, fun x _ α β ↦ ?_, fun x _ α β l hl₁ _ ↦ ?_⟩
  · ext α β
    change (if β = α then schwarzschildFactor m x ^ 4 else 0) =
      if α = β then schwarzschildFactor m x ^ 4 else 0
    by_cases h : α = β <;> simp [h, eq_comm]
  · simpa only [schwarzschildMetricPerturbation_exact] using contDiffOn_const
  · rw [schwarzschildMetricPerturbation_exact, abs_zero, zero_div]
  · have hzero : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        schwarzschildMetricPerturbation m
          (fun z ↦ Matrix.of fun a b ↦ if a = b then schwarzschildFactor m z ^ 4 else 0)
          y α β) = fun _ ↦ (0 : ℝ) := funext fun y ↦ schwarzschildMetricPerturbation_exact m y α β
    rw [hzero, iteratedFDeriv_const_of_ne (by omega : l ≠ 0)]
    rcases l with _ | _ | _ | _ | l <;> simp

/-- **Negative witness 1 (flat Euclidean metric fails positive-mass Schwarzschild asymptotics).**
For all $R, m, C_1, \dots, C_5 \in \mathbb{R}$, the Euclidean metric $\delta_{\alpha\beta}$ does
not satisfy `IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅`. -/
theorem not_isAsymptoticallySchwarzschildMetric_euclidean (R m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    ¬ IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅
        (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  intro h
  have hR : 0 < R := h.1
  have hm : 0 < m := h.2.1
  set r : ℝ := max (R + 1) (|C₁| / m + 1)
  have hr_gt_R : R < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := hR.trans hr_gt_R
  have hr_gt_C : |C₁| / m < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let x : EuclideanSpace ℝ (Fin 3) := r • EuclideanSpace.single 0 1
  have hnx : ‖x‖ = r := by simp [x, norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hb := h.2.2.2.2.1 x (by rwa [hnx]) 0 0
  rw [schwarzschildMetricPerturbation_euclidean, ite_eq_left rfl, mul_one,
    schwarzschildFactor_def, hnx] at hb
  set u : ℝ := m / (2 * r)
  have hu : 0 < u := div_pos hm (by positivity)
  have hexp : 4 * u ≤ (1 + u) ^ 4 - 1 := by
    have hpoly : (1 + u) ^ 4 - 1 - 4 * u = 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 := by ring
    nlinarith [sq_nonneg u, pow_nonneg hu.le 3, pow_nonneg hu.le 4]
  have habs : 4 * u ≤ |1 - (1 + u) ^ 4| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; exact hexp
  have h2mr : 2 * m / r ≤ |C₁| / r ^ 2 := by
    have h4u : 4 * u = 2 * m / r := by simp only [u]; field_simp [hr_pos.ne']; ring
    exact (by linarith : 2 * m / r ≤ C₁ / r ^ 2).trans
      (div_le_div_of_nonneg_right (le_abs_self C₁) (sq_nonneg r))
  have hmul : 2 * m * r ≤ |C₁| := by
    have h1 := mul_le_mul_of_nonneg_right h2mr (sq_nonneg r)
    rw [div_mul_cancel₀ |C₁| (pow_ne_zero 2 hr_pos.ne')] at h1
    have h2 : 2 * m / r * r ^ 2 = 2 * m * r := by field_simp [hr_pos.ne']
    linarith
  nlinarith [(div_lt_iff₀ hm).mp hr_gt_C]

/-- **Negative witness 2 (discontinuous single-point jump perturbation fails $C^4$ regularity).**
Adding a single-point jump at $x_0 = (R + 1) e_0$ to the exact Schwarzschild metric violates
`IsAsymptoticallySchwarzschildMetric` for every choice of constants $R, m, C_1, \dots, C_5$,
ruling out totalized-derivative vacuity on non-smooth perturbations. -/
theorem not_isAsymptoticallySchwarzschildMetric_discontinuous (R m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    ¬ IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅
        (fun y ↦ Matrix.of fun α β ↦
          (if α = β then schwarzschildFactor m y ^ 4 else 0) +
            if y = (R + 1) • EuclideanSpace.single (0 : Fin 3) 1 then 1 else 0) := by
  intro h
  have hR : 0 < R := h.radius_pos
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 3) := (R + 1) • e₀
  have hx₀ : R < ‖x₀‖ := by
    have hnx₀ : ‖x₀‖ = R + 1 := by
      simp [x₀, e₀, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R + 1)]
    linarith
  have hcontAt : ContinuousAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ if y = x₀ then (1 : ℝ) else 0) x₀ := by
    have hcd := h.contDiffOn 0 0
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        schwarzschildMetricPerturbation m
          (fun z ↦ Matrix.of fun α β ↦
            (if α = β then schwarzschildFactor m z ^ 4 else 0) +
              if z = x₀ then 1 else 0) y 0 0) =
        fun y ↦ if y = x₀ then (1 : ℝ) else 0 := by
      funext y; simp [schwarzschildMetricPerturbation_def]
    rw [hfun] at hcd
    exact hcd.continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx₀)
  let seq : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ x₀ + (((n : ℝ) + 1)⁻¹) • e₀
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_tend : Tendsto seq atTop (𝓝 x₀) := by
    simpa [seq] using (tendsto_const_nhds (x := x₀)).add
      (hinv_tend.smul (tendsto_const_nhds (x := e₀)))
  have hseq_ne : ∀ n : ℕ, seq n ≠ x₀ := by
    intro n heq
    have hsmul : (((n : ℝ) + 1)⁻¹) • e₀ = 0 := by simpa [seq] using heq
    have hnorm : (n : ℝ) + 1 = 0 := by
      simpa [e₀, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)] using
        congrArg norm hsmul
    exact (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne' hnorm
  have h0 : Tendsto (fun n ↦ if seq n = x₀ then (1 : ℝ) else 0) atTop (𝓝 0) := by
    simpa only [hseq_ne, ↓reduceIte] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) _ _)
  have h1 : Tendsto (fun n ↦ if seq n = x₀ then (1 : ℝ) else 0) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ↓reduceIte] using hcontAt.tendsto.comp hseq_tend
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end AsymptoticallySchwarzschildMetric

/-! ### 2. Asymptotically Schwarzschild ends on Riemannian 3-manifolds -/

section AsymptoticallySchwarzschildEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A coordinate chart $\Psi : \mathbb{R}^3 \to M$ into a Riemannian manifold $(M, g)$ is a
**$3$-dimensional asymptotically Schwarzschild end** outside radius $R > 0$ if $\Psi$ is a smooth
injective immersion onto an open exterior subset $\Psi(\{\|x\| > R\}) \subset M$ and its
pulled-back coordinate metric $g_{ij}(x) = g_{\Psi(x)}(d\Psi_x e_i, d\Psi_x e_j)$ satisfies
`IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅`. -/
def IsAsymptoticallySchwarzschildEnd (Ψ : EuclideanSpace ℝ (Fin 3) → M)
    (R m C₁ C₂ C₃ C₄ C₅ : ℝ) : Prop :=
  IsOpen (Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖}) ∧
    Set.InjOn Ψ {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ
      {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ →
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I Ψ x)) ∧
    IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅
      (fun x ↦ Matrix.of fun i j ↦ pulledBackMetricCoeff I Ψ x i j)

@[simp, grind =]
theorem isAsymptoticallySchwarzschildEnd_iff (Ψ : EuclideanSpace ℝ (Fin 3) → M)
    (R m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    IsAsymptoticallySchwarzschildEnd I Ψ R m C₁ C₂ C₃ C₄ C₅ ↔
      IsOpen (Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖}) ∧
        Set.InjOn Ψ {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ
          {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ →
          Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I Ψ x)) ∧
        IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅
          (fun x ↦ Matrix.of fun i j ↦ pulledBackMetricCoeff I Ψ x i j) := Iff.rfl

/-- Coordinate-metric projection of an asymptotically Schwarzschild end. -/
theorem IsAsymptoticallySchwarzschildEnd.metric {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    (h : IsAsymptoticallySchwarzschildEnd I Ψ R m C₁ C₂ C₃ C₄ C₅) :
    IsAsymptoticallySchwarzschildMetric R m C₁ C₂ C₃ C₄ C₅
      (fun x ↦ Matrix.of fun i j ↦ pulledBackMetricCoeff I Ψ x i j) :=
  h.2.2.2.2

/-- Positivity of the exterior radius $R$ for an asymptotically Schwarzschild end. -/
theorem IsAsymptoticallySchwarzschildEnd.radius_pos {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    (h : IsAsymptoticallySchwarzschildEnd I Ψ R m C₁ C₂ C₃ C₄ C₅) : 0 < R :=
  h.metric.radius_pos

/-- Positivity of the mass $m$ for an asymptotically Schwarzschild end. -/
theorem IsAsymptoticallySchwarzschildEnd.mass_pos {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    (h : IsAsymptoticallySchwarzschildEnd I Ψ R m C₁ C₂ C₃ C₄ C₅) : 0 < m :=
  h.metric.mass_pos

/-- Monotonicity of `IsAsymptoticallySchwarzschildEnd` under enlarging the decay constants. -/
theorem IsAsymptoticallySchwarzschildEnd.mono {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    {R m C₁ C₂ C₃ C₄ C₅ C₁' C₂' C₃' C₄' C₅' : ℝ}
    (h : IsAsymptoticallySchwarzschildEnd I Ψ R m C₁ C₂ C₃ C₄ C₅)
    (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') (h₃ : C₃ ≤ C₃')
    (h₄ : C₄ ≤ C₄') (h₅ : C₅ ≤ C₅') :
    IsAsymptoticallySchwarzschildEnd I Ψ R m C₁' C₂' C₃' C₄' C₅' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.metric.mono le_rfl h₁ h₂ h₃ h₄ h₅⟩

/-- Monotonicity of `IsAsymptoticallySchwarzschildEnd` under enlarging both the exterior radius
(given openness of the smaller exterior image) and the decay constants. -/
theorem IsAsymptoticallySchwarzschildEnd.mono_radius {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    {R R' m C₁ C₂ C₃ C₄ C₅ C₁' C₂' C₃' C₄' C₅' : ℝ}
    (h : IsAsymptoticallySchwarzschildEnd I Ψ R m C₁ C₂ C₃ C₄ C₅)
    (hR : R ≤ R') (hopen : IsOpen (Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R' < ‖x‖}))
    (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') (h₃ : C₃ ≤ C₃')
    (h₄ : C₄ ≤ C₄') (h₅ : C₅ ≤ C₅') :
    IsAsymptoticallySchwarzschildEnd I Ψ R' m C₁' C₂' C₃' C₄' C₅' :=
  ⟨hopen, h.2.1.mono fun _ hx ↦ hR.trans_lt hx, h.2.2.1.mono fun _ hx ↦ hR.trans_lt hx,
    fun x hx ↦ h.2.2.2.1 x (hR.trans_lt hx), h.metric.mono hR h₁ h₂ h₃ h₄ h₅⟩

/-- Replacing $C_1, \dots, C_5$ by the uniform constant $C_0$ on an asymptotically Schwarzschild
end. -/
theorem IsAsymptoticallySchwarzschildEnd.toUniformConstant {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} {R m C₁ C₂ C₃ C₄ C₅ : ℝ}
    (h : IsAsymptoticallySchwarzschildEnd I Ψ R m C₁ C₂ C₃ C₄ C₅) :
    let C₀ := asymptoticSchwarzschildConstant m C₁ C₂ C₃ C₄ C₅
    IsAsymptoticallySchwarzschildEnd I Ψ R m C₀ C₀ C₀ C₀ C₀ :=
  h.mono
    (le_asymptoticSchwarzschildConstant_c₁ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₂ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₃ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₄ m C₁ C₂ C₃ C₄ C₅)
    (le_asymptoticSchwarzschildConstant_c₅ m C₁ C₂ C₃ C₄ C₅)

end AsymptoticallySchwarzschildEnd

section SchwarzschildEndWitness

private theorem contMDiffAt_schwarzschildExteriorChart {m r₀ : ℝ} (hr₀ : max 0 (-m / 2) ≤ r₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : r₀ < ‖x‖) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (schwarzschildExteriorChart m r₀ hr₀) x := by
  let I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  have hev : (fun y ↦ ((schwarzschildExteriorChart m r₀ hr₀ y).ofWithMetric :
      EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((schwarzschildDomain r₀).isOpen.mem_nhds
      (mem_schwarzschildDomain_iff.mpr hx)) fun z hz ↦ by
      simp [schwarzschildExteriorChart_apply_of_gt hr₀ (mem_schwarzschildDomain_iff.mp hz)]
  have hψ : ContMDiffAt I3 I3 ∞
      (fun z ↦ (schwarzschildExteriorChart m r₀ hr₀ z).ofWithMetric) x := by
    rw [← ContMDiffAt.subtypeVal_comp_iff (schwarzschildDomain r₀)]
    exact contMDiffAt_id.congr_of_eventuallyEq hev
  exact (TauCeti.WithMetric.contMDiff_toWithMetric.contMDiffAt.comp x hψ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ TauCeti.WithMetric.toWithMetric_ofWithMetric _ _)

private theorem schwarzschildExteriorChart_mfderiv_left_inv {m r₀ : ℝ}
    (hr₀ : max 0 (-m / 2) ≤ r₀) {x : EuclideanSpace ℝ (Fin 3)} (hx : r₀ < ‖x‖)
    (v : EuclideanSpace ℝ (Fin 3)) :
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (schwarzschildExteriorChart m r₀ hr₀ x).ofWithMetric
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        TauCeti.WithMetric.ofWithMetric (schwarzschildExteriorChart m r₀ hr₀ x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (schwarzschildExteriorChart m r₀ hr₀) x v)) = v := by
  let I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  have hev : (fun y ↦ ((schwarzschildExteriorChart m r₀ hr₀ y).ofWithMetric :
      EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((schwarzschildDomain r₀).isOpen.mem_nhds
      (mem_schwarzschildDomain_iff.mpr hx)) fun z hz ↦ by
      simp [schwarzschildExteriorChart_apply_of_gt hr₀ (mem_schwarzschildDomain_iff.mp hz)]
  have hmd : MDifferentiableAt I3 I3 (schwarzschildExteriorChart m r₀ hr₀) x :=
    (contMDiffAt_schwarzschildExteriorChart hr₀ hx).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply x
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric
      (schwarzschildExteriorChart m r₀ hr₀ x)).mdifferentiableAt hmd v
  have h2 := mfderiv_comp_apply x
    ((contMDiff_subtype_val (n := ∞) (U := schwarzschildDomain r₀)).mdifferentiable (by simp) _)
    ((TauCeti.WithMetric.hasMFDerivAt_ofWithMetric
      (schwarzschildExteriorChart m r₀ hr₀ x)).mdifferentiableAt.comp x hmd) v
  have hcomp :
      tangentSpaceOpenEquiv (I := I3) (schwarzschildExteriorChart m r₀ hr₀ x).ofWithMetric
          (mfderiv I3 I3 TauCeti.WithMetric.ofWithMetric (schwarzschildExteriorChart m r₀ hr₀ x)
            (mfderiv I3 I3 (schwarzschildExteriorChart m r₀ hr₀) x v)) =
        mfderiv I3 I3 (fun y ↦ ((schwarzschildExteriorChart m r₀ hr₀ y).ofWithMetric :
          EuclideanSpace ℝ (Fin 3))) x v := by
    rw [show (fun y ↦ ((schwarzschildExteriorChart m r₀ hr₀ y).ofWithMetric :
      EuclideanSpace ℝ (Fin 3))) =
      Subtype.val ∘ (TauCeti.WithMetric.ofWithMetric ∘
        schwarzschildExteriorChart m r₀ hr₀) from rfl, h2, h1, mfderiv_subtype_val]
    rfl
  rw [hcomp, hev.mfderiv_eq, mfderiv_id]; rfl

/-- Exact pulled-back coordinate metric coefficients of the canonical isotropic Schwarzschild
exterior chart `schwarzschildExteriorChart m r₀ hr₀` on $\{x \in \mathbb{R}^3 : \|x\| > r_0\}$. -/
theorem pulledBackMetricCoeff_schwarzschildExteriorChart {m r₀ : ℝ}
    (hr₀ : max 0 (-m / 2) ≤ r₀) {x : EuclideanSpace ℝ (Fin 3)} (hx : r₀ < ‖x‖) (i j : Fin 3) :
    pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (schwarzschildExteriorChart m r₀ hr₀) x
      i j = schwarzschildFactor m x ^ 4 * (if i = j then 1 else 0) := by
  rw [pulledBackMetricCoeff_def, TauCeti.WithMetric.inner_def,
    isotropicSchwarzschildMetric_inner_apply,
    schwarzschildExteriorChart_mfderiv_left_inv hr₀ hx,
    schwarzschildExteriorChart_mfderiv_left_inv hr₀ hx,
    show (schwarzschildExteriorChart m r₀ hr₀ x).ofWithMetric.1 = x by
      simp [schwarzschildExteriorChart_apply_of_gt hr₀ hx]]
  have hsing : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single]; by_cases h : i = j <;> simp [h]
  exact congrArg (schwarzschildFactor m x ^ 4 * ·) hsing

/-- **Positive witness (exact isotropic Schwarzschild 3-manifold end).** -/
theorem isAsymptoticallySchwarzschildEnd_schwarzschild {m r₀ R : ℝ}
    (hr₀ : max 0 (-m / 2) ≤ r₀) (hR : r₀ < R) (hm : 0 < m) :
    IsAsymptoticallySchwarzschildEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (schwarzschildExteriorChart m r₀ hr₀) R m 0 0 0 0 0 := by
  have hR_pos : 0 < R := ((le_max_left 0 (-m / 2)).trans hr₀).trans_lt hR
  refine ⟨?_, ?_, ?_, ?_, hR_pos, hm, fun x _ ↦ ?_, fun α β ↦ ?_, fun x hx α β ↦ ?_,
    fun x hx α β l hl₁ _ ↦ ?_⟩
  · have himg : schwarzschildExteriorChart m r₀ hr₀ '' {x | R < ‖x‖} =
        TauCeti.WithMetric.toWithMetric (isotropicSchwarzschildMetric m r₀ hr₀) ''
          {p : schwarzschildDomain r₀ | R < ‖p.1‖} := by
      ext q; simp only [mem_image, mem_ofPred_eq]
      refine ⟨fun ⟨x, hx, hq⟩ ↦ ⟨⟨x, mem_schwarzschildDomain_iff.mpr (hR.trans hx)⟩, hx, by
          rwa [← schwarzschildExteriorChart_apply_of_gt hr₀ (hR.trans hx)]⟩,
        fun ⟨p, hp, hq⟩ ↦ ⟨p.1, hp, by
          rwa [schwarzschildExteriorChart_apply_of_gt hr₀ (mem_schwarzschildDomain_iff.mp p.2)]⟩⟩
    rw [himg, ← TauCeti.WithMetric.coe_homeomorph_symm]
    exact (TauCeti.WithMetric.homeomorph _).symm.isOpenMap _
      (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))
  · intro x hx y hy hxy
    rw [schwarzschildExteriorChart_apply_of_gt hr₀ (hR.trans hx),
      schwarzschildExteriorChart_apply_of_gt hr₀ (hR.trans hy),
      TauCeti.WithMetric.toWithMetric_inj] at hxy
    exact congrArg Subtype.val hxy
  · exact fun x hx ↦
      (contMDiffAt_schwarzschildExteriorChart hr₀ (hR.trans hx)).contMDiffWithinAt
  · intro x hx v w hvw
    rw [← schwarzschildExteriorChart_mfderiv_left_inv hr₀ (hR.trans hx) v,
      ← schwarzschildExteriorChart_mfderiv_left_inv hr₀ (hR.trans hx) w, hvw]
  · ext α β
    change pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (schwarzschildExteriorChart m r₀ hr₀) x β α =
      pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (schwarzschildExteriorChart m r₀ hr₀) x α β
    exact pulledBackMetricCoeff_symm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (schwarzschildExteriorChart m r₀ hr₀) x β α
  · exact contDiffOn_const.congr fun y hy ↦ by
      rw [schwarzschildMetricPerturbation_def, Matrix.of_apply,
        pulledBackMetricCoeff_schwarzschildExteriorChart hr₀ (hR.trans hy) α β, sub_self]
  · rw [schwarzschildMetricPerturbation_def, Matrix.of_apply,
      pulledBackMetricCoeff_schwarzschildExteriorChart hr₀ (hR.trans hx) α β, sub_self,
      abs_zero, zero_div]
  · have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        schwarzschildMetricPerturbation m
          (fun z ↦ Matrix.of fun i j ↦ pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (schwarzschildExteriorChart m r₀ hr₀) z i j) y α β) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((schwarzschildDomain r₀).isOpen.mem_nhds
        (mem_schwarzschildDomain_iff.mpr (hR.trans hx))) fun y hy ↦ by
        dsimp only
        rw [schwarzschildMetricPerturbation_def, Matrix.of_apply,
          pulledBackMetricCoeff_schwarzschildExteriorChart hr₀
            (mem_schwarzschildDomain_iff.mp hy) α β, sub_self]
    rw [hev.iteratedFDeriv ℝ l |>.eq_of_nhds, iteratedFDeriv_const_of_ne (by omega : l ≠ 0)]
    rcases l with _ | _ | _ | _ | l <;> simp

/-- **Negative witness (Euclidean 3-space end fails positive-mass Schwarzschild asymptotics).** -/
theorem not_isAsymptoticallySchwarzschildEnd_euclidean (R m C₁ C₂ C₃ C₄ C₅ : ℝ) :
    ¬ IsAsymptoticallySchwarzschildEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) R m C₁ C₂ C₃ C₄ C₅ := by
  intro h
  have hmet := h.metric
  have hid : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Matrix.of fun i j : Fin 3 ↦
      pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) id x i j) =
      fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext x; ext i j; rw [Matrix.of_apply, pulledBackMetricCoeff_id, Matrix.one_apply]
  rw [hid] at hmet
  exact not_isAsymptoticallySchwarzschildMetric_euclidean R m C₁ C₂ C₃ C₄ C₅ hmet

end SchwarzschildEndWitness

/-! ### 3. Huisken–Yau circular domains $\mathcal{B}_\sigma(B_1, B_2, B_3)$ -/

section CircularDomain

/-- A surface parametrized by `pos : Y → EuclideanSpace ℝ (Fin 3)` with traceless second
fundamental form norm `normTracelessA` and covariant-gradient norm `normGradTracelessA` lies in
the **Huisken--Yau circular domain** $\mathcal{B}_\sigma(B_1, B_2, B_3)$ if $\sigma \ge 1$,
$B_1, B_2, B_3 \ge 0$, and at every point $y \in Y$,
$\sigma - B_1 \le \|\mathrm{pos}(y)\| \le \sigma + B_1$,
$0 \le |\mathring{A}(y)| \le B_2 / \sigma^3$, and
$0 \le |\nabla \mathring{A}(y)| \le B_3 / \sigma^4$. -/
def InCircularDomain {Y : Type*} (σ B₁ B₂ B₃ : ℝ)
    (pos : Y → EuclideanSpace ℝ (Fin 3)) (normTracelessA normGradTracelessA : Y → ℝ) : Prop :=
  1 ≤ σ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
    ∀ y : Y,
      σ - B₁ ≤ ‖pos y‖ ∧ ‖pos y‖ ≤ σ + B₁ ∧
        0 ≤ normTracelessA y ∧ normTracelessA y ≤ B₂ / σ ^ 3 ∧
        0 ≤ normGradTracelessA y ∧ normGradTracelessA y ≤ B₃ / σ ^ 4

@[simp, grind =]
theorem inCircularDomain_iff {Y : Type*} (σ B₁ B₂ B₃ : ℝ)
    (pos : Y → EuclideanSpace ℝ (Fin 3)) (normTracelessA normGradTracelessA : Y → ℝ) :
    InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA ↔
      1 ≤ σ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
        ∀ y : Y,
          σ - B₁ ≤ ‖pos y‖ ∧ ‖pos y‖ ≤ σ + B₁ ∧
            0 ≤ normTracelessA y ∧ normTracelessA y ≤ B₂ / σ ^ 3 ∧
            0 ≤ normGradTracelessA y ∧ normGradTracelessA y ≤ B₃ / σ ^ 4 := Iff.rfl

/-- The radius scale $\sigma$ of a Huisken--Yau circular domain satisfies $1 \le \sigma$. -/
theorem InCircularDomain.one_le_sigma {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA) : 1 ≤ σ := h.1

/-- Lower radial bound $\sigma - B_1 \le \|\mathrm{pos}(y)\|$ in `InCircularDomain`. -/
theorem InCircularDomain.norm_ge {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA) (y : Y) :
    σ - B₁ ≤ ‖pos y‖ := (h.2.2.2.2 y).1

/-- Upper radial bound $\|\mathrm{pos}(y)\| \le \sigma + B_1$ in `InCircularDomain`. -/
theorem InCircularDomain.norm_le {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA) (y : Y) :
    ‖pos y‖ ≤ σ + B₁ := (h.2.2.2.2 y).2.1

/-- Nonnegativity $0 \le |\mathring{A}(y)|$ in `InCircularDomain`. -/
theorem InCircularDomain.normTracelessA_nonneg {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA) (y : Y) :
    0 ≤ normTracelessA y := (h.2.2.2.2 y).2.2.1

/-- Upper curvature bound $|\mathring{A}(y)| \le B_2 / \sigma^3$ in `InCircularDomain`. -/
theorem InCircularDomain.normTracelessA_le {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA) (y : Y) :
    normTracelessA y ≤ B₂ / σ ^ 3 := (h.2.2.2.2 y).2.2.2.1

/-- Nonnegativity $0 \le |\nabla \mathring{A}(y)|$ in `InCircularDomain`. -/
theorem InCircularDomain.normGradTracelessA_nonneg {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA) (y : Y) :
    0 ≤ normGradTracelessA y := (h.2.2.2.2 y).2.2.2.2.1

/-- Upper gradient-curvature bound $|\nabla \mathring{A}(y)| \le B_3 / \sigma^4$ in
`InCircularDomain`. -/
theorem InCircularDomain.normGradTracelessA_le {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA) (y : Y) :
    normGradTracelessA y ≤ B₃ / σ ^ 4 := (h.2.2.2.2 y).2.2.2.2.2

/-- Monotonicity of circular-domain membership under enlarging `(B₁, B₂, B₃)`. -/
theorem InCircularDomain.mono_bounds {Y : Type*} {σ B₁ B₂ B₃ B₁' B₂' B₃' : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA)
    (h₁ : B₁ ≤ B₁') (h₂ : B₂ ≤ B₂') (h₃ : B₃ ≤ B₃') :
    InCircularDomain σ B₁' B₂' B₃' pos normTracelessA normGradTracelessA := by
  have hσ : 0 < σ := one_pos.trans_le h.1
  refine ⟨h.1, h.2.1.trans h₁, h.2.2.1.trans h₂, h.2.2.2.1.trans h₃, fun y ↦
    ⟨by linarith [h.norm_ge y], by linarith [h.norm_le y],
      h.normTracelessA_nonneg y,
      (h.normTracelessA_le y).trans (div_le_div_of_nonneg_right h₂ (by positivity)),
      h.normGradTracelessA_nonneg y,
      (h.normGradTracelessA_le y).trans (div_le_div_of_nonneg_right h₃ (by positivity))⟩⟩

/-- When $10 B_1 \le 9 \sigma$, every point of a surface in $\mathcal{B}_\sigma(B_1, B_2, B_3)$
satisfies $\|\mathrm{pos}(y)\| \ge \frac{1}{10} \sigma$. -/
theorem InCircularDomain.radius_ge_tenth_sigma {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA)
    (hB : 10 * B₁ ≤ 9 * σ) (y : Y) : (1 / 10 : ℝ) * σ ≤ ‖pos y‖ := by
  linarith [h.norm_ge y]

/-- When $11 B_1 \le 9 \sigma$, every point of a surface in $\mathcal{B}_\sigma(B_1, B_2, B_3)$
satisfies $\|\mathrm{pos}(y)\| \ge \frac{1}{10} (\sigma + B_1)$. -/
theorem InCircularDomain.radius_ge_tenth_max {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    {pos : Y → EuclideanSpace ℝ (Fin 3)} {normTracelessA normGradTracelessA : Y → ℝ}
    (h : InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA)
    (hB : 11 * B₁ ≤ 9 * σ) (y : Y) : (1 / 10 : ℝ) * (σ + B₁) ≤ ‖pos y‖ := by
  linarith [h.norm_ge y]

/-- **Positive witness (coordinate sphere of radius $\sigma \ge 1$).** -/
theorem inCircularDomain_sphere {σ B₁ B₂ B₃ : ℝ} (hσ : 1 ≤ σ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) :
    InCircularDomain σ B₁ B₂ B₃
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) σ → EuclideanSpace ℝ (Fin 3))
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hσ_pos : 0 < σ := one_pos.trans_le hσ
  refine ⟨hσ, hB₁, hB₂, hB₃, fun y ↦ ?_⟩
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = σ := mem_sphere_zero_iff_norm.mp y.2
  exact ⟨by linarith, by linarith, le_rfl, by positivity, le_rfl, by positivity⟩

/-- **Negative witness 1 (sub-unit radius $\sigma < 1$).** -/
theorem not_inCircularDomain_of_sigma_lt_one {Y : Type*} {σ B₁ B₂ B₃ : ℝ} (hσ : σ < 1)
    (pos : Y → EuclideanSpace ℝ (Fin 3)) (normTracelessA normGradTracelessA : Y → ℝ) :
    ¬ InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA :=
  fun h ↦ not_le_of_gt hσ h.1

/-- **Negative witness 2 (shifted coordinate sphere).** -/
theorem not_inCircularDomain_shifted_sphere {σ B₁ B₂ B₃ : ℝ} (hσ : 1 ≤ σ) (hB₁ : 0 ≤ B₁)
    (normTracelessA normGradTracelessA : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) σ → ℝ) :
    ¬ InCircularDomain σ B₁ B₂ B₃
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) σ ↦
          (y : EuclideanSpace ℝ (Fin 3)) + (B₁ + 1) • EuclideanSpace.single 0 1)
        normTracelessA normGradTracelessA := by
  intro h
  have hσ_pos : 0 < σ := one_pos.trans_le hσ
  let y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) σ :=
    ⟨σ • EuclideanSpace.single 0 1, by simp [norm_smul, Real.norm_of_nonneg hσ_pos.le]⟩
  have hle := h.norm_le y₀
  have hsum : (y₀ : EuclideanSpace ℝ (Fin 3)) + (B₁ + 1) • EuclideanSpace.single 0 1 =
      (σ + B₁ + 1) • EuclideanSpace.single 0 1 := by
    change σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (B₁ + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = _
    rw [← add_smul]; congr 1; ring
  rw [hsum, norm_smul, Real.norm_of_nonneg (by linarith)] at hle
  simp at hle
  linarith

/-- **Negative witness 3 (negative traceless curvature norm).** Any point where
`normTracelessA y < 0` is rejected by `InCircularDomain`. -/
theorem not_inCircularDomain_of_neg_norm {Y : Type*} {σ B₁ B₂ B₃ : ℝ}
    (pos : Y → EuclideanSpace ℝ (Fin 3)) (normTracelessA normGradTracelessA : Y → ℝ)
    {y : Y} (hy : normTracelessA y < 0) :
    ¬ InCircularDomain σ B₁ B₂ B₃ pos normTracelessA normGradTracelessA :=
  fun h ↦ not_le_of_gt hy (h.normTracelessA_nonneg y)

end CircularDomain

/-! ### 4. Coordinate-sphere area, radius comparison, and radial barrier algebra -/

section AreaRadiusAndBarrier

/-- From $|4\pi \sigma^2 - 4\pi r_0^2| \le K \sigma$ with $\sigma > 0$ and $r_0 \ge 0$, deduce
$|r_0 - \sigma| \le K / (4\pi)$. -/
theorem abs_r0_sub_sigma_le_of_area_sq_diff {σ r₀ K : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 ≤ r₀)
    (hdiff : |4 * Real.pi * σ ^ 2 - 4 * Real.pi * r₀ ^ 2| ≤ K * σ) :
    |r₀ - σ| ≤ K / (4 * Real.pi) := by
  have hpi : 0 < 4 * Real.pi := by positivity
  have hfac : |4 * Real.pi * σ ^ 2 - 4 * Real.pi * r₀ ^ 2| =
      4 * Real.pi * |r₀ - σ| * (σ + r₀) := by
    have hEq : 4 * Real.pi * σ ^ 2 - 4 * Real.pi * r₀ ^ 2 =
        (4 * Real.pi * (σ - r₀)) * (σ + r₀) := by ring
    rw [hEq, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos (by linarith : 0 < σ + r₀), abs_sub_comm]
  have hle : 4 * Real.pi * |r₀ - σ| * σ ≤ K * σ := by
    calc 4 * Real.pi * |r₀ - σ| * σ
        ≤ 4 * Real.pi * |r₀ - σ| * (σ + r₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = |4 * Real.pi * σ ^ 2 - 4 * Real.pi * r₀ ^ 2| := hfac.symm
      _ ≤ K * σ := hdiff
  exact (le_div_iff₀' hpi).mpr (le_of_mul_le_mul_right hle hσ)

/-- Radius comparison $|r_0 - \sigma| \le (K_1 + K_2 + K_3) / (4\pi)$ from three area estimates. -/
theorem abs_r0_sub_sigma_le_of_area_approx {σ r₀ area areaEuc K₁ K₂ K₃ : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 ≤ r₀)
    (h₁ : |4 * Real.pi * σ ^ 2 - area| ≤ K₁ * σ)
    (h₂ : |area - areaEuc| ≤ K₂ * σ)
    (h₃ : |areaEuc - 4 * Real.pi * r₀ ^ 2| ≤ K₃ * σ) :
    |r₀ - σ| ≤ (K₁ + K₂ + K₃) / (4 * Real.pi) := by
  refine abs_r0_sub_sigma_le_of_area_sq_diff hσ hr₀ ?_
  have h12 := abs_add_le (4 * Real.pi * σ ^ 2 - area) (area - areaEuc)
  have h123 := abs_add_le ((4 * Real.pi * σ ^ 2 - area) + (area - areaEuc))
    (areaEuc - 4 * Real.pi * r₀ ^ 2)
  have heq : (4 * Real.pi * σ ^ 2 - area) + (area - areaEuc) +
      (areaEuc - 4 * Real.pi * r₀ ^ 2) = 4 * Real.pi * σ ^ 2 - 4 * Real.pi * r₀ ^ 2 := by ring
  rw [heq] at h123; linarith

/-- Exact algebraic expansion of $h H - \mathrm{avg}(H^2)$ at the radial maximum point. -/
theorem radial_max_product_expansion {r₀ m u₀ uAvg H h avgH2 eH eh eH2 : ℝ}
    (hr₀ : r₀ ≠ 0)
    (hH : H = 2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u₀ / r₀ ^ 3 + eH)
    (hh : h = 2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * uAvg / r₀ ^ 3 + eh)
    (hH2 : avgH2 = 4 / r₀ ^ 2 - 16 * m / r₀ ^ 3 +
      (16 * m ^ 2 + 24 * m * uAvg) / r₀ ^ 4 + eH2) :
    h * H - avgH2 =
      12 * m * (u₀ - uAvg) / r₀ ^ 4 -
        24 * m ^ 2 * (u₀ + uAvg) / r₀ ^ 5 +
        36 * m ^ 2 * u₀ * uAvg / r₀ ^ 6 +
        (2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * uAvg / r₀ ^ 3) * eH +
        (2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u₀ / r₀ ^ 3) * eh +
        eh * eH - eH2 := by
  rw [hH, hh, hH2]; field_simp [hr₀]; ring

private theorem lead_mul_err_lower {σ r₀ m u U E₁ err : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hr₀ : σ / 2 ≤ r₀)
    (hm_σ : 4 * m ≤ σ) (hU_σ : U ≤ σ) (hu : |u| ≤ U) (herr : |err| ≤ E₁ / σ ^ 3) :
    -(20 * E₁ / σ ^ 4) ≤ (2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u / r₀ ^ 3) * err := by
  have hr₀_pos : 0 < r₀ := by linarith
  have hinv : r₀⁻¹ ≤ 2 / σ := by
    rw [inv_le_comm₀ hr₀_pos (by positivity), inv_div]; exact hr₀
  have hU_nn : 0 ≤ U := (abs_nonneg u).trans hu
  have h1 : |2 / r₀| ≤ 4 / σ := by
    rw [abs_of_pos (by positivity), div_eq_mul_inv]
    calc 2 * r₀⁻¹ ≤ 2 * (2 / σ) := by gcongr
      _ = 4 / σ := by ring
  have h2 : |4 * m / r₀ ^ 2| ≤ 4 / σ := by
    rw [abs_of_pos (by positivity), div_eq_mul_inv, ← inv_pow]
    calc 4 * m * r₀⁻¹ ^ 2 ≤ 4 * m * (2 / σ) ^ 2 := by gcongr
      _ = 4 * (4 * m) / σ ^ 2 := by ring
      _ ≤ 4 * σ / σ ^ 2 := by gcongr
      _ = 4 / σ := by field_simp [hσ.ne']
  have h3 : |6 * m * u / r₀ ^ 3| ≤ 12 / σ := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos hm, abs_of_pos (pow_pos hr₀_pos 3), div_eq_mul_inv, ← inv_pow]
    calc 6 * m * |u| * r₀⁻¹ ^ 3 ≤ 6 * m * U * (2 / σ) ^ 3 := by gcongr
      _ = 12 * (4 * m) * U / σ ^ 3 := by ring
      _ ≤ 12 * σ * σ / σ ^ 3 := by gcongr
      _ = 12 / σ := by field_simp [hσ.ne']
  have hlead : |2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u / r₀ ^ 3| ≤ 20 / σ :=
    calc |2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u / r₀ ^ 3|
        ≤ |2 / r₀ - 4 * m / r₀ ^ 2| + |6 * m * u / r₀ ^ 3| := abs_add_le _ _
      _ ≤ |2 / r₀| + |4 * m / r₀ ^ 2| + |6 * m * u / r₀ ^ 3| := by
          linarith [abs_sub (2 / r₀) (4 * m / r₀ ^ 2)]
      _ ≤ 4 / σ + 4 / σ + 12 / σ := by linarith
      _ = 20 / σ := by ring
  have habs : |(2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u / r₀ ^ 3) * err| ≤ 20 * E₁ / σ ^ 4 := by
    rw [abs_mul]
    calc |2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u / r₀ ^ 3| * |err|
        ≤ (20 / σ) * (E₁ / σ ^ 3) := mul_le_mul hlead herr (abs_nonneg _) (by positivity)
      _ = 20 * E₁ / σ ^ 4 := by ring
  exact (neg_le_neg habs).trans (neg_abs_le _)

/-- Quantitative lower bound for $h H - \mathrm{avg}(H^2)$ at the radial maximum point. -/
theorem radial_max_product_lower_bound
    {σ r₀ m normA U E₁ E₂ Eavg u₀ uAvg H h avgH2 eH eh eH2 : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hnormA : 0 ≤ normA)
    (hE₁ : 0 ≤ E₁) (hEavg : 0 ≤ Eavg)
    (hr₀_lo : σ / 2 ≤ r₀) (hr₀_hi : r₀ ≤ (21 / 20 : ℝ) * σ)
    (hm_σ : 4 * m ≤ σ) (hU_σ : U ≤ σ) (hE₁_σ : E₁ ≤ σ ^ 2)
    (hu₀_lo : (1 / 2 : ℝ) * normA ≤ u₀)
    (huAvg_le : uAvg ≤ (1 / 12 : ℝ) * normA + Eavg)
    (hu₀_abs : |u₀| ≤ U) (huAvg_abs : |uAvg| ≤ U)
    (heH : |eH| ≤ E₁ / σ ^ 3) (heh : |eh| ≤ E₁ / σ ^ 3) (heH2 : |eH2| ≤ E₂ / σ ^ 4)
    (hH : H = 2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * u₀ / r₀ ^ 3 + eH)
    (hh : h = 2 / r₀ - 4 * m / r₀ ^ 2 + 6 * m * uAvg / r₀ ^ 3 + eh)
    (hH2 : avgH2 = 4 / r₀ ^ 2 - 16 * m / r₀ ^ 3 +
      (16 * m ^ 2 + 24 * m * uAvg) / r₀ ^ 4 + eH2) :
    (4 * m * normA - (3840 * m ^ 2 + 192 * m * Eavg + 41 * E₁ + E₂)) / σ ^ 4 ≤
      h * H - avgH2 := by
  have hr₀_pos : 0 < r₀ := by linarith
  have hU_nn : 0 ≤ U := (abs_nonneg u₀).trans hu₀_abs
  have hinv : r₀⁻¹ ≤ 2 / σ := by
    rw [inv_le_comm₀ hr₀_pos (by positivity), inv_div]; exact hr₀_lo
  rw [radial_max_product_expansion hr₀_pos.ne' hH hh hH2]
  have hlead : 4 * m * normA / σ ^ 4 - 192 * m * Eavg / σ ^ 4 ≤
      12 * m * (u₀ - uAvg) / r₀ ^ 4 := by
    have h1 : 5 * m * normA / r₀ ^ 4 - 12 * m * Eavg / r₀ ^ 4 ≤
        12 * m * (u₀ - uAvg) / r₀ ^ 4 := by
      rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ (pow_nonneg hr₀_pos.le 4); nlinarith
    have hpow4 : 4 * r₀ ^ 4 ≤ 5 * σ ^ 4 := by
      have hr4 := pow_le_pow_left₀ hr₀_pos.le hr₀_hi 4
      nlinarith [pow_pos hσ 4, show 4 * (21 / 20 : ℝ) ^ 4 ≤ 5 by norm_num]
    have hmain : 4 * m * normA / σ ^ 4 ≤ 5 * m * normA / r₀ ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hσ 4) (pow_pos hr₀_pos 4)]
      nlinarith [mul_nonneg hm.le hnormA]
    have havg : 12 * m * Eavg / r₀ ^ 4 ≤ 192 * m * Eavg / σ ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow]
      calc 12 * m * Eavg * r₀⁻¹ ^ 4 ≤ 12 * m * Eavg * (2 / σ) ^ 4 := by gcongr
        _ = 192 * m * Eavg / σ ^ 4 := by ring
    linarith
  have ht1 : 24 * m ^ 2 * (u₀ + uAvg) / r₀ ^ 5 ≤ 1536 * m ^ 2 / σ ^ 4 := by
    have habs_u : u₀ + uAvg ≤ 2 * U := by
      linarith [(le_abs_self u₀).trans hu₀_abs, (le_abs_self uAvg).trans huAvg_abs]
    rw [div_eq_mul_inv, ← inv_pow]
    calc 24 * m ^ 2 * (u₀ + uAvg) * r₀⁻¹ ^ 5
        ≤ 24 * m ^ 2 * (2 * U) * r₀⁻¹ ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_u (by positivity))
            (by positivity)
      _ ≤ 24 * m ^ 2 * (2 * U) * (2 / σ) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 5) (by positivity)
      _ = 1536 * m ^ 2 * U / σ ^ 5 := by ring
      _ ≤ 1536 * m ^ 2 * σ / σ ^ 5 := by gcongr
      _ = 1536 * m ^ 2 / σ ^ 4 := by field_simp [hσ.ne']
  have ht2 : -(2304 * m ^ 2 / σ ^ 4) ≤ 36 * m ^ 2 * u₀ * uAvg / r₀ ^ 6 := by
    have habs : |36 * m ^ 2 * u₀ * uAvg / r₀ ^ 6| ≤ 2304 * m ^ 2 / σ ^ 4 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36),
        abs_of_nonneg (sq_nonneg m), abs_of_pos (pow_pos hr₀_pos 6), div_eq_mul_inv, ← inv_pow]
      calc 36 * m ^ 2 * |u₀| * |uAvg| * r₀⁻¹ ^ 6 ≤ 36 * m ^ 2 * U * U * (2 / σ) ^ 6 := by gcongr
        _ = 2304 * m ^ 2 * (U * U) / σ ^ 6 := by ring
        _ ≤ 2304 * m ^ 2 * (σ * σ) / σ ^ 6 := by gcongr
        _ = 2304 * m ^ 2 / σ ^ 4 := by field_simp [hσ.ne']
    exact (neg_le_neg habs).trans (neg_abs_le _)
  have ht3 := lead_mul_err_lower hσ hm hr₀_lo hm_σ hU_σ huAvg_abs heH
  have ht4 := lead_mul_err_lower hσ hm hr₀_lo hm_σ hU_σ hu₀_abs heh
  have ht5 : -(E₁ / σ ^ 4) ≤ eh * eH := by
    have habs : |eh * eH| ≤ E₁ / σ ^ 4 := by
      rw [abs_mul]
      calc |eh| * |eH| ≤ (E₁ / σ ^ 3) * (E₁ / σ ^ 3) := by gcongr
        _ = E₁ * E₁ / σ ^ 6 := by ring
        _ ≤ E₁ * σ ^ 2 / σ ^ 6 := by gcongr
        _ = E₁ / σ ^ 4 := by field_simp [hσ.ne']
    exact (neg_le_neg habs).trans (neg_abs_le _)
  have ht6 : eH2 ≤ E₂ / σ ^ 4 := (le_abs_self eH2).trans heH2
  have hcomb : (4 * m * normA - (3840 * m ^ 2 + 192 * m * Eavg + 41 * E₁ + E₂)) / σ ^ 4 =
      4 * m * normA / σ ^ 4 - 192 * m * Eavg / σ ^ 4 - 1536 * m ^ 2 / σ ^ 4 -
        2304 * m ^ 2 / σ ^ 4 - 20 * E₁ / σ ^ 4 - 20 * E₁ / σ ^ 4 - E₁ / σ ^ 4 - E₂ / σ ^ 4 := by
    ring
  linarith

/-- Two-constant pure-algebraic barrier bound:
$D \le \max(c_1 / 4, c_2) (m^{-1} + 1)(C_0^2 + B_2 + B_3)$. -/
theorem radial_max_barrier_le_of_constants {σ m C₀ B₂ B₃ D normA c₁ c₂ hH_sub_avg : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hC₀ : 1 ≤ C₀) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hc₂ : 0 ≤ c₂) (hsign : hH_sub_avg ≤ 0)
    (hlower : (4 * m * normA - c₁ * (C₀ ^ 2 + B₂ + B₃)) / σ ^ 4 ≤ hH_sub_avg)
    (hnormA : D - c₂ * (C₀ + B₂ + B₃) ≤ normA) :
    D ≤ max (c₁ / 4) c₂ * (m⁻¹ + 1) * (C₀ ^ 2 + B₂ + B₃) := by
  have hnum : 4 * m * normA - c₁ * (C₀ ^ 2 + B₂ + B₃) ≤ 0 := by
    have h1 := (div_le_iff₀ (pow_pos hσ 4)).mp (hlower.trans hsign); linarith
  have hC_sq : C₀ ≤ C₀ ^ 2 := by nlinarith
  have h4mD : 4 * m * D ≤ (c₁ + 4 * m * c₂) * (C₀ ^ 2 + B₂ + B₃) := by
    have h2 : D - c₂ * (C₀ ^ 2 + B₂ + B₃) ≤ normA := by nlinarith
    nlinarith
  have hdiv : D ≤ (c₁ / 4 * m⁻¹ + c₂) * (C₀ ^ 2 + B₂ + B₃) := by
    rw [show (c₁ / 4 * m⁻¹ + c₂) * (C₀ ^ 2 + B₂ + B₃) =
      ((c₁ + 4 * m * c₂) * (C₀ ^ 2 + B₂ + B₃)) / (4 * m) by field_simp [hm.ne']]
    exact (le_div_iff₀' (by positivity)).mpr h4mD
  have hcoeff : c₁ / 4 * m⁻¹ + c₂ ≤ max (c₁ / 4) c₂ * (m⁻¹ + 1) := by
    nlinarith [inv_nonneg.mpr hm.le, le_max_left (c₁ / 4) c₂, le_max_right (c₁ / 4) c₂]
  exact hdiv.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- Pure-algebraic contradiction bound powering the uniform radial maximum barrier:
$D \le c (m^{-1} + 1) (C_0^2 + B_2 + B_3)$. -/
theorem radial_max_barrier_le {σ m C₀ B₂ B₃ D normA c hH_sub_avg : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hC₀ : 1 ≤ C₀) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hc : 0 ≤ c) (hsign : hH_sub_avg ≤ 0)
    (hlower : (4 * m * normA - c * (C₀ ^ 2 + B₂ + B₃)) / σ ^ 4 ≤ hH_sub_avg)
    (hnormA : D - c * (C₀ + B₂ + B₃) ≤ normA) :
    D ≤ c * (m⁻¹ + 1) * (C₀ ^ 2 + B₂ + B₃) := by
  have h := radial_max_barrier_le_of_constants hσ hm hC₀ hB₂ hB₃ hc hsign hlower hnormA
  rwa [max_eq_right (by linarith : c / 4 ≤ c)] at h

end AreaRadiusAndBarrier

/-! ### 5. Quotient-ODE Poincaré algebra and exponential decay -/

section QuotientPoincareAlgebra

/-- Exact algebraic cancellation identity for the $\frac{d}{dt}(h_0 / h)$ Poincaré inequality. -/
theorem quotient_h0_h_poincare_eq {h h₀ A σ m E₁ E₂ E₃ : ℝ} (hh : h ≠ 0) (hA : A ≠ 0) :
    (-2 / (h ^ 2 * A)) * (2 / σ ^ 2 - 4 * m / σ ^ 3 - E₁) * (h * (h₀ - h) * A) +
      (2 / (h ^ 2 * A)) * (-2 * m / σ ^ 3 + E₂) * (h₀ * (h₀ - h) * A) +
      (1 / (h ^ 2 * A)) * (4 / σ ^ 2 - 16 * m / σ ^ 3 + E₃) * (h₀ * (h₀ - h) * A) =
    (h₀ / h - 1) * (-12 * m / σ ^ 3 + (2 * E₁ + 2 * E₂ + E₃)) +
      (h₀ / h - 1) ^ 2 * (4 / σ ^ 2 - 20 * m / σ ^ 3 + (2 * E₂ + E₃)) := by
  field_simp [hh, hA]; ring

/-- Quotient-ODE Poincaré algebra inequality for $\frac{d}{dt}(h_0 / h)$. -/
theorem quotient_h0_h_poincare_algebra {d h h₀ A σ m E₁ E₂ E₃ : ℝ}
    (hh : 0 < h) (hA : 0 < A)
    (hd : d ≤ (-2 / (h ^ 2 * A)) * (2 / σ ^ 2 - 4 * m / σ ^ 3 - E₁) * (h * (h₀ - h) * A) +
      (2 / (h ^ 2 * A)) * (-2 * m / σ ^ 3 + E₂) * (h₀ * (h₀ - h) * A) +
      (1 / (h ^ 2 * A)) * (4 / σ ^ 2 - 16 * m / σ ^ 3 + E₃) * (h₀ * (h₀ - h) * A)) :
    d ≤ (h₀ / h - 1) * (-12 * m / σ ^ 3 + (2 * E₁ + 2 * E₂ + E₃)) +
      (h₀ / h - 1) ^ 2 * (4 / σ ^ 2 - 20 * m / σ ^ 3 + (2 * E₂ + E₃)) := by
  rwa [quotient_h0_h_poincare_eq hh.ne' hA.ne'] at hd

/-- Absorbing the error and quadratic terms in $\frac{d}{dt}(h_0 / h)$ to obtain linear decay. -/
theorem quotient_h0_h_decay_ineq {d h h₀ σ m E₁ E₂ E₃ δ Kq ε : ℝ}
    (hh : 0 < h) (hle : h ≤ h₀)
    (hd : d ≤ (h₀ / h - 1) * (-12 * m / σ ^ 3 + (2 * E₁ + 2 * E₂ + E₃)) +
      (h₀ / h - 1) ^ 2 * (4 / σ ^ 2 - 20 * m / σ ^ 3 + (2 * E₂ + E₃)))
    (hsmall : h₀ / h - 1 ≤ δ) (hKq_nn : 0 ≤ Kq)
    (hquad : 4 / σ ^ 2 - 20 * m / σ ^ 3 + (2 * E₂ + E₃) ≤ Kq)
    (habsorb : (2 * E₁ + 2 * E₂ + E₃) + δ * Kq ≤ ε * m / σ ^ 3) :
    d ≤ (h₀ / h - 1) * (-(12 - ε) * m / σ ^ 3) := by
  set y : ℝ := h₀ / h - 1
  have hy_nn : 0 ≤ y := by simp only [y]; linarith [(one_le_div hh).mpr hle]
  have h1 : y ^ 2 * (4 / σ ^ 2 - 20 * m / σ ^ 3 + (2 * E₂ + E₃)) ≤ y * (δ * Kq) :=
    calc y ^ 2 * (4 / σ ^ 2 - 20 * m / σ ^ 3 + (2 * E₂ + E₃))
        ≤ y ^ 2 * Kq := mul_le_mul_of_nonneg_left hquad (sq_nonneg y)
      _ = y * (y * Kq) := by ring
      _ ≤ y * (δ * Kq) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsmall hKq_nn) hy_nn
  calc d ≤ y * (-12 * m / σ ^ 3 + ((2 * E₁ + 2 * E₂ + E₃) + δ * Kq)) := by linarith
    _ ≤ y * (-12 * m / σ ^ 3 + ε * m / σ ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hy_nn
    _ = y * (-(12 - ε) * m / σ ^ 3) := by ring

/-- Exponential decay Grönwall step for $q'(t) \le -\alpha (q(t) - 1)$ on $[t_0, \infty)$. -/
theorem quotient_h0_h_exp_decay {q q' : ℝ → ℝ} {t₀ α : ℝ}
    (hderiv : ∀ t ≥ t₀, HasDerivAt q (q' t) t)
    (hineq : ∀ t ≥ t₀, q' t ≤ -α * (q t - 1))
    {t : ℝ} (ht : t₀ ≤ t) :
    q t - 1 ≤ (q t₀ - 1) * Real.exp (-α * (t - t₀)) :=
  TauCeti.le_mul_exp_of_hasDerivAt_le_mul (u := fun s ↦ q s - 1) (u' := q')
    (a := t₀) (b := t) (K := -α)
    (fun s hs ↦ (hderiv s hs.1).sub_const 1)
    (fun s hs ↦ hineq s hs.1) t ⟨ht, le_rfl⟩

end QuotientPoincareAlgebra

/-! ### 6. Huisken–Yau CMC uniqueness and center-of-mass transfer -/

section CMCUniquenessTransfer

/-- **Huisken--Yau CMC uniqueness transfer.** Any limit surface `sLim` in `IsCMC` lying in
$\mathcal{B}_\sigma(B_1, B_2, B_3)$ equals the Huisken--Yau CMC surface `sHY` and shares its
center of mass. -/
theorem cmc_uniqueness_transfer {S Z : Type*} {Y : S → Type*}
    {σ B₁ B₂ B₃ : ℝ}
    {pos : ∀ s : S, Y s → EuclideanSpace ℝ (Fin 3)}
    {normTracelessA normGradTracelessA : ∀ s : S, Y s → ℝ}
    {IsCMC : S → Prop} (centerOfMass : S → Z) {sHY sLim : S}
    (huniq : ∀ s₁ s₂ : S, IsCMC s₁ →
      InCircularDomain σ B₁ B₂ B₃ (pos s₁) (normTracelessA s₁) (normGradTracelessA s₁) →
      IsCMC s₂ →
      InCircularDomain σ B₁ B₂ B₃ (pos s₂) (normTracelessA s₂) (normGradTracelessA s₂) →
      s₁ = s₂)
    (hHY_cmc : IsCMC sHY)
    (hHY_dom : InCircularDomain σ B₁ B₂ B₃ (pos sHY) (normTracelessA sHY)
      (normGradTracelessA sHY))
    (hLim_cmc : IsCMC sLim)
    (hLim_dom : InCircularDomain σ B₁ B₂ B₃ (pos sLim) (normTracelessA sLim)
      (normGradTracelessA sLim)) :
    sLim = sHY ∧ centerOfMass sLim = centerOfMass sHY := by
  have heq : sLim = sHY := huniq sLim sHY hLim_cmc hLim_dom hHY_cmc hHY_dom
  exact ⟨heq, congrArg centerOfMass heq⟩

/-- **Asymptotic center-of-mass transfer along a CMC foliation.** -/
theorem cmc_foliation_centerOfMass_tendsto {S : Type*} {Y : S → Type*}
    {B₁ B₂ B₃ σ₀ : ℝ}
    {pos : ∀ s : S, Y s → EuclideanSpace ℝ (Fin 3)}
    {normTracelessA normGradTracelessA : ∀ s : S, Y s → ℝ}
    {IsCMC : ℝ → S → Prop} (centerOfMass : S → EuclideanSpace ℝ (Fin 3))
    {sHY sLim : ℝ → S} {c : EuclideanSpace ℝ (Fin 3)}
    (huniq : ∀ σ ≥ σ₀, ∀ s₁ s₂ : S, IsCMC σ s₁ →
      InCircularDomain σ B₁ B₂ B₃ (pos s₁) (normTracelessA s₁) (normGradTracelessA s₁) →
      IsCMC σ s₂ →
      InCircularDomain σ B₁ B₂ B₃ (pos s₂) (normTracelessA s₂) (normGradTracelessA s₂) →
      s₁ = s₂)
    (hHY : ∀ σ ≥ σ₀, IsCMC σ (sHY σ) ∧
      InCircularDomain σ B₁ B₂ B₃ (pos (sHY σ)) (normTracelessA (sHY σ))
        (normGradTracelessA (sHY σ)))
    (hLim : ∀ σ ≥ σ₀, IsCMC σ (sLim σ) ∧
      InCircularDomain σ B₁ B₂ B₃ (pos (sLim σ)) (normTracelessA (sLim σ))
        (normGradTracelessA (sLim σ)))
    (htend : Tendsto (fun σ ↦ centerOfMass (sHY σ)) atTop (𝓝 c)) :
    Tendsto (fun σ ↦ centerOfMass (sLim σ)) atTop (𝓝 c) := by
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop σ₀] with σ hσ
  exact (cmc_uniqueness_transfer centerOfMass (huniq σ hσ) (hHY σ hσ).1 (hHY σ hσ).2
    (hLim σ hσ).1 (hLim σ hσ).2).2.symm

end CMCUniquenessTransfer

end TauCeti.Manifold

end
