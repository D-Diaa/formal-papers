module

public import PaperLib.Analysis.EllipticBoundaryContinuity.Barrier
public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorCone

import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorSphere
import PaperLib.Analysis.EllipticBoundaryContinuity.Modulus.Comparison
import TauCeti.Analysis.PDE.Perron.Poisson

/-!
# Exterior-Sphere and Exterior-Cone Boundary Regularity and Dirichlet Solvability

This module combines Bouligand's two-barrier comparison and two-scale Hölder interpolation
(`Modulus.Comparison`) with the universal radial negative-power barriers on exterior-sphere and
convex domains (`ExteriorSphere`) and the Miller–Lieberman angular-exponential conical barriers
(`ExteriorCone`) to establish quantitative boundary Lipschitz and Hölder estimates for
variable-coefficient non-divergence operators `ℒ_{a,b,c}` (`c ≤ 0`), as well as global classical
Dirichlet solvability and uniqueness for Laplace's and Poisson's equations on bounded exterior-cone
domains, including the non-convex planar L-shaped disk `TauCeti.PDE.planarLShapedDisk`.

## Main declarations

* `TauCeti.PDE.exists_abs_sub_le_mul_norm_sub_of_exterior_sphere`,
  `TauCeti.PDE.exists_abs_sub_le_mul_rpow_of_exterior_sphere`,
  `TauCeti.PDE.exists_abs_sub_le_mul_norm_sub_of_convex_isOpen`,
  `TauCeti.PDE.exists_abs_sub_le_mul_rpow_of_convex_isOpen`: quantitative boundary Lipschitz and
  `α / (1 + α)`-Hölder estimates under exterior spheres and on convex open domains.
* `TauCeti.PDE.exists_isStrongEllipticBarrier_coneBarrier`: Miller–Lieberman rescaled strong
  elliptic barrier `(c₀ ρ₁^(p - 2))⁻¹ • w` on `Ω ∩ ball ξ ρ₁` and scale-invariant elliptic
  barriers `r^(-p) • w` on `Ω ∩ ball ξ r` (`r ∈ (0, ρ₁]`) when `ξ ∉ Ω`.
* `TauCeti.PDE.exists_boundary_holder_of_hasExteriorConeAt`: universal boundary `p`-Hölder and
  `α p / (α + p)`-Hölder estimates for variable-coefficient non-divergence operators at an
  exterior-cone frontier point in dimension `n ≥ 2`.
* `TauCeti.PDE.exists_isBarrier_of_hasExteriorConeAt`,
  `TauCeti.PDE.existsUnique_harmonic_dirichlet_of_exterior_cone`,
  `TauCeti.PDE.existsUnique_poisson_dirichlet_of_exterior_cone`: global superharmonic Perron
  barriers and unique classical solvability of the harmonic and Poisson Dirichlet problems on
  bounded open exterior-cone domains in `ℝⁿ` (`n ≥ 2`), with concrete non-convex instantiations
  `TauCeti.PDE.existsUnique_harmonic_dirichlet_planarLShapedDisk`,
  `TauCeti.PDE.existsUnique_poisson_dirichlet_planarLShapedDisk`, and
  `TauCeti.PDE.exists_modulus_and_dirichlet_witnesses_fin_two`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian Matrix Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

/-! ### Quantitative boundary Lipschitz and Hölder estimates under exterior spheres -/

section ExteriorSphereRegularity

variable {n : ℕ}

/-- Packaging `strong_radialPowerBarrier` on `Ω ∩ ball ξ (R / 2)` as an `IsStrongEllipticBarrier`
with its linear upper bound and spherical collar lower bound. -/
private lemma strong_radialPowerBarrier_packaged
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ y : EuclideanSpace ℝ (Fin n)} {R lam T β : ℝ}
    (hR : 0 < R) (hξy : ‖ξ - y‖ = R) (hΩ : ∀ x ∈ closure Ω, R ≤ ‖x - y‖) (hlam : 0 < lam)
    (ha : ∀ x ∈ Ω ∩ ball ξ (R / 2),
      (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
        (a x).trace ≤ T ∧ ‖b x‖ ≤ β) :
    let r₀ := R / 2
    let q := exteriorSphereExponent R lam T β
    let y₀ := interpolatedPole ξ y (1 / 2)
    let C₀ := (4 * r₀ ^ 2) ^ (q + 1) / (2 * q * lam)
    let W := fun x ↦ C₀ * radialPowerBarrier r₀ q y₀ x
    IsStrongEllipticBarrier (Ω ∩ ball ξ r₀) a b ξ W ∧
      (∀ x ∈ closure (Ω ∩ ball ξ r₀), W x ≤ 2 * q * C₀ * r₀ ^ (-2 * q - 1) * ‖x - ξ‖) ∧
      ∀ z ∈ closure (Ω ∩ ball ξ r₀) \ ball ξ r₀,
        (q * C₀ / 2) * (2 / 3) ^ (q + 1) * (r₀ ^ 2) ^ (-q - 1) * r₀ ^ 2 ≤ W z := by
  intro r₀ q y₀ C₀ W
  obtain ⟨_, _, hW_c2, hW_cont, hW_zero, hW_pos, hW_lip, hW_quad, hW_op⟩ :=
    strong_radialPowerBarrier hR hξy hΩ hlam ha
  have hr₀_pos : 0 < r₀ := half_pos hR
  have hcl_sub : closure (Ω ∩ ball ξ r₀) ⊆ closure Ω := closure_mono inter_subset_left
  refine ⟨isStrongEllipticBarrier_iff.mpr ⟨hW_c2.mono inter_subset_left,
    hW_cont.mono hcl_sub, hW_zero, fun x hx hne ↦ hW_pos x (hcl_sub hx) hne, hW_op⟩,
    fun x hx ↦ hW_lip x (hcl_sub hx), fun z hz ↦ ?_⟩
  have hzr : r₀ ≤ ‖z - ξ‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz.2)
  exact hW_quad r₀ ⟨hr₀_pos.le, le_rfl⟩ z (hcl_sub hz.1) hzr

/-- Packaging `scale_invariant_radialPowerBarrier` on `Ω ∩ ball ξ δ` as an `IsEllipticBarrier`. -/
private lemma scale_invariant_radialPowerBarrier_packaged
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ y : EuclideanSpace ℝ (Fin n)} {R lam T β δ : ℝ}
    (hR : 0 < R) (hξy : ‖ξ - y‖ = R) (hΩ : ∀ x ∈ closure Ω, R ≤ ‖x - y‖) (hlam : 0 < lam)
    (ha : ∀ x ∈ Ω ∩ ball ξ (R / 2),
      (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
        (a x).trace ≤ T ∧ ‖b x‖ ≤ β)
    (hδ : δ ∈ Ioc 0 (R / 2)) :
    let q := exteriorSphereExponent R lam T β
    let y_δ := interpolatedPole ξ y (δ / R)
    let w_δ := fun x ↦ (δ ^ 2) ^ q * radialPowerBarrier δ q y_δ x
    IsEllipticBarrier (Ω ∩ ball ξ δ) a b ξ w_δ ∧
      0 < 1 - (2 / 3 : ℝ) ^ q ∧
      (∀ x ∈ closure (Ω ∩ ball ξ δ), w_δ x ≤ (2 * q / δ) * ‖x - ξ‖) ∧
      ∀ z ∈ closure (Ω ∩ ball ξ δ) ∩ sphere ξ δ, 1 - (2 / 3) ^ q ≤ w_δ z := by
  intro q y_δ w_δ
  obtain ⟨_, _, hw_c2, hw_cont, hw_zero, hw_pos, hw_lip, hw_col, hc_pos, hw_op⟩ :=
    scale_invariant_radialPowerBarrier hR hξy hΩ hlam ha hδ
  have hcl_sub : closure (Ω ∩ ball ξ δ) ⊆ closure Ω := closure_mono inter_subset_left
  refine ⟨isEllipticBarrier_iff.mpr ⟨hw_c2.mono inter_subset_left, hw_cont.mono hcl_sub,
    hw_zero, fun x hx hne ↦ hw_pos x (hcl_sub hx) hne, hw_op⟩, hc_pos,
    fun x hx ↦ (hw_lip x (hcl_sub hx)).2, fun z hz ↦ ?_⟩
  have hzd : δ ≤ ‖z - ξ‖ := (by simpa [mem_sphere, dist_eq_norm] using hz.2 : ‖z - ξ‖ = δ).ge
  exact hw_col z (hcl_sub hz.1) hzd

/-- **Boundary Lipschitz estimate under an exterior sphere.** Given parameters `R > 0`, `lam > 0`,
`T`, `β`, `γ_c ≥ 0`, `M ≥ 0`, `F ≥ 0`, and `u₀ ≥ 0`, there exists an explicit constant `C_L ≥ 0`
depending only on `(R, lam, T, β, γ_c, M, F, u₀)` such that for any open `Ω ⊆ ℝⁿ`, exterior sphere
`(y, R)` touching `ξ ∈ frontier Ω`, operator `(a, b, c)` on `Ω ∩ ball ξ (R / 2)` with lower
ellipticity `lam`, trace `≤ T`, drift `≤ β`, `-γ_c ≤ c ≤ 0`, and solution `u` with
`|u ξ| ≤ u₀`, `|u - u ξ| ≤ M`, `|ℒ_{a,b,c} u| ≤ F`, and `u = u ξ` on `frontier Ω ∩ ball ξ (R / 2)`,
one has `|u x - u ξ| ≤ C_L * ‖x - ξ‖` on `closure (Ω ∩ ball ξ (R / 2))`. -/
theorem exists_abs_sub_le_mul_norm_sub_of_exterior_sphere
    {R lam T β γ_c M F u₀ : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hγc : 0 ≤ γ_c) (hM : 0 ≤ M) (hF : 0 ≤ F) (hu₀ : 0 ≤ u₀) :
    ∃ C_L ≥ 0,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ y : EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ},
        IsOpen Ω → ξ ∈ frontier Ω → ‖ξ - y‖ = R → (∀ x ∈ closure Ω, R ≤ ‖x - y‖) →
        (∀ x ∈ Ω ∩ ball ξ (R / 2),
          (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
            (a x).trace ≤ T ∧ ‖b x‖ ≤ β ∧ -γ_c ≤ c x ∧ c x ≤ 0) →
        ContinuousOn u (closure (Ω ∩ ball ξ (R / 2))) →
        ContDiffOn ℝ 2 u (Ω ∩ ball ξ (R / 2)) →
        |u ξ| ≤ u₀ →
        (∀ x ∈ closure (Ω ∩ ball ξ (R / 2)), |u x - u ξ| ≤ M) →
        (∀ x ∈ Ω ∩ ball ξ (R / 2), |nonDivergenceOp a b c u x| ≤ F) →
        (∀ z ∈ frontier Ω ∩ ball ξ (R / 2), u z = u ξ) →
        ∀ x ∈ closure (Ω ∩ ball ξ (R / 2)), |u x - u ξ| ≤ C_L * ‖x - ξ‖ := by
  set r₀ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  set q := exteriorSphereExponent R lam T β
  have hq : 0 < q := exteriorSphereExponent_pos R lam T β
  set C₀ := (4 * r₀ ^ 2) ^ (q + 1) / (2 * q * lam)
  have hC₀ : 0 < C₀ := by positivity
  set C_W := 2 * q * C₀ * r₀ ^ (-2 * q - 1)
  have hCW : 0 < C_W := by positivity
  set m := (q * C₀ / 2) * (2 / 3) ^ (q + 1) * (r₀ ^ 2) ^ (-q - 1) * r₀ ^ 2
  have hm : 0 < m := by positivity
  set C_L := (M / m + F + γ_c * u₀) * C_W
  have hCL_nn : 0 ≤ C_L :=
    mul_nonneg (add_nonneg (add_nonneg (div_nonneg hM hm.le) hF) (mul_nonneg hγc hu₀)) hCW.le
  refine ⟨C_L, hCL_nn,
    fun {Ω ξ y a b c u} hΩ hξ hξy hΩ_ext ha_all hu_cont hu_c2 huξ huM huF hu_zero x hx ↦ ?_⟩
  have ha_bar : ∀ z ∈ Ω ∩ ball ξ (R / 2),
      (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a z).toQuadraticForm' η) ∧
        (a z).trace ≤ T ∧ ‖b z‖ ≤ β :=
    fun z hz ↦ ⟨(ha_all z hz).1, (ha_all z hz).2.1, (ha_all z hz).2.2.1⟩
  have ha_nn : ∀ z ∈ Ω ∩ ball ξ r₀, ∀ η : EuclideanSpace ℝ (Fin n),
      0 ≤ (a z).toQuadraticForm' η :=
    fun z hz η ↦ (mul_nonneg hlam.le (sq_nonneg ‖η‖)).trans ((ha_all z hz).1 η)
  have hc_bd : ∀ z ∈ Ω ∩ ball ξ r₀, -γ_c ≤ c z ∧ c z ≤ 0 :=
    fun z hz ↦ ⟨(ha_all z hz).2.2.2.1, (ha_all z hz).2.2.2.2⟩
  obtain ⟨hW_bar, hW_lip, hW_col⟩ := strong_radialPowerBarrier_packaged hR hξy hΩ_ext hlam ha_bar
  have hcomp := abs_sub_le_of_isStrongEllipticBarrier hΩ hξ ha_nn hγc hc_bd hu_cont hu_c2
    hM huM hF huF hW_bar hr₀ le_rfl hm le_rfl
    (fun z hz ↦ by simp [hu_zero z hz]) hW_col x hx
  rw [zero_add] at hcomp
  have hW_nonneg : 0 ≤ (C₀ * radialPowerBarrier r₀ q (interpolatedPole ξ y (1 / 2)) x) :=
    hW_bar.nonneg x hx
  have hcoeff_le : M / m + F + γ_c * |u ξ| ≤ M / m + F + γ_c * u₀ := by
    linarith [mul_le_mul_of_nonneg_left huξ hγc]
  have hcoeff_nn : 0 ≤ M / m + F + γ_c * u₀ :=
    add_nonneg (add_nonneg (div_nonneg hM hm.le) hF) (mul_nonneg hγc hu₀)
  calc |u x - u ξ|
      ≤ (M / m + F + γ_c * |u ξ|) *
          (C₀ * radialPowerBarrier r₀ q (interpolatedPole ξ y (1 / 2)) x) := hcomp
    _ ≤ (M / m + F + γ_c * u₀) *
          (C₀ * radialPowerBarrier r₀ q (interpolatedPole ξ y (1 / 2)) x) :=
        mul_le_mul_of_nonneg_right hcoeff_le hW_nonneg
    _ ≤ (M / m + F + γ_c * u₀) * (C_W * ‖x - ξ‖) :=
        mul_le_mul_of_nonneg_left (hW_lip x hx) hcoeff_nn
    _ = C_L * ‖x - ξ‖ := by dsimp only [C_L]; ring

/-- **Boundary `α / (1 + α)`-Hölder estimate under an exterior sphere.** Given parameters `R > 0`,
`lam > 0`, `T`, `β`, `γ_c ≥ 0`, `M ≥ 0`, `F ≥ 0`, `L ≥ 0`, `α > 0`, and `u₀ ≥ 0`, there exists an
explicit constant `C_* ≥ 0` depending only on `(R, lam, T, β, γ_c, M, F, L, α, u₀)` such that any
solution `u` satisfying `|u z - u ξ| ≤ L * ‖z - ξ‖ ^ α` on `frontier Ω ∩ closedBall ξ (R / 2)`
obeys `|u x - u ξ| ≤ C_* * ‖x - ξ‖ ^ (α / (1 + α))` on `closure (Ω ∩ ball ξ (R / 2))` (and when
`α ≤ 1`, the exponent `α / (1 + α)` lies in `(0, 1 / 2]`). -/
theorem exists_abs_sub_le_mul_rpow_of_exterior_sphere
    {R lam T β γ_c M F L α u₀ : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hγc : 0 ≤ γ_c) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hL : 0 ≤ L) (hα : 0 < α) (hu₀ : 0 ≤ u₀) :
    ∃ CStar ≥ 0,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ y : EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ},
        IsOpen Ω → ξ ∈ frontier Ω → ‖ξ - y‖ = R → (∀ x ∈ closure Ω, R ≤ ‖x - y‖) →
        (∀ x ∈ Ω ∩ ball ξ (R / 2),
          (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
            (a x).trace ≤ T ∧ ‖b x‖ ≤ β ∧ -γ_c ≤ c x ∧ c x ≤ 0) →
        ContinuousOn u (closure (Ω ∩ ball ξ (R / 2))) →
        ContDiffOn ℝ 2 u (Ω ∩ ball ξ (R / 2)) →
        |u ξ| ≤ u₀ →
        (∀ x ∈ closure (Ω ∩ ball ξ (R / 2)), |u x - u ξ| ≤ M) →
        (∀ x ∈ Ω ∩ ball ξ (R / 2), |nonDivergenceOp a b c u x| ≤ F) →
        (∀ z ∈ frontier Ω ∩ closedBall ξ (R / 2), |u z - u ξ| ≤ L * ‖z - ξ‖ ^ α) →
        ∀ x ∈ closure (Ω ∩ ball ξ (R / 2)),
          |u x - u ξ| ≤ CStar * ‖x - ξ‖ ^ (α / (1 + α)) := by
  set r₀ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  set q := exteriorSphereExponent R lam T β
  have hq : 0 < q := exteriorSphereExponent_pos R lam T β
  set C₀ := (4 * r₀ ^ 2) ^ (q + 1) / (2 * q * lam)
  have hC₀ : 0 < C₀ := by positivity
  set C_W := 2 * q * C₀ * r₀ ^ (-2 * q - 1)
  have hCW : 0 < C_W := by positivity
  set m₁ := 1 - (2 / 3 : ℝ) ^ q
  have hm₁ : 0 < m₁ := sub_pos.mpr (Real.rpow_lt_one (by positivity) (by norm_num) hq)
  set μ := α * 1 / (α + 1)
  have hμ_eq : μ = α / (1 + α) := by dsimp only [μ]; ring
  set CStar := max (M * r₀ ^ (-μ))
    (L * r₀ ^ (α ^ 2 / (α + 1)) + (2 * q * M / m₁) * r₀ ^ (-μ) +
      (F + γ_c * u₀) * C_W * r₀ ^ (1 ^ 2 / (α + 1)))
  have hCStar_nn : 0 ≤ CStar := le_max_of_le_left (mul_nonneg hM (Real.rpow_nonneg hr₀.le _))
  refine ⟨CStar, hCStar_nn,
    fun {Ω ξ y a b c u} hΩ hξ hξy hΩ_ext ha_all hu_cont hu_c2 huξ huM huF hu_hol x hx ↦ ?_⟩
  rw [← hμ_eq]
  have ha_bar : ∀ z ∈ Ω ∩ ball ξ (R / 2),
      (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a z).toQuadraticForm' η) ∧
        (a z).trace ≤ T ∧ ‖b z‖ ≤ β :=
    fun z hz ↦ ⟨(ha_all z hz).1, (ha_all z hz).2.1, (ha_all z hz).2.2.1⟩
  have ha_nn : ∀ z ∈ Ω ∩ ball ξ r₀, ∀ η : EuclideanSpace ℝ (Fin n),
      0 ≤ (a z).toQuadraticForm' η :=
    fun z hz η ↦ (mul_nonneg hlam.le (sq_nonneg ‖η‖)).trans ((ha_all z hz).1 η)
  have hc_bd : ∀ z ∈ Ω ∩ ball ξ r₀, -γ_c ≤ c z ∧ c z ≤ 0 :=
    fun z hz ↦ ⟨(ha_all z hz).2.2.2.1, (ha_all z hz).2.2.2.2⟩
  obtain ⟨hW_bar, hW_lip, _⟩ := strong_radialPowerBarrier_packaged hR hξy hΩ_ext hlam ha_bar
  exact abs_sub_le_rpow_of_two_scale_barriers hΩ hξ hr₀ ha_nn hγc hc_bd hu_cont hu_c2
    huξ hu₀ hM huM hF huF hL hα zero_lt_one hu_hol hCW.le hW_bar
    (fun z hz ↦ by simpa only [Real.rpow_one] using hW_lip z hz) hm₁
    (fun δ hδ ↦ by
      obtain ⟨hwδ_bar, _, hwδ_lip, hwδ_sph⟩ :=
        scale_invariant_radialPowerBarrier_packaged hR hξy hΩ_ext hlam ha_bar hδ
      refine ⟨_, hwδ_bar, fun z hz ↦ ?_, hwδ_sph⟩
      rw [Real.rpow_one]
      exact (hwδ_lip z hz).trans_eq (by ring)) x hx

/-- **Convex-domain boundary Lipschitz specialization.** At every frontier point `ξ` of a convex
open set `Ω ⊆ ℝⁿ` and for every reference radius `R > 0`, locally constant boundary data yields a
linear boundary Lipschitz modulus with constant depending only on
`(R, lam, T, β, γ_c, M, F, u₀)`. -/
theorem exists_abs_sub_le_mul_norm_sub_of_convex_isOpen
    {R lam T β γ_c M F u₀ : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hγc : 0 ≤ γ_c) (hM : 0 ≤ M) (hF : 0 ≤ F) (hu₀ : 0 ≤ u₀) :
    ∃ C_L ≥ 0,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ},
        Convex ℝ Ω → IsOpen Ω → ξ ∈ frontier Ω →
        (∀ x ∈ Ω ∩ ball ξ (R / 2),
          (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
            (a x).trace ≤ T ∧ ‖b x‖ ≤ β ∧ -γ_c ≤ c x ∧ c x ≤ 0) →
        ContinuousOn u (closure (Ω ∩ ball ξ (R / 2))) →
        ContDiffOn ℝ 2 u (Ω ∩ ball ξ (R / 2)) →
        |u ξ| ≤ u₀ →
        (∀ x ∈ closure (Ω ∩ ball ξ (R / 2)), |u x - u ξ| ≤ M) →
        (∀ x ∈ Ω ∩ ball ξ (R / 2), |nonDivergenceOp a b c u x| ≤ F) →
        (∀ z ∈ frontier Ω ∩ ball ξ (R / 2), u z = u ξ) →
        ∀ x ∈ closure (Ω ∩ ball ξ (R / 2)), |u x - u ξ| ≤ C_L * ‖x - ξ‖ := by
  obtain ⟨C_L, hCL, hmain⟩ :=
    exists_abs_sub_le_mul_norm_sub_of_exterior_sphere (n := n) hR hlam hγc hM hF hu₀
  refine ⟨C_L, hCL,
    fun {Ω ξ a b c u} hconv hΩ hξ ha hu_cont hu_c2 huξ huM huF hu_zero x hx ↦ ?_⟩
  obtain ⟨y, hξy, hyΩ⟩ := exists_exterior_sphere_of_convex_isOpen hconv hΩ hξ hR.le
  have hyΩ_norm : ∀ z ∈ closure Ω, R ≤ ‖z - y‖ := fun z hz ↦
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [hyΩ z hz, sq_nonneg ‖z - ξ‖])
  exact hmain hΩ hξ hξy hyΩ_norm ha hu_cont hu_c2 huξ huM huF hu_zero x hx

/-- **Convex-domain boundary Hölder specialization.** At every frontier point `ξ` of a convex open
set `Ω ⊆ ℝⁿ` and for every reference radius `R > 0`, `α`-Hölder boundary data yields an explicit
`α / (1 + α)`-Hölder boundary modulus. -/
theorem exists_abs_sub_le_mul_rpow_of_convex_isOpen
    {R lam T β γ_c M F L α u₀ : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hγc : 0 ≤ γ_c) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hL : 0 ≤ L) (hα : 0 < α) (hu₀ : 0 ≤ u₀) :
    ∃ CStar ≥ 0,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ},
        Convex ℝ Ω → IsOpen Ω → ξ ∈ frontier Ω →
        (∀ x ∈ Ω ∩ ball ξ (R / 2),
          (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
            (a x).trace ≤ T ∧ ‖b x‖ ≤ β ∧ -γ_c ≤ c x ∧ c x ≤ 0) →
        ContinuousOn u (closure (Ω ∩ ball ξ (R / 2))) →
        ContDiffOn ℝ 2 u (Ω ∩ ball ξ (R / 2)) →
        |u ξ| ≤ u₀ →
        (∀ x ∈ closure (Ω ∩ ball ξ (R / 2)), |u x - u ξ| ≤ M) →
        (∀ x ∈ Ω ∩ ball ξ (R / 2), |nonDivergenceOp a b c u x| ≤ F) →
        (∀ z ∈ frontier Ω ∩ closedBall ξ (R / 2), |u z - u ξ| ≤ L * ‖z - ξ‖ ^ α) →
        ∀ x ∈ closure (Ω ∩ ball ξ (R / 2)),
          |u x - u ξ| ≤ CStar * ‖x - ξ‖ ^ (α / (1 + α)) := by
  obtain ⟨CStar, hCStar, hmain⟩ :=
    exists_abs_sub_le_mul_rpow_of_exterior_sphere (n := n) hR hlam hγc hM hF hL hα hu₀
  refine ⟨CStar, hCStar,
    fun {Ω ξ a b c u} hconv hΩ hξ ha hu_cont hu_c2 huξ huM huF hu_hol x hx ↦ ?_⟩
  obtain ⟨y, hξy, hyΩ⟩ := exists_exterior_sphere_of_convex_isOpen hconv hΩ hξ hR.le
  have hyΩ_norm : ∀ z ∈ closure Ω, R ≤ ‖z - y‖ := fun z hz ↦
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [hyΩ z hz, sq_nonneg ‖z - ξ‖])
  exact hmain hΩ hξ hξy hyΩ_norm ha hu_cont hu_c2 huξ huM huF hu_hol x hx

end ExteriorSphereRegularity

/-! ### Boundary Hölder regularity and classical Dirichlet solvability under exterior cones -/

section ExteriorConeRegularity

/-- **Miller–Lieberman rescaled strong and scale-invariant conical elliptic barriers (`n ≥ 2`).**
Given `2 ≤ n`, `0 < lam ≤ Lam`, `0 ≤ β`, `κ < 1`, and `0 < ρ`, there exist universal constants
`γ > 0`, `K ≥ exp γ + 1`, `p ∈ (0, 1)`, `ρ₁ ∈ (0, ρ]`, and `c₀ > 0` such that whenever `Ω ⊆ ℝⁿ`
satisfies `HasExteriorConeAt Ω ξ ν κ ρ` with `ξ ∉ Ω` and `(a, b)` is uniformly elliptic with
`(lam, Lam)` and drift `‖b‖ ≤ β` on `Ω ∩ ball ξ ρ₁`:
1. `(c₀ * ρ₁ ^ (p - 2))⁻¹ • coneBarrier ν γ K p ξ` is a strong elliptic barrier at `ξ` relative to
   `Ω ∩ ball ξ ρ₁` for `(a, b)`;
2. for every `r ∈ (0, ρ₁]`, `r ^ (-p) • coneBarrier ν γ K p ξ` is an elliptic barrier at `ξ`
   relative to `Ω ∩ ball ξ r` for `(a, b)` taking values `≥ 1` on `sphere ξ r`. -/
theorem exists_isStrongEllipticBarrier_coneBarrier {n : ℕ} (hn : 2 ≤ n)
    {lam Lam β κ ρ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ : 0 ≤ β)
    (hκ : κ < 1) (hρ : 0 < ρ) :
    ∃ γ > 0, ∃ K ≥ Real.exp γ + 1, ∃ p ∈ Ioo (0 : ℝ) 1,
      ∃ ρ₁ ∈ Ioc (0 : ℝ) ρ, ∃ c₀ > 0,
        ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ ν : EuclideanSpace ℝ (Fin n)}
          {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
          {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
          ξ ∉ Ω →
          HasExteriorConeAt Ω ξ ν κ ρ →
          UniformlyEllipticOn (Ω ∩ ball ξ ρ₁) a lam Lam →
          (∀ x ∈ Ω ∩ ball ξ ρ₁, ‖b x‖ ≤ β) →
          IsStrongEllipticBarrier (Ω ∩ ball ξ ρ₁) a b ξ
            ((c₀ * ρ₁ ^ (p - 2))⁻¹ • coneBarrier ν γ K p ξ) ∧
          ∀ r ∈ Ioc (0 : ℝ) ρ₁,
            IsEllipticBarrier (Ω ∩ ball ξ r) a b ξ
              (r ^ (-p) • coneBarrier ν γ K p ξ) ∧
            ∀ z ∈ sphere ξ r, 1 ≤ (r ^ (-p) • coneBarrier ν γ K p ξ) z := by
  obtain ⟨γ, hγ, K, hK, p, hp, ρ₁, hρ₁, c₀, hc₀, hsup⟩ :=
    exists_coneBarrier_strong_supersolution hn hlam hlamLam hβ hκ hρ
  refine ⟨γ, hγ, K, hK, p, hp, ρ₁, hρ₁, c₀, hc₀, fun {Ω ξ ν a b} hξ_not hcone hell hb ↦ ?_⟩
  set U := Ω ∩ ball ξ ρ₁
  have hU_sub : U ⊆ {ξ}ᶜ := fun x hx h ↦ hξ_not (h ▸ hx.1)
  set w := coneBarrier ν γ K p ξ
  set η := c₀ * ρ₁ ^ (p - 2)
  have hη : 0 < η := mul_pos hc₀ (Real.rpow_pos_of_pos hρ₁.1 _)
  have hw_c2 : ContDiffOn ℝ 2 w U :=
    (contDiffOn_coneBarrier_compl_singleton (k := 2) ν γ K p ξ).mono hU_sub
  have hw_cont : ContinuousOn w (closure U) :=
    (continuous_coneBarrier hcone.norm_eq_one γ K hp.1 ξ).continuousOn
  have hw_zero : w ξ = 0 := coneBarrier_self ν γ K hp.1 ξ
  have hw_pos : ∀ x ∈ closure U, x ≠ ξ → 0 < w x := fun x _ hne ↦
    coneBarrier_pos_of_ne hcone.norm_eq_one hγ hK hp.1 hne
  have hw_op : ∀ x ∈ U, nonDivergenceOp a b 0 w x ≤ -η := fun x hx ↦ by
    have h1 := hsup hcone hell hb x ⟨hx, hU_sub hx⟩
    linarith [h1.1, h1.2]
  have hW_bar : IsStrongEllipticBarrier U a b ξ (η⁻¹ • w) :=
    isStrongEllipticBarrier_inv_smul_of_le_neg hη hw_c2 hw_cont hw_zero hw_pos hw_op
  have hw_ell : IsEllipticBarrier U a b ξ w :=
    isEllipticBarrier_iff.mpr ⟨hw_c2, hw_cont, hw_zero, hw_pos,
      fun y hy ↦ (hw_op y hy).trans (by linarith)⟩
  refine ⟨hW_bar, fun r hr ↦ ⟨(hw_ell.mono (inter_subset_inter_right Ω
    (ball_subset_ball hr.2))).const_smul (Real.rpow_pos_of_pos hr.1 (-p)), fun z hz ↦ ?_⟩⟩
  have hzr : ‖z - ξ‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
  have hlo := norm_rpow_le_coneBarrier hcone.norm_eq_one hγ hK hp.1 ξ z
  rw [hzr] at hlo
  have hmul := mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hr.1.le (-p))
  have hcancel : r ^ (-p) * r ^ p = 1 := by
    rw [← Real.rpow_add hr.1, neg_add_cancel, Real.rpow_zero]
  simpa [w, hcancel] using hmul

/-- **Universal boundary Hölder regularity at an exterior-cone point (`n ≥ 2`).** Given dimension
`2 ≤ n` and structural parameters `0 < lam ≤ Lam`, `0 ≤ β`, `κ < 1`, and `0 < ρ`, there exist
universal constants `p ∈ (0, 1)` and `ρ₁ ∈ (0, ρ]` such that on any open domain `Ω ⊆ ℝⁿ` satisfying
`HasExteriorConeAt Ω ξ ν κ ρ` at `ξ ∈ frontier Ω` and for any `(a, b, c)` uniformly elliptic with
`(lam, Lam)`, drift `‖b‖ ≤ β`, and `-γ_c ≤ c ≤ 0` on `Ω ∩ ball ξ ρ₁`:
1. locally constant boundary data (`u = u ξ` on `frontier Ω ∩ ball ξ ρ₁`) obeys a `p`-Hölder
   boundary estimate `|u x - u ξ| ≤ C * ‖x - ξ‖ ^ p`;
2. `α`-Hölder boundary data (`|u z - u ξ| ≤ L * ‖z - ξ‖ ^ α` on `frontier Ω ∩ closedBall ξ ρ₁`)
   obeys an `(α * p / (α + p))`-Hölder boundary estimate
   `|u x - u ξ| ≤ C' * ‖x - ξ‖ ^ (α * p / (α + p))`. -/
theorem exists_boundary_holder_of_hasExteriorConeAt {n : ℕ} (hn : 2 ≤ n)
    {lam Lam β κ ρ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ : 0 ≤ β)
    (hκ : κ < 1) (hρ : 0 < ρ) :
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ ρ₁ ∈ Ioc (0 : ℝ) ρ,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ ν : EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {γ_c M F : ℝ},
        IsOpen Ω → ξ ∈ frontier Ω →
        HasExteriorConeAt Ω ξ ν κ ρ →
        UniformlyEllipticOn (Ω ∩ ball ξ ρ₁) a lam Lam →
        (∀ x ∈ Ω ∩ ball ξ ρ₁, ‖b x‖ ≤ β) →
        0 ≤ γ_c → (∀ x ∈ Ω ∩ ball ξ ρ₁, -γ_c ≤ c x ∧ c x ≤ 0) →
        ContinuousOn u (closure (Ω ∩ ball ξ ρ₁)) →
        ContDiffOn ℝ 2 u (Ω ∩ ball ξ ρ₁) →
        0 ≤ M → (∀ x ∈ closure (Ω ∩ ball ξ ρ₁), |u x - u ξ| ≤ M) →
        0 ≤ F → (∀ x ∈ Ω ∩ ball ξ ρ₁, |nonDivergenceOp a b c u x| ≤ F) →
        ((∀ z ∈ frontier Ω ∩ ball ξ ρ₁, u z = u ξ) →
          ∃ C ≥ 0, ∀ x ∈ closure (Ω ∩ ball ξ ρ₁), |u x - u ξ| ≤ C * ‖x - ξ‖ ^ p) ∧
        (∀ {L α : ℝ}, 0 ≤ L → 0 < α →
          (∀ z ∈ frontier Ω ∩ closedBall ξ ρ₁, |u z - u ξ| ≤ L * ‖z - ξ‖ ^ α) →
          ∃ C' ≥ 0, ∀ x ∈ closure (Ω ∩ ball ξ ρ₁),
            |u x - u ξ| ≤ C' * ‖x - ξ‖ ^ (α * p / (α + p))) := by
  obtain ⟨γ, hγ, K, hK, p, hp, ρ₁, hρ₁, c₀, hc₀, hbar⟩ :=
    exists_isStrongEllipticBarrier_coneBarrier hn hlam hlamLam hβ hκ hρ
  refine ⟨p, hp, ρ₁, hρ₁, fun {Ω ξ ν a b c u γ_c M F} hΩ hξ hcone hell hb
    hγc hc hu_cont hu_c2 hM huM hF huF ↦ ?_⟩
  have hK_pos : 0 < K := (by positivity : 0 < Real.exp γ + 1).trans_le hK
  have hξ_not : ξ ∉ Ω := (hΩ.frontier_eq ▸ hξ).2
  obtain ⟨hW_bar, hscale⟩ := hbar hξ_not hcone hell hb
  set U := Ω ∩ ball ξ ρ₁
  set w := coneBarrier ν γ K p ξ
  set η := c₀ * ρ₁ ^ (p - 2)
  have hη : 0 < η := mul_pos hc₀ (Real.rpow_pos_of_pos hρ₁.1 _)
  set W := η⁻¹ • w
  have ha_nn : ∀ x ∈ U, ∀ ζ : EuclideanSpace ℝ (Fin n), 0 ≤ (a x).toQuadraticForm' ζ :=
    fun x hx ζ ↦ hell.quadraticForm_nonneg hx ζ
  have hW_upper : ∀ x, W x ≤ η⁻¹ * K * ‖x - ξ‖ ^ p := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_left
      (coneBarrier_le_mul_norm_rpow ν γ K p ξ x) (inv_nonneg.mpr hη.le)
    simpa [W, w, mul_assoc] using h1
  constructor
  · intro hu_zero
    set m := η⁻¹ * ρ₁ ^ p
    have hm : 0 < m := mul_pos (inv_pos.mpr hη) (Real.rpow_pos_of_pos hρ₁.1 p)
    have hW_col : ∀ z ∈ closure U \ ball ξ ρ₁, m ≤ W z := fun z hz ↦ by
      have hzr : ρ₁ ≤ ‖z - ξ‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz.2)
      have hlo := (Real.rpow_le_rpow hρ₁.1.le hzr hp.1.le).trans
        (norm_rpow_le_coneBarrier hcone.norm_eq_one hγ hK hp.1 ξ z)
      exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hη.le)
    set C := (M / m + F + γ_c * |u ξ|) * (η⁻¹ * K)
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨C, hC_nn, fun x hx ↦ ?_⟩
    have hcomp := abs_sub_le_of_isStrongEllipticBarrier hΩ hξ ha_nn hγc hc hu_cont hu_c2
      hM huM hF huF hW_bar hρ₁.1 le_rfl hm le_rfl
      (fun z hz ↦ by simp [hu_zero z hz]) hW_col x hx
    rw [zero_add] at hcomp
    calc |u x - u ξ|
        ≤ (M / m + F + γ_c * |u ξ|) * W x := hcomp
      _ ≤ (M / m + F + γ_c * |u ξ|) * (η⁻¹ * K * ‖x - ξ‖ ^ p) :=
          mul_le_mul_of_nonneg_left (hW_upper x) (by positivity)
      _ = C * ‖x - ξ‖ ^ p := by dsimp only [C]; ring
  · intro L α hL hα hu_hol
    set μ := α * p / (α + p)
    set C' := max (M * ρ₁ ^ (-μ))
      (L * ρ₁ ^ (α ^ 2 / (α + p)) + (K * M / 1) * ρ₁ ^ (-μ) +
        (F + γ_c * |u ξ|) * (η⁻¹ * K) * ρ₁ ^ (p ^ 2 / (α + p)))
    have hC'_nn : 0 ≤ C' := le_max_of_le_left (mul_nonneg hM (Real.rpow_nonneg hρ₁.1.le _))
    refine ⟨C', hC'_nn, abs_sub_le_rpow_of_two_scale_barriers hΩ hξ hρ₁.1 ha_nn hγc hc
      hu_cont hu_c2 le_rfl (abs_nonneg _) hM huM hF huF hL hα hp.1 hu_hol
      (by positivity) hW_bar (fun z _ ↦ hW_upper z) zero_lt_one fun δ hδ ↦ ?_⟩
    obtain ⟨hw_δ_bar, hw_δ_sph⟩ := hscale δ hδ
    refine ⟨(δ ^ (-p)) • w, hw_δ_bar, fun z _ ↦ ?_, fun z hz ↦ hw_δ_sph z hz.2⟩
    have hhi := coneBarrier_le_mul_norm_rpow ν γ K p ξ z
    have hm := mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg hδ.1.le (-p))
    calc ((δ ^ (-p)) • w) z ≤ δ ^ (-p) * (K * ‖z - ξ‖ ^ p) := hm
      _ = K * (‖z - ξ‖ ^ p * δ ^ (-p)) := by ring
      _ = K * (‖z - ξ‖ / δ) ^ p := by
          rw [Real.div_rpow (norm_nonneg _) hδ.1.le, Real.rpow_neg hδ.1.le, div_eq_mul_inv]

/-- **Global Perron barrier at an exterior-cone point (`n ≥ 2`).** Every frontier point `ξ` of an
open set `Ω ⊆ ℝⁿ` (`2 ≤ n`) satisfying `HasExteriorConeAt Ω ξ ν κ ρ` admits a global superharmonic
Perron barrier `TauCeti.IsBarrier Ω ξ W`. -/
theorem exists_isBarrier_of_hasExteriorConeAt {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ}
    (hΩ : IsOpen Ω) (hξ : ξ ∈ frontier Ω) (hcone : HasExteriorConeAt Ω ξ ν κ ρ) :
    ∃ W : EuclideanSpace ℝ (Fin n) → ℝ, TauCeti.IsBarrier Ω ξ W := by
  have hξ_not_Ω : ξ ∉ Ω := (hΩ.frontier_eq ▸ hξ).2
  obtain ⟨γ, _, K, _, p, _, ρ₁, hρ₁, c₀, _, hbar⟩ :=
    exists_isStrongEllipticBarrier_coneBarrier hn zero_lt_one le_rfl le_rfl hcone.lt_one hcone.pos
  set U := Ω ∩ ball ξ ρ₁
  have hell : UniformlyEllipticOn U (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one_one U
  have hb0 : ∀ x ∈ U, ‖(0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ 0 :=
    fun _ _ ↦ by simp
  have hstrong : IsStrongEllipticBarrier U (fun _ ↦ 1) 0 ξ
      ((c₀ * ρ₁ ^ (p - 2))⁻¹ • coneBarrier ν γ K p ξ) :=
    (hbar hξ_not_Ω hcone hell hb0).1
  have hbar_loc : TauCeti.IsBarrier U ξ ((c₀ * ρ₁ ^ (p - 2))⁻¹ • coneBarrier ν γ K p ξ) :=
    hstrong.isEllipticBarrier.isBarrier (hΩ.inter isOpen_ball)
  exact hbar_loc.exists_isBarrier_of_inter hΩ (ball_mem_nhds ξ hρ₁.1)

/-- **Classical harmonic Dirichlet solvability and uniqueness on exterior-cone domains (`n ≥ 2`).**
Let `Ω ⊆ ℝⁿ` (`2 ≤ n`) be a bounded open set satisfying a local exterior cone condition at every
frontier point. Then every continuous boundary datum `g` on `frontier Ω` admits a classical
harmonic extension `u` on `Ω`, continuous on `closure Ω` with `u = g` on `frontier Ω`, unique on
`closure Ω`. -/
theorem existsUnique_harmonic_dirichlet_of_exterior_cone {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hcone : ∀ ξ ∈ frontier Ω, ∃ ν κ ρ, HasExteriorConeAt Ω ξ ν κ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          HarmonicOnNhd v Ω → ContinuousOn v (closure Ω) → EqOn v g (frontier Ω) →
            EqOn v u (closure Ω) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by simpa using congrArg norm h⟩
  have hreg : ∀ ξ ∈ frontier Ω, ∃ w, TauCeti.IsBarrier Ω ξ w := fun ξ hξ ↦ by
    obtain ⟨ν, κ, ρ, hc⟩ := hcone ξ hξ
    exact exists_isBarrier_of_hasExteriorConeAt hn hΩ hξ hc
  obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ hb hreg hg
  refine ⟨u, hu_harm, hu_cont, hu_fr, fun v hv_harm hv_cont hv_fr x hx ↦ le_antisymm ?_ ?_⟩
  · exact hv_harm.subharmonicOn.le_of_le_frontier hΩ hb hv_cont hu_harm hu_cont
      (fun z hz ↦ (hv_fr hz).trans_le (hu_fr hz).ge) x hx
  · exact hu_harm.subharmonicOn.le_of_le_frontier hΩ hb hu_cont hv_harm hv_cont
      (fun z hz ↦ (hu_fr hz).trans_le (hv_fr hz).ge) x hx

/-- **Classical Poisson Dirichlet solvability, interior `C^{2,α}` regularity, and uniqueness on
exterior-cone domains (`n ≥ 2`).** On a bounded open set `Ω ⊆ ℝⁿ` (`2 ≤ n`) satisfying an exterior
cone condition at every frontier point, for any `0 < α < 1`, bounded locally `α`-Hölder right-hand
side `f` on `Ω`, and continuous boundary datum `g` on `frontier Ω`, there exists a `C²(Ω) ∩
C⁰(closure Ω)` solution `u` of `Δ u = f` in `Ω` and `u = g` on `frontier Ω` with locally `α`-Hölder
second derivatives in `Ω`, unique on `closure Ω`. -/
theorem existsUnique_poisson_dirichlet_of_exterior_cone {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hcone : ∀ ξ ∈ frontier Ω, ∃ ν κ ρ, HasExteriorConeAt Ω ξ ν κ ρ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfb : Bornology.IsBounded (f '' Ω))
    (hfH : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T)
    (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, Δ u x = f x) ∧
        EqOn u g (frontier Ω) ∧
        (∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) T) ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 2 v Ω → ContinuousOn v (closure Ω) → (∀ x ∈ Ω, Δ v x = f x) →
            EqOn v g (frontier Ω) → EqOn v u (closure Ω) := by
  have hreg : ∀ ξ ∈ frontier Ω, ∃ w, TauCeti.IsBarrier Ω ξ w := fun ξ hξ ↦ by
    obtain ⟨ν, κ, ρ, hc⟩ := hcone ξ hξ
    exact exists_isBarrier_of_hasExteriorConeAt hn hΩ hξ hc
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by simpa using congrArg norm h⟩
  obtain ⟨u, hu_c2, hu_cont, hu_lap, hu_fr, hu_sch⟩ :=
    exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier hα hα1 hΩ hb hreg hfb hfH hg
  refine ⟨u, hu_c2, hu_cont, hu_lap, hu_fr, hu_sch, fun v hv_c2 hv_cont hv_lap hv_fr ↦
    TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier hΩ hb hv_c2 hu_c2 hv_cont hu_cont
      (fun x hx ↦ (hv_lap x hx).trans (hu_lap x hx).symm)
      (fun x hx ↦ (hv_fr hx).trans (hu_fr hx).symm)⟩

/-- **Unique classical harmonic Dirichlet solvability on the non-convex planar L-shaped disk.**
Although `TauCeti.PDE.planarLShapedDisk` fails every local exterior sphere condition at its
re-entrant corner `0`, every continuous boundary datum `g` on `frontier planarLShapedDisk` admits a
unique classical harmonic extension continuous up to `closure planarLShapedDisk`. -/
theorem existsUnique_harmonic_dirichlet_planarLShapedDisk
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContinuousOn g (frontier planarLShapedDisk)) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd u planarLShapedDisk ∧ ContinuousOn u (closure planarLShapedDisk) ∧
        EqOn u g (frontier planarLShapedDisk) ∧
        ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
          HarmonicOnNhd v planarLShapedDisk → ContinuousOn v (closure planarLShapedDisk) →
            EqOn v g (frontier planarLShapedDisk) → EqOn v u (closure planarLShapedDisk) :=
  existsUnique_harmonic_dirichlet_of_exterior_cone (by decide) isOpen_planarLShapedDisk
    isBounded_planarLShapedDisk forall_mem_frontier_exists_hasExteriorConeAt_planarLShapedDisk hg

/-- **Unique classical Poisson Dirichlet solvability on the non-convex planar L-shaped disk.** For
every `0 < α < 1`, bounded locally `α`-Hölder `f` on `planarLShapedDisk`, and continuous boundary
datum `g` on `frontier planarLShapedDisk`, the Poisson Dirichlet problem `Δ u = f` in
`planarLShapedDisk`, `u = g` on `frontier planarLShapedDisk`, admits a `C^{2,α}` interior /
`C⁰(closure planarLShapedDisk)` classical solution unique on `closure planarLShapedDisk`. -/
theorem existsUnique_poisson_dirichlet_planarLShapedDisk
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfb : Bornology.IsBounded (f '' planarLShapedDisk))
    (hfH : ∀ x ∈ planarLShapedDisk, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T)
    (hg : ContinuousOn g (frontier planarLShapedDisk)) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 2 u planarLShapedDisk ∧ ContinuousOn u (closure planarLShapedDisk) ∧
        (∀ x ∈ planarLShapedDisk, Δ u x = f x) ∧ EqOn u g (frontier planarLShapedDisk) ∧
        (∀ x ∈ planarLShapedDisk,
          ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) T) ∧
        ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffOn ℝ 2 v planarLShapedDisk → ContinuousOn v (closure planarLShapedDisk) →
            (∀ x ∈ planarLShapedDisk, Δ v x = f x) → EqOn v g (frontier planarLShapedDisk) →
            EqOn v u (closure planarLShapedDisk) :=
  existsUnique_poisson_dirichlet_of_exterior_cone (by decide) hα hα1 isOpen_planarLShapedDisk
    isBounded_planarLShapedDisk forall_mem_frontier_exists_hasExteriorConeAt_planarLShapedDisk
    hfb hfH hg

end ExteriorConeRegularity

/-! ### Concrete planar (`ℝ²`) non-vacuity witnesses -/

section PlanarWitnesses

/-- Concrete planar (`ℝ²`) non-vacuity witness exercising `abs_perronSolution_sub_le_of_isBarrier`
on the unit disk `ball 0 1 ⊂ ℝ²` with quadratic barrier `ballQuadraticBarrier 0 e₀` and
`existsUnique_harmonic_dirichlet_planarLShapedDisk` on the non-convex planar L-shaped disk
`planarLShapedDisk` with linear boundary datum `x ↦ x 0`. -/
theorem exists_modulus_and_dirichlet_witnesses_fin_two :
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w₀ : EuclideanSpace ℝ (Fin 2) → ℝ := ballQuadraticBarrier 0 ξ₀
    (TauCeti.IsBarrier Ω₀ ξ₀ w₀ ∧ 0 < w₀ 0 ∧
      |TauCeti.perronSolution Ω₀ 0 0 - (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ξ₀| ≤ w₀ 0) ∧
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd u planarLShapedDisk ∧ ContinuousOn u (closure planarLShapedDisk) ∧
        EqOn u (fun x ↦ x 0) (frontier planarLShapedDisk) ∧ u 0 = 0 := by
  intro Ω₀ ξ₀ w₀
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, ξ₀, fun h ↦ by simpa [ξ₀] using congrArg norm h⟩
  have hξ_sph : ξ₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [ξ₀]
  have hw_strong := isStrongEllipticBarrier_ballQuadraticBarrier (n := 2) (by decide)
    zero_lt_one hξ_sph
  have hw_bar : TauCeti.IsBarrier Ω₀ ξ₀ w₀ := hw_strong.isEllipticBarrier.isBarrier isOpen_ball
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure Ω₀ :=
    subset_closure (mem_ball_self zero_lt_one)
  have h0_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ ξ₀ := fun h ↦ by
    simpa [ξ₀] using congrArg norm h
  have hw0_pos : 0 < w₀ 0 := hw_bar.pos 0 h0_cl h0_ne
  have hwm : ∀ z ∈ closure Ω₀ \ ball ξ₀ 1, (1 / 4 : ℝ) ≤ w₀ z := fun z hz ↦ by
    have hz_cb : z ∈ closedBall 0 1 := by
      simpa [Ω₀, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hz.1
    have hzr : 1 ≤ ‖z - ξ₀‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz.2)
    have hlo : (2 * ((2 : ℕ) : ℝ))⁻¹ * ‖z - ξ₀‖ ^ 2 ≤ w₀ z :=
      le_ballQuadraticBarrier_of_mem_closedBall (n := 2) (by decide) hξ_sph hz_cb
    have hcoeff : (2 * ((2 : ℕ) : ℝ))⁻¹ = (1 / 4 : ℝ) := by norm_num
    have hsq : (1 : ℝ) ≤ ‖z - ξ₀‖ ^ 2 := by nlinarith
    rw [hcoeff] at hlo
    linarith
  have hperron := abs_perronSolution_sub_le_of_isBarrier
    (g := (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) (M := 1 / 4) (δ := 1) (m := 1 / 4) (ε := 0)
    isOpen_ball isBounded_ball (by norm_num) (fun _ _ ↦ by simp) hw_bar
    zero_lt_one (by norm_num) le_rfl (fun _ _ ↦ by simp) hwm 0 h0_cl
  have hperron' : |TauCeti.perronSolution Ω₀ 0 0 - (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ξ₀| ≤
      w₀ 0 := by
    have h1 : (1 / 4 : ℝ) / (1 / 4) = 1 := by norm_num
    rw [zero_add, h1, one_mul] at hperron
    exact hperron
  obtain ⟨u, hu_harm, hu_cont, hu_fr, _⟩ :=
    existsUnique_harmonic_dirichlet_planarLShapedDisk
      (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (PiLp.continuous_apply 2 _ 0).continuousOn
  have hu0 : u 0 = 0 := by simpa using hu_fr zero_mem_frontier_planarLShapedDisk
  exact ⟨⟨hw_bar, hw0_pos, hperron'⟩, u, hu_harm, hu_cont, hu_fr, hu0⟩

end PlanarWitnesses

end TauCeti.PDE

end
