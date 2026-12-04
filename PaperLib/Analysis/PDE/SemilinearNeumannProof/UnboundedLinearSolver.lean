module

public import PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts
public import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping

import PaperLib.Analysis.PDE.SemilinearNeumannProof.UnboundedRegularizer
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Unbounded-Domain Parabolic Neumann Linear Solver

Combines the unbounded-domain right regularizer from `UnboundedRegularizer` with Banach fixed-point
contraction and global-in-time Schauder stepping (`ParabolicStepping`) to produce a global linear
parabolic Neumann solver on arbitrary (possibly unbounded) uniformly $C^{3,\alpha}$ defining
domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) for any Hölder exponent $\delta \in (0, 1)$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian
  BoundedContinuousFunction

open TauCeti.PDE

namespace PaperLib.PDE

/-- **Uniform short-time zero-initial-data parabolic Neumann solver on unbounded domains.** -/
theorem exists_unbounded_short_time_zero_init_solver {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {D : GaussGreenBundle n}
    (hopen : IsOpen D.interiorSet) (hbdry_eq : D.boundarySet = frontier D.interiorSet)
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hρ₁ : 0 < ρ₁) (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv)
    (hcharts : ∀ z₀ ∈ D.boundarySet,
      Nonempty (StraightenedBoundaryChart (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀))
    {M_bc : ℝ} (hM_bc : 0 ≤ M_bc) :
    ∃ (τ₀ C_sol : ℝ), 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 ≤ C_sol ∧
      ∀ (τ : ℝ≥0) (hτ : (0 : ℝ) < τ), (τ : ℝ) ≤ τ₀ →
        ∀ (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
              (EuclideanSpace ℝ (Fin n)))
          (c_cyl : CylHolder α D.interiorSet (τ : ℝ)),
          ‖b_cyl‖ ≤ M_bc → ‖c_cyl‖ ≤ M_bc →
          ∀ f : CylHolder α D.interiorSet (τ : ℝ),
            ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
              (∀ p : closure (parabolicCylinder D.interiorSet (τ : ℝ)),
                timeDerivL u (cylToSlab hτ p) -
                  Δ (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p)))) p.1.space +
                  ⟪b_cyl p, gradient (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p))))
                    p.1.space⟫_ℝ +
                  c_cyl p * u (cylToSlab hτ p) = f p) ∧
              (∀ x : EuclideanSpace ℝ (Fin n),
                u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
              (∀ x ∈ D.boundarySet, ∀ t : Icc (0 : ℝ) (τ : ℝ),
                ⟪gradient (fun y ↦ u (slabMk y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
              ‖u‖ ≤ C_sol * ‖f‖ := by
  have hα₁_le : (α : ℝ) ≤ 1 := (show (α : ℝ) < 1 from hα₁).le
  obtain ⟨C_eta, N_pair, _, hpart_ex⟩ :=
    exists_unboundedNeumannPartition hn hα₀ hα₁_le hopen hbdry_eq hK₂i hKδi hcharts
  obtain ⟨C_D, hCD_nn, hCD_all⟩ := exists_duhamel_short_time_const n hα₀ hα₁
  set A₁ : ℝ := (N_pair : ℝ) * (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * C_D * (3 + 2 * C_eta)
  have h1mα : 0 < 1 - (α : ℝ) := sub_pos.mpr hα₁
  set r : ℝ := min (min 1 (ρ₁ / 4)) ((1 / (8 * (A₁ + 1))) ^ (1 - (α : ℝ))⁻¹)
  have hr : 0 < r := lt_min (lt_min one_pos (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h4r : 4 * r ≤ ρ₁ := by
    have : r ≤ ρ₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_pow : A₁ * r ^ (1 - (α : ℝ)) ≤ 1 / 8 := by
    have hr_le : r ≤ (1 / (8 * (A₁ + 1))) ^ (1 - (α : ℝ))⁻¹ := min_le_right _ _
    have hpow : r ^ (1 - (α : ℝ)) ≤ 1 / (8 * (A₁ + 1)) := by
      calc r ^ (1 - (α : ℝ))
          ≤ ((1 / (8 * (A₁ + 1))) ^ (1 - (α : ℝ))⁻¹) ^ (1 - (α : ℝ)) :=
            Real.rpow_le_rpow hr.le hr_le h1mα.le
        _ = (1 / (8 * (A₁ + 1))) ^ ((1 - (α : ℝ))⁻¹ * (1 - (α : ℝ))) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / (8 * (A₁ + 1)) := by rw [inv_mul_cancel₀ h1mα.ne', Real.rpow_one]
    have hA1_ne : A₁ + 1 ≠ 0 := by positivity
    calc A₁ * r ^ (1 - (α : ℝ))
        ≤ (A₁ + 1) * (1 / (8 * (A₁ + 1))) :=
          mul_le_mul (by linarith) hpow (Real.rpow_nonneg hr.le _) (by positivity)
      _ = 1 / 8 := by field_simp [hA1_ne]
  obtain ⟨P, hP_eta, hP_ov⟩ := hpart_ex r hr hr1 h4r
  have hζ0_nn := P.zeta0Const_nonneg
  have hζ_nn := P.zetaConst_nonneg
  have hη0_nn := P.eta0HolderConst_nonneg
  have hη_nn := P.etaHolderConst_nonneg
  set B_prin : ℝ := (P.overlapPair : ℝ) *
      (3 * (n : ℝ) * (3 * K₂_inv * r * (1 + 2 * max 1 P.zetaConst) + (K₂_inv + 4)) +
        (1 + 2 * r⁻¹ ^ (α : ℝ)) * (9 * (n : ℝ))) *
      C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))
  set B_low : ℝ :=
    (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) * (1 + 2 * max 1 P.zetaConst) *
      (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) +
    (8 * (n : ℝ) * P.zeta0Const * (2 + P.eta0HolderConst) +
      (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) *
        (16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv)) *
        (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) +
    M_bc * ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) +
      2 * (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) *
        (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) * (2 * (6 + K₂_inv)) *
        (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))
  set τ_prin : ℝ := min 1 ((1 / (8 * (B_prin + 1))) ^ (2 / (α : ℝ)))
  have hτ_prin_pos : 0 < τ_prin :=
    lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  set ε : ℝ := 1 / (4 * (B_low + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨τ_low, hτ_low_pos, hτ_low_le1, hlow_all⟩ :=
    exists_small_time_duhamel_lower_bound n hα₀ hα₁ hε_pos
  set τ₀ : ℝ := min τ_prin τ_low
  have hτ₀_pos : 0 < τ₀ := lt_min hτ_prin_pos hτ_low_pos
  have hτ₀_le1 : τ₀ ≤ 1 := (min_le_right _ _).trans hτ_low_le1
  set C_reg : ℝ := 1200 * (1 + 3 * P.zeta0Const) * C_D * (2 + P.eta0HolderConst) +
      (P.overlapPair : ℝ) * (6 + 4 * r⁻¹ ^ (α : ℝ)) *
        (1200 * (1 + 3 * P.zetaConst) *
          (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
          C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))
  have hCreg_nn : 0 ≤ C_reg := by positivity
  refine ⟨τ₀, 2 * C_reg, hτ₀_pos, hτ₀_le1, by positivity,
    fun τ hτ hτ_le b_cyl c_cyl hb hc f ↦ ?_⟩
  have hτ1 : (τ : ℝ) ≤ 1 := hτ_le.trans hτ₀_le1
  have hτ_p : (τ : ℝ) ≤ (1 / (8 * (B_prin + 1))) ^ (2 / (α : ℝ)) :=
    (hτ_le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hτ_l : (τ : ℝ) ≤ τ_low := hτ_le.trans (min_le_right _ _)
  have hBprin_τ : B_prin * (τ : ℝ) ^ ((α : ℝ) / 2) ≤ 1 / 8 := by
    have hα2 : 0 < (α : ℝ) / 2 := div_pos hα₀ two_pos
    have hpow : (τ : ℝ) ^ ((α : ℝ) / 2) ≤ 1 / (8 * (B_prin + 1)) := by
      calc (τ : ℝ) ^ ((α : ℝ) / 2)
          ≤ ((1 / (8 * (B_prin + 1))) ^ (2 / (α : ℝ))) ^ ((α : ℝ) / 2) :=
            Real.rpow_le_rpow τ.coe_nonneg hτ_p hα2.le
        _ = (1 / (8 * (B_prin + 1))) ^ ((2 / (α : ℝ)) * ((α : ℝ) / 2)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / (8 * (B_prin + 1)) := by
            have hne : (α : ℝ) ≠ 0 := (show (0 : ℝ) < (α : ℝ) from hα₀).ne'
            have h1 : (2 / (α : ℝ)) * ((α : ℝ) / 2) = 1 := by field_simp [hne]
            rw [h1, Real.rpow_one]
    have hBp_ne : B_prin + 1 ≠ 0 := by positivity
    calc B_prin * (τ : ℝ) ^ ((α : ℝ) / 2)
        ≤ (B_prin + 1) * (1 / (8 * (B_prin + 1))) :=
          mul_le_mul (by linarith) hpow (Real.rpow_nonneg τ.coe_nonneg _) (by positivity)
      _ = 1 / 8 := by field_simp [hBp_ne]
  have hBlow_ε : B_low * ε ≤ 1 / 4 := by
    have hBl_ne : B_low + 1 ≠ 0 := by positivity
    calc B_low * ε ≤ (B_low + 1) * (1 / (4 * (B_low + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      _ = 1 / 4 := by field_simp [hBl_ne]
  let E : CylHolder α D.interiorSet (τ : ℝ) → CylHolder α D.interiorSet (τ : ℝ) := fun g ↦
    parabolicOpCyl hα₁.le hτ b_cyl c_cyl
      (unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn (hCD_all τ hτ hτ1) g) - g
  have hE_sub : ∀ g₁ g₂, E g₁ - E g₂ = E (g₁ - g₂) := fun g₁ g₂ ↦ by
    have hsub := unboundedRegularizer_sub hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn
      (hCD_all τ hτ hτ1) g₁ g₂
    dsimp only [E]
    rw [hsub, parabolicOpCyl_sub]
    abel
  have hE_bound : ∀ g, ‖E g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := fun g ↦ by
    have hmain := norm_parabolicOpCyl_unboundedRegularizer_sub_le hn hα₀ hα₁ hK₂i hKδi hr hr1 h4r
      P hτ hCD_nn hM_bc hε_pos.le b_cyl c_cyl hb hc (hCD_all τ hτ hτ1) (hlow_all τ hτ hτ_l) g
    have hA1_eq : (P.overlapPair : ℝ) * (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * C_D *
        (3 + 2 * P.etaHolderConst) = A₁ := by rw [hP_ov, hP_eta]
    rw [hA1_eq] at hmain
    have h1 : A₁ * r ^ (1 - (α : ℝ)) * ‖g‖ ≤ (1 / 8) * ‖g‖ :=
      mul_le_mul_of_nonneg_right hr_pow (norm_nonneg g)
    have h2 : B_prin * (τ : ℝ) ^ ((α : ℝ) / 2) * ‖g‖ ≤ (1 / 8) * ‖g‖ :=
      mul_le_mul_of_nonneg_right hBprin_τ (norm_nonneg g)
    have h3 : B_low * ε * ‖g‖ ≤ (1 / 4) * ‖g‖ :=
      mul_le_mul_of_nonneg_right hBlow_ε (norm_nonneg g)
    change ‖parabolicOpCyl hα₁.le hτ b_cyl c_cyl
      (unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn (hCD_all τ hτ hτ1) g) - g‖ ≤ _
    linarith
  let T : CylHolder α D.interiorSet (τ : ℝ) → CylHolder α D.interiorSet (τ : ℝ) :=
    fun g ↦ f - E g
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T g₁ - T g₂ = -E (g₁ - g₂) := by
      dsimp only [T]; rw [← hE_sub g₁ g₂]; abel
    rw [hdiff, norm_neg]
    simpa using hE_bound (g₁ - g₂)
  obtain ⟨g, hfix, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  have hg_eq : f - E g = g := hfix
  have hLg_eq : parabolicOpCyl hα₁.le hτ b_cyl c_cyl
      (unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn (hCD_all τ hτ hτ1) g) = f := by
    have : E g + g = f := by
      have h1 := congrArg (fun x ↦ x + E g) hg_eq
      rw [sub_add_cancel] at h1
      simpa [add_comm] using h1.symm
    simpa [E, sub_add_cancel] using this
  have hg_norm : ‖g‖ ≤ 2 * ‖f‖ := by
    have h1 : ‖g‖ ≤ ‖f‖ + ‖E g‖ := by
      conv_lhs => rw [← hg_eq]
      exact norm_sub_le f (E g)
    linarith [hE_bound g]
  have hreg_norm :
      ‖unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn (hCD_all τ hτ hτ1) g‖ ≤
        2 * C_reg * ‖f‖ := by
    have hrn := norm_unboundedRegularizer_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn
      (hCD_all τ hτ hτ1) g
    calc _ ≤ C_reg * ‖g‖ := hrn
      _ ≤ C_reg * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hg_norm hCreg_nn
      _ = 2 * C_reg * ‖f‖ := by ring
  refine ⟨unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn (hCD_all τ hτ hτ1) g,
    ?_, ?_, ?_, hreg_norm⟩
  · intro p
    have hpt := congrArg (fun h ↦ h p) hLg_eq
    rwa [parabolicOpCyl_apply] at hpt
  · exact unboundedRegularizer_zero_init hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn
      (hCD_all τ hτ hτ1) g
  · intro x hx t
    exact unboundedRegularizer_neumann hn hα₀ hα₁ hopen hbdry_eq hK₂i hKδi hr h4r P hτ hCD_nn
      (hCD_all τ hτ hτ1) g hx t

/-- **Global-in-time unbounded parabolic Neumann linear solver for $C^{3,\alpha}$ defining-function
domains**: for any (possibly unbounded) open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$)
satisfying `HasCkHolderDefiningBoundary 3 α r₀ M Ω`, any exponent $\delta \in (0, 1)$, horizon
$T > 0$, and $C^{\delta,\delta/2}$ drift/potential coefficients $(b, c)$, there exists a uniform
constant $C_{\mathrm{par}} \ge 0$ such that for every $f \in C^{\delta,\delta/2}(\overline{Q_T})$
and compatible initial datum $u_0 \in C^{2,\delta}(\overline{\Omega})$, there exists a global
$C^{2+\delta, 1+\delta/2}$ solution $u$ solving the PDE and homogeneous Neumann condition on the
closed cylinder $\overline{Q_T}$ with both parabolic Schauder and global $\mathbb{R}^d$ spatial
$C^2_b(\mathbb{R}^d)$ slice bounds. -/
theorem exists_unbounded_parabolic_neumann_solver {d : ℕ} (hd : 1 ≤ d) {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω)
    {δ : ℝ≥0} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {T : ℝ} (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs (δ : ℝ) Ω T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin d) → ℝ),
        MemParabolicHolder (δ : ℝ) Ω T f →
        MemSpatialC2Holder (δ : ℝ) Ω u₀ →
        (∀ x ∈ frontier Ω, ⟪gradient u₀ x, (definingDomainBundle Ω).outwardNormal x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d)) → ℝ,
          MemParabolicC21Holder (δ : ℝ) Ω T u ∧
            (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
              DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
            (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
              parabolicNeumannOp b c u (ofCoords x t) = f (ofCoords x t)) ∧
            (∀ x ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) T,
              ⟪gradient (fun y ↦ u (ofCoords y t)) x,
                (definingDomainBundle Ω).outwardNormal x⟫_ℝ = 0) ∧
            (∀ x : EuclideanSpace ℝ (Fin d), u (ofCoords x 0) = u₀ x) ∧
            parabolicC21HolderNorm (δ : ℝ) Ω T u ≤
              C_par * (spatialC2HolderNorm (δ : ℝ) Ω u₀ +
                parabolicHolderNorm (δ : ℝ) Ω T f) ∧
            ∀ M₀ : ℝ,
              (∀ x : EuclideanSpace ℝ (Fin d),
                |u₀ x| ≤ M₀ ∧ ‖gradient u₀ x‖ ≤ M₀ ∧ |Δ u₀ x| ≤ M₀) →
              ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
                |u (ofCoords x t)| ≤ M₀ + C_par * (spatialC2HolderNorm (δ : ℝ) Ω u₀ +
                  parabolicHolderNorm (δ : ℝ) Ω T f) ∧
                ‖gradient (fun y ↦ u (ofCoords y t)) x‖ ≤
                  M₀ + C_par * (spatialC2HolderNorm (δ : ℝ) Ω u₀ +
                    parabolicHolderNorm (δ : ℝ) Ω T f) ∧
                |Δ (fun y ↦ u (ofCoords y t)) x| ≤
                  M₀ + C_par * (spatialC2HolderNorm (δ : ℝ) Ω u₀ +
                    parabolicHolderNorm (δ : ℝ) Ω T f) := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  obtain ⟨ρ₁, K₂, K_δ, K₂_inv, K_δ_inv, hρ₁, _, _, hK₂i, hKδi, hcharts⟩ :=
    exists_uniform_straightened_charts_of_defining hΩ (show (0 : ℝ) < (δ : ℝ) from hδ₀)
      (show (δ : ℝ) < 1 from hδ₁)
  have hopen : IsOpen (definingDomainBundle Ω).interiorSet := by
    rw [definingDomainBundle_interiorSet]; exact hΩ.isOpen
  have hbdry_eq : (definingDomainBundle Ω).boundarySet =
      frontier (definingDomainBundle Ω).interiorSet := by simp
  have hc_nn : 0 ≤ parabolicHolderNorm (δ : ℝ) (definingDomainBundle Ω).interiorSet T c := by
    rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  obtain ⟨τ₀, C_sol, hτ₀_pos, _, hCsol_nn, hsolve⟩ :=
    exists_unbounded_short_time_zero_init_solver hd_pos hδ₀ hδ₁ hopen hbdry_eq hρ₁ hK₂i hKδi
      hcharts (hc_nn.trans (le_max_right _ _))
  have hbc' : IsHolderRegularParabolicCoeffs (δ : ℝ)
      (definingDomainBundle Ω).interiorSet T b c := by
    rw [definingDomainBundle_interiorSet]; exact hbc
  obtain ⟨C_par, hC_nn, hsol⟩ :=
    parabolic_neumann_schauder_of_short_time_solver hδ₀ hδ₁ hT hbc' hτ₀_pos hCsol_nn hsolve
  refine ⟨C_par, hC_nn, fun f u₀ hf hu₀ hneu ↦ ?_⟩
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hsol f u₀ (by rwa [definingDomainBundle_interiorSet])
      (by rwa [definingDomainBundle_interiorSet]) (by rwa [definingDomainBundle_boundarySet])
  rw [definingDomainBundle_interiorSet] at h1 h2 h3 h6 h7
  rw [definingDomainBundle_boundarySet] at h4
  exact ⟨u, h1, h2, h3, h4, h5, h6, h7⟩

end PaperLib.PDE

end
