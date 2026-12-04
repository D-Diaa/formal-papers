module

public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain
public import PaperLib.Analysis.ParabolicInverseSource.RellichMorawetz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Global Parabolic Carleman Estimates on Gauss--Green Domains

This module establishes dimension-independent ($n \ge 1$) global parabolic Carleman estimates for
the heat operator $L_0 = \partial_t - \Delta$ and lower-order perturbations
$L_{b,c} = \partial_t - \Delta - b \cdot \nabla - c$ on bounded open Euclidean Gauss--Green domains
carried by `MeasureTheory.GaussGreenBundle`:

1. **Time-slice energy**: `carlemanSliceEnergy` and nonnegativity `carlemanSliceEnergy_nonneg`.
2. **Global parabolic Carleman estimate for $L_0$**: `parabolic_carleman_estimate` on any bounded
   open `IsGaussGreenBoundaryDomain` with partial boundary observation on a measurable subset
   $\Gamma \subseteq \partial\Omega$.
3. **Lower-order perturbation absorption**: `parabolic_carleman_estimate_perturbed` absorbing
   bounded measurable drift $b$ and zeroth-order potential $c$ for sufficiently large $s \ge s_1$.
4. **Active geometric witness**: `exists_carleman_geometry_unitBall2` verifying all Carleman
   geometric hypotheses on the two-dimensional Euclidean unit ball $B(0, 1) \subset \mathbb{R}^2$
   with linear weight phase $d(x) = x_0 + 2$ and open eastern hemisphere observation boundary
   $\Gamma = \partial B(0, 1) \cap \{x_0 > 0\}$.

## Main declarations

* `TauCeti.PDE.carlemanSliceEnergy`, `TauCeti.PDE.carlemanSliceEnergy_nonneg`
* `TauCeti.PDE.parabolic_carleman_estimate`
* `TauCeti.PDE.parabolic_carleman_estimate_perturbed`
* `TauCeti.PDE.exists_carleman_geometry_unitBall2`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Time-Slice Energy and Coercivity Estimates -/

section CarlemanEstimate

variable {n : ℕ}

/-- Spatial $H^1$-energy on $\Omega$ at time $t$:
$\mathcal{E}_1(z, \Omega, t) = \int_\Omega \big(z(x, t)^2 + \|\nabla_x z(x, t)\|^2\big)\,dx$. -/
def carlemanSliceEnergy (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  ∫ x in Ω, (z (x, t) ^ 2 + ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2)

theorem carlemanSliceEnergy_def (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    carlemanSliceEnergy z Ω = fun t ↦
      ∫ x in Ω, (z (x, t) ^ 2 + ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2) := by rfl

@[simp, grind =] theorem carlemanSliceEnergy_apply (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    carlemanSliceEnergy z Ω t =
      ∫ x in Ω, (z (x, t) ^ 2 + ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2) := by rfl

/-- The slice energy `carlemanSliceEnergy z Ω t` is always nonnegative. -/
theorem carlemanSliceEnergy_nonneg (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    0 ≤ carlemanSliceEnergy z Ω t := by
  rw [carlemanSliceEnergy_apply]
  exact setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ by positivity)

private lemma deriv_eq_zero_of_eq_zero_on_Icc {f : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hf : DifferentiableAt ℝ f t)
    (h0 : ∀ τ ∈ Icc a b, f τ = 0) : deriv f t = 0 := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hev : f =ᶠ[𝓝[≥] t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ico_mem_nhdsGE hlt) fun τ hτ ↦ h0 τ ⟨ht.1.trans hτ.1, hτ.2.le⟩
    have h1 : HasDerivWithinAt f (deriv f t) (Ici t) t := hf.hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt f 0 (Ici t) t :=
      (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq hev (h0 t ht)
    rw [← h1.derivWithin (uniqueDiffWithinAt_Ici t), h2.derivWithin (uniqueDiffWithinAt_Ici t)]
  · have hev : f =ᶠ[𝓝[≤] t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioc_mem_nhdsLE hab) fun τ hτ ↦ h0 τ ⟨hτ.1.le, hτ.2⟩
    have h1 : HasDerivWithinAt f (deriv f t) (Iic t) t := hf.hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt f 0 (Iic t) t :=
      (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_of_eventuallyEq hev (h0 t ht)
    rw [← h1.derivWithin (uniqueDiffWithinAt_Iic t), h2.derivWithin (uniqueDiffWithinAt_Iic t)]

private lemma exists_nonneg_bound_on_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ 0, ∀ x ∈ K, |f x| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hf.abs.continuousOn
    exact ⟨max 0 |f x₀|, le_max_left _ _, fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩

private lemma slice_integrableOn_of_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : Continuous f)
    (t : ℝ) : IntegrableOn (fun x ↦ f (x, t)) Ω volume :=
  ((hf.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    hΩ_bdd.isCompact_closure).mono_set subset_closure

private lemma slice_integral_continuousOn_of_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {a b : ℝ}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun t ↦ ∫ x in Ω, f (x, t)) (Icc a b) := by
  obtain ⟨M, _, hbd⟩ := exists_nonneg_bound_on_compact (hΩ_bdd.isCompact_closure.prod isCompact_Icc)
    hf
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  refine continuousOn_of_dominated (bound := fun _ ↦ M)
    (fun t _ ↦ (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun t ht ↦ (ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hbd ⟨x, t⟩ ⟨subset_closure hx, ht⟩))
    (integrable_const M)
    (Eventually.of_forall fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).continuousOn)

private lemma exists_carleman_coercivity
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖) (hδ : 0 < δ) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₀ ≥ (1 : ℝ), ∃ c₁ > 0, ∃ c₃ > 0,
      ∀ s ≥ s₀, ∀ x ∈ closure Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        (∀ ξ : EuclideanSpace ℝ (Fin n),
          c₁ * s * ‖ξ‖ ^ 2 ≤
            4 * hessianQuad (fun y ↦ s * carlemanPhi d lam β t₀ y t) x ξ +
              2 * Δ (fun y ↦ s * carlemanPhi d lam β t₀ y t) x * ‖ξ‖ ^ 2) ∧
        c₃ * s ^ 3 ≤
          carlemanZeroOrderPot (fun p ↦ s * carlemanPhi d lam β t₀ p.1 p.2) x t -
            2 * Δ (fun y ↦ s * carlemanPhi d lam β t₀ y t) x ^ 2 := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hK_ne : (closure Ω).Nonempty := hΩ_ne.mono subset_closure
  have hI : IsCompact (Icc (t₀ - δ) (t₀ + δ)) := isCompact_Icc
  have hI_ne : (Icc (t₀ - δ) (t₀ + δ)).Nonempty := ⟨t₀, by linarith, by linarith⟩
  have hH_cont : Continuous (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix d x i j|) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_hessianMatrix_entry hd i j).abs
  have hΔ_cont : Continuous (Δ d) := (hd.of_le (by norm_num)).continuous_laplacian
  have hgd : ContDiff ℝ 3 (gradient d) := contDiff_gradient (k := 3) (hd.of_le (by norm_num))
  have hgn : ContDiff ℝ 2 (gradient (fun y ↦ ‖gradient d y‖ ^ 2)) :=
    contDiff_gradient (k := 2) ((hgd.norm_sq ℝ).of_le (by norm_num))
  have hg0_cont : Continuous (fun x ↦
      2 * ⟪gradient (fun y ↦ ‖gradient d y‖ ^ 2) x, gradient d x⟫_ℝ -
        2 * ‖gradient d x‖ ^ 2 * Δ d x) :=
    (continuous_const.mul (hgn.continuous.inner hgd.continuous)).sub
      ((continuous_const.mul (hgd.continuous.norm.pow 2)).mul hΔ_cont)
  obtain ⟨K_H, hK_H, hH_bd⟩ := exists_nonneg_bound_on_compact hK hH_cont
  obtain ⟨K_Δ, hK_Δ, hΔ_bd⟩ := exists_nonneg_bound_on_compact hK hΔ_cont
  obtain ⟨K_0, hK_0, hg0_bd⟩ := exists_nonneg_bound_on_compact hK hg0_cont
  refine ⟨max 1 (max ((4 * K_H + 2 * K_Δ + 1) / c_d ^ 2) ((K_0 + 1) / c_d ^ 4)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hlam_H : 4 * K_H + 2 * K_Δ + 1 ≤ lam * c_d ^ 2 := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hlam
    exact (div_le_iff₀ (sq_pos_of_pos hc_d)).mp h
  have hlam_0 : K_0 + 1 ≤ lam * c_d ^ 4 := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hlam
    exact (div_le_iff₀ (pow_pos hc_d 4)).mp h
  have hφ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      carlemanPhi d lam β t₀ p.1 p.2) := (contDiff_carlemanPhi hd lam β t₀).continuous
  obtain ⟨p_min, _, hp_min⟩ :=
    (hK.prod hI).exists_isMinOn (hK_ne.prod hI_ne) hφ_cont.continuousOn
  let φ_min : ℝ := carlemanPhi d lam β t₀ p_min.1 p_min.2
  have hφ_min_pos : 0 < φ_min := carlemanPhi_pos _ _ _ _ _ _
  have hφ_ge : ∀ x ∈ closure Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      φ_min ≤ carlemanPhi d lam β t₀ x t := fun x hx t ht ↦
    hp_min (show (x, t) ∈ closure Ω ×ˢ Icc (t₀ - δ) (t₀ + δ) from ⟨hx, ht⟩)
  obtain ⟨A₂, A₁, hA₂_cont, hA₁_cont, hP_eq⟩ :=
    carlemanZeroOrderPot_smul_carlemanPhi hd lam β t₀
  obtain ⟨M₂, hM₂, hA₂_bd⟩ := exists_nonneg_bound_on_compact (hK.prod hI) hA₂_cont
  obtain ⟨M₁, hM₁, hA₁_bd⟩ := exists_nonneg_bound_on_compact (hK.prod hI) hA₁_cont
  let c₁ : ℝ := lam ^ 2 * φ_min * c_d ^ 2
  let c₃ : ℝ := (1 / 2) * lam ^ 4 * φ_min ^ 3 * c_d ^ 4
  have hc₁ : 0 < c₁ := by positivity
  have hc₃ : 0 < c₃ := by positivity
  refine ⟨max 1 ((M₁ + M₂) / c₃), le_max_left _ _, c₁, hc₁, c₃, hc₃, fun s hs x hx t ht ↦ ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hφ_x : φ_min ≤ carlemanPhi d lam β t₀ x t := hφ_ge x hx t ht
  have hφ_pos : 0 < carlemanPhi d lam β t₀ x t := carlemanPhi_pos _ _ _ _ _ _
  have hnd : c_d ≤ ‖gradient d x‖ := hgrad_d x hx
  have hnd2 : c_d ^ 2 ≤ ‖gradient d x‖ ^ 2 := by nlinarith
  have hnd4 : c_d ^ 4 ≤ ‖gradient d x‖ ^ 4 := by
    have : (c_d ^ 2) ^ 2 ≤ (‖gradient d x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg c_d]
    linarith
  constructor
  · intro ξ
    have hH_le : -K_H * ‖ξ‖ ^ 2 ≤ hessianQuad d x ξ := by
      have h1 := (abs_le.mp (hessianQuad_abs_le d x ξ)).1
      have h2 := (abs_le.mp (hH_bd x hx)).2
      nlinarith [sq_nonneg ‖ξ‖]
    have hΔ_le : -K_Δ ≤ Δ d x := (abs_le.mp (hΔ_bd x hx)).1
    have hlap_s : Δ (fun y ↦ s * carlemanPhi d lam β t₀ y t) x =
        s * (lam * carlemanPhi d lam β t₀ x t * Δ d x +
          lam ^ 2 * carlemanPhi d lam β t₀ x t * ‖gradient d x‖ ^ 2) := by
      have hfun : (fun y ↦ s * carlemanPhi d lam β t₀ y t) =
          s • (fun y ↦ carlemanPhi d lam β t₀ y t) := rfl
      have hcd : ContDiffAt ℝ 2 (fun y ↦ carlemanPhi d lam β t₀ y t) x :=
        ((contDiff_carlemanPhi (hd.of_le (by norm_num)) lam β t₀).comp
          (contDiff_id.prodMk contDiff_const)).contDiffAt
      rw [hfun, InnerProductSpace.laplacian_smul s hcd, smul_eq_mul,
        laplacian_carlemanPhi (hd.of_le (by norm_num)).contDiffAt]
    rw [hessianQuad_smul, hessianQuad_carlemanPhi (hd.of_le (by norm_num)), hlap_s]
    have hquad_nn : 0 ≤ 4 * s * lam ^ 2 * carlemanPhi d lam β t₀ x t *
        ⟪gradient d x, ξ⟫_ℝ ^ 2 := by positivity
    have hcore : lam * c_d ^ 2 ≤ 2 * lam * ‖gradient d x‖ ^ 2 - 4 * K_H - 2 * K_Δ := by
      nlinarith [mul_le_mul_of_nonneg_left hnd2 hlam_pos.le]
    have hmul1 : s * lam * φ_min * (lam * c_d ^ 2) ≤
        s * lam * carlemanPhi d lam β t₀ x t * (2 * lam * ‖gradient d x‖ ^ 2 - 4 * K_H - 2 * K_Δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hφ_x (by positivity)) hcore (by positivity)
        (by positivity)
    have hmul2 : s * lam * carlemanPhi d lam β t₀ x t *
          ((2 * lam * ‖gradient d x‖ ^ 2 - 4 * K_H - 2 * K_Δ) * ‖ξ‖ ^ 2) ≤
        s * lam * carlemanPhi d lam β t₀ x t *
          (4 * hessianQuad d x ξ + 2 * Δ d x * ‖ξ‖ ^ 2 + 2 * lam * ‖gradient d x‖ ^ 2 * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖ξ‖]) (by positivity)
    have hmul3 := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg ‖ξ‖)
    dsimp only [c₁]; linarith
  · rw [hP_eq]
    have hg0_le : -K_0 ≤ 2 * ⟪gradient (fun y ↦ ‖gradient d y‖ ^ 2) x, gradient d x⟫_ℝ -
        2 * ‖gradient d x‖ ^ 2 * Δ d x := (abs_le.mp (hg0_bd x hx)).1
    have hA₃_core : lam * c_d ^ 4 ≤
        2 * lam * ‖gradient d x‖ ^ 4 +
          2 * ⟪gradient (fun y ↦ ‖gradient d y‖ ^ 2) x, gradient d x⟫_ℝ -
          2 * ‖gradient d x‖ ^ 2 * Δ d x := by
      nlinarith [mul_le_mul_of_nonneg_left hnd4 hlam_pos.le]
    have hφ3 : φ_min ^ 3 ≤ carlemanPhi d lam β t₀ x t ^ 3 :=
      pow_le_pow_left₀ hφ_min_pos.le hφ_x 3
    have hA₃_ge : 2 * c₃ ≤ lam ^ 3 * carlemanPhi d lam β t₀ x t ^ 3 *
        (2 * lam * ‖gradient d x‖ ^ 4 +
          2 * ⟪gradient (fun y ↦ ‖gradient d y‖ ^ 2) x, gradient d x⟫_ℝ -
          2 * ‖gradient d x‖ ^ 2 * Δ d x) := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hφ3 (by positivity : 0 ≤ lam ^ 3))
        hA₃_core (by positivity) (by positivity)
      dsimp only [c₃]; linarith
    have hA₂_le : -M₂ ≤ A₂ (x, t) := (abs_le.mp (hA₂_bd ⟨x, t⟩ ⟨hx, ht⟩)).1
    have hA₁_le : -M₁ ≤ A₁ (x, t) := (abs_le.mp (hA₁_bd ⟨x, t⟩ ⟨hx, ht⟩)).1
    have hs_M : M₁ + M₂ ≤ s * c₃ := (div_le_iff₀ hc₃).mp ((le_max_right _ _).trans hs)
    have hs_le_s2 : s ≤ s ^ 2 := by nlinarith
    have h1 : s ^ 3 * (2 * c₃) ≤ s ^ 3 * (lam ^ 3 * carlemanPhi d lam β t₀ x t ^ 3 *
        (2 * lam * ‖gradient d x‖ ^ 4 +
          2 * ⟪gradient (fun y ↦ ‖gradient d y‖ ^ 2) x, gradient d x⟫_ℝ -
          2 * ‖gradient d x‖ ^ 2 * Δ d x)) :=
      mul_le_mul_of_nonneg_left hA₃_ge (by positivity)
    have h2 : s ^ 2 * (-M₂) ≤ s ^ 2 * A₂ (x, t) :=
      mul_le_mul_of_nonneg_left hA₂_le (sq_nonneg s)
    have h3 : s * (-M₁) ≤ s * A₁ (x, t) := mul_le_mul_of_nonneg_left hA₁_le hs_pos.le
    have h4 : (M₁ + M₂) * s ^ 2 ≤ c₃ * s ^ 3 := by
      calc (M₁ + M₂) * s ^ 2 ≤ (s * c₃) * s ^ 2 :=
            mul_le_mul_of_nonneg_right hs_M (sq_nonneg s)
        _ = c₃ * s ^ 3 := by ring
    nlinarith

private lemma carleman_boundary_flux_bound
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β δ t₀ s Φ_max K_gd M_z : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hd : ContDiff ℝ 4 d) (hlam_pos : 0 < lam) (hs_pos : 0 < s) (hδ : 0 < δ)
    (hK_gd : 0 ≤ K_gd)
    (hΦ_bd : ∀ p ∈ closure Ω ×ˢ Icc (t₀ - δ) (t₀ + δ), |carlemanPhi d lam β t₀ p.1 p.2| ≤ Φ_max)
    (hKgd_bd : ∀ x ∈ closure Ω, |‖gradient d x‖| ≤ K_gd)
    (hΓ_sign : ∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hz : ContDiff ℝ 2 z)
    (hz_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω,
      z (x, t) = 0 ∧
        gradient (fun y ↦ z (y, t)) x =
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x)
    (hΓ_dom : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Γ,
      ‖⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t‖ ≤ M_z)
    {t : ℝ} (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
    let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ s * carlemanPhi d lam β t₀ p.1 p.2
    let v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ Real.exp (ψ p) * z p
    ∫ x in Ω, fderivDivergence (carlemanFluxField ψ v t) x ≤
      (2 * lam * Φ_max * K_gd) * s *
        (∫ x in Γ, ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) := by
  intro ψ v
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, hdiv_GG⟩ := isGaussGreenBoundaryDomain_iff.mp hGG
  have hφ_cd : ContDiff ℝ 4 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      carlemanPhi d lam β t₀ p.1 p.2) := contDiff_carlemanPhi hd lam β t₀
  have hψ_cd : ContDiff ℝ 4 ψ := contDiff_const.mul hφ_cd
  have hv_cd : ContDiff ℝ 2 v := (hψ_cd.of_le (by norm_num)).exp.mul hz
  have hgz_cont := (contDiff_gradient_space (m := 1) hz (by norm_num)).continuous
  have hw_cont := continuous_carlemanWeight hd.continuous lam β t₀ s
  have hgrad_sφ : ∀ x τ, gradient (fun y ↦ ψ (y, τ)) x =
      s • gradient (fun y ↦ carlemanPhi d lam β t₀ y τ) x := fun x τ ↦ by
    have hfd : DifferentiableAt ℝ (fun y ↦ carlemanPhi d lam β t₀ y τ) x :=
      (hφ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
    rw [gradient, fderiv_const_mul hfd s, map_smul]; rfl
  obtain ⟨_, hflux_int, hgg_eq⟩ := hdiv_GG (carlemanFluxField ψ v t)
    (contDiff_carlemanFluxField hψ_cd hv_cd t)
  rw [hgg_eq]
  have hpt_bd : ∀ x ∈ frontier Ω,
      ⟪carlemanFluxField ψ v t x, D.outwardNormal x⟫_ℝ =
        2 * s * lam * carlemanPhi d lam β t₀ x t * ⟪gradient d x, D.outwardNormal x⟫_ℝ *
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t := by
    intro x hx
    obtain ⟨hz0, hgz_n⟩ := hz_bd t ht x hx
    have hv0 : v (x, t) = 0 := by simp [v, hz0]
    have hvt0 : deriv (fun τ ↦ v (x, τ)) t = 0 :=
      deriv_eq_zero_of_eq_zero_on_Icc (by linarith) ht
        ((hv_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t)
        fun τ hτ ↦ by simp [v, (hz_bd τ hτ x hx).1]
    have hgv_eq : gradient (fun y ↦ v (y, t)) x =
        Real.exp (ψ (x, t)) • gradient (fun y ↦ z (y, t)) x := by
      rw [gradient_exp_mul_eq (hψ_cd.of_le (by norm_num)) hz x t, hz0, zero_smul, add_zero]
    have hgv_n : gradient (fun y ↦ v (y, t)) x =
        ⟪gradient (fun y ↦ v (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x := by
      rw [hgv_eq, real_inner_smul_left]
      conv_lhs => rw [hgz_n]
      rw [smul_smul]
    rw [inner_carlemanFluxField_eq_of_boundary_zero hv0 hvt0 (hunit_ν x hx) hgv_n,
      hgrad_sφ, gradient_carlemanPhi (hd.differentiable (by norm_num) x), hgv_eq,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, mul_pow,
      carlemanWeight_eq_sq]
    simp only [ψ]; ring
  have hdiff_meas : MeasurableSet (frontier Ω \ Γ) :=
    isClosed_frontier.measurableSet.diff hΓ_meas
  rw [← union_sdiff_cancel hΓ_sub, setIntegral_union disjoint_sdiff_self_right hdiff_meas
    (hflux_int.mono_set hΓ_sub) (hflux_int.mono_set sdiff_subset)]
  have hnonpos : ∫ x in frontier Ω \ Γ,
      ⟪carlemanFluxField ψ v t x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure ≤ 0 := by
    refine setIntegral_nonpos hdiff_meas fun x hx ↦ ?_
    rw [hpt_bd x hx.1]
    have h1 := carlemanPhi_pos d lam β t₀ x t
    have h2 := carlemanWeight_pos d lam β t₀ s x t
    have hrew : 2 * s * lam * carlemanPhi d lam β t₀ x t * ⟪gradient d x, D.outwardNormal x⟫_ℝ *
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t =
        ⟪gradient d x, D.outwardNormal x⟫_ℝ * (2 * s * lam * carlemanPhi d lam β t₀ x t *
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonpos_of_nonneg (hΓ_sign x hx) (by positivity)
  have hΓ_rhs_int : IntegrableOn (fun x ↦
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t) Γ D.boundaryMeasure :=
    (integrableOn_const (hs := measure_ne_top D.boundaryMeasure Γ) (C := M_z)).mono'
      (((continuous_inner.measurable.comp
          ((hgz_cont.comp (continuous_id.prodMk continuous_const)).measurable.prodMk
            hmeas_ν)).pow_const 2).mul
        (hw_cont.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
      ((ae_restrict_iff' hΓ_meas).mpr (Eventually.of_forall (hΓ_dom t ht)))
  have hΓ_le : ∫ x in Γ, ⟪carlemanFluxField ψ v t x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure ≤
      (2 * lam * Φ_max * K_gd) * s *
        (∫ x in Γ, ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hflux_int.mono_set hΓ_sub)
      (hΓ_rhs_int.const_mul ((2 * lam * Φ_max * K_gd) * s)) hΓ_meas fun x hxΓ ↦ ?_
    have hxfr := hΓ_sub hxΓ
    have hxcl := frontier_subset_closure hxfr
    rw [hpt_bd x hxfr]
    have hφ_le : carlemanPhi d lam β t₀ x t ≤ Φ_max :=
      (le_abs_self _).trans (hΦ_bd ⟨x, t⟩ ⟨hxcl, ht⟩)
    have hgd_le : ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ K_gd :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
        rw [hunit_ν x hxfr, mul_one]
        simpa [abs_of_nonneg (norm_nonneg _)] using hKgd_bd x hxcl))
    have hcoeff : 2 * s * lam * carlemanPhi d lam β t₀ x t * ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤
        (2 * lam * Φ_max * K_gd) * s := by
      have h1 : 2 * s * lam * carlemanPhi d lam β t₀ x t * ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤
          2 * s * lam * carlemanPhi d lam β t₀ x t * K_gd :=
        mul_le_mul_of_nonneg_left hgd_le (by have := carlemanPhi_pos d lam β t₀ x t; positivity)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hφ_le (by positivity : 0 ≤ 2 * s * lam)) hK_gd
      linarith
    have := mul_le_mul_of_nonneg_right hcoeff
      (by have := carlemanWeight_pos d lam β t₀ s x t; positivity :
        0 ≤ ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t)
    linarith
  linarith

private lemma carleman_fubini_ftc_bound
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam β δ t₀ s K_g K_t Φ_end : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hd : ContDiff ℝ 4 d) (hδ : 0 < δ) (hs1 : 1 ≤ s) (hK_t : 0 ≤ K_t)
    (hKg_bd : ∀ p ∈ closure Ω ×ˢ Icc (t₀ - δ) (t₀ + δ),
      |‖gradient (fun y ↦ carlemanPhi d lam β t₀ y p.2) p.1‖| ≤ K_g)
    (hKt_bd : ∀ p ∈ closure Ω ×ˢ Icc (t₀ - δ) (t₀ + δ),
      |deriv (fun τ ↦ carlemanPhi d lam β t₀ p.1 τ) p.2| ≤ K_t)
    (hΦ_end : ∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end)
    (hz : ContDiff ℝ 2 z) :
    let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ s * carlemanPhi d lam β t₀ p.1 p.2
    let v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ Real.exp (ψ p) * z p;
    -(∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
        deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2 -
          carlemanConjPot ψ x τ * v (x, τ) ^ 2) t) ≤
      (2 + 3 * K_g ^ 2 + K_t) * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
        (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  intro ψ v
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hI : IsCompact (Icc (t₀ - δ) (t₀ + δ)) := isCompact_Icc
  have hφ_cd : ContDiff ℝ 4 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      carlemanPhi d lam β t₀ p.1 p.2) := contDiff_carlemanPhi hd lam β t₀
  have hψ_cd : ContDiff ℝ 4 ψ := contDiff_const.mul hφ_cd
  have hv_cd : ContDiff ℝ 2 v := (hψ_cd.of_le (by norm_num)).exp.mul hz
  have hEdt_cont := continuous_deriv_carlemanEnergy hψ_cd hv_cd
  have hgz_cont := (contDiff_gradient_space (m := 1) hz (by norm_num)).continuous
  have hprod_int : Integrable (Function.uncurry fun t x ↦
      deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2 -
        carlemanConjPot ψ x τ * v (x, τ) ^ 2) t)
      ((volume.restrict (Ioc (t₀ - δ) (t₀ + δ))).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact ((hEdt_cont.comp continuous_swap).continuousOn.integrableOn_compact
      (hI.prod hK)).mono_set (prod_mono Ioc_subset_Icc_self subset_closure)
  have hswap : (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
        deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2 -
          carlemanConjPot ψ x τ * v (x, τ) ^ 2) t) =
      ∫ x in Ω, (‖gradient (fun y ↦ v (y, t₀ + δ)) x‖ ^ 2 -
          carlemanConjPot ψ x (t₀ + δ) * v (x, t₀ + δ) ^ 2 -
        (‖gradient (fun y ↦ v (y, t₀ - δ)) x‖ ^ 2 -
          carlemanConjPot ψ x (t₀ - δ) * v (x, t₀ - δ) ^ 2)) := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_integral_swap hprod_int]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_carlemanEnergy_time hψ_cd hv_cd x τ)
      ((continuous_deriv_carlemanEnergy_time hψ_cd hv_cd x).intervalIntegrable (t₀ - δ) (t₀ + δ))
  rw [hswap, ← integral_neg]
  have hgrad_sφ : ∀ x t, gradient (fun y ↦ ψ (y, t)) x =
      s • gradient (fun y ↦ carlemanPhi d lam β t₀ y t) x := fun x t ↦ by
    have hfd : DifferentiableAt ℝ (fun y ↦ carlemanPhi d lam β t₀ y t) x :=
      (hφ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
    rw [gradient, fderiv_const_mul hfd s, map_smul]; rfl
  have hdt_sφ : ∀ x t, deriv (fun τ ↦ ψ (x, τ)) t =
      s * deriv (fun τ ↦ carlemanPhi d lam β t₀ x τ) t := fun x t ↦ by
    have hfd : DifferentiableAt ℝ (fun τ ↦ carlemanPhi d lam β t₀ x τ) t :=
      (hφ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
    exact (hfd.hasDerivAt.const_mul s).deriv
  have hslice_bd : ∀ x ∈ Ω, ∀ t ∈ ({t₀ - δ, t₀ + δ} : Set ℝ),
      |‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 - carlemanConjPot ψ x t * v (x, t) ^ 2| ≤
        (2 + 3 * K_g ^ 2 + K_t) * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
          (z (x, t) ^ 2 + ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2) := by
    intro x hx t ht_mem
    have hxcl := subset_closure hx
    have ht_I : t ∈ Icc (t₀ - δ) (t₀ + δ) := by
      rcases ht_mem with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hφ_end : carlemanPhi d lam β t₀ x t ≤ Φ_end := by
      rcases ht_mem with rfl | rfl
      · rw [carlemanPhi_sub_eq_add d lam β t₀ δ x]; exact hΦ_end x hxcl
      · exact hΦ_end x hxcl
    have hw_le : carlemanWeight d lam β t₀ s x t ≤ Real.exp (2 * s * Φ_end) := by
      rw [carlemanWeight_apply]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hw_sq : Real.exp (ψ (x, t)) ^ 2 = carlemanWeight d lam β t₀ s x t :=
      (carlemanWeight_eq_sq d lam β t₀ s x t).symm
    have hgψ_le : ‖gradient (fun y ↦ ψ (y, t)) x‖ ≤ s * K_g := by
      rw [hgrad_sφ, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left
        (by simpa [abs_of_nonneg (norm_nonneg _)] using hKg_bd ⟨x, t⟩ ⟨hxcl, ht_I⟩) hs_pos.le
    have hdtψ_le : |deriv (fun τ ↦ ψ (x, τ)) t| ≤ s * K_t := by
      rw [hdt_sφ, abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (hKt_bd ⟨x, t⟩ ⟨hxcl, ht_I⟩) hs_pos.le
    have hgv_le : ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 ≤
        Real.exp (2 * s * Φ_end) * (2 * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 +
          2 * s ^ 2 * K_g ^ 2 * z (x, t) ^ 2) := by
      rw [gradient_exp_mul_eq (hψ_cd.of_le (by norm_num)) hz x t, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow, hw_sq]
      have htri : ‖gradient (fun y ↦ z (y, t)) x + z (x, t) • gradient (fun y ↦ ψ (y, t)) x‖ ≤
          ‖gradient (fun y ↦ z (y, t)) x‖ + |z (x, t)| * (s * K_g) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hgψ_le (abs_nonneg _)))
      have hsq : ‖gradient (fun y ↦ z (y, t)) x + z (x, t) • gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 ≤
          2 * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + 2 * s ^ 2 * K_g ^ 2 * z (x, t) ^ 2 := by
        set A : ℝ := ‖gradient (fun y ↦ z (y, t)) x‖
        set B : ℝ := |z (x, t)| * (s * K_g)
        have h1 : ‖gradient (fun y ↦ z (y, t)) x + z (x, t) • gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 ≤
            (A + B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : B ^ 2 = s ^ 2 * K_g ^ 2 * z (x, t) ^ 2 := by
          simp only [B, mul_pow, sq_abs]; ring
        nlinarith [sq_nonneg (A - B)]
      exact mul_le_mul hw_le hsq (sq_nonneg _) (Real.exp_pos _).le
    have hq_le : |carlemanConjPot ψ x t| ≤ (K_g ^ 2 + K_t) * (1 + s ^ 2) := by
      rw [carlemanConjPot_apply]
      have h1' : |‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2| ≤ (s * K_g) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hgψ_le 2
      have h2 := (abs_add_le (‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2)
        (deriv (fun τ ↦ ψ (x, τ)) t)).trans (add_le_add h1' hdtψ_le)
      nlinarith [sq_nonneg (s - 1), hK_t, sq_nonneg K_g]
    have hqv_le : |carlemanConjPot ψ x t * v (x, t) ^ 2| ≤
        Real.exp (2 * s * Φ_end) * ((K_g ^ 2 + K_t) * (1 + s ^ 2) * z (x, t) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (v (x, t)))]
      have hv2 : v (x, t) ^ 2 ≤ Real.exp (2 * s * Φ_end) * z (x, t) ^ 2 := by
        have : v (x, t) ^ 2 = carlemanWeight d lam β t₀ s x t * z (x, t) ^ 2 := by
          rw [← hw_sq]; simp only [v]; ring
        rw [this]; exact mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
      linarith [mul_le_mul hq_le hv2 (sq_nonneg _) (by positivity)]
    have habs : |‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 - carlemanConjPot ψ x t * v (x, t) ^ 2| ≤
        ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 + |carlemanConjPot ψ x t * v (x, t) ^ 2| := by
      have hsub := abs_sub (‖gradient (fun y ↦ v (y, t)) x‖ ^ 2)
        (carlemanConjPot ψ x t * v (x, t) ^ 2)
      rwa [abs_of_nonneg (sq_nonneg ‖gradient (fun y ↦ v (y, t)) x‖)] at hsub
    have h1 : 2 * s ^ 2 * K_g ^ 2 + (K_g ^ 2 + K_t) * (1 + s ^ 2) ≤
        (2 + 3 * K_g ^ 2 + K_t) * (1 + s ^ 2) := by nlinarith [sq_nonneg K_g]
    have h2 : (2 : ℝ) ≤ (2 + 3 * K_g ^ 2 + K_t) * (1 + s ^ 2) := by
      nlinarith [sq_nonneg K_g, hK_t, sq_nonneg s]
    have h3 := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg (z (x, t))))
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖gradient (fun y ↦ z (y, t)) x‖))
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (2 * s * Φ_end)).le
    linarith
  have hE_cont : ∀ τ, Continuous (fun x ↦
      ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2 - carlemanConjPot ψ x τ * v (x, τ) ^ 2) := fun τ ↦
    (((contDiff_gradient_space (m := 1) hv_cd (by norm_num)).continuous.comp
        (continuous_id.prodMk continuous_const)).norm.pow 2).sub
      (((contDiff_carlemanConjPot hψ_cd).continuous.comp
        (continuous_id.prodMk continuous_const)).mul
        ((hv_cd.continuous.comp (continuous_id.prodMk continuous_const)).pow 2))
  have hE_int : IntegrableOn (fun x ↦ -(‖gradient (fun y ↦ v (y, t₀ + δ)) x‖ ^ 2 -
      carlemanConjPot ψ x (t₀ + δ) * v (x, t₀ + δ) ^ 2 -
      (‖gradient (fun y ↦ v (y, t₀ - δ)) x‖ ^ 2 -
        carlemanConjPot ψ x (t₀ - δ) * v (x, t₀ - δ) ^ 2))) Ω volume :=
    (((hE_cont (t₀ + δ)).sub (hE_cont (t₀ - δ))).neg.continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  have hSE_int : ∀ τ, IntegrableOn (fun x ↦ z (x, τ) ^ 2 + ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2)
      Ω volume := fun τ ↦
    ((((hz.continuous.comp (continuous_id.prodMk continuous_const)).pow 2).add
      ((hgz_cont.comp (continuous_id.prodMk continuous_const)).norm.pow
        2)).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hmono := setIntegral_mono_on hE_int
    (((hSE_int (t₀ - δ)).add (hSE_int (t₀ + δ))).const_mul
      ((2 + 3 * K_g ^ 2 + K_t) * (1 + s ^ 2) * Real.exp (2 * s * Φ_end)))
    hΩ_open.measurableSet fun x hx ↦ by
      have hminus := (abs_le.mp (hslice_bd x hx (t₀ - δ) (Or.inl rfl))).2
      have hplus := (abs_le.mp (hslice_bd x hx (t₀ + δ) (Or.inr rfl))).1
      dsimp only [Pi.add_apply]; linarith
  dsimp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hSE_int (t₀ - δ)) (hSE_int (t₀ + δ))] at hmono
  simpa only [carlemanSliceEnergy_apply] using hmono

/-- **Global parabolic Carleman estimate for the heat operator $L_0 = \partial_t - \Delta$.**
On any bounded open Gauss--Green domain $\Omega \subset \mathbb{R}^n$ with $C^4$ weight phase
$d$ satisfying $0 < c_d \le \|\nabla d\|$ on $\overline{\Omega}$ and
$\langle \nabla d, \nu \rangle \le 0$ on $\partial\Omega \setminus \Gamma$, there exist
$\lambda_0 > 0$ and, for every $\lambda \ge \lambda_0$, constants $s_0 > 0$ and $C > 0$
independent of $z$, such that for all $s \ge s_0$, all upper bounds $\Phi_{\mathrm{end}}$ of
$\varphi(\cdot, t_0 \pm \delta)$ on $\overline{\Omega}$, and all $C^2$ functions $z$ vanishing on
$\partial\Omega \times [t_0 - \delta, t_0 + \delta]$ with normal-aligned gradient on
$\partial\Omega$,
$$
\int_{t_0-\delta}^{t_0+\delta} \int_\Omega
  \Big(\tfrac{1}{s}\big((\partial_t z)^2 + (\Delta z)^2\big) + s\|\nabla z\|^2 + s^3 z^2\Big)
  w\,dx\,dt
\le C \int_{t_0-\delta}^{t_0+\delta} \int_\Omega (L_0 z)^2 w\,dx\,dt
  + C s \int_{t_0-\delta}^{t_0+\delta} \int_\Gamma (\partial_\nu z)^2 w\,d\sigma\,dt
  + C (1 + s^2) e^{2 s \Phi_{\mathrm{end}}}
    \big(\mathcal{E}_1(z, \Omega, t_0 - \delta) + \mathcal{E}_1(z, \Omega, t_0 + \delta)\big).
$$ -/
theorem parabolic_carleman_estimate
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₀ > 0, ∃ C > 0, ∀ s ≥ s₀,
      ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 z →
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω,
        z (x, t) = 0 ∧
          gradient (fun y ↦ z (y, t)) x =
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
            s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          carlemanWeight d lam β t₀ s x t) ≤
        C * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
          C * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
              carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
          C * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
            (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · refine ⟨1, zero_lt_one, fun _ _ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ _ ↦ ?_⟩⟩
    have hΓ0 : Γ = ∅ := eq_empty_of_subset (by simpa [frontier_empty] using hΓ_sub) rfl
    simp [hΓ0, carlemanSliceEnergy_apply]
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, hdiv_GG⟩ := isGaussGreenBoundaryDomain_iff.mp hGG
  obtain ⟨lam₀, hlam₀_pos, hcoerc⟩ :=
    exists_carleman_coercivity (β := β) (t₀ := t₀) hΩ_bdd hΩ_ne hd hc_d hgrad_d hδ
  refine ⟨lam₀, hlam₀_pos, fun lam hlam ↦ ?_⟩
  obtain ⟨s₀, hs₀1, c₁, hc₁, c₃, hc₃, hcoerc_s⟩ := hcoerc lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀_pos hlam
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hKI : IsCompact (closure Ω ×ˢ Icc (t₀ - δ) (t₀ + δ)) := hK.prod isCompact_Icc
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ carlemanPhi d lam β t₀ p.1 p.2
  have hφ_cd : ContDiff ℝ 4 φ := contDiff_carlemanPhi hd lam β t₀
  obtain ⟨K_g, _, hKg_bd⟩ := exists_nonneg_bound_on_compact hKI
    (contDiff_gradient_space (m := 1) hφ_cd (by norm_num)).continuous.norm
  obtain ⟨K_t, hK_t, hKt_bd⟩ := exists_nonneg_bound_on_compact hKI
    (contDiff_deriv_time (m := 1) hφ_cd (by norm_num)).continuous
  obtain ⟨K_Δφ, _, hKΔ_bd⟩ := exists_nonneg_bound_on_compact hKI
    (contDiff_laplacian_space (m := 1) hφ_cd (by norm_num)).continuous
  obtain ⟨Φ_max, _, hΦ_bd⟩ := exists_nonneg_bound_on_compact hKI hφ_cd.continuous
  obtain ⟨K_gd, hK_gd, hKgd_bd⟩ := exists_nonneg_bound_on_compact hK
    (contDiff_gradient (k := 1) (hd.of_le (by norm_num))).continuous.norm
  let C_back : ℝ := max 3 (max ((2 + 24 * K_g ^ 2) / c₁)
    ((1 + 2 * K_g ^ 2 + 3 * (K_t + K_Δφ) ^ 2 + 3 * (2 * K_Δφ + K_t) ^ 2) / c₃))
  have hC_back_pos : 0 < C_back := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_bd : ℝ := 2 * lam * Φ_max * K_gd
  let C_end : ℝ := 2 + 3 * K_g ^ 2 + K_t
  let C : ℝ := C_back * max 2 (max C_bd C_end)
  have hC_pos : 0 < C := mul_pos hC_back_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  refine ⟨s₀, lt_of_lt_of_le zero_lt_one hs₀1, C, hC_pos, fun s hs Φ_end hΦ_end z hz hz_bd ↦ ?_⟩
  have hs1 : 1 ≤ s := hs₀1.trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ s * φ p
  let v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ Real.exp (ψ p) * z p
  have hψ_cd : ContDiff ℝ 4 ψ := contDiff_const.mul hφ_cd
  have hv_cd : ContDiff ℝ 2 v := (hψ_cd.of_le (by norm_num)).exp.mul hz
  have hgrad_sφ : ∀ x t, gradient (fun y ↦ ψ (y, t)) x = s • gradient (fun y ↦ φ (y, t)) x :=
    fun x t ↦ by
      have hfd : DifferentiableAt ℝ (fun y ↦ φ (y, t)) x :=
        (hφ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
      rw [gradient, fderiv_const_mul hfd s, map_smul]; rfl
  have hdt_sφ : ∀ x t, deriv (fun τ ↦ ψ (x, τ)) t = s * deriv (fun τ ↦ φ (x, τ)) t :=
    fun x t ↦ by
      have hfd : DifferentiableAt ℝ (fun τ ↦ φ (x, τ)) t :=
        (hφ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
      exact (hfd.hasDerivAt.const_mul s).deriv
  have hΔ_sφ : ∀ x t, Δ (fun y ↦ ψ (y, t)) x = s * Δ (fun y ↦ φ (y, t)) x := fun x t ↦ by
    have hfun : (fun y ↦ ψ (y, t)) = s • (fun y ↦ φ (y, t)) := rfl
    have hcd : ContDiffAt ℝ 2 (fun y ↦ φ (y, t)) x :=
      ((hφ_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    rw [hfun, InnerProductSpace.laplacian_smul s hcd, smul_eq_mul]
  let L_z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    ((1 / s) * (deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2) +
      s * ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 + s ^ 3 * z p ^ 2) *
      carlemanWeight d lam β t₀ s p.1 p.2
  let E_dt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) p.1‖ ^ 2 -
      carlemanConjPot ψ p.1 τ * v (p.1, τ) ^ 2) p.2
  have hpt : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      L_z (x, t) ≤ C_back * (2 * (heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) -
        E_dt (x, t) + fderivDivergence (carlemanFluxField ψ v t) x) := by
    intro x hx t ht
    have hxcl : x ∈ closure Ω := subset_closure hx
    obtain ⟨hgrad_coerc, hzero_coerc⟩ := hcoerc_s s hs x hxcl t ht
    have hw_sq : carlemanWeight d lam β t₀ s x t = Real.exp (ψ (x, t)) ^ 2 :=
      carlemanWeight_eq_sq d lam β t₀ s x t
    have hgψ_le : ‖gradient (fun y ↦ ψ (y, t)) x‖ ≤ s * K_g := by
      rw [hgrad_sφ, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left
        (by simpa [abs_of_nonneg (norm_nonneg _)] using hKg_bd ⟨x, t⟩ ⟨hxcl, ht⟩) hs_pos.le
    have hdtψ_le : |deriv (fun τ ↦ ψ (x, τ)) t| ≤ s * K_t := by
      rw [hdt_sφ, abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (hKt_bd ⟨x, t⟩ ⟨hxcl, ht⟩) hs_pos.le
    have hΔψ_le : |Δ (fun y ↦ ψ (y, t)) x| ≤ s * K_Δφ := by
      rw [hΔ_sφ, abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left (hKΔ_bd ⟨x, t⟩ ⟨hxcl, ht⟩) hs_pos.le
    have hback := carleman_pointwise_back_bound (hψ_cd.of_le (by norm_num)) hz hs1
      hc₁ hc₃ x t hgψ_le hdtψ_le hΔψ_le
    rw [← hw_sq] at hback
    have hconj : conjHeatOp ψ v x t = Real.exp (ψ (x, t)) * heatOp z x t := by
      have hz_fun : z = fun p ↦ Real.exp (-ψ p) * v p := funext fun p ↦ by
        simp only [v, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      conv_rhs => rw [hz_fun]
      exact (exp_mul_heatOp_exp_neg_mul (hψ_cd.of_le (by norm_num)) hv_cd x t).symm
    have hsq_split : carlemanSymOp ψ v x t ^ 2 + carlemanSkewOp ψ v x t ^ 2 +
          2 * carlemanSymOp ψ v x t * carlemanSkewOp ψ v x t ≤
        2 * (heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
          2 * Δ (fun y ↦ ψ (y, t)) x ^ 2 * v (x, t) ^ 2 := by
      have hsum : carlemanSymOp ψ v x t + carlemanSkewOp ψ v x t =
          Real.exp (ψ (x, t)) * heatOp z x t + Δ (fun y ↦ ψ (y, t)) x * v (x, t) := by
        rw [carlemanSymOp_add_carlemanSkewOp, hconj]
      have hsq : (carlemanSymOp ψ v x t + carlemanSkewOp ψ v x t) ^ 2 =
          (Real.exp (ψ (x, t)) * heatOp z x t + Δ (fun y ↦ ψ (y, t)) x * v (x, t)) ^ 2 :=
        congrArg (· ^ 2) hsum
      have hrew : (Real.exp (ψ (x, t)) * heatOp z x t) ^ 2 =
          heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t := by rw [hw_sq]; ring
      nlinarith [hsq, hrew, sq_nonneg (Real.exp (ψ (x, t)) * heatOp z x t -
        Δ (fun y ↦ ψ (y, t)) x * v (x, t))]
    have hid := carleman_pointwise_identity hψ_cd hv_cd x t
    have hgrad_v_coerc := hgrad_coerc (gradient (fun y ↦ v (y, t)) x)
    have hzero_v_coerc := mul_le_mul_of_nonneg_right hzero_coerc (sq_nonneg (v (x, t)))
    have hcore : carlemanSymOp ψ v x t ^ 2 + carlemanSkewOp ψ v x t ^ 2 +
          c₁ * s * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 + c₃ * s ^ 3 * v (x, t) ^ 2 ≤
        2 * (heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) -
          E_dt (x, t) + fderivDivergence (carlemanFluxField ψ v t) x := by
      dsimp only [E_dt, ψ, φ] at *; linarith
    exact hback.trans (mul_le_mul_of_nonneg_left hcore hC_back_pos.le)
  have hw_cont := continuous_carlemanWeight hd.continuous lam β t₀ s
  have hdtz_cont := (contDiff_deriv_time (m := 1) hz (by norm_num)).continuous
  have hΔz_cont := (contDiff_laplacian_space (m := 0) hz (by norm_num)).continuous
  have hgz_cont := (contDiff_gradient_space (m := 1) hz (by norm_num)).continuous
  have hLz_cont : Continuous L_z :=
    (((continuous_const.mul ((hdtz_cont.pow 2).add (hΔz_cont.pow 2))).add
      (continuous_const.mul (hgz_cont.norm.pow 2))).add
      (continuous_const.mul (hz.continuous.pow 2))).mul hw_cont
  have hHeat_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      heatOp z p.1 p.2 ^ 2 * carlemanWeight d lam β t₀ s p.1 p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        heatOp z p.1 p.2 ^ 2 * carlemanWeight d lam β t₀ s p.1 p.2) =
      fun p ↦ (deriv (fun τ ↦ z (p.1, τ)) p.2 - Δ (fun y ↦ z (y, p.2)) p.1) ^ 2 *
        carlemanWeight d lam β t₀ s p.1 p.2 from funext fun p ↦ by rw [heatOp_apply]]
    exact ((hdtz_cont.sub hΔz_cont).pow 2).mul hw_cont
  have hEdt_cont : Continuous E_dt := continuous_deriv_carlemanEnergy hψ_cd hv_cd
  obtain ⟨M_z, _, hMz_bd⟩ := exists_nonneg_bound_on_compact hKI ((hgz_cont.norm.pow 2).mul hw_cont)
  have hΓ_dom : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Γ,
      ‖⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t‖ ≤ M_z := fun t ht x hxΓ ↦ by
    have hxfr : x ∈ frontier Ω := hΓ_sub hxΓ
    have hw_nn : 0 ≤ carlemanWeight d lam β t₀ s x t := (carlemanWeight_pos d lam β t₀ s x t).le
    have h1 : |⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ| ≤
        ‖gradient (fun y ↦ z (y, t)) x‖ := by
      simpa [hunit_ν x hxfr] using
        abs_real_inner_le_norm (gradient (fun y ↦ z (y, t)) x) (D.outwardNormal x)
    have h2 : ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ≤
        ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right h2 hw_nn).trans
      (by simpa [abs_of_nonneg (by positivity :
        0 ≤ ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 * carlemanWeight d lam β t₀ s x t)] using
        hMz_bd ⟨x, t⟩ ⟨frontier_subset_closure hxfr, ht⟩)
  have hΓ_t_cont : ContinuousOn (fun t ↦ ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) (Icc (t₀ - δ) (t₀ + δ)) := by
    have : IsFiniteMeasure (D.boundaryMeasure.restrict Γ) := inferInstance
    refine continuousOn_of_dominated (bound := fun _ ↦ M_z)
      (fun t _ ↦ (((continuous_inner.measurable.comp
          ((hgz_cont.comp (continuous_id.prodMk continuous_const)).measurable.prodMk
            hmeas_ν)).pow_const 2).mul
        (hw_cont.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable)
      (fun t ht ↦ (ae_restrict_iff' hΓ_meas).mpr (Eventually.of_forall (hΓ_dom t ht)))
      (integrable_const M_z)
      (Eventually.of_forall fun x ↦
        (((hgz_cont.comp (continuous_const.prodMk continuous_id)).inner continuous_const).pow 2
          |>.mul (hw_cont.comp (continuous_const.prodMk continuous_id))).continuousOn)
  have hspatial : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      (∫ x in Ω, L_z (x, t)) ≤ C_back * (2 * (∫ x in Ω,
          heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) -
        (∫ x in Ω, E_dt (x, t)) +
        C_bd * s * (∫ x in Γ, ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure)) := by
    intro t ht
    obtain ⟨hdiv_int, _, _⟩ := hdiv_GG (carlemanFluxField ψ v t)
      (contDiff_carlemanFluxField hψ_cd hv_cd t)
    have hL_int := slice_integrableOn_of_continuous hΩ_bdd hLz_cont t
    have hH_int := slice_integrableOn_of_continuous hΩ_bdd hHeat_cont t
    have hE_int := slice_integrableOn_of_continuous hΩ_bdd hEdt_cont t
    have h2H_int : IntegrableOn (fun x ↦ 2 * (heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t))
        Ω volume := hH_int.const_mul 2
    have h2HE_int : IntegrableOn (fun x ↦ 2 * (heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) -
        E_dt (x, t)) Ω volume := h2H_int.sub hE_int
    have hmono := setIntegral_mono_on hL_int
      ((h2HE_int.add hdiv_int).const_mul C_back)
      hΩ_open.measurableSet fun x hx ↦ by
        simpa only [Pi.add_apply] using hpt x hx t ht
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add h2HE_int hdiv_int, integral_sub h2H_int hE_int,
      integral_const_mul] at hmono
    have hbd_t := carleman_boundary_flux_bound hGG hΓ_sub hΓ_meas hd hlam_pos hs_pos hδ
      hK_gd hΦ_bd hKgd_bd hΓ_sign hz hz_bd hΓ_dom ht
    exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hC_back_pos.le)
  have htime_mono : (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, L_z (x, t)) ≤
      C_back * (2 * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) -
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, E_dt (x, t)) +
        C_bd * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure)) := by
    have h1 := (slice_integral_continuousOn_of_continuous hΩ_open hΩ_bdd
      (a := t₀ - δ) (b := t₀ + δ) hLz_cont).intervalIntegrable_of_Icc (μ := volume) hab
    have h2 := (slice_integral_continuousOn_of_continuous hΩ_open hΩ_bdd
      (a := t₀ - δ) (b := t₀ + δ) hHeat_cont).intervalIntegrable_of_Icc (μ := volume) hab
    have h3 := (slice_integral_continuousOn_of_continuous hΩ_open hΩ_bdd
      (a := t₀ - δ) (b := t₀ + δ) hEdt_cont).intervalIntegrable_of_Icc (μ := volume) hab
    have h4 := hΓ_t_cont.intervalIntegrable_of_Icc (μ := volume) hab
    have hle := intervalIntegral.integral_mono_on hab h1
      ((((h2.const_mul 2).sub h3).add (h4.const_mul (C_bd * s))).const_mul C_back) hspatial
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((h2.const_mul 2).sub h3) (h4.const_mul (C_bd * s)),
      intervalIntegral.integral_sub (h2.const_mul 2) h3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    exact hle
  have hFubini_FTC : -(∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, E_dt (x, t)) ≤
      C_end * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
        (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) :=
    carleman_fubini_ftc_bound hΩ_open hΩ_bdd hd hδ hs1 hK_t hKg_bd hKt_bd hΦ_end hz
  have hHeat_nn : 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
      heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x ↦ by have := carlemanWeight_pos d lam β t₀ s x t; positivity)
  have hΓ_nn : 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x ↦ by have := carlemanWeight_pos d lam β t₀ s x t; positivity)
  have hSE_nn : 0 ≤ (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
      (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
    have := carlemanSliceEnergy_nonneg z Ω (t₀ - δ)
    have := carlemanSliceEnergy_nonneg z Ω (t₀ + δ)
    positivity
  have h2C : C_back * 2 ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hC_back_pos.le
  have hbdC : C_back * C_bd ≤ C :=
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hC_back_pos.le
  have hendC : C_back * C_end ≤ C :=
    mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hC_back_pos.le
  have hinner : 2 * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) -
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, E_dt (x, t)) +
        C_bd * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) ≤
      2 * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
        C_end * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
          (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) +
        C_bd * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) := by linarith [hFubini_FTC]
  have hcomb := htime_mono.trans (mul_le_mul_of_nonneg_left hinner hC_back_pos.le)
  have hterm1 := mul_le_mul_of_nonneg_right h2C hHeat_nn
  have hterm2 := mul_le_mul_of_nonneg_right hbdC (mul_nonneg hs_pos.le hΓ_nn)
  have hterm3 := mul_le_mul_of_nonneg_right hendC hSE_nn
  dsimp only [L_z] at hcomb
  linarith

end CarlemanEstimate

/-! ### Lower-Order Perturbation Absorption -/

section PerturbedCarleman

variable {n : ℕ}

/-- **Parabolic Carleman estimate with bounded measurable lower-order perturbations.**
For measurable drift $b$ and potential $c$ satisfying $\|b(x, t)\| \le B$ and $|c(x, t)| \le C_0$
on $\Omega \times [t_0 - \delta, t_0 + \delta]$, the lower-order terms $b \cdot \nabla z + c z$
are absorbed into the left-hand side of `parabolic_carleman_estimate` for all sufficiently large
$s \ge s_1$. -/
theorem parabolic_carleman_estimate_perturbed
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ)
    (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₁ > 0, ∃ C' > 0, ∀ s ≥ s₁,
      ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 z →
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω,
        z (x, t) = 0 ∧
          gradient (fun y ↦ z (y, t)) x =
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ • D.outwardNormal x) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
            s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          carlemanWeight d lam β t₀ s x t) ≤
        C' * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
          C' * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
              carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
          C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
            (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨lam₀, hlam₀, hbase⟩ := parabolic_carleman_estimate (β := β) hΩ_open hΩ_bdd hGG hΓ_sub
    hΓ_meas hd hc_d hgrad_d hΓ_sign hδ
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨s₀, hs₀, C, hC, hcar⟩ := hbase lam hlam
  let s₁ : ℝ := max s₀ (max 1 (max (6 * C * B ^ 2) (6 * C * C₀ ^ 2)))
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hs₀ (le_max_left _ _)
  refine ⟨s₁, hs₁_pos, 6 * C, by positivity, fun s hs Φ_end hΦ_end z hz hz_bd ↦ ?_⟩
  have hs_s₀ : s₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : 1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs_B : 6 * C * B ^ 2 ≤ s :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs
  have hs_C₀ : 6 * C * C₀ ^ 2 ≤ s :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hbase_s := hcar s hs_s₀ Φ_end hΦ_end z hz hz_bd
  have hKI : IsCompact (closure Ω ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have hw_cont := continuous_carlemanWeight hd.continuous lam β t₀ s
  have hdtz_cont := (contDiff_deriv_time (m := 1) hz (by norm_num)).continuous
  have hΔz_cont := (contDiff_laplacian_space (m := 0) hz (by norm_num)).continuous
  have hgz_cont := (contDiff_gradient_space (m := 1) hz (by norm_num)).continuous
  have hHeat_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatOp z p.1 p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatOp z p.1 p.2) =
      fun p ↦ deriv (fun τ ↦ z (p.1, τ)) p.2 - Δ (fun y ↦ z (y, p.2)) p.1 from
      funext fun p ↦ heatOp_apply z p.1 p.2]
    exact hdtz_cont.sub hΔz_cont
  have hHeat_sq_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      heatOp z p.1 p.2 ^ 2 * carlemanWeight d lam β t₀ s p.1 p.2) :=
    (hHeat_cont.pow 2).mul hw_cont
  have hLz_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ((1 / s) * (deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2) +
        s * ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 + s ^ 3 * z p ^ 2) *
        carlemanWeight d lam β t₀ s p.1 p.2) :=
    (((continuous_const.mul ((hdtz_cont.pow 2).add (hΔz_cont.pow 2))).add
      (continuous_const.mul (hgz_cont.norm.pow 2))).add
      (continuous_const.mul (hz.continuous.pow 2))).mul hw_cont
  have hP_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      parabolicLinearOp b c z p.1 p.2 ^ 2 * carlemanWeight d lam β t₀ s p.1 p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        parabolicLinearOp b c z p.1 p.2 ^ 2 * carlemanWeight d lam β t₀ s p.1 p.2) =
      fun p ↦ (heatOp z p.1 p.2 - ⟪b p, gradient (fun y ↦ z (y, p.2)) p.1⟫_ℝ - c p * z p) ^ 2 *
        carlemanWeight d lam β t₀ s p.1 p.2 from funext fun p ↦ by rw [parabolicLinearOp_apply]]
    exact (((hHeat_cont.measurable.sub
      (continuous_inner.measurable.comp (hb_meas.prodMk hgz_cont.measurable))).sub
      (hc_meas.mul hz.continuous.measurable)).pow_const 2).mul hw_cont.measurable
  obtain ⟨M_P, _, hMP_bd⟩ := exists_nonneg_bound_on_compact hKI
    (((hHeat_cont.abs.add (continuous_const.mul hgz_cont.norm)).add
      (continuous_const.mul hz.continuous.abs)).pow 2 |>.mul hw_cont :
      Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (|heatOp z p.1 p.2| + |B| * ‖gradient (fun y ↦ z (y, p.2)) p.1‖ +
          |C₀| * |z p|) ^ 2 * carlemanWeight d lam β t₀ s p.1 p.2)
  have hP_pt_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      ‖parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t‖ ≤ M_P := by
    intro x hx t ht
    have hw_nn := (carlemanWeight_pos d lam β t₀ s x t).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |parabolicLinearOp b c z x t| ≤
        |heatOp z x t| + |B| * ‖gradient (fun y ↦ z (y, t)) x‖ + |C₀| * |z (x, t)| := by
      rw [parabolicLinearOp_apply]
      have hbi : |⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ| ≤
          |B| * ‖gradient (fun y ↦ z (y, t)) x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((hb_bd x hx t ht).trans (le_abs_self B)) (norm_nonneg _))
      have hci : |c (x, t) * z (x, t)| ≤ |C₀| * |z (x, t)| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hc_bd x hx t ht).trans (le_abs_self C₀)) (abs_nonneg _)
      have ha1 := abs_sub (heatOp z x t - ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ)
        (c (x, t) * z (x, t))
      have ha2 := abs_sub (heatOp z x t) (⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ)
      linarith
    have h2 : parabolicLinearOp b c z x t ^ 2 ≤
        (|heatOp z x t| + |B| * ‖gradient (fun y ↦ z (y, t)) x‖ + |C₀| * |z (x, t)|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact (mul_le_mul_of_nonneg_right h2 hw_nn).trans (by
      have hnn : 0 ≤ (|heatOp z x t| + |B| * ‖gradient (fun y ↦ z (y, t)) x‖ +
          |C₀| * |z (x, t)|) ^ 2 * carlemanWeight d lam β t₀ s x t := by positivity
      simpa [abs_of_nonneg hnn] using hMP_bd ⟨x, t⟩ ⟨subset_closure hx, ht⟩)
  have hP_slice_int : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      IntegrableOn (fun x ↦ parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t)
        Ω volume := fun t ht ↦
    (integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne) (C := M_P)).mono'
      (hP_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      ((ae_restrict_iff' hΩ_open.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ hP_pt_bd x hx t ht))
  have hP_t_int : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t)
      volume (t₀ - δ) (t₀ + δ) := by
    have hprod : Integrable (Function.uncurry fun t x ↦
        parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t)
        ((volume.restrict (Ioc (t₀ - δ) (t₀ + δ))).prod (volume.restrict Ω)) := by
      rw [Measure.prod_restrict]
      have hfin : volume (Ioc (t₀ - δ) (t₀ + δ) ×ˢ Ω) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne hΩ_bdd.measure_lt_top.ne
      refine (integrableOn_const (hs := hfin) (C := M_P)).mono'
        (hP_meas.comp measurable_swap).aestronglyMeasurable ?_
      refine (ae_restrict_iff' (measurableSet_Ioc.prod hΩ_open.measurableSet)).mpr
        (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hP_pt_bd x hx t (Ioc_subset_Icc_self ht))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hprod.integral_prod_left
  have hpert_int : C * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
        heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) ≤
      3 * C * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
        (1 / 2) * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
            s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          carlemanWeight d lam β t₀ s x t) := by
    have hspatial : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        C * (∫ x in Ω, heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) ≤
          3 * C * (∫ x in Ω, parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
          (1 / 2) * (∫ x in Ω,
            ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
              s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
            carlemanWeight d lam β t₀ s x t) := by
      intro t ht
      have hH_int := slice_integrableOn_of_continuous hΩ_bdd hHeat_sq_cont t
      have hL_int := slice_integrableOn_of_continuous hΩ_bdd hLz_cont t
      have hP_int := hP_slice_int t ht
      have hmono := setIntegral_mono_on (hH_int.const_mul C)
        ((hP_int.const_mul (3 * C)).add (hL_int.const_mul (1 / 2)))
        hΩ_open.measurableSet fun x hx ↦ by
        have h3 : heatOp z x t ^ 2 ≤ 3 * parabolicLinearOp b c z x t ^ 2 +
            3 * B ^ 2 * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + 3 * C₀ ^ 2 * z (x, t) ^ 2 := by
          have hsum : heatOp z x t = parabolicLinearOp b c z x t +
              ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ + c (x, t) * z (x, t) := by
            rw [parabolicLinearOp_apply]; ring
          have h3a : ∀ u v w : ℝ, (u + v + w) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 :=
            fun u v w ↦ by nlinarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (v - w)]
          have hb2 : ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ ^ 2 ≤
              B ^ 2 * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by
            have h1 : |⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ| ≤
                B * ‖gradient (fun y ↦ z (y, t)) x‖ :=
              (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb_bd x hx t ht)
                (norm_nonneg _))
            have h2 : ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ ^ 2 ≤
                (B * ‖gradient (fun y ↦ z (y, t)) x‖) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            nlinarith
          have hc2 : (c (x, t) * z (x, t)) ^ 2 ≤ C₀ ^ 2 * z (x, t) ^ 2 := by
            rw [mul_pow, ← sq_abs (c (x, t))]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hc_bd x hx t ht) 2) (sq_nonneg _)
          rw [hsum]
          have := h3a (parabolicLinearOp b c z x t) ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ
            (c (x, t) * z (x, t))
          linarith
        have hs_le_s3 : s ≤ s ^ 3 := by
          have hs2 : s ≤ s ^ 2 := by nlinarith
          exact hs2.trans (by simpa [pow_succ] using mul_le_mul_of_nonneg_left hs1 (sq_nonneg s))
        have hcore : C * heatOp z x t ^ 2 ≤ 3 * C * parabolicLinearOp b c z x t ^ 2 +
            (1 / 2) * ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
              s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) := by
          have hpos : 0 ≤ (1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) :=
            by positivity
          nlinarith [sq_nonneg ‖gradient (fun y ↦ z (y, t)) x‖, sq_nonneg (z (x, t))]
        have hmul := mul_le_mul_of_nonneg_right hcore (carlemanWeight_pos d lam β t₀ s x t).le
        dsimp only [Pi.add_apply]; linarith
      dsimp only [Pi.add_apply] at hmono
      rw [integral_const_mul, integral_add (hP_int.const_mul (3 * C)) (hL_int.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have h1 := (slice_integral_continuousOn_of_continuous hΩ_open hΩ_bdd
      (a := t₀ - δ) (b := t₀ + δ) hHeat_sq_cont).intervalIntegrable_of_Icc (μ := volume) hab
    have h2 := (slice_integral_continuousOn_of_continuous hΩ_open hΩ_bdd
      (a := t₀ - δ) (b := t₀ + δ) hLz_cont).intervalIntegrable_of_Icc (μ := volume) hab
    have hle := intervalIntegral.integral_mono_on hab (h1.const_mul C)
      ((hP_t_int.const_mul (3 * C)).add (h2.const_mul (1 / 2))) hspatial
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hP_t_int.const_mul (3 * C)) (h2.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    exact hle
  have hΓ_nn : 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x ↦ by have := carlemanWeight_pos d lam β t₀ s x t; positivity)
  have hSE_nn : 0 ≤ (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
      (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
    have := carlemanSliceEnergy_nonneg z Ω (t₀ - δ)
    have := carlemanSliceEnergy_nonneg z Ω (t₀ + δ)
    positivity
  have hΓ_term : 0 ≤ C * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) := by positivity
  have hSE_term : 0 ≤ C * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
      (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
    simpa [mul_assoc] using mul_nonneg hC.le hSE_nn
  linarith

end PerturbedCarleman

/-! ### Active Geometric Witness on the Two-Dimensional Unit Ball -/

section GeometricWitness

/-- **Active `[Nontrivial]` geometric witness for `parabolic_carleman_estimate`.**
On the two-dimensional Euclidean unit ball $\Omega = B(0, 1) \subset \mathbb{R}^2$ equipped with
`ballGaussGreenBundle 0 1`, the linear weight function $d(x) = x_0 + 2$ and open eastern
hemisphere $\Gamma = \partial B(0, 1) \cap \{x_0 > 0\}$ satisfy all geometric hypotheses of
`parabolic_carleman_estimate` (with $c_d = 1$), and both $\Gamma$ and
$\partial\Omega \setminus \Gamma$ are nonempty. -/
theorem exists_carleman_geometry_unitBall2 :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let D : GaussGreenBundle 2 := ballGaussGreenBundle (0 : EuclideanSpace ℝ (Fin 2)) 1
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := frontier Ω ∩ {x | 0 < x 0}
    let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + 2
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsGaussGreenBoundaryDomain Ω D ∧
      Γ ⊆ frontier Ω ∧ MeasurableSet Γ ∧ Γ.Nonempty ∧ (frontier Ω \ Γ).Nonempty ∧
      ContDiff ℝ 4 d ∧ (∀ x ∈ closure Ω, (1 : ℝ) ≤ ‖gradient d x‖) ∧
      (∀ x ∈ frontier Ω \ Γ, ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0) := by
  intro Ω D Γ d
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd_eq : d = fun x ↦ p0 x + 2 := rfl
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hgrad_d : ∀ x, gradient d x = EuclideanSpace.single (0 : Fin 2) 1 := fun x ↦ by
    have hfd : fderiv ℝ d x = p0 := (p0.hasFDerivAt.add_const 2).fderiv
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfd]
    simp [p0, EuclideanSpace.inner_single_left]
  have hfr : frontier Ω = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    frontier_ball 0 one_ne_zero
  refine ⟨isOpen_ball, isBounded_ball, isGaussGreenBoundaryDomain_ball (le_refl 2) 0 zero_lt_one,
    inter_subset_left,
    isClosed_frontier.measurableSet.inter
      (isOpen_lt continuous_const p0.continuous).measurableSet, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · rw [hfr, mem_sphere_zero_iff_norm, he0_norm]
    · simp
  · refine ⟨-EuclideanSpace.single 0 1, ?_, ?_⟩
    · rw [hfr, mem_sphere_zero_iff_norm, norm_neg, he0_norm]
    · intro h
      have h0 : 0 < (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := h.2
      simp at h0
      linarith
  · rw [hd_eq]; exact p0.contDiff.add contDiff_const
  · intro x _
    rw [hgrad_d, he0_norm]
  · intro x ⟨hxfr, hxnot⟩
    have hxnorm : ‖x‖ = 1 := by rwa [hfr, mem_sphere_zero_iff_norm] at hxfr
    have hx0 : x 0 ≤ 0 := not_lt.mp fun hlt ↦ hxnot ⟨hxfr, hlt⟩
    rw [hgrad_d, show D.outwardNormal x = ‖x - 0‖⁻¹ • (x - 0) from
      congrFun (ballGaussGreenBundle_outwardNormal 0 1) x, sub_zero, hxnorm, inv_one, one_smul]
    simpa [EuclideanSpace.inner_single_left] using hx0

end GeometricWitness

end TauCeti.PDE
