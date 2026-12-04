module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.GeometricFlow.DualityFlow
import PaperLib.Geometry.GeometricFlow.HypDualFlow
import PaperLib.Geometry.GeometricFlow.HypTotallyUmbilic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hyperbolic Harmonic Mean Curvature Flow Step-Two Descent

Elementary symmetric curvature inequalities (with equality characterization) and step-two
monotonicity with totally-umbilic equality rigidity along hyperbolic harmonic mean curvature flow
(HMCF).

## Main results

* `PaperLib.SpaceForm.normElemSymm_mul_top_div_le`: for positive principal curvatures
  $\kappa_i > 0$, $E_m(\kappa)\,(E_n(\kappa)/E_{n-1}(\kappa)) \le E_{m+1}(\kappa)$.
* `PaperLib.SpaceForm.normElemSymm_mul_top_div_eq_iff`: for $n \ge 2$, $m + 2 \le n$, and
  $\kappa_i > 0$, equality in $E_m(\kappa)\,(E_n(\kappa)/E_{n-1}(\kappa)) = E_{m+1}(\kappa)$
  forces all $\kappa_i$ to be equal.
* `PaperLib.SpaceForm.hyp_hmcf_step_ineq`: pointwise-integrated step-two variational inequality
  along hyperbolic HMCF.
* `PaperLib.SpaceForm.hyp_hmcf_profile_deriv_of_le`: quermassintegral ODEs and geodesic-ball
  profile derivative along hyperbolic HMCF for any $m + 2 \le n$.
* `PaperLib.SpaceForm.hyp_hmcf_step_two_descent`: Gronwall step-two descent
  $W_{m+2} \le f_{m+2}(\zeta_{n-1}) \implies W_m \le f_m(\zeta_{n-1})$ with equality forcing a
  hyperbolic geodesic ball via totally-umbilic rigidity
  (`PaperLib.SpaceForm.isHypGeodesicBall_of_totallyUmbilic`).

## References

* B. Andrews, Y. Hu, and H. Li, *"Harmonic mean curvature flow and geometric inequalities"*,
  Adv. Math. **375** (2020), 107393, DOI `10.1016/j.aim.2020.107393`.
-/

open MeasureTheory Set Filter Topology
open scoped SpaceForm

namespace PaperLib.SpaceForm

public section
open PaperLib.Geometry.GeometricFlow
open PaperLib.Geometry.Hyperbolic

open _root_.SpaceForm

private lemma integrableOn_of_setIntegral_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} (hf : ∫ x in s, f x ∂μ ≠ 0) :
    IntegrableOn f s μ := by
  by_contra hnot; exact hf (MeasureTheory.integral_undef hnot)

private lemma normElemSymm_le_mul_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {μ : Fin n → ℝ} (hμ : ∀ i : Fin n, 0 < μ i) :
    normElemSymm k μ ≤ normElemSymm (k - 1) μ * normElemSymm 1 μ := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have h1 := normElemSymm_pow_le_pred hk1 hkn hμ_nn
  have h2 := maclaurin_normElemSymm (s := 1) (t := k) le_rfl hk1 hkn hμ_nn
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h2
  have hEk_pos := normElemSymm_pos hkn hμ
  rw [show normElemSymm k μ =
      normElemSymm k μ ^ (((k : ℝ) - 1) / (k : ℝ)) *
        normElemSymm k μ ^ (1 / (k : ℝ)) by
    rw [← Real.rpow_add hEk_pos, show (((k : ℝ) - 1) / (k : ℝ)) + 1 / (k : ℝ) = 1 by
      field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring, Real.rpow_one]]
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hEk_pos.le _)
    (normElemSymm_nonneg (k - 1) hμ_nn)

/-- **Newton–Maclaurin reciprocal curvature inequality**: for $n \ge 1$, $m \le n - 1$, and
positive $\kappa : \mathrm{Fin}\,n \to \mathbb{R}$,
$E_m(\kappa)\,(E_n(\kappa)/E_{n-1}(\kappa)) \le E_{m+1}(\kappa)$. -/
theorem normElemSymm_mul_top_div_le {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {κ : Fin n → ℝ} (hκ : ∀ i : Fin n, 0 < κ i) :
    normElemSymm m κ *
        (normElemSymm n κ / normElemSymm (n - 1) κ) ≤
      normElemSymm (m + 1) κ := by
  have hκ_ne : ∀ i, κ i ≠ 0 := fun i ↦ (hκ i).ne'
  have hEn := normElemSymm_pos le_rfl hκ
  have hEn1 := normElemSymm_pos (Nat.sub_le n 1) hκ
  have hkey := normElemSymm_le_mul_one (k := n - m) (by omega) (Nat.sub_le n m)
    fun i ↦ inv_pos.mpr (hκ i)
  rw [normElemSymm_sub_inv (by omega) hκ_ne,
    show n - m - 1 = n - (m + 1) by omega, normElemSymm_sub_inv (by omega) hκ_ne,
    show (1 : ℕ) = n - (n - 1) by omega,
    normElemSymm_sub_inv (k := n - 1) (Nat.sub_le n 1) hκ_ne,
    show m + (n - (n - 1)) = m + 1 by omega] at hkey
  have hmul := mul_le_mul_of_nonneg_right hkey
    (mul_nonneg hEn.le (div_nonneg hEn.le hEn1.le))
  have hlhs : normElemSymm m κ / normElemSymm n κ *
      (normElemSymm n κ * (normElemSymm n κ / normElemSymm (n - 1) κ)) =
      normElemSymm m κ * (normElemSymm n κ / normElemSymm (n - 1) κ) := by
    field_simp [hEn.ne', hEn1.ne']
  have hrhs : normElemSymm (m + 1) κ / normElemSymm n κ *
      (normElemSymm (n - 1) κ / normElemSymm n κ) *
      (normElemSymm n κ * (normElemSymm n κ / normElemSymm (n - 1) κ)) =
      normElemSymm (m + 1) κ := by
    field_simp [hEn.ne', hEn1.ne']
  linarith

/-- **Equality rigidity for `normElemSymm_mul_top_div_le`**: for $n \ge 2$, $m + 2 \le n$, and
positive $\kappa : \mathrm{Fin}\,n \to \mathbb{R}$, equality
$E_m(\kappa)\,(E_n(\kappa)/E_{n-1}(\kappa)) = E_{m+1}(\kappa)$ implies that all entries $\kappa_i$
are equal. -/
theorem normElemSymm_mul_top_div_eq_iff {n m : ℕ} (hn : 2 ≤ n) (hm : m + 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ i : Fin n, 0 < κ i)
    (heq : normElemSymm m κ *
        (normElemSymm n κ / normElemSymm (n - 1) κ) =
      normElemSymm (m + 1) κ) :
    ∀ i j : Fin n, κ i = κ j := by
  let μ : Fin n → ℝ := fun i ↦ (κ i)⁻¹
  have hμ : ∀ i, 0 < μ i := fun i ↦ inv_pos.mpr (hκ i)
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hκ_ne : ∀ i, κ i ≠ 0 := fun i ↦ (hκ i).ne'
  have hEn := normElemSymm_pos le_rfl hκ
  have hEn1 := normElemSymm_pos (Nat.sub_le n 1) hκ
  have hkey_eq : normElemSymm (n - m) μ =
      normElemSymm (n - m - 1) μ * normElemSymm 1 μ := by
    dsimp only [μ]
    rw [normElemSymm_sub_inv (by omega) hκ_ne, show n - m - 1 = n - (m + 1) by omega,
      normElemSymm_sub_inv (by omega) hκ_ne, show (1 : ℕ) = n - (n - 1) by omega,
      normElemSymm_sub_inv (k := n - 1) (Nat.sub_le n 1) hκ_ne,
      show m + (n - (n - 1)) = m + 1 by omega]
    have h1 := congrArg (· * normElemSymm (n - 1) κ) heq
    field_simp [hEn.ne', hEn1.ne'] at h1 ⊢; linarith
  have hk2 : 2 ≤ n - m := by omega
  have hkn : n - m ≤ n := Nat.sub_le n m
  have h1 := normElemSymm_pow_le_pred (by omega : 1 ≤ n - m) hkn hμ_nn
  have h2 := maclaurin_normElemSymm (s := 1) (t := n - m) le_rfl (by omega) hkn hμ_nn
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h2
  have hEk_pos := normElemSymm_pos hkn hμ
  have hpow : normElemSymm (n - m) μ =
      normElemSymm (n - m) μ ^ ((((n - m : ℕ) : ℝ) - 1) / ((n - m : ℕ) : ℝ)) *
        normElemSymm (n - m) μ ^ (1 / ((n - m : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hEk_pos,
      show ((((n - m : ℕ) : ℝ) - 1) / ((n - m : ℕ) : ℝ)) + 1 / ((n - m : ℕ) : ℝ) = 1 by
        field_simp [Nat.cast_ne_zero.mpr (by omega : n - m ≠ 0)]; ring, Real.rpow_one]
  have hmac_eq : normElemSymm (n - m) μ ^ (1 / ((n - m : ℕ) : ℝ)) =
      normElemSymm 1 μ := by
    refine le_antisymm h2 (le_of_not_gt fun hlt ↦ ?_)
    have hlt1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hEk_pos _))
      (mul_le_mul_of_nonneg_right h1 (normElemSymm_pos (by omega) hμ).le)
    linarith
  exact fun i j ↦ inv_injective
    ((maclaurin_normElemSymm_one_eq_iff hk2 hkn hμ_nn).mp hmac_eq i j)

private lemma isHypGeodesicBall_beltramiBoostHyp_iff {n : ℕ} (z : HypAmbient n)
    {K : Set (HypAmbient n)} :
    IsHypGeodesicBall (beltramiBoostHyp z '' K) ↔ IsHypGeodesicBall K := by
  refine ⟨fun ⟨w, r, hr, himg⟩ ↦ ⟨(beltramiBoostHyp z).symm w, r, hr, ?_⟩,
    fun ⟨w, r, hr, hB⟩ ↦ ⟨beltramiBoostHyp z w, r, hr, ?_⟩⟩
  · rw [hypGeodesicBall_def, ← (beltramiBoostHyp z).symm.image_closedBall, ← hypGeodesicBall_def,
      ← himg]
    ext x; simp
  · rw [hB, hypGeodesicBall_def, hypGeodesicBall_def, (beltramiBoostHyp z).image_closedBall]

private lemma hypBallProfile_top_add_half {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    ((n : ℝ) + 1)⁻¹ * (unitSphereArea n * Real.cosh r ^ n) -
        ((n : ℝ) / 2) * hypBallProfile n (n - 1) r =
      unitSphereArea n / ((n : ℝ) + 1) := by
  let g : ℝ → ℝ := fun s ↦ ((n : ℝ) + 1)⁻¹ *
    (unitSphereArea n * Real.cosh s ^ n) -
    ((n : ℝ) / 2) * hypBallProfile n (n - 1) s
  have hg0 : g 0 = unitSphereArea n / ((n : ℝ) + 1) := by
    simp [g, Real.cosh_zero, hypBallProfile_zero hn (Nat.sub_le n 1), div_eq_inv_mul]
  have hcont : ContinuousOn g (Ici 0) :=
    ((continuous_const.mul (continuous_const.mul ((Real.continuous_cosh).pow n))).continuousOn).sub
      (continuousOn_const.mul (continuousOn_hypBallProfile hn (Nat.sub_le n 1)))
  have hderiv : ∀ s ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt g 0 (interior (Ici (0 : ℝ))) s := by
    intro s hs
    have hs_pos : 0 < s := by rwa [interior_Ici] at hs
    have h1 : HasDerivAt (fun u ↦ ((n : ℝ) + 1)⁻¹ *
        (unitSphereArea n * Real.cosh u ^ n))
        (((n : ℝ) + 1)⁻¹ * (unitSphereArea n *
          ((n : ℝ) * Real.cosh s ^ (n - 1) * Real.sinh s))) s :=
      (((Real.hasDerivAt_cosh s).pow n).const_mul _).const_mul _
    have h2 := (hasDerivAt_hypBallProfile hn (Nat.sub_le n 1) hs_pos).const_mul ((n : ℝ) / 2)
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    rw [roundSphereVolume_eq_unitSphereArea, Nat.cast_sub hn, Nat.cast_one,
      show n - (n - 1) = 1 by omega, pow_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv (fun _ _ ↦ le_rfl)
    le_rfl hr hr
  have hge := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont hderiv (fun _ _ ↦ le_rfl)
    le_rfl hr hr
  exact (le_antisymm hge hle).trans hg0

private lemma hypBallProfile_add_two {n m : ℕ} (hn : 1 ≤ n) (hm : m + 2 ≤ n + 1) (r : ℝ)
    (hr : 0 < r) :
    hypBallProfile n (m + 2) r =
      ((n : ℝ) + 1)⁻¹ * (unitSphereArea n *
        (Real.sinh r ^ (n - (m + 1)) * Real.cosh r ^ (m + 1))) -
      (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * hypBallProfile n m r := by
  rw [hypBallProfile_def, hypQuermass_add_two,
    hypCurvIntegral_geodesicBall hn (by omega) HyperbolicSpace.origin hr,
    roundSphereVolume_eq_unitSphereArea, ← hypBallProfile_def]

/-- **Integrated step-two variational inequality along hyperbolic HMCF**: integrating
`normElemSymm_mul_top_div_le` over $\partial K$ bounds the HMCF quermassintegral variation below
by $-(n + 1 - m)\,W_{m+2}(K) - (m + 1)\,W_m(K)$. -/
@[megatheorem_corollary] lemma hyp_hmcf_step_ineq {n m : ℕ} (hn : 1 ≤ n) (hm : m + 2 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    (hunit : ∀ p ∈ frontier K, TauCeti.lorentzForm (hypUnitNormal K p) (hypUnitNormal K p) = 1)
    (hneg : (∫ p in frontier K, normElemSymm m (hypPrincipalCurvatures K p) *
        (-(normElemSymm n (hypPrincipalCurvatures K p) /
          normElemSymm (n - 1) (hypPrincipalCurvatures K p)) *
          TauCeti.lorentzForm (hypUnitNormal K p) (hypUnitNormal K p))
        ∂(μHE[n] : Measure (HypAmbient n))) < 0) :
    -(((n + 1 - m : ℕ) : ℝ) * hypQuermass n (m + 2) K) -
        ((m + 1 : ℕ) : ℝ) * hypQuermass n m K ≤
      (((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier K,
        normElemSymm m (hypPrincipalCurvatures K p) *
          (-(normElemSymm n (hypPrincipalCurvatures K p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures K p)))
        ∂(μHE[n] : Measure (HypAmbient n)) := by
  have hint_lhs : IntegrableOn (fun p ↦ normElemSymm m (hypPrincipalCurvatures K p) *
      (normElemSymm n (hypPrincipalCurvatures K p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures K p))) (frontier K) μHE[n] := by
    have hcongr : (∫ p in frontier K, normElemSymm m (hypPrincipalCurvatures K p) *
        (-(normElemSymm n (hypPrincipalCurvatures K p) /
          normElemSymm (n - 1) (hypPrincipalCurvatures K p)) *
          TauCeti.lorentzForm (hypUnitNormal K p) (hypUnitNormal K p))
        ∂(μHE[n] : Measure (HypAmbient n))) =
        -(∫ p in frontier K, normElemSymm m (hypPrincipalCurvatures K p) *
          (normElemSymm n (hypPrincipalCurvatures K p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures K p))
          ∂(μHE[n] : Measure (HypAmbient n))) := by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_frontier fun p hp ↦ ?_
      rw [hunit p hp]; ring
    rw [hcongr] at hneg; exact integrableOn_of_setIntegral_ne_zero (by linarith)
  have hint_rhs : IntegrableOn (fun p ↦ normElemSymm (m + 1) (hypPrincipalCurvatures K p))
      (frontier K) μHE[n] := by
    have hpos_wm2 := hypQuermass_pos_of_strictConvex hn hm hK hconn
    have hpos_wm := hypQuermass_pos_of_strictConvex hn (by omega : m ≤ n) hK hconn
    have hrec := hypQuermass_add_two n m K
    have hcoeff_pos : 0 ≤ (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) := by
      have : (m : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : m < n + 1)
      positivity
    have h1 : 0 < ((n : ℝ) + 1)⁻¹ * hypCurvIntegral (m + 1) K := by
      linarith [mul_nonneg hcoeff_pos hpos_wm.le]
    exact integrableOn_of_setIntegral_ne_zero
      (pos_of_mul_pos_right h1 (by positivity)).ne'
  have hint_mono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_frontier fun p hp ↦
    normElemSymm_mul_top_div_le hn (by omega) (hK.2 p hp)
  have hneg_int : (∫ p in frontier K, normElemSymm m (hypPrincipalCurvatures K p) *
      (-(normElemSymm n (hypPrincipalCurvatures K p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures K p)))
      ∂(μHE[n] : Measure (HypAmbient n))) =
      -(∫ p in frontier K, normElemSymm m (hypPrincipalCurvatures K p) *
        (normElemSymm n (hypPrincipalCurvatures K p) /
          normElemSymm (n - 1) (hypPrincipalCurvatures K p))
        ∂(μHE[n] : Measure (HypAmbient n))) := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_frontier fun _ _ ↦ by ring
  have hden : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : m < n + 1)
    linarith
  rw [hneg_int, show -(((n + 1 - m : ℕ) : ℝ) * hypQuermass n (m + 2) K) -
      ((m + 1 : ℕ) : ℝ) * hypQuermass n m K =
      (((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1)) * (-hypCurvIntegral (m + 1) K) by
    rw [hypQuermass_add_two n m K, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    push_cast; field_simp [hden]; ring]
  exact mul_le_mul_of_nonneg_left (neg_le_neg hint_mono) (by positivity)

/-- **Hyperbolic HMCF quermassintegral ODEs and geodesic-ball profile derivative** for any
$m + 2 \le n$, given the Gauss–Bonnet–Chern evaluation $W_{n+1}(K) = \omega_n / (n + 1)$. -/
@[megatheorem_corollary] lemma hyp_hmcf_profile_deriv_of_le {n m : ℕ} (hn : 1 ≤ n)
    (hm : m + 2 ≤ n) {T : ℝ} {K : ℝ → Set (HypAmbient n)}
    (hgb : ∀ S : Set (HypAmbient n), IsHypStrictConvex S → IsConnected (frontier S) →
      hypQuermass n (n + 1) S = unitSphereArea n / ((n : ℝ) + 1))
    (hstep : ∀ t ∈ Ico 0 T, IsHypStrictConvex (K t) ∧ IsConnected (frontier (K t)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K t) ∧
      (∃ X : ℝ → DeSitterAmbient n → DeSitterAmbient n, IsSmoothHypFamily (Ico 0 T) t K X ∧
        ((∀ x ∈ interior (K t), ∀ᶠ s in 𝓝[Ico 0 T] t, x ∈ K s) ∧
          (∀ x ∈ (K t)ᶜ, ∀ᶠ s in 𝓝[Ico 0 T] t, x ∉ K s)) ∧
        ∀ p ∈ frontier (K t), derivWithin (fun s ↦ X s p.toHyperboloid) (Ico 0 T) t =
          -(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)) •
            hypUnitNormal (K t) p) ∧
      ∀ j : ℕ, j ≤ n → (∫ p in frontier (K t),
        normElemSymm j (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)) *
            TauCeti.lorentzForm (hypUnitNormal (K t) p) (hypUnitNormal (K t) p))
        ∂(μHE[n] : Measure (HypAmbient n))) < 0)
    (hunit : ∀ t ∈ Ico 0 T, ∀ p ∈ frontier (K t),
      TauCeti.lorentzForm (hypUnitNormal (K t) p) (hypUnitNormal (K t) p) = 1) :
    let r : ℝ → ℝ := fun t ↦ hypMeanRadius n (n - 1) (K t)
    (∀ j ≤ n, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ hypQuermass n j (K s))
      ((((n + 1 - j : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier (K t),
        normElemSymm j (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)))
        ∂(μHE[n] : Measure (HypAmbient n))) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ hypBallProfile n m (r s))
      (-((n + 1 - m : ℕ) : ℝ) * hypBallProfile n (m + 2) (r t) -
        ((m + 1 : ℕ) : ℝ) * hypBallProfile n m (r t)) (Ico 0 T) t) := by
  intro r
  have hW_ode : ∀ j ≤ n, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ hypQuermass n j (K s))
      ((((n + 1 - j : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier (K t),
        normElemSymm j (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)))
        ∂(μHE[n] : Measure (HypAmbient n))) (Ico 0 T) t := fun j hj t ht ↦ by
    rcases hstep t ht with ⟨_, _, _, ⟨X, hfam, hcont, hvel⟩, _⟩
    have hW := hasDerivWithinAt_hypQuermass hn hj hfam hcont
    have hcongr : (∫ p in frontier (K t), normElemSymm j (hypPrincipalCurvatures (K t) p) *
        TauCeti.lorentzForm (derivWithin (fun s ↦ X s p.toHyperboloid) (Ico 0 T) t)
          (hypUnitNormal (K t) p) ∂(μHE[n] : Measure (HypAmbient n))) =
        ∫ p in frontier (K t), normElemSymm j (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)))
        ∂(μHE[n] : Measure (HypAmbient n)) := by
      refine setIntegral_congr_fun measurableSet_frontier fun p hp ↦ ?_
      rw [hvel p hp, map_smul]; change _ * (_ * TauCeti.lorentzForm _ _) = _
      rw [hunit t ht p hp, mul_one]
    rwa [hcongr] at hW
  refine ⟨hW_ode, fun t ht ↦ ?_⟩
  have hpos_n1 := hypQuermass_pos_of_strictConvex hn (Nat.sub_le n 1) (hstep t ht).1
    (hstep t ht).2.1
  have hr_pos : 0 < r t := hypMeanRadius_pos_of_pos hn (Nat.sub_le n 1) (K t) hpos_n1
  have hcongr_n1 : (∫ p in frontier (K t),
      normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p) *
        (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
          normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)))
      ∂(μHE[n] : Measure (HypAmbient n))) = -hypCurvIntegral n (K t) := by
    rw [hypCurvIntegral_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_frontier fun p hp ↦ ?_
    rw [mul_neg, mul_div_cancel₀ _
      (normElemSymm_pos (Nat.sub_le n 1) ((hstep t ht).1.2 p hp)).ne']
  have hrec : hypQuermass n (n + 1) (K t) =
      ((n : ℝ) + 1)⁻¹ * hypCurvIntegral n (K t) - ((n : ℝ) / 2) * hypQuermass n (n - 1) (K t) := by
    have h := hypQuermass_add_two n (n - 1) (K t)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega, Nat.cast_sub hn,
      Nat.cast_one, show ((n : ℝ) - 1 + 1) / ((n : ℝ) + 1 - ((n : ℝ) - 1)) = (n : ℝ) / 2 by ring]
      at h; exact h
  have hgb_t := hgb (K t) (hstep t ht).1 (hstep t ht).2.1
  have hW_ball : hypQuermass n (n - 1) (K t) = hypBallProfile n (n - 1) (r t) :=
    (apply_hypBallProfile_meanRadius hn (Nat.sub_le n 1) (K t) hpos_n1.le).symm
  have hI_val :
      hypCurvIntegral n (K t) = unitSphereArea n * Real.cosh (r t) ^ n := by
    rw [hgb_t, hW_ball] at hrec
    exact mul_left_cancel₀ (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
      (by linarith [hypBallProfile_top_add_half hn (r t) hr_pos.le])
  have hWn1_deriv := hW_ode (n - 1) (Nat.sub_le n 1) t ht
  rw [hcongr_n1, hI_val, show n + 1 - (n - 1) = 2 by omega] at hWn1_deriv
  have hsinh := (Real.sinh_pos_iff.mpr hr_pos).ne'; have hcosh := (Real.cosh_pos (r t)).ne'
  have hω := (unitSphereArea_pos n).ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr_deriv : HasDerivWithinAt r (-(Real.cosh (r t) / Real.sinh (r t))) (Ico 0 T) t := by
    refine (hasDerivWithinAt_hypMeanRadius hn (Nat.sub_le n 1) K hpos_n1 hWn1_deriv).congr_deriv ?_
    dsimp only [r]
    rw [roundSphereVolume_eq_unitSphereArea, show n - (n - 1) = 1 by omega, pow_one,
      Nat.cast_sub hn, Nat.cast_one,
      show Real.cosh (hypMeanRadius n (n - 1) (K t)) ^ n =
          Real.cosh (hypMeanRadius n (n - 1) (K t)) ^ (n - 1) *
            Real.cosh (hypMeanRadius n (n - 1) (K t)) by
        rw [← pow_succ, Nat.sub_add_cancel hn]]
    push_cast; field_simp [hsinh, hcosh, hω, hn1_ne]; ring
  have hf := (hasDerivAt_hypBallProfile hn (by omega : m ≤ n) hr_pos).comp_hasDerivWithinAt t
    hr_deriv
  have hrec_b := hypBallProfile_add_two hn (by omega : m + 2 ≤ n + 1) (r t) hr_pos
  have hpow_sh : Real.sinh (r t) ^ (n - m) / Real.sinh (r t) =
      Real.sinh (r t) ^ (n - (m + 1)) := by
    rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hsinh]
  refine hf.congr_deriv ?_
  rw [roundSphereVolume_eq_unitSphereArea, hrec_b, Nat.cast_sub (by omega : m ≤ n + 1),
    Nat.cast_add, Nat.cast_one]
  have hden : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : m < n + 1)
    linarith
  have hstep1 : ((n : ℝ) + 1 - (m : ℝ)) / ((n : ℝ) + 1) *
      (unitSphereArea n * (Real.sinh (r t) ^ (n - m) * Real.cosh (r t) ^ m)) *
      -(Real.cosh (r t) / Real.sinh (r t)) =
      -((((n : ℝ) + 1 - (m : ℝ)) / ((n : ℝ) + 1)) * (unitSphereArea n *
        (Real.sinh (r t) ^ (n - (m + 1)) * Real.cosh (r t) ^ (m + 1)))) := by
    rw [← hpow_sh, pow_succ (Real.cosh (r t))]; field_simp [hsinh, hn1_ne]
  rw [hstep1]; push_cast; field_simp [hden, hn1_ne]; ring

/-- **Hyperbolic HMCF step-two descent with totally-umbilic equality rigidity**: for $n \ge 2$ and
$m + 2 \le n$, if $W_{m+2}(K) \le f_{m+2}(\zeta_{n-1}(K))$ holds for all closed, connected, smooth
strictly convex hyperbolic domains $K \subset \mathbb{H}^{n+1}$, then
$W_m(K_0) \le f_m(\zeta_{n-1}(K_0))$ holds for every such $K_0$, and equality forces $K_0$ to be a
hyperbolic geodesic ball (via `isHypGeodesicBall_of_totallyUmbilic`). -/
@[megatheorem_corollary] theorem hyp_hmcf_step_two_descent {n m : ℕ} (hn : 2 ≤ n)
    (hm : m + 2 ≤ n)
    (hgb : ∀ S : Set (HypAmbient n), IsHypStrictConvex S → IsConnected (frontier S) →
      hypQuermass n (n + 1) S = unitSphereArea n / ((n : ℝ) + 1))
    (hih : ∀ K : Set (HypAmbient n), IsHypStrictConvex K → IsConnected (frontier K) →
      hypQuermass n (m + 2) K ≤ hypBallProfile n (m + 2) (hypMeanRadius n (n - 1) K))
    (K₀ : Set (HypAmbient n)) (hK₀ : IsHypStrictConvex K₀) (hconn₀ : IsConnected (frontier K₀)) :
    hypQuermass n m K₀ ≤ hypBallProfile n m (hypMeanRadius n (n - 1) K₀) ∧
      (hypQuermass n m K₀ = hypBallProfile n m (hypMeanRadius n (n - 1) K₀) →
        IsHypGeodesicBall K₀) := by
  have hn1 : 1 ≤ n := by omega
  have hm_le : m ≤ n := by omega
  rcases hyp_hmcf_convergence hn1 hK₀ hconn₀ with ⟨T, hT, x₀, _, K', hKinit, hstep', hsub, hcurv⟩
  let K : ℝ → Set (HypAmbient n) := fun s ↦ deSitterHypDual (K' s)
  have hstep := hyp_hmcf_step_of_dual hn1 hstep'
  obtain ⟨hV, _⟩ := tendsto_hypVol_and_deSitterVol_zero_of_subset_ball hn1 hsub
  have hI : ∀ j, j < n → Tendsto (fun t ↦ hypCurvIntegral j (K t)) (𝓝[<] T) (𝓝 0) :=
    fun j hj ↦ by simpa [K, hj.ne] using hcurv j hj.le
  let r : ℝ → ℝ := fun t ↦ hypMeanRadius n (n - 1) (K t)
  let J : ℝ → ℝ := fun t ↦ ∫ p in frontier (K t),
    normElemSymm m (hypPrincipalCurvatures (K t) p) *
      (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)))
    ∂(μHE[n] : Measure (HypAmbient n))
  have hunit : ∀ t ∈ Ico 0 T, ∀ p ∈ frontier (K t),
      TauCeti.lorentzForm (hypUnitNormal (K t) p) (hypUnitNormal (K t) p) = 1 :=
    fun t ht p hp ↦ lorentzForm_hypUnitNormal_self (K t) p ((hstep t ht).1.1.2.2 p hp)
  obtain ⟨hW_ode, hf_deriv⟩ := hyp_hmcf_profile_deriv_of_le hn1 hm hgb hstep hunit
  let g : ℝ → ℝ := fun t ↦ Real.exp (((m + 1 : ℕ) : ℝ) * t) *
    (hypBallProfile n m (r t) - hypQuermass n m (K t))
  let D : ℝ → ℝ := fun t ↦ Real.exp (((m + 1 : ℕ) : ℝ) * t) *
    (((m + 1 : ℕ) : ℝ) * (hypBallProfile n m (r t) - hypQuermass n m (K t)) +
      ((-((n + 1 - m : ℕ) : ℝ) * hypBallProfile n (m + 2) (r t) -
          ((m + 1 : ℕ) : ℝ) * hypBallProfile n m (r t)) -
        (((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1)) * J t))
  have hg_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (D t) (Ico 0 T) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (((m + 1 : ℕ) : ℝ) * s))
        (((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (((m + 1 : ℕ) : ℝ))).exp
    refine (hexp.hasDerivWithinAt.mul ((hf_deriv t ht).sub (hW_ode m hm_le t ht))).congr_deriv ?_
    dsimp only [D, J, r]; simp only [Pi.sub_apply]; ring
  have hg_le : ∀ t ∈ Ico 0 T, D t ≤ 0 := fun t ht ↦ by
    have hW_ge := hyp_hmcf_step_ineq hn1 hm (hstep t ht).1 (hstep t ht).2.1
      (hunit t ht) ((hstep t ht).2.2.2.2 m hm_le)
    have hih_t := hih (K t) (hstep t ht).1 (hstep t ht).2.1
    have hpos_c : (0 : ℝ) ≤ ((n + 1 - m : ℕ) : ℝ) := by positivity
    have hexp_nn : 0 ≤ Real.exp (((m + 1 : ℕ) : ℝ) * t) := (Real.exp_pos _).le
    dsimp only [D, J, r] at *; nlinarith [mul_le_mul_of_nonneg_left hih_t hpos_c]
  have hg_anti : AntitoneOn g (Ico 0 T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
    (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hg_le t (interior_subset ht))
  have hg_tend : Tendsto g (𝓝[<] T) (𝓝 0) := by
    have hr_tend : Tendsto r (𝓝[<] T) (𝓝 0) :=
      tendsto_hypMeanRadius_zero hn1 (Nat.sub_le n 1)
        (by filter_upwards [Ico_mem_nhdsLT hT] with t ht
            exact (hypQuermass_pos_of_strictConvex hn1 (Nat.sub_le n 1)
              (hstep t ht).1 (hstep t ht).2.1).le)
        (tendsto_hypQuermass_zero (Nat.sub_le n 1) hV hI)
    have hf_tend : Tendsto (fun t ↦ hypBallProfile n m (r t)) (𝓝[<] T) (𝓝 0) := by
      have hc := (continuousOn_hypBallProfile hn1 hm_le 0 le_rfl).tendsto
      rw [hypBallProfile_zero hn1 hm_le] at hc
      exact hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend (by
        filter_upwards [Ico_mem_nhdsLT hT] with t ht
        exact hypMeanRadius_nonneg hn1 (Nat.sub_le n 1) (K t)
          (hypQuermass_pos_of_strictConvex hn1 (Nat.sub_le n 1)
            (hstep t ht).1 (hstep t ht).2.1).le))
    have hexp_tend : Tendsto (fun t ↦ Real.exp (((m + 1 : ℕ) : ℝ) * t)) (𝓝[<] T)
        (𝓝 (Real.exp (((m + 1 : ℕ) : ℝ) * T))) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (((m + 1 : ℕ) : ℝ) * t)).continuousAt
        (x := T)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [g] using hexp_tend.mul (hf_tend.sub (tendsto_hypQuermass_zero hm_le hV hI))
  have hg_nn : 0 ≤ g 0 := le_of_tendsto hg_tend (by
    filter_upwards [Ico_mem_nhdsLT hT] with s hs; exact hg_anti ⟨le_rfl, hT⟩ hs hs.1)
  have hKinit_eq : K 0 = beltramiBoostHyp (hypReflect x₀) '' K₀ := hKinit
  have hboost := beltramiBoost_preserves_quermass hn1 hK₀ hconn₀ x₀
  have hW_m0 : hypQuermass n m (K 0) = hypQuermass n m K₀ := by
    rw [hKinit_eq]; exact hboost.2.2.1 m hm_le
  have hW_n10 : hypQuermass n (n - 1) (K 0) = hypQuermass n (n - 1) K₀ := by
    rw [hKinit_eq]; exact hboost.2.2.1 (n - 1) (Nat.sub_le n 1)
  have hr0_eq : r 0 = hypMeanRadius n (n - 1) K₀ := by simp only [r, hypMeanRadius_def, hW_n10]
  have hexp0 : Real.exp (((m + 1 : ℕ) : ℝ) * 0) = 1 := by simp
  have hle0 : hypQuermass n m K₀ ≤ hypBallProfile n m (hypMeanRadius n (n - 1) K₀) := by
    have hg0 : 0 ≤ g 0 := hg_nn
    dsimp [g] at hg0; rw [hexp0, one_mul, hr0_eq, hW_m0] at hg0; linarith
  refine ⟨hle0, fun heq0 ↦ ?_⟩
  have hg0_zero : g 0 = 0 := by dsimp [g]; rw [hexp0, one_mul, hr0_eq, hW_m0, heq0, sub_self]
  have hg_zero : ∀ t ∈ Ico 0 T, g t = 0 := fun t ht ↦ le_antisymm
    (hg0_zero ▸ hg_anti ⟨le_rfl, hT⟩ ht ht.1)
    (le_of_tendsto hg_tend (by
      filter_upwards [Ico_mem_nhdsLT ht.2] with s hs
      exact hg_anti ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1))
  have h0mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hderiv0 : D 0 = 0 := by
    have hcon : HasDerivWithinAt g 0 (Ico 0 T) 0 :=
      (hasDerivWithinAt_const 0 (Ico 0 T) (0 : ℝ)).congr
        (fun t ht ↦ hg_zero t ht) (hg_zero 0 h0mem)
    have hu := uniqueDiffOn_Ico (0 : ℝ) T 0 h0mem
    exact ((hg_deriv 0 h0mem).derivWithin hu).symm.trans (hcon.derivWithin hu)
  have hW_ge0 := hyp_hmcf_step_ineq hn1 hm (hstep 0 h0mem).1 (hstep 0 h0mem).2.1
    (hunit 0 h0mem) ((hstep 0 h0mem).2.2.2.2 m hm_le)
  have hih0 := hih (K 0) (hstep 0 h0mem).1 (hstep 0 h0mem).2.1
  have hpos_c : (0 : ℝ) < ((n + 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzero_diff : hypBallProfile n m (r 0) - hypQuermass n m (K 0) = 0 := by
    rw [hr0_eq, hW_m0, heq0, sub_self]
  dsimp only [D] at hderiv0
  rw [hexp0, one_mul, hzero_diff, mul_zero, zero_add] at hderiv0
  have hstep_eq : -(((n + 1 - m : ℕ) : ℝ) * hypQuermass n (m + 2) (K 0)) -
      ((m + 1 : ℕ) : ℝ) * hypQuermass n m (K 0) =
      (((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1)) * J 0 := by
    have hW_m_eq : hypQuermass n m (K 0) = hypBallProfile n m (r 0) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hih0 hpos_c.le]
  have hden : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : m < n + 1)
    linarith
  have hlhs_rec : -(((n + 1 - m : ℕ) : ℝ) * hypQuermass n (m + 2) (K 0)) -
      ((m + 1 : ℕ) : ℝ) * hypQuermass n m (K 0) =
      (((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1)) * (-hypCurvIntegral (m + 1) (K 0)) := by
    rw [hypQuermass_add_two n m (K 0), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    push_cast; field_simp [hden]; ring
  have hJ0_eq : hypCurvIntegral (m + 1) (K 0) = -J 0 := by
    have hc_pos : (0 : ℝ) < ((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1) := by positivity
    nlinarith
  have hJ0_neg : J 0 < 0 := by
    have hneg := (hstep 0 h0mem).2.2.2.2 m hm_le
    have hcongr : (∫ p in frontier (K 0), normElemSymm m (hypPrincipalCurvatures (K 0) p) *
        (-(normElemSymm n (hypPrincipalCurvatures (K 0) p) /
          normElemSymm (n - 1) (hypPrincipalCurvatures (K 0) p)) *
          TauCeti.lorentzForm (hypUnitNormal (K 0) p) (hypUnitNormal (K 0) p))
        ∂(μHE[n] : Measure (HypAmbient n))) = J 0 := by
      refine setIntegral_congr_fun measurableSet_frontier fun p hp ↦ ?_
      rw [hunit 0 h0mem p hp, mul_one]
    rwa [hcongr] at hneg
  have hJ0_pos_int : (∫ p in frontier (K 0),
      normElemSymm m (hypPrincipalCurvatures (K 0) p) *
        (normElemSymm n (hypPrincipalCurvatures (K 0) p) /
          normElemSymm (n - 1) (hypPrincipalCurvatures (K 0) p))
      ∂(μHE[n] : Measure (HypAmbient n))) = -J 0 := by
    dsimp only [J]; rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_frontier fun _ _ ↦ by ring
  have hint_lhs : IntegrableOn (fun p ↦ normElemSymm m (hypPrincipalCurvatures (K 0) p) *
      (normElemSymm n (hypPrincipalCurvatures (K 0) p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures (K 0) p))) (frontier (K 0)) μHE[n] :=
    integrableOn_of_setIntegral_ne_zero (by linarith)
  have hint_rhs : IntegrableOn (fun p ↦ normElemSymm (m + 1)
      (hypPrincipalCurvatures (K 0) p)) (frontier (K 0)) μHE[n] :=
    integrableOn_of_setIntegral_ne_zero (by rw [← hypCurvIntegral_def]; linarith)
  let F : HypAmbient n → ℝ := fun p ↦ normElemSymm (m + 1)
      (hypPrincipalCurvatures (K 0) p) -
    normElemSymm m (hypPrincipalCurvatures (K 0) p) *
      (normElemSymm n (hypPrincipalCurvatures (K 0) p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures (K 0) p))
  have hF_cont : ContinuousOn F (frontier (K 0)) :=
    (continuousOn_normElemSymm_hypPrincipalCurvatures (by omega : m + 1 ≤ n)
      (hstep 0 h0mem).1.1).sub
      ((continuousOn_normElemSymm_hypPrincipalCurvatures hm_le (hstep 0 h0mem).1.1).mul
        ((continuousOn_normElemSymm_hypPrincipalCurvatures le_rfl (hstep 0 h0mem).1.1).div
          (continuousOn_normElemSymm_hypPrincipalCurvatures (Nat.sub_le n 1)
            (hstep 0 h0mem).1.1)
          fun p hp ↦ (normElemSymm_pos (Nat.sub_le n 1) ((hstep 0 h0mem).1.2 p hp)).ne'))
  have hF_nn : ∀ p ∈ frontier (K 0), 0 ≤ F p := fun p hp ↦
    sub_nonneg.mpr (normElemSymm_mul_top_div_le hn1 (by omega) ((hstep 0 h0mem).1.2 p hp))
  have hF_zero : ∫ p in frontier (K 0), F p ∂(μHE[n] : Measure (HypAmbient n)) = 0 := by
    rw [integral_sub hint_rhs hint_lhs, ← hypCurvIntegral_def, hJ0_eq, hJ0_pos_int, sub_self]
  have hF_eq0 := eq_zero_of_setIntegral_frontier_eq_zero
    (hstep 0 h0mem).1.1 hF_cont hF_nn (hint_rhs.sub hint_lhs) hF_zero
  have humb : ∀ p ∈ frontier (K 0), ∀ i j : Fin n,
      hypPrincipalCurvatures (K 0) p i = hypPrincipalCurvatures (K 0) p j := fun p hp ↦
    normElemSymm_mul_top_div_eq_iff hn hm ((hstep 0 h0mem).1.2 p hp)
      (sub_eq_zero.mp (hF_eq0 p hp)).symm
  have hball_K0 : IsHypGeodesicBall (K 0) :=
    isHypGeodesicBall_of_totallyUmbilic hn (hstep 0 h0mem).1.1 (hstep 0 h0mem).2.1 humb
  rwa [hKinit_eq, isHypGeodesicBall_beltramiBoostHyp_iff] at hball_K0

end

end PaperLib.SpaceForm
