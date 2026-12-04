module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.Sobolev.C11Extension.Affine
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticPDE.C11Sobolev
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Global Deny–Lions $P_1$-Quotient Inequalities on Preconnected $C^{1,1}$ Domains

This module establishes the finite-dimensional affine parameter equivalence and global Deny–Lions
polynomial-quotient inequalities on preconnected bounded $C^{1,1}$ domains
$\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) via Rellich–Kondrachov compactness.

## Main declarations

* `SobolevExtension.exists_affine_param_bound`: norm equivalence
  `|c| + ‖b‖ ≤ M * ‖affineToWkp1 hΩ c b‖` on any nonempty bounded open domain `Ω`.
* `SobolevExtension.norm_lowerOrder_one_sq_eq_norm_firstOrder_one_sq`: squared-norm compatibility
  between `Wkp.lowerOrder 1 d` and `Wkp.firstOrder 1 d`.
* `TauCeti.PDE.IsC11Domain.exists_affine_approx_w12`: global Deny–Lions $P_1$-quotient
  inequality in $W^{1,2}(\Omega)$ on preconnected bounded $C^{1,1}$ domains.
* `TauCeti.PDE.IsC11Domain.exists_affine_approx_w22`: global Deny–Lions $P_1$-quotient
  inequality in the full $W^{2,2}(\Omega)$ norm on preconnected bounded $C^{1,1}$ domains.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Topology

namespace SobolevExtension

private def affineToWkp1L {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 :=
  let L : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 :=
    { toFun := fun p ↦ affineToWkp1 hΩ p.1 p.2
      map_add' := fun p q ↦ affineToWkp1_add hΩ p.1 q.1 p.2 q.2
      map_smul' := fun r p ↦ by
        change affineToWkp1 hΩ (r * p.1) (r • p.2) = r • affineToWkp1 hΩ p.1 p.2
        exact affineToWkp1_smul hΩ r p.1 p.2 }
  { toLinearMap := L
    cont := L.continuous_of_finiteDimensional }

private lemma affineToWkp1L_injective {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    Function.Injective (affineToWkp1L hΩ) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  have hpos : (volume : Measure _) (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    (Omega.isOpen.measure_pos volume hΩne).ne'
  have hneBot : NeBot (ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) :=
    ae_neBot.2 (by simpa using hpos)
  intro p q hpq
  have hpq0 : affineToWkp1 hΩ (p.1 - q.1) (p.2 - q.2) = 0 := by
    have h := sub_eq_zero.2 hpq
    change affineToWkp1L hΩ p - affineToWkp1L hΩ q = 0 at h
    rwa [← map_sub] at h
  have hgrad : (fun _ : EuclideanSpace ℝ (Fin n) ↦ p.2 - q.2) =ᵐ[volume.restrict (Omega : Set _)]
      0 := by
    have h0 : W1p.gradient (affineToWkp1 hΩ (p.1 - q.1) (p.2 - q.2)) = 0 := by
      rw [← W1p.gradientL_apply, hpq0, map_zero]
    filter_upwards [affineToWkp1_gradient_ae hΩ (p.1 - q.1) (p.2 - q.2),
      show (W1p.gradient (affineToWkp1 hΩ (p.1 - q.1) (p.2 - q.2)) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Omega : Set _)] 0 from h0 ▸ Lp.coeFn_zero _ _ _] with x h1 h2
    exact h1.symm.trans h2
  obtain ⟨_, hx⟩ := hgrad.exists
  have hb : p.2 = q.2 := sub_eq_zero.1 hx
  have hval : (fun _ : EuclideanSpace ℝ (Fin n) ↦ p.1 - q.1) =ᵐ[volume.restrict (Omega : Set _)]
      0 := by
    have h0 : W1p.value (affineToWkp1 hΩ (p.1 - q.1) (p.2 - q.2)) = 0 := by
      rw [← W1p.valueL_apply, hpq0, map_zero]
    filter_upwards [affineToWkp1_value_ae hΩ (p.1 - q.1) (p.2 - q.2),
      show (W1p.value (affineToWkp1 hΩ (p.1 - q.1) (p.2 - q.2)) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] 0 from
        h0 ▸ Lp.coeFn_zero _ _ _] with x h1 h2
    have h1' : W1p.value (affineToWkp1 hΩ (p.1 - q.1) (p.2 - q.2)) x = p.1 - q.1 := by
      simpa [affineFun_def, hb] using h1
    exact h1'.symm.trans h2
  obtain ⟨_, hx'⟩ := hval.exists
  exact Prod.ext (sub_eq_zero.1 hx') hb

/-- On any nonempty bounded open domain `Ω`, the Euclidean parameters `(c, b)` of an affine
function are controlled uniformly by the `W^{1,2}(Ω)` norm of `affineToWkp1 hΩ c b`. -/
theorem exists_affine_param_bound {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ M : ℝ, 0 < M ∧ ∀ c b, |c| + ‖b‖ ≤ M * ‖affineToWkp1 hΩ c b‖ := by
  let L := affineToWkp1L hΩ
  have hL_inj := affineToWkp1L_injective hΩ hΩne
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_cpt : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨((1 : ℝ), 0), by simp [S, Prod.norm_def]⟩
  obtain ⟨p₀, hp₀S, hp₀_min⟩ := hS_cpt.exists_isMinOn hS_ne L.continuous.norm.continuousOn
  have hp₀_ne : p₀ ≠ 0 := fun h ↦ by
    have h1 : ‖p₀‖ = 1 := mem_sphere_zero_iff_norm.1 hp₀S
    rw [h, norm_zero] at h1
    norm_num at h1
  have hm_pos : 0 < ‖L p₀‖ := norm_pos_iff.2 fun h ↦ hp₀_ne (hL_inj (h.trans (map_zero L).symm))
  have hnorm_le : ∀ p : ℝ × EuclideanSpace ℝ (Fin n), ‖p‖ ≤ (‖L p₀‖)⁻¹ * ‖L p‖ := fun p ↦ by
    by_cases hp : p = 0
    · simp [hp]
    · have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp
      let q : ℝ × EuclideanSpace ℝ (Fin n) := (‖p‖⁻¹) • p
      have hqS : q ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnp.le),
          inv_mul_cancel₀ hnp.ne']
      have hmin : ‖L p₀‖ ≤ ‖L q‖ := isMinOn_iff.1 hp₀_min q hqS
      have hLq : ‖L q‖ = ‖p‖⁻¹ * ‖L p‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnp.le)]
      rw [hLq] at hmin
      have h1 : ‖p‖ * ‖L p₀‖ ≤ ‖L p‖ := by
        calc ‖p‖ * ‖L p₀‖ ≤ ‖p‖ * (‖p‖⁻¹ * ‖L p‖) := mul_le_mul_of_nonneg_left hmin hnp.le
          _ = ‖L p‖ := by rw [← mul_assoc, mul_inv_cancel₀ hnp.ne', one_mul]
      calc ‖p‖ = (‖L p₀‖)⁻¹ * (‖p‖ * ‖L p₀‖) := by
            rw [mul_comm ‖p‖, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        _ ≤ (‖L p₀‖)⁻¹ * ‖L p‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hm_pos.le)
  refine ⟨2 * (‖L p₀‖)⁻¹, by positivity, fun c b ↦ ?_⟩
  have h1 : |c| ≤ ‖(c, b)‖ := by
    simpa only [Real.norm_eq_abs] using norm_fst_le (c, b)
  have h2 : ‖b‖ ≤ ‖(c, b)‖ := norm_snd_le (c, b)
  have h3 := hnorm_le (c, b)
  have hLcb : L (c, b) = affineToWkp1 hΩ c b := rfl
  rw [hLcb] at h3
  linarith

private lemma exists_best_affine_approx {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2) :
    ∃ (c : ℝ) (b : EuclideanSpace ℝ (Fin n)), ∀ c' b',
      ‖v - affineToWkp1 hΩ c b‖ ≤ ‖v - affineToWkp1 hΩ c' b'‖ := by
  obtain ⟨M, hM_pos, hM⟩ := exists_affine_param_bound hΩ hΩne
  let R : ℝ := 2 * M * ‖v‖ + 1
  let B : Set (ℝ × EuclideanSpace ℝ (Fin n)) := closedBall 0 R
  have hB_cpt : IsCompact B := isCompact_closedBall 0 R
  have hB_ne : B.Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
  have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖v - affineToWkp1L hΩ p‖ :=
    (continuous_const.sub (affineToWkp1L hΩ).continuous).norm
  obtain ⟨p₀, _, hp₀_min⟩ := hB_cpt.exists_isMinOn hB_ne hcont.continuousOn
  refine ⟨p₀.1, p₀.2, fun c' b' ↦ ?_⟩
  by_cases hmem : (c', b') ∈ B
  · exact isMinOn_iff.1 hp₀_min (c', b') hmem
  · have hzero : (0 : ℝ × EuclideanSpace ℝ (Fin n)) ∈ B := mem_closedBall_self (by positivity)
    have hp₀_le : ‖v - affineToWkp1L hΩ p₀‖ ≤ ‖v‖ := by
      have h := isMinOn_iff.1 hp₀_min 0 hzero
      simpa [map_zero, sub_zero] using h
    rw [mem_closedBall, dist_zero_right, not_le] at hmem
    have hnorm_p : R < |c'| + ‖b'‖ := by
      have h1 : ‖(c', b')‖ ≤ |c'| + ‖b'‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact max_le (le_add_of_nonneg_right (norm_nonneg b'))
          (le_add_of_nonneg_left (abs_nonneg c'))
      exact hmem.trans_le h1
    have hM' := hM c' b'
    have h2M : 2 * M * ‖v‖ < M * ‖affineToWkp1 hΩ c' b'‖ := by linarith
    have hLp : 2 * ‖v‖ < ‖affineToWkp1 hΩ c' b'‖ := by
      have h2M' : M * (2 * ‖v‖) < M * ‖affineToWkp1 hΩ c' b'‖ := by linarith
      exact (mul_lt_mul_iff_right₀ hM_pos).1 h2M'
    have htri : ‖affineToWkp1 hΩ c' b'‖ - ‖v‖ ≤ ‖v - affineToWkp1 hΩ c' b'‖ := by
      have h := norm_sub_norm_le (affineToWkp1 hΩ c' b') v
      rwa [norm_sub_rev] at h
    have hres : ‖v‖ ≤ ‖v - affineToWkp1 hΩ c' b'‖ := by linarith
    exact hp₀_le.trans hres

private lemma firstOrder_one_smul_sub {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (r : ℝ) (x y : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2) :
    Wkp.firstOrder 1 (r • (x - y)) = r • (Wkp.firstOrder 1 x - Wkp.firstOrder 1 y) := by
  rw [← Wkp.firstOrderL_apply 1 (r • (x - y)), map_smul, map_sub,
    Wkp.firstOrderL_apply 1 x, Wkp.firstOrderL_apply 1 y]

private lemma norm_iteratedGradient_one_smul_sub {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (r : ℝ)
    (x y : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2) :
    ‖Wkp.iteratedGradient 1 (r • (x - y))‖ =
      |r| * ‖Wkp.iteratedGradient 1 x - Wkp.iteratedGradient 1 y‖ := by
  rw [← Wkp.iteratedGradientL_apply 1 (r • (x - y)),
    (Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := 2) 1).map_smul r (x - y),
    (Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := 2) 1).map_sub x y,
    norm_smul, Real.norm_eq_abs, Wkp.iteratedGradientL_apply 1 x, Wkp.iteratedGradientL_apply 1 y]

/-- Squared-norm identity identifying `‖Wkp.lowerOrder 1 d‖^2` and `‖Wkp.firstOrder 1 d‖^2`. -/
theorem norm_lowerOrder_one_sq_eq_norm_firstOrder_one_sq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (d : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2) :
    ‖Wkp.lowerOrder 1 d‖ ^ 2 = ‖Wkp.firstOrder 1 d‖ ^ 2 := by
  have h1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 d)
  have h2 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (Wkp.firstOrder 1 d)
  rw [Wkp.lowerOrder_zero (Wkp.lowerOrder 1 d), Wkp.iteratedGradient_zero (Wkp.lowerOrder 1 d)]
    at h1
  have hv : W1p.value (Wkp.firstOrder 1 d) = W1p.value (Wkp.lowerOrder 1 d) := by
    rw [Wkp.firstOrder_one d]
  have hg : W1p.gradient (Wkp.firstOrder 1 d) = W1p.gradient (Wkp.lowerOrder 1 d) := by
    rw [Wkp.firstOrder_one d]
  rw [h1, h2, hv, hg]

end SobolevExtension

namespace TauCeti.PDE

open SobolevExtension

/-- **Global Deny–Lions $P_1$-quotient inequality on preconnected bounded $C^{1,1}$ domains.**
For every preconnected bounded $C^{1,1}$ domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$),
there exists $C > 0$ such that every $u \in W^{2,2}(\Omega)$ admits an affine approximation
$a(x) = c + \langle b, x \rangle$ with
$\lVert u - a \rVert_{W^{1,2}(\Omega)} \le C \lVert D^2 u \rVert_{L^2(\Omega)}$. -/
theorem IsC11Domain.exists_affine_approx_w12 {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
      ∃ (c : ℝ) (b : EuclideanSpace ℝ (Fin n)),
        ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ ≤ C * ‖Wkp.iteratedGradient 1 u‖ := by
  by_contra hno
  push Not at hno
  have hstep : ∀ k : ℕ, ∃ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
      ∀ (c : ℝ) (b : EuclideanSpace ℝ (Fin n)),
        ((k : ℝ) + 1) * ‖Wkp.iteratedGradient 1 u‖ <
          ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ := fun k ↦
    hno ((k : ℝ) + 1) (by positivity)
  choose u hu using hstep
  choose c b hcb_min using fun k ↦
    exists_best_affine_approx hΩ.isBounded hΩ.nonempty (Wkp.firstOrder 1 (u k))
  let α : ℕ → ℝ := fun k ↦ ‖Wkp.firstOrder 1 (u k) - affineToWkp1 hΩ.isBounded (c k) (b k)‖
  have hα_pos : ∀ k, 0 < α k := fun k ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hu k (c k) (b k))
  let w : ℕ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2 := fun k ↦
    (α k)⁻¹ • (u k - affineToWkp hΩ.isBounded (c k) (b k))
  have hw_fo_eq : ∀ k, Wkp.firstOrder 1 (w k) =
      (α k)⁻¹ • (Wkp.firstOrder 1 (u k) - affineToWkp1 hΩ.isBounded (c k) (b k)) := fun k ↦ by
    dsimp only [w]
    rw [firstOrder_one_smul_sub, affineToWkp_firstOrder]
  have hw_fo_norm : ∀ k, ‖Wkp.firstOrder 1 (w k)‖ = 1 := fun k ↦ by
    rw [hw_fo_eq k, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hα_pos k).le)]
    exact inv_mul_cancel₀ (hα_pos k).ne'
  have hw_dist_ge : ∀ k c' b', 1 ≤ ‖Wkp.firstOrder 1 (w k) - affineToWkp1 hΩ.isBounded c' b'‖ := by
    intro k c' b'
    have hdiff_eq : Wkp.firstOrder 1 (w k) - affineToWkp1 hΩ.isBounded c' b' =
        (α k)⁻¹ • (Wkp.firstOrder 1 (u k) -
          affineToWkp1 hΩ.isBounded (c k + α k * c') (b k + α k • b')) := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_sub_ae (Wkp.firstOrder 1 (w k))
          (affineToWkp1 hΩ.isBounded c' b'),
        W1p.value_smul_ae (α k)⁻¹ (Wkp.firstOrder 1 (u k) -
          affineToWkp1 hΩ.isBounded (c k + α k * c') (b k + α k • b')),
        W1p.value_sub_ae (Wkp.firstOrder 1 (u k))
          (affineToWkp1 hΩ.isBounded (c k + α k * c') (b k + α k • b')),
        show (W1p.value (Wkp.firstOrder 1 (w k)) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (Omega : Set _)]
            fun x ↦ (α k)⁻¹ * (W1p.value (Wkp.firstOrder 1 (u k)) x -
              W1p.value (affineToWkp1 hΩ.isBounded (c k) (b k)) x) by
          rw [hw_fo_eq k]
          filter_upwards [W1p.value_smul_ae (α k)⁻¹
              (Wkp.firstOrder 1 (u k) - affineToWkp1 hΩ.isBounded (c k) (b k)),
            W1p.value_sub_ae (Wkp.firstOrder 1 (u k))
              (affineToWkp1 hΩ.isBounded (c k) (b k))] with x hs1 hs2
          rw [hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.sub_apply],
        affineToWkp1_value_ae hΩ.isBounded c' b',
        affineToWkp1_value_ae hΩ.isBounded (c k) (b k),
        affineToWkp1_value_ae hΩ.isBounded (c k + α k * c') (b k + α k • b')]
        with x hs_lhs hs_rhs hs_sub hwk ha1 ha2 ha3
      rw [hs_lhs, Pi.sub_apply, hwk, ha2, ha1, hs_rhs, Pi.smul_apply, smul_eq_mul, hs_sub,
        Pi.sub_apply, ha3, affineFun_add, affineFun_smul]
      have hαne : α k ≠ 0 := (hα_pos k).ne'
      field_simp [hαne]
      ring
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hα_pos k).le)]
    have hmin : α k ≤ ‖Wkp.firstOrder 1 (u k) -
        affineToWkp1 hΩ.isBounded (c k + α k * c') (b k + α k • b')‖ :=
      hcb_min k (c k + α k * c') (b k + α k • b')
    calc (1 : ℝ) = (α k)⁻¹ * α k := (inv_mul_cancel₀ (hα_pos k).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin (inv_nonneg.2 (hα_pos k).le)
  have hw_hess_lt : ∀ k, ‖Wkp.iteratedGradient 1 (w k)‖ < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hgrad_norm : ‖Wkp.iteratedGradient 1 (w k)‖ =
        |(α k)⁻¹| * ‖Wkp.iteratedGradient 1 (u k)‖ := by
      dsimp only [w]
      rw [norm_iteratedGradient_one_smul_sub, affineToWkp_iteratedGradient, sub_zero]
    rw [hgrad_norm, abs_of_nonneg (inv_nonneg.2 (hα_pos k).le)]
    have hk_lt := hu k (c k) (b k)
    change ((k : ℝ) + 1) * ‖Wkp.iteratedGradient 1 (u k)‖ < α k at hk_lt
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (α k)⁻¹ * ‖Wkp.iteratedGradient 1 (u k)‖
        < (α k)⁻¹ * (α k / ((k : ℝ) + 1)) := by
          gcongr
          · exact inv_pos.2 (hα_pos k)
          · exact (lt_div_iff₀ hk_pos).2 (by linarith)
      _ = ((k : ℝ) + 1)⁻¹ := by
          rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (hα_pos k).ne', one_mul]
  have hw_bdd : ∀ k, ‖w k‖ ≤ 2 := fun k ↦ by
    have hsq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 (w k)
    rw [norm_lowerOrder_one_sq_eq_norm_firstOrder_one_sq (w k), hw_fo_norm k, one_pow] at hsq
    have h2 : ‖Wkp.iteratedGradient 1 (w k)‖ < 1 :=
      (hw_hess_lt k).trans_le (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hsq2 : ‖Wkp.iteratedGradient 1 (w k)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (Wkp.iteratedGradient 1 (w k))]
    have hnorm_sq : ‖w k‖ ^ 2 ≤ 2 ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hnorm_sq
  obtain ⟨w₀, φ, hφ_mono, -, hφ_lo⟩ :=
    PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_subseq_tendsto_lowerOrder hΩ (p := 2)
      (by norm_num) (by norm_num) 1 hw_bdd
  have hgrad_tend : Tendsto (fun j ↦ Wkp.iteratedGradient 1 (w (φ j))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by
      simpa only [sub_zero] using (hw_hess_lt (φ j)).le) ?_
    have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact h1.comp hφ_mono.tendsto_atTop
  have hw_cauchy : CauchySeq (fun j ↦ w (φ j)) := by
    have hlo_c := hφ_lo.cauchySeq
    have hgr_c := hgrad_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hlo_c hgr_c ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlo_c (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hgr_c (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun j hj l hl ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖Wkp.lowerOrder 1 (w (φ j) - w (φ l))‖ < ε / 2 := by
      simpa only [← Wkp.lowerOrderL_apply, map_sub, dist_eq_norm] using
        hN₁ j (le_trans (le_max_left _ _) hj) l (le_trans (le_max_left _ _) hl)
    have h2 : ‖Wkp.iteratedGradient 1 (w (φ j) - w (φ l))‖ < ε / 2 := by
      simpa only [← Wkp.iteratedGradientL_apply, map_sub, dist_eq_norm] using
        hN₂ j (le_trans (le_max_right _ _) hj) l (le_trans (le_max_right _ _) hl)
    exact (Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1
      (w (φ j) - w (φ l))).trans_lt (by linarith)
  obtain ⟨w', hw'_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hw'_lo : Wkp.lowerOrder 1 w' = Wkp.lowerOrder 1 w₀ := by
    have ht : Tendsto (fun j ↦ Wkp.lowerOrder 1 (w (φ j))) atTop (𝓝 (Wkp.lowerOrder 1 w')) := by
      have h := ((Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := 2) 1).continuous.tendsto
        w').comp hw'_tend
      convert h using 1
      · funext j; exact (Wkp.lowerOrderL_apply (mu := volume) (Omega := Omega) (p := 2) 1 _).symm
      · exact congrArg 𝓝
          (Wkp.lowerOrderL_apply (mu := volume) (Omega := Omega) (p := 2) 1 w').symm
    exact tendsto_nhds_unique ht hφ_lo
  have hw'_eq : w' = w₀ := Wkp.ext_lowerOrder 1 hw'_lo
  have hw₀_hess : Wkp.iteratedGradient 1 w₀ = 0 := by
    rw [← hw'_eq]
    have ht : Tendsto (fun j ↦ Wkp.iteratedGradient 1 (w (φ j))) atTop
        (𝓝 (Wkp.iteratedGradient 1 w')) := by
      have h := ((Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := 2)
        1).continuous.tendsto w').comp hw'_tend
      convert h using 1
      · funext j
        exact (Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := 2) 1 _).symm
      · exact congrArg 𝓝
          (Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := 2) 1 w').symm
    exact tendsto_nhds_unique ht hgrad_tend
  have hcomp_const : ∀ i : Fin n, ∃ b_i : ℝ,
      ∀ᵐ x ∂volume.restrict (Omega : Set _),
        ⟪W1p.gradient (Wkp.firstOrder 1 w₀) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = b_i := by
    intro i
    obtain ⟨d_i, hd_val, hd_grad⟩ :=
      Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq w₀
        (EuclideanSpace.single i (1 : ℝ))
    have hd_grad0 : W1p.gradient d_i = 0 := by
      refine Lp.ext ?_
      have hbasis := ae_all_iff.2 fun j : Fin n ↦ hd_grad (EuclideanSpace.single j (1 : ℝ))
      have hhess_ae : (Wkp.iteratedGradient 1 w₀ : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =ᵐ[
            volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
        hw₀_hess ▸ Lp.coeFn_zero _ _ _
      filter_upwards [hbasis, hhess_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))] with x hxj hhess0 h0
      rw [h0, Pi.zero_apply]
      refine PiLp.ext fun j ↦ ?_
      have hj := hxj j
      rw [hhess0, Pi.zero_apply, zero_apply, inner_zero_left] at hj
      simpa [EuclideanSpace.inner_single_right] using hj
    obtain ⟨b_i, hb_i⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hd_grad0
    have hgrad_w0 : HasWeakLineDerivOn (volume : Measure _) Omega (Wkp.value 2 w₀)
        (fun x ↦ ⟪W1p.gradient (Wkp.firstOrder 1 w₀) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
        (EuclideanSpace.single i (1 : ℝ)) := by
      have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 w₀)).hasWeakLineDerivOn
        (EuclideanSpace.single i (1 : ℝ))
      rw [Wkp.value_firstOrder] at h
      simpa only [innerSL_apply_apply] using h
    have hd_eq : W1p.value d_i =ᵐ[volume.restrict (Omega : Set _)]
        fun x ↦ ⟪W1p.gradient (Wkp.firstOrder 1 w₀) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ :=
      hd_val.ae_eq hgrad_w0
    exact ⟨b_i, hd_eq.symm.trans hb_i⟩
  choose b_coord hb_coord using hcomp_const
  let b₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b_coord
  have hw₀_diff_grad :
      W1p.gradient (Wkp.firstOrder 1 w₀ - affineToWkp1 hΩ.isBounded 0 b₀) = 0 := by
    rw [W1p.gradient_sub]
    refine sub_eq_zero.2 (Lp.ext ?_)
    have hall := ae_all_iff.2 hb_coord
    filter_upwards [hall, affineToWkp1_gradient_ae hΩ.isBounded 0 b₀] with x hx haff
    rw [haff]
    refine PiLp.ext fun i ↦ ?_
    have hi := hx i
    simpa [b₀, EuclideanSpace.inner_single_right] using hi
  obtain ⟨c₀, hc₀⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hw₀_diff_grad
  have hw₀_aff : Wkp.firstOrder 1 w₀ = affineToWkp1 hΩ.isBounded c₀ b₀ := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_sub_ae (Wkp.firstOrder 1 w₀) (affineToWkp1 hΩ.isBounded 0 b₀),
      hc₀, affineToWkp1_value_ae hΩ.isBounded 0 b₀,
      affineToWkp1_value_ae hΩ.isBounded c₀ b₀] with x hsub hcx h0 hx
    rw [affineFun_def] at h0 hx
    rw [Pi.sub_apply] at hsub
    linarith
  have hfo_tend : Tendsto (fun j ↦ Wkp.firstOrder 1 (w (φ j))) atTop
      (𝓝 (Wkp.firstOrder 1 w₀)) := by
    rw [← hw'_eq]
    have h := ((Wkp.firstOrderL (mu := volume) (Omega := Omega) (p := 2) 1).continuous.tendsto
      w').comp hw'_tend
    convert h using 1
    · funext j; exact (Wkp.firstOrderL_apply (mu := volume) (Omega := Omega) (p := 2) 1 _).symm
    · exact congrArg 𝓝
        (Wkp.firstOrderL_apply (mu := volume) (Omega := Omega) (p := 2) 1 w').symm
  have hnorm_tend : Tendsto (fun j ↦ ‖Wkp.firstOrder 1 (w (φ j)) - affineToWkp1 hΩ.isBounded c₀ b₀‖)
      atTop (𝓝 0) := by
    rw [← hw₀_aff, ← tendsto_iff_norm_sub_tendsto_zero]
    exact hfo_tend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hnorm_tend (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith [hw_dist_ge (φ N) c₀ b₀]

/-- **Global Deny–Lions $P_1$-quotient inequality in the full $W^{2,2}(\Omega)$ norm** on
preconnected bounded $C^{1,1}$ domains. -/
theorem IsC11Domain.exists_affine_approx_w22 {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
      ∃ (c : ℝ) (b : EuclideanSpace ℝ (Fin n)),
        ‖u - affineToWkp hΩ.isBounded c b‖ ≤ C * ‖Wkp.iteratedGradient 1 u‖ := by
  obtain ⟨C₁, hC₁, hdl⟩ := hΩ.exists_affine_approx_w12 hconn
  refine ⟨√(C₁ ^ 2 + 1), Real.sqrt_pos.2 (by positivity), fun u ↦ ?_⟩
  obtain ⟨c, b, hcb⟩ := hdl u
  refine ⟨c, b, ?_⟩
  let d := u - affineToWkp hΩ.isBounded c b
  have hsq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 d
  have hlo_sq : ‖Wkp.lowerOrder 1 d‖ ^ 2 =
      ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ ^ 2 := by
    have heq : Wkp.firstOrder 1 d = Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b := by
      dsimp only [d]
      rw [← Wkp.firstOrderL_apply 1 (u - affineToWkp hΩ.isBounded c b), map_sub,
        Wkp.firstOrderL_apply 1 u, Wkp.firstOrderL_apply 1 (affineToWkp hΩ.isBounded c b),
        affineToWkp_firstOrder]
    rw [norm_lowerOrder_one_sq_eq_norm_firstOrder_one_sq d, heq]
  have hgr : Wkp.iteratedGradient 1 d = Wkp.iteratedGradient 1 u := by
    dsimp only [d]
    rw [← Wkp.iteratedGradientL_apply 1 (u - affineToWkp hΩ.isBounded c b), map_sub,
      Wkp.iteratedGradientL_apply 1 u,
      Wkp.iteratedGradientL_apply 1 (affineToWkp hΩ.isBounded c b),
      affineToWkp_iteratedGradient, sub_zero]
  rw [hlo_sq, hgr] at hsq
  have hsq1 : ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ ^ 2 ≤
      C₁ ^ 2 * ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hcb 2
  have hsq_le : ‖d‖ ^ 2 ≤ (√(C₁ ^ 2 + 1) * ‖Wkp.iteratedGradient 1 u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul]
    linarith [hsq, hsq1]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_le

end TauCeti.PDE
