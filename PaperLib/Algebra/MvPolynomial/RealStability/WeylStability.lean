/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.MvPolynomial.RealStability.WeylNecessity

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Borcea–Brändén Characterization of Linear Real-Stability Preservers

This module proves the Borcea–Brändén algebraic characterization of finite-order polynomial
differential operators preserving real stability on `MvPolynomial σ ℝ`, and derives its
first-order nonnegative differential corollaries together with a negative sharpness witness,
proved entirely under standard Lean axioms.

## Main results

* `PaperLib.MvPolynomial.preservesRealStability_weylSeriesOp_iff`: `weylSeriesOp c` preserves real
  stability on `MvPolynomial σ ℝ` if and only if its reflected bivariate symbol
  `weylReflectedSymbol c` is real-stable.
* `PaperLib.MvPolynomial.IsRealStable.one_add_sum_smul_pderiv`,
  `PaperLib.MvPolynomial.IsRealStable.one_add_pderiv_add_pderiv`: nonnegative first-order
  differential stability preservers.
* `PaperLib.MvPolynomial.not_preservesRealStability_one_add_pderiv_sq`: negative sharpness witness
  showing `1 + ∂^2` fails to preserve real stability.

## References

* J. Borcea and P. Brändén, *The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving
  stability*, Inventiones Mathematicae 177 (2009), no. 3, 541--569,
  `doi:10.1007/s00222-009-0189-3`.
* D. G. Wagner, *Multivariate stable polynomials: theory and applications*, Bulletin of the
  American Mathematical Society 48 (2010), no. 1, 53--84, `doi:10.1090/s0273-0979-2010-01321-5`.
* A. Marcus, D. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison-Singer problem*, Annals of Mathematics 182 (2015), 327--350,
  `doi:10.4007/annals.2015.182.1.8`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  `doi:10.1093/oso/9780198534938.001.0001`.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  `doi:10.1090/surv/003`.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section FinsetContinuity

private lemma continuousOn_finset_sum {X ι : Type*} [TopologicalSpace X]
    {S : Set X} (U : Finset ι) (fn : ι → X → ℂ)
    (hfn : ∀ u ∈ U, ContinuousOn (fn u) S) :
    ContinuousOn (fun x ↦ ∑ u ∈ U, fn u x) S := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a U haU ih =>
    simp only [Finset.sum_insert haU]
    exact (hfn a (Finset.mem_insert_self a U)).add
      (ih fun u hu ↦ hfn u (Finset.mem_insert_of_mem hu))

private lemma continuousOn_finset_prod {X ι : Type*} [TopologicalSpace X]
    {S : Set X} (U : Finset ι) (fn : ι → X → ℂ)
    (hfn : ∀ u ∈ U, ContinuousOn (fn u) S) :
    ContinuousOn (fun x ↦ ∏ u ∈ U, fn u x) S := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a U haU ih =>
    simp only [Finset.prod_insert haU]
    exact (hfn a (Finset.mem_insert_self a U)).mul
      (ih fun u hu ↦ hfn u (Finset.mem_insert_of_mem hu))

private lemma differentiableOn_finset_sum {ι : Type*}
    {S : Set ℂ} (U : Finset ι) (fn : ι → ℂ → ℂ)
    (hfn : ∀ u ∈ U, DifferentiableOn ℂ (fn u) S) :
    DifferentiableOn ℂ (fun s ↦ ∑ u ∈ U, fn u s) S := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U haU ih =>
    simp only [Finset.sum_insert haU]
    exact (hfn a (Finset.mem_insert_self a U)).add
      (ih fun u hu ↦ hfn u (Finset.mem_insert_of_mem hu))

private lemma differentiableOn_finset_prod {ι : Type*}
    {S : Set ℂ} (U : Finset ι) (fn : ι → ℂ → ℂ)
    (hfn : ∀ u ∈ U, DifferentiableOn ℂ (fn u) S) :
    DifferentiableOn ℂ (fun s ↦ ∏ u ∈ U, fn u s) S := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U haU ih =>
    simp only [Finset.prod_insert haU]
    exact (hfn a (Finset.mem_insert_self a U)).mul
      (ih fun u hu ↦ hfn u (Finset.mem_insert_of_mem hu))

end FinsetContinuity

section BorceaBranden

private lemma exists_upperHalfPlane_aeval_ne_zero {σ : Type*} [Finite σ]
    {F_ref : _root_.MvPolynomial (σ ⊕ σ) ℝ} (hF0 : F_ref ≠ 0) :
    ∃ zw₁ : σ ⊕ σ → ℂ, aeval zw₁ F_ref ≠ 0 := by
  cases nonempty_fintype σ
  obtain ⟨xy, hxy⟩ : ∃ xy : σ ⊕ σ → ℝ, eval xy F_ref ≠ 0 := by
    by_contra! hall
    exact hF0 (_root_.MvPolynomial.funext fun xy ↦ by simpa using hall xy)
  let q₁ : _root_.Polynomial ℂ :=
    aeval (fun k : σ ⊕ σ ↦
      _root_.Polynomial.C (xy k : ℂ) + _root_.Polynomial.C Complex.I * _root_.Polynomial.X)
      F_ref
  have hq₁_0 : q₁.eval 0 = (eval xy F_ref : ℂ) := by
    have h : ((_root_.Polynomial.aeval (0 : ℂ)).restrictScalars ℝ).comp
        (aeval (fun k : σ ⊕ σ ↦
          _root_.Polynomial.C (xy k : ℂ) + _root_.Polynomial.C Complex.I * _root_.Polynomial.X)) =
        (Algebra.ofId ℝ ℂ).comp (aeval xy) :=
      _root_.MvPolynomial.algHom_ext fun k ↦ by simp
    simpa [q₁, aeval_eq_eval] using AlgHom.congr_fun h F_ref
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hxy (by simpa [h0] using hq₁_0.symm)
  let t₁ : ℝ := 1 + (q₁.roots.map norm).sum
  have ht₁_pos : 0 < t₁ := by
    have : 0 ≤ (q₁.roots.map norm).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩
        exact norm_nonneg u
    linarith
  let zw₁ : σ ⊕ σ → ℂ := fun k ↦ (xy k : ℂ) + (t₁ : ℂ) * Complex.I
  have hzw₁_ne : aeval zw₁ F_ref ≠ 0 := by
    have hev : aeval zw₁ F_ref = q₁.eval (t₁ : ℂ) := by
      have h : ((_root_.Polynomial.aeval (t₁ : ℂ)).restrictScalars ℝ).comp
          (aeval (fun k : σ ⊕ σ ↦
            _root_.Polynomial.C (xy k : ℂ) + _root_.Polynomial.C Complex.I * _root_.Polynomial.X)) =
          aeval zw₁ :=
        _root_.MvPolynomial.algHom_ext fun k ↦ by simp [zw₁, mul_comm Complex.I]
      simpa [q₁] using (AlgHom.congr_fun h F_ref).symm
    rw [hev]
    intro h0
    have hmem := (_root_.Polynomial.mem_roots hq₁_ne).mpr h0
    have hle : ‖(t₁ : ℂ)‖ ≤ (q₁.roots.map norm).sum :=
      Multiset.single_le_sum
        (fun x hx ↦ by rcases Multiset.mem_map.mp hx with ⟨v, _, rfl⟩; exact norm_nonneg v)
        _ (Multiset.mem_map_of_mem norm hmem)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₁_pos] at hle
    dsimp [t₁] at hle; linarith
  exact ⟨zw₁, hzw₁_ne⟩


private lemma exists_max_order_top_homogeneous {σ : Type*} [Fintype σ]
    {c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ} (hsupp_ne : c.support.Nonempty) :
    ∃ (B_max : ℕ) (β₀ : σ →₀ ℕ) (d₀ : ℕ),
      (∀ ab ∈ c.support, (∑ i : σ, ab.2 i) ≤ B_max) ∧
      (∑ i : σ, β₀ i) = B_max ∧
      d₀ = (c.support.filter (fun ab ↦ ab.2 = β₀)).sup (fun ab ↦ ∑ i : σ, ab.1 i) ∧
      (∑ ab ∈ (c.support.filter (fun ab ↦ ab.2 = β₀)).filter
        (fun ab ↦ (∑ i : σ, ab.1 i) = d₀), monomial ab.1 (c ab)) ≠ 0 := by
  let degSum (α : σ →₀ ℕ) : ℕ := ∑ i : σ, α i
  let B_max : ℕ := c.support.sup fun ab ↦ degSum ab.2
  have hB_le : ∀ ab ∈ c.support, degSum ab.2 ≤ B_max := fun ab hab ↦
    Finset.le_sup (f := fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ degSum ab.2) hab
  obtain ⟨ab_star, hab_star, hB_eq⟩ :=
    Finset.exists_mem_eq_sup c.support hsupp_ne (fun ab ↦ degSum ab.2)
  let β₀ : σ →₀ ℕ := ab_star.2
  have hβ₀_max : degSum β₀ = B_max := hB_eq.symm
  let S_β₀ : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)) := c.support.filter fun ab ↦ ab.2 = β₀
  have hSβ₀_ne : S_β₀.Nonempty := ⟨ab_star, Finset.mem_filter.mpr ⟨hab_star, rfl⟩⟩
  let d₀ : ℕ := S_β₀.sup fun ab ↦ degSum ab.1
  obtain ⟨ab_top, hab_top, hd₀_eq⟩ :=
    Finset.exists_mem_eq_sup S_β₀ hSβ₀_ne (fun ab ↦ degSum ab.1)
  let S_top : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)) := S_β₀.filter fun ab ↦ degSum ab.1 = d₀
  let P_top : _root_.MvPolynomial σ ℝ := ∑ ab ∈ S_top, monomial ab.1 (c ab)
  have hPtop_ne : P_top ≠ 0 := by
    intro h0
    have hmem_top : ab_top ∈ S_top := Finset.mem_filter.mpr ⟨hab_top, hd₀_eq.symm⟩
    have hab_top_supp : ab_top ∈ c.support := (Finset.mem_filter.mp hab_top).1
    have hab_top_snd : ab_top.2 = β₀ := (Finset.mem_filter.mp hab_top).2
    have hab_snd : ∀ ab ∈ S_top, ab.2 = β₀ := fun ab hab ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
    have hcoeff0 : P_top.coeff ab_top.1 = 0 := by simp [h0]
    rw [show P_top = _ from rfl, coeff_sum, Finset.sum_eq_single ab_top] at hcoeff0
    · classical
      rw [coeff_monomial] at hcoeff0
      split_ifs at hcoeff0 with htriv
      · exact (Finsupp.mem_support_iff.mp hab_top_supp) hcoeff0
      · exact htriv rfl
    · intro ab hab hne
      classical
      rw [coeff_monomial]
      split_ifs with heq
      · exfalso; apply hne
        ext1
        · exact heq
        · exact (hab_snd ab hab).trans hab_top_snd.symm
      · rfl
    · exact fun hnot ↦ (hnot hmem_top).elim
  exact ⟨B_max, β₀, d₀, hB_le, hβ₀_max, rfl, hPtop_ne⟩


private lemma exists_closedBall_im_pos_and_Ptop_gt {σ : Type*} [Finite σ] (j₀ : σ)
    {z₀ w₀ : σ → ℂ} {zw₁ : σ ⊕ σ → ℂ}
    (hzw₀ : ∀ k : σ ⊕ σ, 0 < (Sum.elim z₀ w₀ k).im)
    {r : σ → ℕ} {P_top : _root_.MvPolynomial σ ℝ}
    (hr_top_ne : aeval (fun i : σ ↦ (r i : ℂ) / w₀ i) P_top ≠ 0) :
    let z_s (s : ℂ) (i : σ) : ℂ := z₀ i + s * (zw₁ (Sum.inl i) - z₀ i)
    let w_s (s : ℂ) (i : σ) : ℂ := w₀ i + s * (zw₁ (Sum.inr i) - w₀ i)
    let δ₀ : ℝ := ‖aeval (fun i : σ ↦ (r i : ℂ) / w₀ i) P_top‖ / 2
    ∃ (ρ M_wz : ℝ), 0 < ρ ∧ 0 < δ₀ ∧ 0 < M_wz ∧
      (∀ s ∈ Metric.closedBall (0 : ℂ) ρ, ∀ i : σ, 0 < (z_s s i).im ∧ 0 < (w_s s i).im) ∧
      (∀ s ∈ Metric.closedBall (0 : ℂ) ρ,
        δ₀ < ‖aeval (fun i : σ ↦ (r i : ℂ) / w_s s i) P_top‖) ∧
      (∀ s ∈ Metric.closedBall (0 : ℂ) ρ, ∀ i : σ, ‖w_s s i * z_s s i‖ ≤ M_wz) := by
  cases nonempty_fintype σ
  intro z_s w_s δ₀
  have hzw₀' : ∀ k : σ ⊕ σ, 0 < (Sum.elim z₀ w₀ k).im := hzw₀
  have hopen_im : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ s ∈ Metric.closedBall (0 : ℂ) ρ₁,
      ∀ i : σ, 0 < (z_s s i).im ∧ 0 < (w_s s i).im := by
    have h_each : ∀ i : σ, ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Metric.closedBall (0 : ℂ) δ,
        0 < (z_s s i).im ∧ 0 < (w_s s i).im := fun i ↦ by
      have hcz : Continuous fun s : ℂ ↦ (z_s s i).im :=
        Complex.continuous_im.comp (continuous_const.add (continuous_id.mul continuous_const))
      have hcw : Continuous fun s : ℂ ↦ (w_s s i).im :=
        Complex.continuous_im.comp (continuous_const.add (continuous_id.mul continuous_const))
      have ho : IsOpen {s : ℂ | 0 < (z_s s i).im ∧ 0 < (w_s s i).im} :=
        (isOpen_Ioi.preimage hcz).inter (isOpen_Ioi.preimage hcw)
      have h0_mem : (0 : ℂ) ∈ {s : ℂ | 0 < (z_s s i).im ∧ 0 < (w_s s i).im} :=
        ⟨by simpa [z_s] using hzw₀' (Sum.inl i), by simpa [w_s] using hzw₀' (Sum.inr i)⟩
      rcases Metric.mem_nhds_iff.mp (ho.mem_nhds h0_mem) with ⟨δ, hδ, hsub⟩
      exact ⟨δ / 2, half_pos hδ, fun s hs ↦ hsub (lt_of_le_of_lt hs (half_lt_self hδ))⟩
    choose δ hδ_pos hδ using h_each
    exact ⟨Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ δ,
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i,
      fun s hs i ↦ hδ i s
        (Metric.closedBall_subset_closedBall (Finset.inf'_le δ (Finset.mem_univ i)) hs)⟩
  rcases hopen_im with ⟨ρ₁, hρ₁_pos, hρ₁_im⟩
  have hcont_all : ∀ P : _root_.MvPolynomial σ ℝ, ContinuousOn
      (fun s : ℂ ↦ aeval (fun i : σ ↦ (r i : ℂ) / w_s s i) P)
      (Metric.closedBall (0 : ℂ) ρ₁) := fun P ↦ by
    have hcoord : ∀ i : σ, ContinuousOn (fun s : ℂ ↦ (r i : ℂ) / w_s s i)
        (Metric.closedBall (0 : ℂ) ρ₁) := fun i ↦
      continuousOn_const.div
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun s hs h0 ↦ by have := (hρ₁_im s hs i).2; simp [h0] at this
    induction P using _root_.MvPolynomial.induction_on with
    | C a => simp [continuousOn_const]
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hcoord i)
  have hcont_Ptop := hcont_all P_top
  let δ₀ : ℝ := ‖aeval (fun i : σ ↦ (r i : ℂ) / w₀ i) P_top‖ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (norm_pos_iff.mpr hr_top_ne)
  have hcont_at0 : ContinuousAt
      (fun s : ℂ ↦ ‖aeval (fun i : σ ↦ (r i : ℂ) / w_s s i) P_top‖) 0 :=
    (hcont_Ptop.continuousAt (Metric.closedBall_mem_nhds 0 hρ₁_pos)).norm
  have hgt_nhds : ∀ᶠ s in nhds (0 : ℂ),
      δ₀ < ‖aeval (fun i : σ ↦ (r i : ℂ) / w_s s i) P_top‖ := by
    have h0_gt : δ₀ < ‖aeval (fun i : σ ↦ (r i : ℂ) / w_s 0 i) P_top‖ := by
      have hw00 : w_s 0 = w₀ := by ext i; simp [w_s]
      rw [hw00]
      exact half_lt_self (norm_pos_iff.mpr hr_top_ne)
    exact hcont_at0.eventually (isOpen_Ioi.mem_nhds h0_gt)
  rcases Metric.mem_nhds_iff.mp hgt_nhds with ⟨ρ₂, hρ₂_pos, hρ₂_gt⟩
  let ρ : ℝ := min ρ₁ (ρ₂ / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos (half_pos hρ₂_pos)
  have hball_im : ∀ s ∈ Metric.closedBall (0 : ℂ) ρ,
      ∀ i : σ, 0 < (z_s s i).im ∧ 0 < (w_s s i).im := fun s hs i ↦
    hρ₁_im s (Metric.closedBall_subset_closedBall (min_le_left _ _) hs) i
  have hball_Ptop : ∀ s ∈ Metric.closedBall (0 : ℂ) ρ,
      δ₀ < ‖aeval (fun i : σ ↦ (r i : ℂ) / w_s s i) P_top‖ := fun s hs ↦
    hρ₂_gt (lt_of_le_of_lt (Metric.closedBall_subset_closedBall (min_le_right _ _) hs)
      (half_lt_self hρ₂_pos))
  let K_ball : Set ℂ := Metric.closedBall (0 : ℂ) ρ
  have hK_compact : IsCompact K_ball := isCompact_closedBall 0 ρ
  have hK_ne : K_ball.Nonempty := ⟨0, Metric.mem_closedBall_self hρ_pos.le⟩
  have h_ub_wz : ∃ M_wz : ℝ, 0 < M_wz ∧ ∀ s ∈ K_ball, ∀ i : σ,
      ‖w_s s i * z_s s i‖ ≤ M_wz := by
    have h_i : ∀ i : σ, ∃ B_i : ℝ, 0 < B_i ∧ ∀ s ∈ K_ball,
        ‖w_s s i * z_s s i‖ ≤ B_i := fun i ↦ by
      have hc1 : ContinuousOn (fun s : ℂ ↦ ‖w_s s i * z_s s i‖) K_ball :=
        ((continuous_const.add (continuous_id.mul continuous_const)).mul
          (continuous_const.add (continuous_id.mul continuous_const))).norm.continuousOn
      obtain ⟨s₁, _, hs₁⟩ := hK_compact.exists_isMaxOn hK_ne hc1
      refine ⟨1 + ‖w_s s₁ i * z_s s₁ i‖, by positivity, fun s hs ↦ ?_⟩
      have hle1 : ‖w_s s i * z_s s i‖ ≤ ‖w_s s₁ i * z_s s₁ i‖ :=
        isMaxOn_iff.mp hs₁ s hs
      linarith
    choose B hB_pos hB using h_i
    exact ⟨Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ B,
      lt_of_lt_of_le (hB_pos j₀) (Finset.le_sup' B (Finset.mem_univ j₀)),
      fun s hs i ↦ (hB i s hs).trans (Finset.le_sup' B (Finset.mem_univ i))⟩
  rcases h_ub_wz with ⟨M_wz, hMwz_pos, hMwz⟩
  exact ⟨ρ, M_wz, hρ_pos, hδ₀_pos, hMwz_pos, hball_im, hball_Ptop, hMwz⟩


private noncomputable def weylApproxSeq {σ : Type*} [Fintype σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (r : σ → ℕ)
    (z_s w_s : ℂ → σ → ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  c.sum fun ab coeff ↦
    (coeff : ℂ) * (∏ i : σ, z_s s i ^ ab.1 i) * (∏ i : σ, (-w_s s i) ^ ab.2 i) *
      ∏ i : σ, (((m * r i).descFactorial (ab.2 i) : ℂ) / ((m * r i : ℕ) : ℂ) ^ ab.2 i) *
        (1 - w_s s i * z_s s i / ((m * r i : ℕ) : ℂ))⁻¹ ^ ab.2 i

private lemma descFactorial_div_pow_eq_prod {n b : ℕ} (hbn : b ≤ n) (hn0 : n ≠ 0) :
    ((n.descFactorial b : ℂ) / (n : ℂ) ^ b) =
      ∏ j ∈ Finset.range b, (1 - (j : ℂ) / (n : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  induction b with
  | zero => simp
  | succ b ihb =>
    have hblt : b < n := Nat.lt_of_succ_le hbn
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, mul_comm ((n : ℂ) ^ b) (n : ℂ),
      ← div_mul_div_comm, ihb hblt.le, Finset.prod_range_succ, Nat.cast_sub hblt.le,
      mul_comm]
    congr 1; field_simp [hnC]

private lemma tendstoUniformlyOn_and_den_weylApproxSeq {σ : Type*} [Fintype σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) {B_max : ℕ}
    (hB_le : ∀ ab ∈ c.support, (∑ i : σ, ab.2 i) ≤ B_max)
    {r : σ → ℕ} (hr1 : ∀ i, 1 ≤ r i)
    {z₀ w₀ : σ → ℂ} {zw₁ : σ ⊕ σ → ℂ}
    {ρ M_wz : ℝ} (hMwz_pos : 0 < M_wz)
    (hMwz : ∀ s ∈ Metric.closedBall (0 : ℂ) ρ, ∀ i : σ,
      ‖(w₀ i + s * (zw₁ (Sum.inr i) - w₀ i)) * (z₀ i + s * (zw₁ (Sum.inl i) - z₀ i))‖ ≤ M_wz)
    {g_line : _root_.Polynomial ℂ}
    (hg_line_eval : ∀ s : ℂ, g_line.eval s =
      aeval (Sum.elim (fun i ↦ z₀ i + s * (zw₁ (Sum.inl i) - z₀ i))
        (fun i ↦ w₀ i + s * (zw₁ (Sum.inr i) - w₀ i))) (weylReflectedSymbol c)) :
    let z_s (s : ℂ) (i : σ) : ℂ := z₀ i + s * (zw₁ (Sum.inl i) - z₀ i)
    let w_s (s : ℂ) (i : σ) : ℂ := w₀ i + s * (zw₁ (Sum.inr i) - w₀ i)
    let m₀ : ℕ := max (B_max + 1) (Nat.ceil (2 * M_wz) + 1)
    let K_ball : Set ℂ := Metric.closedBall (0 : ℂ) ρ
    (∀ m ≥ m₀, ∀ s ∈ K_ball, ∀ i : σ,
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w_s s i * z_s s i / ((m * r i : ℕ) : ℂ)‖ ∧
        (1 : ℂ) - w_s s i * z_s s i / ((m * r i : ℕ) : ℂ) ≠ 0) ∧
    TendstoUniformlyOn (weylApproxSeq c r z_s w_s) (fun s ↦ g_line.eval s)
      Filter.atTop K_ball := by
  intro z_s w_s m₀ K_ball
  let degSum (α : σ →₀ ℕ) : ℕ := ∑ i : σ, α i
  let F_seq := weylApproxSeq c r z_s w_s
  have hK_compact : IsCompact K_ball := isCompact_closedBall 0 ρ
  have hden_ge : ∀ m ≥ m₀, ∀ s ∈ K_ball, ∀ i : σ,
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w_s s i * z_s s i / ((m * r i : ℕ) : ℂ)‖ ∧
        (1 : ℂ) - w_s s i * z_s s i / ((m * r i : ℕ) : ℂ) ≠ 0 := by
    intro m hm s hs i
    have hm_gt : 2 * M_wz < (m : ℝ) := by
      have h1 : Nat.ceil (2 * M_wz) + 1 ≤ m := le_trans (le_max_right _ _) hm
      have h1' : (Nat.ceil (2 * M_wz) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * M_wz)]
    have hmr_ge : (m : ℝ) ≤ ((m * r i : ℕ) : ℝ) := by
      have : m * 1 ≤ m * r i := Nat.mul_le_mul_left m (hr1 i)
      exact_mod_cast (by simpa using this)
    have hmr_pos : (0 : ℝ) < ((m * r i : ℕ) : ℝ) := by linarith
    have hq_le : ‖w_s s i * z_s s i / ((m * r i : ℕ) : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hmr_pos]
      linarith [hMwz s hs i]
    have hrev := norm_sub_norm_le (1 : ℂ) (w_s s i * z_s s i / ((m * r i : ℕ) : ℂ))
    rw [norm_one] at hrev
    refine ⟨by linarith, fun h0 ↦ by rw [h0, norm_zero] at hrev; linarith⟩
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  have hm₀_real_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  let I_param : Set ℝ := Set.Icc 0 (1 / (m₀ : ℝ))
  let Φ : ℂ × ℝ → ℂ := fun st ↦
    c.sum fun ab coeff ↦
      (coeff : ℂ) * (∏ i : σ, z_s st.1 i ^ ab.1 i) * (∏ i : σ, (-w_s st.1 i) ^ ab.2 i) *
        ∏ i : σ, (∏ j ∈ Finset.range (ab.2 i),
            (1 - (j : ℂ) * (st.2 : ℂ) / (r i : ℂ))) *
          (1 - w_s st.1 i * z_s st.1 i * (st.2 : ℂ) / (r i : ℂ))⁻¹ ^ ab.2 i
  have hΦ_den_ne : ∀ st ∈ K_ball ×ˢ I_param, ∀ i : σ,
      (1 : ℂ) - w_s st.1 i * z_s st.1 i * (st.2 : ℂ) / (r i : ℂ) ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht0, ht_le⟩ i h0
    have hm0_gt : 2 * M_wz < (m₀ : ℝ) := by
      have h1 : Nat.ceil (2 * M_wz) + 1 ≤ m₀ := le_max_right _ _
      have h1' : (Nat.ceil (2 * M_wz) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * M_wz)]
    have hri_ge1 : (1 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hr1 i
    have hri_pos : (0 : ℝ) < (r i : ℝ) := by linarith
    have hnorm_le : ‖w_s s i * z_s s i * (t : ℂ) / (r i : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
        Complex.norm_natCast, div_le_iff₀ hri_pos]
      have hmul_le : ‖w_s s i * z_s s i‖ * t ≤ M_wz * (1 / (m₀ : ℝ)) :=
        mul_le_mul (hMwz s hs i) ht_le ht0 hMwz_pos.le
      have h12 : M_wz * (1 / (m₀ : ℝ)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hm₀_real_pos]; linarith
      linarith
    have hrev := norm_sub_norm_le (1 : ℂ) (w_s s i * z_s s i * (t : ℂ) / (r i : ℂ))
    rw [h0, norm_zero, norm_one] at hrev; linarith
  have hΦ_cont : ContinuousOn Φ (K_ball ×ˢ I_param) := by
    dsimp only [Φ]; simp_rw [Finsupp.sum]
    refine continuousOn_finset_sum c.support _ fun ab _ ↦ ?_
    refine ((continuousOn_const.mul ?_).mul ?_).mul ?_
    · refine continuousOn_finset_prod Finset.univ _ fun i _ ↦ ?_
      exact (continuous_const.add (continuous_fst.mul continuous_const)).pow _ |>.continuousOn
    · refine continuousOn_finset_prod Finset.univ _ fun i _ ↦ ?_
      exact (continuous_const.add (continuous_fst.mul continuous_const)).neg.pow _
        |>.continuousOn
    · refine continuousOn_finset_prod Finset.univ _ fun i _ ↦ ?_
      refine (continuousOn_finset_prod (Finset.range (ab.2 i)) _ fun j _ ↦ ?_).mul ?_
      · exact (continuous_const.sub ((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd)).div_const _)).continuousOn
      · refine ContinuousOn.pow ?_ _
        refine ContinuousOn.inv₀ ?_ fun st hst ↦ hΦ_den_ne st hst i
        exact (continuous_const.sub ((((continuous_const.add
          (continuous_fst.mul continuous_const)).mul
          (continuous_const.add (continuous_fst.mul continuous_const))).mul
          (Complex.continuous_ofReal.comp continuous_snd)).div_const _)).continuousOn
  have hΦ0 : ∀ s : ℂ, Φ (s, 0) = g_line.eval s := by
    intro s
    rw [hg_line_eval s, aeval_weylReflectedSymbol, aeval_weylSymbol]
    dsimp only [Φ]; rw [Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), z_s, w_s]
  have hΦ_m : ∀ m ≥ m₀, ∀ s : ℂ, Φ (s, 1 / (m : ℝ)) = F_seq m s := by
    intro m hm s
    have hm_ne : m ≠ 0 := (lt_of_lt_of_le hm₀_pos hm).ne'
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    dsimp [Φ, F_seq, weylApproxSeq]; rw [Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hri_ne : r i ≠ 0 := by have := hr1 i; omega
    have hriC : (r i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hri_ne
    have hmr_ne : m * r i ≠ 0 := mul_ne_zero hm_ne hri_ne
    have hβ_le_mr : ab.2 i ≤ m * r i := by
      have h1 : ab.2 i ≤ degSum ab.2 :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h2 := hB_le ab hab
      have h3 : B_max + 1 ≤ m := le_trans (le_max_left _ _) hm
      have h4 : m ≤ m * r i := by simpa using Nat.mul_le_mul_left m (hr1 i)
      dsimp only [degSum] at h1
      omega
    rw [descFactorial_div_pow_eq_prod hβ_le_mr hmr_ne]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_mul]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      field_simp [hmC, hriC]
    · congr 2; field_simp [hmC, hriC]
  have hconv_F : TendstoUniformlyOn F_seq (fun s ↦ g_line.eval s) Filter.atTop K_ball := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have huc := IsCompact.uniformContinuousOn_of_continuous
      (hK_compact.prod isCompact_Icc) hΦ_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc ε hε
    let M_conv : ℕ := max m₀ (Nat.ceil (1 / η) + 1)
    refine Filter.eventually_atTop.mpr ⟨M_conv, fun m hm s hs ↦ ?_⟩
    have hm_ge0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀_pos hm_ge0)
    have ht_lt : 1 / (m : ℝ) < η := by
      rw [div_lt_iff₀ hm_pos, mul_comm, ← div_lt_iff₀ hη_pos]
      have h1 : Nat.ceil (1 / η) + 1 ≤ m := le_trans (le_max_right _ _) hm
      have h1' : (Nat.ceil (1 / η) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (1 / η)]
    have ht_mem : 1 / (m : ℝ) ∈ I_param :=
      ⟨by positivity, one_div_le_one_div_of_le hm₀_real_pos (by exact_mod_cast hm_ge0)⟩
    have hdist : dist (s, 1 / (m : ℝ)) (s, (0 : ℝ)) < η := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
        abs_of_pos (div_pos zero_lt_one hm_pos), max_lt_iff]
      exact ⟨hη_pos, ht_lt⟩
    have hclose := hη (s, 1 / (m : ℝ)) ⟨hs, ht_mem⟩ (s, 0) ⟨hs, le_rfl, by positivity⟩ hdist
    rwa [hΦ_m m hm_ge0 s, hΦ0 s, dist_comm] at hclose
  exact ⟨hden_ge, hconv_F⟩


private lemma differentiableOn_weylApproxSeq {σ : Type*} [Fintype σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (r : σ → ℕ)
    {z₀ w₀ : σ → ℂ} {zw₁ : σ ⊕ σ → ℂ} {ρ : ℝ} {m₀ : ℕ}
    (hden_ge : ∀ m ≥ m₀, ∀ s ∈ Metric.closedBall (0 : ℂ) ρ, ∀ i : σ,
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (w₀ i + s * (zw₁ (Sum.inr i) - w₀ i)) *
        (z₀ i + s * (zw₁ (Sum.inl i) - z₀ i)) / ((m * r i : ℕ) : ℂ)‖ ∧
        (1 : ℂ) - (w₀ i + s * (zw₁ (Sum.inr i) - w₀ i)) *
          (z₀ i + s * (zw₁ (Sum.inl i) - z₀ i)) / ((m * r i : ℕ) : ℂ) ≠ 0) :
    let z_s (s : ℂ) (i : σ) : ℂ := z₀ i + s * (zw₁ (Sum.inl i) - z₀ i)
    let w_s (s : ℂ) (i : σ) : ℂ := w₀ i + s * (zw₁ (Sum.inr i) - w₀ i)
    ∀ᶠ m in Filter.atTop,
      DifferentiableOn ℂ (weylApproxSeq c r z_s w_s m) (Metric.closedBall (0 : ℂ) ρ) := by
  intro z_s w_s
  let K_ball : Set ℂ := Metric.closedBall (0 : ℂ) ρ
  let F_seq := weylApproxSeq c r z_s w_s
  have hdiff_F : ∀ᶠ m in Filter.atTop, DifferentiableOn ℂ (F_seq m) K_ball := by
    refine Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩
    unfold F_seq weylApproxSeq; simp_rw [Finsupp.sum]
    refine differentiableOn_finset_sum c.support _ fun ab _ ↦ ?_
    refine (((differentiableOn_const _).mul ?_).mul ?_).mul ?_
    · refine differentiableOn_finset_prod Finset.univ _ fun i _ ↦ ?_
      exact ((differentiable_const _).add
        (differentiable_id.mul (differentiable_const _))).pow _ |>.differentiableOn
    · refine differentiableOn_finset_prod Finset.univ _ fun i _ ↦ ?_
      exact ((differentiable_const _).add
        (differentiable_id.mul (differentiable_const _))).neg.pow _ |>.differentiableOn
    · refine differentiableOn_finset_prod Finset.univ _ fun i _ ↦ ?_
      refine (differentiableOn_const _).mul (DifferentiableOn.pow ?_ _)
      refine DifferentiableOn.inv ?_ fun s hs ↦ (hden_ge m hm s hs i).2
      exact ((differentiable_const _).sub
        ((((differentiable_const _).add (differentiable_id.mul (differentiable_const _))).mul
          ((differentiable_const _).add
            (differentiable_id.mul (differentiable_const _)))).div_const _)).differentiableOn
  exact hdiff_F


private lemma exists_eventually_top_sum_ne_zero_on_ball {σ : Type*} [Fintype σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (β₀ : σ →₀ ℕ) (r : σ → ℕ)
    {w_s : ℂ → σ → ℂ} (hw_cont : ∀ i : σ, Continuous fun s : ℂ ↦ w_s s i)
    {ρ δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    {m₀ : ℕ} (hm₀_pos : 0 < m₀)
    (hball_w_im : ∀ s ∈ Metric.closedBall (0 : ℂ) ρ, ∀ i : σ, 0 < (w_s s i).im)
    {d₀ : ℕ} (hd₀_def : d₀ = (c.support.filter (fun ab ↦ ab.2 = β₀)).sup
      (fun ab ↦ ∑ i : σ, ab.1 i))
    (hball_Ptop : ∀ s ∈ Metric.closedBall (0 : ℂ) ρ,
      δ₀ < ‖aeval (fun i : σ ↦ (r i : ℂ) / w_s s i)
        (∑ ab ∈ (c.support.filter (fun ab ↦ ab.2 = β₀)).filter
          (fun ab ↦ (∑ i : σ, ab.1 i) = d₀), monomial ab.1 (c ab))‖) :
    ∃ M₁ ≥ m₀, ∀ m ≥ M₁, ∀ s ∈ Metric.closedBall (0 : ℂ) ρ,
      ∑ ab ∈ c.support.filter (fun ab ↦ ab.2 = β₀),
        (c ab : ℂ) * (∏ i : σ, (((m * r i : ℕ) : ℂ) / w_s s i) ^ ab.1 i) ≠ 0 := by
  let degSum (α : σ →₀ ℕ) : ℕ := ∑ i : σ, α i
  let S_β₀ : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)) := c.support.filter fun ab ↦ ab.2 = β₀
  subst hd₀_def
  let S_top : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)) :=
    S_β₀.filter fun ab ↦ degSum ab.1 = S_β₀.sup fun ab' ↦ degSum ab'.1
  let P_top : _root_.MvPolynomial σ ℝ := ∑ ab ∈ S_top, monomial ab.1 (c ab)
  classical
  let K_ball : Set ℂ := Metric.closedBall (0 : ℂ) ρ
  have hK_compact : IsCompact K_ball := isCompact_closedBall 0 ρ
  have hm₀_real_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  let I_param : Set ℝ := Set.Icc 0 (1 / (m₀ : ℝ))
  set d₀ : ℕ := S_β₀.sup fun ab ↦ degSum ab.1
  let Ψ : ℂ × ℝ → ℂ := fun st ↦
    ∑ ab ∈ S_β₀, (c ab : ℂ) * (st.2 : ℂ) ^ (d₀ - degSum ab.1) *
      ∏ i : σ, ((r i : ℂ) / w_s st.1 i) ^ ab.1 i
  have hΨ_cont : ContinuousOn Ψ (K_ball ×ˢ I_param) := by
    dsimp [Ψ]
    refine continuousOn_finset_sum S_β₀ _ fun ab _ ↦ (continuousOn_const.mul
      (((Complex.continuous_ofReal.comp continuous_snd).pow _).continuousOn)).mul ?_
    refine continuousOn_finset_prod Finset.univ _ fun i _ ↦ ContinuousOn.pow ?_ _
    exact continuousOn_const.div
      ((hw_cont i).comp continuous_fst).continuousOn
      fun st hst h0 ↦ by have := hball_w_im st.1 hst.1 i; simp [h0] at this
  have hΨ0 : ∀ s : ℂ, Ψ (s, 0) = aeval (fun i : σ ↦ (r i : ℂ) / w_s s i) P_top := by
    intro s
    dsimp [Ψ, P_top]; rw [map_sum]
    have hsplit : ∑ ab ∈ S_β₀, (c ab : ℂ) * (0 : ℂ) ^ (d₀ - degSum ab.1) *
        (∏ i : σ, ((r i : ℂ) / w_s s i) ^ ab.1 i) =
        ∑ ab ∈ S_top, (c ab : ℂ) * (0 : ℂ) ^ (d₀ - degSum ab.1) *
          (∏ i : σ, ((r i : ℂ) / w_s s i) ^ ab.1 i) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_).symm
      have hlt : degSum ab.1 < d₀ := lt_of_le_of_ne
        (Finset.le_sup (f := fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ degSum ab.1) hab)
        fun heq ↦ hnot (Finset.mem_filter.mpr ⟨hab, heq⟩)
      rw [zero_pow (by omega), mul_zero, zero_mul]
    rw [hsplit]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hd_eq : degSum ab.1 = d₀ := (Finset.mem_filter.mp hab).2
    simp [hd_eq, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hex_M1 : ∃ M₁ ≥ m₀, ∀ m ≥ M₁, ∀ s ∈ K_ball,
      ∑ ab ∈ S_β₀, (c ab : ℂ) * (∏ i : σ, (((m * r i : ℕ) : ℂ) / w_s s i) ^ ab.1 i) ≠ 0 := by
    have huc := IsCompact.uniformContinuousOn_of_continuous
      (hK_compact.prod isCompact_Icc) hΨ_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc (δ₀ / 2) (half_pos hδ₀_pos)
    let M₁ : ℕ := max m₀ (Nat.ceil (1 / η) + 1)
    refine ⟨M₁, le_max_left _ _, fun m hm s hs hsum0 ↦ ?_⟩
    have hm_ge0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀_pos hm_ge0)
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hm₀_pos hm_ge0).ne'
    have ht_lt : 1 / (m : ℝ) < η := by
      rw [div_lt_iff₀ hm_pos, mul_comm, ← div_lt_iff₀ hη_pos]
      have h1 : Nat.ceil (1 / η) + 1 ≤ m := le_trans (le_max_right _ _) hm
      have h1' : (Nat.ceil (1 / η) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (1 / η)]
    have ht_mem : 1 / (m : ℝ) ∈ I_param :=
      ⟨by positivity, one_div_le_one_div_of_le hm₀_real_pos (by exact_mod_cast hm_ge0)⟩
    have hdist : dist (s, 1 / (m : ℝ)) (s, (0 : ℝ)) < η := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
        abs_of_pos (div_pos zero_lt_one hm_pos), max_lt_iff]
      exact ⟨hη_pos, ht_lt⟩
    have hclose := hη (s, 1 / (m : ℝ)) ⟨hs, ht_mem⟩ (s, 0) ⟨hs, le_rfl, by positivity⟩ hdist
    rw [dist_eq_norm, hΨ0 s] at hclose
    have hΨ_eq : Ψ (s, 1 / (m : ℝ)) = ((m : ℂ) ^ d₀)⁻¹ *
        ∑ ab ∈ S_β₀, (c ab : ℂ) * (∏ i : σ, (((m * r i : ℕ) : ℂ) / w_s s i) ^ ab.1 i) := by
      dsimp [Ψ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hle_d0 : degSum ab.1 ≤ d₀ :=
        Finset.le_sup (f := fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ degSum ab.1) hab
      have hprod_m : (∏ i : σ, (((m * r i : ℕ) : ℂ) / w_s s i) ^ ab.1 i) =
          (m : ℂ) ^ degSum ab.1 * ∏ i : σ, ((r i : ℂ) / w_s s i) ^ ab.1 i := by
        have h1 : ∀ i : σ, (((m * r i : ℕ) : ℂ) / w_s s i) ^ ab.1 i =
            (m : ℂ) ^ ab.1 i * ((r i : ℂ) / w_s s i) ^ ab.1 i := fun i ↦ by
          rw [Nat.cast_mul, mul_div_assoc, mul_pow]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
      rw [hprod_m]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have hpow_m : ((1 / (m : ℂ)) ^ (d₀ - degSum ab.1)) =
          ((m : ℂ) ^ d₀)⁻¹ * (m : ℂ) ^ degSum ab.1 := by
        have hd_add : d₀ = (d₀ - degSum ab.1) + degSum ab.1 := (Nat.sub_add_cancel hle_d0).symm
        conv_rhs => rw [hd_add, pow_add]
        field_simp [pow_ne_zero (d₀ - degSum ab.1) hmC, pow_ne_zero (degSum ab.1) hmC]
        rw [← mul_pow, one_div_mul_cancel hmC, one_pow]
      rw [hpow_m]; ring
    rw [hΨ_eq, hsum0, mul_zero, zero_sub, norm_neg] at hclose
    linarith [hball_Ptop s hs]
  exact hex_M1


private lemma eventually_weylApproxSeq_ne_zero_on_ball {σ : Type*} [Fintype σ] (j₀ : σ)
    {c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ}
    (hT : ∀ p : _root_.MvPolynomial σ ℝ, p.IsRealStable → (weylSeriesOp c p).IsRealStable)
    {B_max : ℕ} (hB_le : ∀ ab ∈ c.support, (∑ i : σ, ab.2 i) ≤ B_max)
    {β₀ : σ →₀ ℕ} (hβ₀_max : (∑ i : σ, β₀ i) = B_max)
    {r : σ → ℕ} (hr1 : ∀ i, 1 ≤ r i)
    {z_s w_s : ℂ → σ → ℂ} {K_ball : Set ℂ} {M_wz : ℝ}
    (hball_im : ∀ s ∈ K_ball, ∀ i : σ, 0 < (z_s s i).im ∧ 0 < (w_s s i).im)
    (hden_ge : ∀ m ≥ max (B_max + 1) (Nat.ceil (2 * M_wz) + 1), ∀ s ∈ K_ball, ∀ i : σ,
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w_s s i * z_s s i / ((m * r i : ℕ) : ℂ)‖ ∧
        (1 : ℂ) - w_s s i * z_s s i / ((m * r i : ℕ) : ℂ) ≠ 0)
    {M₁ : ℕ} (hM₁_ge : max (B_max + 1) (Nat.ceil (2 * M_wz) + 1) ≤ M₁)
    (hM₁_sum_ne : ∀ m ≥ M₁, ∀ s ∈ K_ball,
      ∑ ab ∈ c.support.filter (fun ab ↦ ab.2 = β₀),
        (c ab : ℂ) * (∏ i : σ, (((m * r i : ℕ) : ℂ) / w_s s i) ^ ab.1 i) ≠ 0) :
    ∀ᶠ m in Filter.atTop, ∀ s ∈ K_ball, weylApproxSeq c r z_s w_s m s ≠ 0 := by
  classical
  let degSum (α : σ →₀ ℕ) : ℕ := ∑ i : σ, α i
  let m₀ : ℕ := max (B_max + 1) (Nat.ceil (2 * M_wz) + 1)
  let F_seq := weylApproxSeq c r z_s w_s
  have hne_F : ∀ᶠ m in Filter.atTop, ∀ s ∈ K_ball, F_seq m s ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨M₁, fun m hm s hs ↦ ?_⟩
    have hm0 : m₀ ≤ m := le_trans hM₁_ge hm
    have hmB : B_max < m := lt_of_lt_of_le (Nat.lt_succ_self B_max)
      (le_trans (le_max_left _ _) hm0)
    let k : σ → ℕ := fun i ↦ m * r i
    have hk_gt : ∀ i : σ, B_max < k i := fun i ↦
      lt_of_lt_of_le hmB (by simpa [k] using Nat.mul_le_mul_left m (hr1 i))
    have hk_ne : ∀ i : σ, (k i : ℂ) ≠ 0 := fun i ↦
      Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := hk_gt i; omega)).ne'
    have hTg_zs_ne := eval_weylSeriesOp_bernoulli_ne_zero j₀ hT hB_le hβ₀_max hk_gt
      (fun i ↦ (hball_im s hs i).1) (fun i ↦ (hball_im s hs i).2)
      (by convert hM₁_sum_ne m hm s hs)
    let a : σ → ℂ := fun i ↦ w_s s i / (k i : ℂ)
    let g_poly : _root_.MvPolynomial σ ℂ := ∏ i : σ, (1 - C (a i) * X i) ^ k i
    have hg_zs_val : _root_.MvPolynomial.eval (z_s s) g_poly =
        ∏ i : σ, (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i := by
      dsimp only [g_poly, a]
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [map_pow, map_sub, map_one, map_mul, eval_C, eval_X, div_mul_eq_mul_div]
    have hF_rel : _root_.MvPolynomial.eval (z_s s)
        (weylSeriesOp (c.mapRange (algebraMap ℝ ℂ) (map_zero _)) g_poly) =
        F_seq m s * _root_.MvPolynomial.eval (z_s s) g_poly := by
      rw [eval_weylSeriesOp_prod_one_sub_pow c hB_le hk_gt a (z_s s), hg_zs_val]
      dsimp only [F_seq, weylApproxSeq]; rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hβ_le_k : ∀ i : σ, ab.2 i ≤ k i := fun i ↦
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (hB_le ab hab)).trans (hk_gt i).le
      have hprod_id :
          (∏ i : σ, (-w_s s i) ^ ab.2 i) *
            (∏ i : σ, (((k i).descFactorial (ab.2 i) : ℂ) / (k i : ℂ) ^ ab.2 i) *
              (1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i) *
            (∏ i : σ, (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i) =
          ∏ i : σ, (-a i) ^ ab.2 i * ((k i).descFactorial (ab.2 i) : ℂ) *
            (1 - a i * z_s s i) ^ (k i - ab.2 i) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hd_ne := (hden_ge m hm0 s hs i).2
        have hpow_k : (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i =
            (1 - w_s s i * z_s s i / (k i : ℂ)) ^ (k i - ab.2 i) *
              (1 - w_s s i * z_s s i / (k i : ℂ)) ^ ab.2 i := by
          rw [← pow_add, Nat.sub_add_cancel (hβ_le_k i)]
        have hpow_cancel : (1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i *
            (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i =
            (1 - w_s s i * z_s s i / (k i : ℂ)) ^ (k i - ab.2 i) := by
          rw [hpow_k]
          calc (1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i *
                ((1 - w_s s i * z_s s i / (k i : ℂ)) ^ (k i - ab.2 i) *
                  (1 - w_s s i * z_s s i / (k i : ℂ)) ^ ab.2 i)
              = (1 - w_s s i * z_s s i / (k i : ℂ)) ^ (k i - ab.2 i) *
                  ((1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ *
                    (1 - w_s s i * z_s s i / (k i : ℂ))) ^ ab.2 i := by
                  rw [mul_pow]; ring
            _ = (1 - w_s s i * z_s s i / (k i : ℂ)) ^ (k i - ab.2 i) := by
                  rw [inv_mul_cancel₀ hd_ne, one_pow, mul_one]
        have ha_pow : (-a i) ^ ab.2 i = (-w_s s i) ^ ab.2 i / (k i : ℂ) ^ ab.2 i := by
          dsimp [a]; rw [← neg_div, div_pow]
        have ha_mul : a i * z_s s i = w_s s i * z_s s i / (k i : ℂ) := by
          dsimp [a]; rw [div_mul_eq_mul_div]
        rw [ha_pow, ha_mul]
        calc (-w_s s i) ^ ab.2 i *
              ((((k i).descFactorial (ab.2 i) : ℂ) / (k i : ℂ) ^ ab.2 i) *
                (1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i) *
              (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i
            = (-w_s s i) ^ ab.2 i *
                (((k i).descFactorial (ab.2 i) : ℂ) / (k i : ℂ) ^ ab.2 i) *
                ((1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i *
                  (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i) := by ring
          _ = (-w_s s i) ^ ab.2 i / (k i : ℂ) ^ ab.2 i *
                ((k i).descFactorial (ab.2 i) : ℂ) *
                (1 - w_s s i * z_s s i / (k i : ℂ)) ^ (k i - ab.2 i) := by
                rw [hpow_cancel]; field_simp [pow_ne_zero (ab.2 i) (hk_ne i)]
      symm
      change ((c ab : ℂ) * (∏ i : σ, z_s s i ^ ab.1 i) * (∏ i : σ, (-w_s s i) ^ ab.2 i) *
          (∏ i : σ, (((k i).descFactorial (ab.2 i) : ℂ) / (k i : ℂ) ^ ab.2 i) *
            (1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i)) *
          (∏ i : σ, (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i) = _
      calc ((c ab : ℂ) * (∏ i : σ, z_s s i ^ ab.1 i) * (∏ i : σ, (-w_s s i) ^ ab.2 i) *
            (∏ i : σ, (((k i).descFactorial (ab.2 i) : ℂ) / (k i : ℂ) ^ ab.2 i) *
              (1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i)) *
            ∏ i : σ, (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i
          = (c ab : ℂ) * (∏ i : σ, z_s s i ^ ab.1 i) *
              ((∏ i : σ, (-w_s s i) ^ ab.2 i) *
                (∏ i : σ, (((k i).descFactorial (ab.2 i) : ℂ) / (k i : ℂ) ^ ab.2 i) *
                  (1 - w_s s i * z_s s i / (k i : ℂ))⁻¹ ^ ab.2 i) *
                ∏ i : σ, (1 - w_s s i * z_s s i / (k i : ℂ)) ^ k i) := by ring
        _ = _ := by rw [hprod_id]
    intro hFs0
    rw [hFs0, zero_mul] at hF_rel
    exact hTg_zs_ne hF_rel
  exact hne_F

private lemma isRealStable_weylReflectedSymbol_of_isEmpty {σ : Type*} [IsEmpty σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) :
    (weylReflectedSymbol c).IsRealStable := by
  have hsub : Subsingleton ((σ →₀ ℕ) × (σ →₀ ℕ)) :=
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Prod.ext (by ext i; exact isEmptyElim i)
      (by ext i; exact isEmptyElim i)⟩
  have hsym_const : weylReflectedSymbol c = C (c (0, 0)) := by
    rw [weylReflectedSymbol_def, weylSymbol_def]
    by_cases hc00 : (0, 0) ∈ c.support
    · have hsupp_eq : c.support = {(0, 0)} := by
        ext ab; simp [Subsingleton.elim ab (0, 0), hc00]
      rw [Finsupp.sum, hsupp_eq, Finset.sum_singleton]
      simp
    · have hsupp_emp : c.support = ∅ := by
        ext ab; simp [Subsingleton.elim ab (0, 0), hc00]
      rw [Finsupp.sum, hsupp_emp, Finset.sum_empty, Finsupp.notMem_support_iff.mp hc00,
        C_0, map_zero]
  rw [hsym_const]
  exact isRealStable_C _

/-- **Borcea–Brändén Theorem on Linear Real-Stability Preservers**: a finite-order polynomial
differential operator `weylSeriesOp c` preserves real stability on `MvPolynomial σ ℝ` if and only
if its reflected bivariate symbol `weylReflectedSymbol c` is real-stable. -/
theorem preservesRealStability_weylSeriesOp_iff {σ : Type*} [Finite σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) :
    (∀ p : _root_.MvPolynomial σ ℝ, p.IsRealStable → (weylSeriesOp c p).IsRealStable) ↔
      (weylReflectedSymbol c).IsRealStable := by
  classical
  cases nonempty_fintype σ
  refine ⟨fun hT ↦ ?_, fun hsym _ hp ↦ IsRealStable.weylSeriesOp_of_weylReflectedSymbol hsym hp⟩
  let F_ref := weylReflectedSymbol c
  by_cases hF0 : F_ref = 0
  · exact Or.inl hF0
  · by_cases hne_σ : Nonempty σ
    · right
      obtain ⟨j₀⟩ := hne_σ
      have hc_ne : c ≠ 0 := by
        rintro rfl
        exact hF0 (by simp [F_ref, weylReflectedSymbol_def, weylSymbol_def])
      have hsupp_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
      intro zw₀ hzw₀
      let z₀ : σ → ℂ := fun i ↦ zw₀ (Sum.inl i)
      let w₀ : σ → ℂ := fun i ↦ zw₀ (Sum.inr i)
      have hw₀_ne : ∀ i : σ, w₀ i ≠ 0 := fun i h ↦ by
        have := hzw₀ (Sum.inr i); simp [w₀, h] at this
      obtain ⟨zw₁, hzw₁_ne⟩ := exists_upperHalfPlane_aeval_ne_zero hF0
      obtain ⟨B_max, β₀, d₀, hB_le, hβ₀_max, hd₀_def, hPtop_ne⟩ :=
        exists_max_order_top_homogeneous hsupp_ne
      obtain ⟨r, hr1, hr_top_ne⟩ := exists_pos_nat_aeval_div_ne_zero hPtop_ne hw₀_ne
      let z_s (s : ℂ) (i : σ) : ℂ := z₀ i + s * (zw₁ (Sum.inl i) - z₀ i)
      let w_s (s : ℂ) (i : σ) : ℂ := w₀ i + s * (zw₁ (Sum.inr i) - w₀ i)
      let g_line : _root_.Polynomial ℂ :=
        aeval (Sum.elim
          (fun i : σ ↦ _root_.Polynomial.C (z₀ i) +
            _root_.Polynomial.X * _root_.Polynomial.C (zw₁ (Sum.inl i) - z₀ i))
          (fun i : σ ↦ _root_.Polynomial.C (w₀ i) +
            _root_.Polynomial.X * _root_.Polynomial.C (zw₁ (Sum.inr i) - w₀ i))) F_ref
      have hg_line_eval : ∀ s : ℂ, g_line.eval s = aeval (Sum.elim (z_s s) (w_s s)) F_ref := by
        intro s
        have h : ((_root_.Polynomial.aeval s).restrictScalars ℝ).comp
            (aeval (Sum.elim
              (fun i : σ ↦
                _root_.Polynomial.C (z₀ i) +
                  _root_.Polynomial.X * _root_.Polynomial.C (zw₁ (Sum.inl i) - z₀ i))
              (fun i : σ ↦
                _root_.Polynomial.C (w₀ i) +
                  _root_.Polynomial.X * _root_.Polynomial.C (zw₁ (Sum.inr i) - w₀ i)))) =
            aeval (Sum.elim (z_s s) (w_s s)) :=
          _root_.MvPolynomial.algHom_ext fun k ↦ by cases k <;> simp [z_s, w_s]
        simpa [g_line] using AlgHom.congr_fun h F_ref
      have hg_line_0 : g_line.eval 0 = aeval zw₀ F_ref := by
        rw [hg_line_eval 0]; congr 1; ext k; cases k <;> simp [z_s, w_s, z₀, w₀]
      have hg_line_ne : g_line ≠ 0 := fun h0 ↦ by
        have h1 : g_line.eval 1 = 0 := by rw [h0]; simp
        rw [hg_line_eval 1, show Sum.elim (z_s 1) (w_s 1) = zw₁ by
          ext k; cases k <;> simp [z_s, w_s, z₀, w₀]] at h1
        exact hzw₁_ne h1
      have hzw₀_elim : ∀ k : σ ⊕ σ, 0 < (Sum.elim z₀ w₀ k).im := fun k ↦ by
        cases k <;> simpa [z₀, w₀] using hzw₀ _
      obtain ⟨ρ, M_wz, hρ_pos, hδ₀_pos, hMwz_pos, hball_im, hball_Ptop, hMwz⟩ :=
        exists_closedBall_im_pos_and_Ptop_gt j₀ (zw₁ := zw₁) hzw₀_elim hr_top_ne
      obtain ⟨hden_ge, hconv_F⟩ :=
        tendstoUniformlyOn_and_den_weylApproxSeq c hB_le hr1 hMwz_pos hMwz hg_line_eval
      have hdiff_F := differentiableOn_weylApproxSeq c r hden_ge
      have hm₀_pos : 0 < max (B_max + 1) (Nat.ceil (2 * M_wz) + 1) :=
        lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
      obtain ⟨M₁, hM₁_ge, hM₁_sum_ne⟩ :=
        exists_eventually_top_sum_ne_zero_on_ball c β₀ r
          (fun i ↦ continuous_const.add (continuous_id.mul continuous_const))
          hδ₀_pos hm₀_pos (fun s hs i ↦ (hball_im s hs i).2) hd₀_def hball_Ptop
      have hne_F := eventually_weylApproxSeq_ne_zero_on_ball j₀ hT hB_le hβ₀_max hr1
        hball_im hden_ge hM₁_ge hM₁_sum_ne
      rw [← hg_line_0]
      exact PaperLib.Polynomial.hurwitz_seq_ball_eval hg_line_ne hρ_pos hconv_F hdiff_F hne_F
    · have : IsEmpty σ := not_nonempty_iff.mp hne_σ
      exact isRealStable_weylReflectedSymbol_of_isEmpty c

/-- **First-Order Nonnegative Differential Stability Preservers**: for any finite variable type `σ`
and nonnegative real weights `w : σ → ℝ`, the operator `1 + ∑ i, w i • ∂_{z_i}` preserves real
stability. -/
theorem IsRealStable.one_add_sum_smul_pderiv {σ : Type*} [Fintype σ]
    {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) {p : _root_.MvPolynomial σ ℝ} (hp : p.IsRealStable) :
    (p + ∑ i : σ, w i • _root_.MvPolynomial.pderiv i p).IsRealStable := by
  classical
  let c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ :=
    Finsupp.single (0, 0) 1 + ∑ i : σ, Finsupp.single (0, Finsupp.single i 1) (w i)
  have hsym_eq : weylReflectedSymbol c = 1 - ∑ i : σ, C (w i) * X (Sum.inr i) := by
    have hmap : ∀ d : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ,
        weylReflectedSymbol d = d.sum fun ab coeff ↦
          C coeff * _root_.MvPolynomial.rename Sum.inl (monomial ab.1 (1 : ℝ)) *
            ∏ j : σ, (-X (Sum.inr j)) ^ ab.2 j := by
      intro d
      rw [weylReflectedSymbol_def, weylSymbol_def, Finsupp.sum, map_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      change (aeval (Sum.elim (X ∘ Sum.inl) (fun i : σ ↦ -X (Sum.inr i)))) _ = _
      simp only [map_mul, aeval_C, algebraMap_eq]
      congr 1
      · congr 1
        have h : (aeval (Sum.elim (X ∘ Sum.inl) (fun i : σ ↦ -X (Sum.inr i)))).comp
            (_root_.MvPolynomial.rename (R := ℝ) (Sum.inl : σ → σ ⊕ σ)) =
            _root_.MvPolynomial.rename (R := ℝ) (Sum.inl : σ → σ ⊕ σ) :=
          _root_.MvPolynomial.algHom_ext fun i ↦ by simp
        exact AlgHom.congr_fun h _
      · rw [aeval_rename, aeval_monomial, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rfl
    have hlin_ref : AddMonoidHom.mk' weylReflectedSymbol (fun d₁ d₂ ↦ by
        simp only [hmap]
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [C_add]; ring)) c =
        weylReflectedSymbol c := rfl
    rw [← hlin_ref, map_add, map_sum]
    simp only [AddMonoidHom.mk'_apply, hmap]
    rw [Finsupp.sum_single_index (by simp)]
    have h00 : C (1 : ℝ) * _root_.MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (monomial 0 (1 : ℝ)) *
        (∏ j : σ, (-X (Sum.inr j) : _root_.MvPolynomial (σ ⊕ σ) ℝ) ^ (0 : σ →₀ ℕ) j) = 1 := by
      simp [← C_apply]
    rw [h00, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]
    have hprod_i : (∏ j : σ, (-X (Sum.inr j) : _root_.MvPolynomial (σ ⊕ σ) ℝ) ^
        (Finsupp.single i 1 : σ →₀ ℕ) j) = -X (Sum.inr i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have herase : (∏ j ∈ Finset.univ.erase i,
          (-X (Sum.inr j) : _root_.MvPolynomial (σ ⊕ σ) ℝ) ^ (Finsupp.single i 1 : σ →₀ ℕ) j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          simp [hne]
      rw [herase, mul_one, Finsupp.single_eq_same, pow_one]
    rw [show monomial (0 : σ →₀ ℕ) (1 : ℝ) = 1 by simp [← C_apply], map_one, mul_one, hprod_i]
    ring
  have hsym_rs : (weylReflectedSymbol c).IsRealStable := by
    rw [hsym_eq]
    refine Or.inr fun zw hzw h0 ↦ ?_
    by_cases hall0 : ∀ i : σ, w i = 0
    · simp [hall0] at h0
    · push Not at hall0
      rcases hall0 with ⟨i₀, hi₀⟩
      have him : (aeval zw (1 - ∑ i : σ, C (w i) * X (Sum.inr i))).im < 0 := by
        simp only [map_sub, map_one, map_sum, map_mul, aeval_C, aeval_X, Complex.sub_im,
          Complex.one_im, zero_sub, Complex.im_sum, Complex.coe_algebraMap, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Right.neg_neg_iff]
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i) (hzw (Sum.inr i)).le)
          ⟨i₀, Finset.mem_univ i₀,
            mul_pos (lt_of_le_of_ne (hw i₀) (Ne.symm hi₀)) (hzw (Sum.inr i₀))⟩
      rw [h0] at him; simp at him
  have hop_eq : weylSeriesOp c p = p + ∑ i : σ, w i • _root_.MvPolynomial.pderiv i p := by
    have hlin_op : AddMonoidHom.mk' (fun d ↦ weylSeriesOp d p) (fun d₁ d₂ ↦ by
        simp only [weylSeriesOp_def]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun ab r₁ r₂ ↦ by
          have : monomial ab.1 (r₁ + r₂) = monomial ab.1 r₁ + monomial ab.1 r₂ :=
            map_add (monomial ab.1) r₁ r₂
          ext q; simp [this, add_mul]), LinearMap.add_apply]) c = weylSeriesOp c p := rfl
    rw [← hlin_op, map_add, map_sum]
    simp only [AddMonoidHom.mk'_apply, weylSeriesOp_def]
    rw [Finsupp.sum_single_index (by simp)]
    have h00 : ((LinearMap.mulLeft ℝ (monomial (0 : σ →₀ ℕ) (1 : ℝ)) *
        weylPderivMonomial ℝ 0 : Module.End ℝ (_root_.MvPolynomial σ ℝ))) p = p := by
      rw [mul_apply_eq_comp, weylPderivMonomial_zero, one_apply_eq_self,
        LinearMap.mulLeft_apply, ← C_apply, C_1, one_mul]
    rw [h00]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp [← C_apply, Algebra.smul_def, algebraMap_eq]
  rw [← hop_eq]
  exact IsRealStable.weylSeriesOp_of_weylReflectedSymbol hsym_rs hp

/-- **Two-Variable First-Order Stability Preserver**: for any finite variable type `σ`, any
variables `u, v : σ` (not necessarily distinct), and any nonnegative reals `a, b ≥ 0`, the operator
`1 + a ∂_u + b ∂_v` preserves real stability. -/
theorem IsRealStable.one_add_pderiv_add_pderiv {σ : Type*} [Finite σ]
    (u v : σ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : _root_.MvPolynomial σ ℝ} (hp : p.IsRealStable) :
    (p + a • _root_.MvPolynomial.pderiv u p + b • _root_.MvPolynomial.pderiv v p).IsRealStable := by
  classical
  cases nonempty_fintype σ
  let w : σ → ℝ := fun i ↦ (if i = u then a else 0) + (if i = v then b else 0)
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> linarith
  have hsum : (∑ i : σ, w i • _root_.MvPolynomial.pderiv i p) =
      a • _root_.MvPolynomial.pderiv u p + b • _root_.MvPolynomial.pderiv v p := by
    simp only [w, add_smul, Finset.sum_add_distrib]
    congr 1 <;> simp [ite_smul]
  rw [add_assoc, ← hsum]
  exact IsRealStable.one_add_sum_smul_pderiv hw hp

/-! ### Concrete Positive and Negative `[Nontrivial]` Witnesses -/

/-- Positive witness: `1 - ∂^2` on `MvPolynomial Unit ℝ` preserves real stability because its
reflected symbol `1 - w^2 = (1 - w)(1 + w)` is real-stable. -/
private theorem isRealStable_one_sub_pderiv_sq_witness :
    let c : (Unit →₀ ℕ) × (Unit →₀ ℕ) →₀ ℝ :=
      Finsupp.single (0, 0) 1 + Finsupp.single (0, Finsupp.single () 2) (-1)
    ∀ p : _root_.MvPolynomial Unit ℝ, p.IsRealStable → (weylSeriesOp c p).IsRealStable := by
  intro c
  rw [preservesRealStability_weylSeriesOp_iff]
  refine Or.inr fun zw hzw h0 ↦ ?_
  have hev : aeval zw (weylReflectedSymbol c) = 1 - zw (Sum.inr ()) ^ 2 := by
    let z : Unit → ℂ := fun u ↦ zw (Sum.inl u)
    let w : Unit → ℂ := fun u ↦ zw (Sum.inr u)
    have hzw_eq : zw = Sum.elim z w := by ext k; rcases k with ⟨⟩ | ⟨⟩ <;> rfl
    rw [hzw_eq, aeval_weylReflectedSymbol]
    dsimp [c]
    rw [aeval_weylSymbol, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      rw [map_add]; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), w]
    ring
  rw [hev] at h0
  have hsq : zw (Sum.inr ()) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
  have him0 := congrArg Complex.im hsq
  rw [sq, Complex.mul_im, Complex.one_im] at him0
  have hw_im : 0 < (zw (Sum.inr ())).im := hzw (Sum.inr ())
  have hre0 : (zw (Sum.inr ())).re = 0 := by nlinarith
  have hre_sq := congrArg Complex.re hsq
  rw [sq, Complex.mul_re, Complex.one_re, hre0] at hre_sq
  nlinarith

/-- Negative witness: `1 + ∂^2` on `MvPolynomial Unit ℝ` does NOT preserve real stability—it sends
the real-stable polynomial `X () ^ 2` to `X () ^ 2 + 2`, which vanishes at `i √2` in the open
upper half-plane. -/
theorem not_preservesRealStability_one_add_pderiv_sq :
    let c : (Unit →₀ ℕ) × (Unit →₀ ℕ) →₀ ℝ :=
      Finsupp.single (0, 0) 1 + Finsupp.single (0, Finsupp.single () 2) 1
    ¬ ∀ p : _root_.MvPolynomial Unit ℝ, p.IsRealStable → (weylSeriesOp c p).IsRealStable := by
  intro c hpres
  have hsym := (preservesRealStability_weylSeriesOp_iff c).mp hpres
  let zw : Unit ⊕ Unit → ℂ := fun _ ↦ Complex.I
  have hzw : ∀ k, 0 < (zw k).im := fun _ ↦ by simp [zw]
  have hev : aeval zw (weylReflectedSymbol c) = 0 := by
    have hzw_eq : zw = Sum.elim (fun _ : Unit ↦ Complex.I) (fun _ : Unit ↦ Complex.I) := by
      ext k; rcases k with ⟨⟩ | ⟨⟩ <;> rfl
    rw [hzw_eq, aeval_weylReflectedSymbol]
    dsimp [c]
    rw [aeval_weylSymbol, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      rw [map_add]; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rcases hsym with h0 | hnz
  · have hz0 : aeval (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) (fun _ : Unit ↦ (0 : ℂ)))
        (weylReflectedSymbol c) = 0 := by simp [h0]
    rw [aeval_weylReflectedSymbol] at hz0
    dsimp [c] at hz0
    rw [aeval_weylSymbol, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      rw [map_add]; ring), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)] at hz0
    simp [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hz0
  · exact hnz zw hzw hev

end BorceaBranden

end PaperLib.MvPolynomial
