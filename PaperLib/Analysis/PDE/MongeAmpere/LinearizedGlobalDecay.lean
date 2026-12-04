module

public import PaperLib.Analysis.PDE.MongeAmpere.ExhaustionGeometry
public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedGreen
public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedHarnack
import PaperLib.Analysis.PDE.MongeAmpere.SubdomainDecay

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Global `L∞` Bound and Boundary Hölder Regularity

Pure-proof under standard Lean axioms of the Le–Nguyen global `L∞` estimate and boundary Hölder
estimate for driftless
linearized Monge–Ampère equations `L_{u, 0} v = f` (`f ∈ L^q(Ω)`, `q > n / 2`, `n ≥ 2`) on a
bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ`, with NO dependence on any boundary datum `φ_u` of
`u`.

Passes from the smooth exhaustion `(-ρ_t)^γ` decay (`smooth_subdomain_gamma_upper` in
`SubdomainDecay.lean`) via smooth mollification on `Ω_t` (`t → 0⁺`) and the concave boundary
barrier `B_δ(z) = (⟪ν_{p₀}, z - p₀⟫ + δ)^(α/2)` (`δ → 0⁺`).
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass exists_exhaustion_subdomain_geometry
  linearizedMongeAmpereDriftOp_concave_power_nonpos linearizedMongeAmpereDriftOp_ge_of_hess_lower
  mongeAmpereCofactor mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section Helpers

/-- Smoothness of `L_{u, 0} v` on an open set `U` when `u, v ∈ C^∞(U)`. -/
private lemma contDiffOn_linearizedOp_dec {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) U := by
  have heq : (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j := by
    ext x
    rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left, add_zero]
    simp only [← mongeAmpereHessian_apply]
  rw [heq]
  have hinf : ((∞ : WithTop ℕ∞) + 2) = (∞ : WithTop ℕ∞) := by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((2 : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, top_add]
  have hu' : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 2) u U := hinf.symm ▸ hu
  have hv' : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 2) v U := hinf.symm ▸ hv
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_mongeAmpereCofactor_entry hUo hu' i j).mul
      (contDiffOn_mongeAmpereHessian_entry hUo hv' i j)

/-- Continuity of `L_{u, 0} v` on an open set `U` when `u, v ∈ C²(U)`. -/
private lemma continuousOn_linearizedOp_dec {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContinuousOn (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) U := by
  have heq : (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j := by
    ext x
    rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left, add_zero]
    simp only [← mongeAmpereHessian_apply]
  rw [heq]
  have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u U := by simpa using hu
  have hv0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) v U := by simpa using hv
  exact (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_mongeAmpereCofactor_entry (m := 0) hUo hu0 i j).mul
      (contDiffOn_mongeAmpereHessian_entry (m := 0) hUo hv0 i j)).continuousOn

/-- Uniform convergence of `L_{u_k, 0} v_k → L_{u, 0} v` on a compact set `L ⊆ S`. -/
private lemma tendstoUniformlyOn_linearizedOp_dec {n : ℕ}
    {S L : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hLc : IsCompact L) (hLS : L ⊆ S)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u S) (hv_cd : ContDiffOn ℝ 2 v S)
    {u_seq v_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcof_lim : ∀ i j, TendstoUniformlyOn (fun k x ↦ mongeAmpereCofactor (u_seq k) x i j)
      (fun x ↦ mongeAmpereCofactor u x i j) atTop L)
    (hv2_lim : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (v_seq k))
      (iteratedFDeriv ℝ 2 v) atTop L) :
    TendstoUniformlyOn (fun k x ↦ linearizedMongeAmpereDriftOp (u_seq k) 0 (v_seq k) x)
      (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) atTop L := by
  have hhess_lim : ∀ i j : Fin n, TendstoUniformlyOn
      (fun k x ↦ mongeAmpereHessian (v_seq k) x i j)
      (fun x ↦ mongeAmpereHessian v x i j) atTop L := fun i j ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv2_lim ε hε] with k hk x hx
    have hdiff : mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j =
        (iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x)
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      simp [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]
    rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
    calc ‖(iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x)
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖
        ≤ ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x‖ *
            ∏ r : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
              EuclideanSpace.single j 1] : Fin 2 → _) r‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x‖ := by
          simp [Fin.prod_univ_two, PiLp.norm_single]
      _ < ε := by simpa [dist_eq_norm] using hk x hx
  have hprod_lim : ∀ i j : Fin n, TendstoUniformlyOn
      (fun k x ↦ mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j)
      (fun x ↦ mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j) atTop L := fun i j ↦ by
    have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u S := by simpa using hu_cd
    have hv0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) v S := by simpa using hv_cd
    have hc_cont : ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) L :=
      ((contDiffOn_mongeAmpereCofactor_entry (m := 0) hSo hu0 i j).continuousOn).mono hLS
    have hh_cont : ContinuousOn (fun x ↦ mongeAmpereHessian v x i j) L :=
      ((contDiffOn_mongeAmpereHessian_entry (m := 0) hSo hv0 i j).continuousOn).mono hLS
    obtain ⟨M₁, hM₁⟩ := hLc.exists_bound_of_continuousOn hc_cont
    obtain ⟨M₂, hM₂⟩ := hLc.exists_bound_of_continuousOn hh_cont
    set M : ℝ := max (max M₁ M₂) 0 + 1
    have hM_ge1 : 1 ≤ M := by
      have : 0 ≤ max (max M₁ M₂) 0 := le_max_right _ _
      simp only [M]; linarith only [this]
    have hM_pos : 0 < M := by linarith only [hM_ge1]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set δ : ℝ := min 1 (ε / (4 * M))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcof_lim i j) δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp (hhess_lim i j) δ hδ_pos] with k hck hhk x hx
    rw [Real.dist_eq]
    have hc_d : |mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j| < δ := by
      simpa [Real.dist_eq] using hck x hx
    have hh_d : |mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j| < δ := by
      simpa [Real.dist_eq] using hhk x hx
    have hc_bd : |mongeAmpereCofactor u x i j| ≤ M := by
      have h1 : |mongeAmpereCofactor u x i j| ≤ M₁ := by
        simpa [Real.norm_eq_abs] using hM₁ x hx
      have h2 : M₁ ≤ max (max M₁ M₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [h1, h2]
    have hh_bd : |mongeAmpereHessian v x i j| ≤ M := by
      have h1 : |mongeAmpereHessian v x i j| ≤ M₂ := by
        simpa [Real.norm_eq_abs] using hM₂ x hx
      have h2 : M₂ ≤ max (max M₁ M₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
      linarith only [h1, h2]
    have hck_bd : |mongeAmpereCofactor (u_seq k) x i j| ≤ M + 1 := by
      have htri : |mongeAmpereCofactor (u_seq k) x i j| - |mongeAmpereCofactor u x i j| ≤
          |mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have hδ1 : δ ≤ 1 := min_le_left _ _
      linarith only [htri, hc_d, hc_bd, hδ1]
    have hsplit : mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
        mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j =
        (mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j) *
          mongeAmpereHessian v x i j +
        mongeAmpereCofactor (u_seq k) x i j *
          (mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j) := by ring
    rw [hsplit]
    have ht1 : |(mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j) *
        mongeAmpereHessian v x i j| ≤ δ * M := by
      rw [abs_mul]; exact mul_le_mul hc_d.le hh_bd (abs_nonneg _) hδ_pos.le
    have ht2 : |mongeAmpereCofactor (u_seq k) x i j *
        (mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j)| ≤ (M + 1) * δ := by
      rw [abs_mul]; exact mul_le_mul hck_bd hh_d.le (abs_nonneg _) (by positivity)
    have h3 : (M + (M + 1)) * δ < ε := by
      have hδ_le : δ ≤ ε / (4 * M) := min_le_right _ _
      have hmul : (2 * M + 1) * δ ≤ (2 * M + 1) * (ε / (4 * M)) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      have hlt : (2 * M + 1) * (ε / (4 * M)) < ε := by
        have hlt' : (2 * M + 1) / (4 * M) < 1 := by
          rw [div_lt_one (by positivity)]; linarith only [hM_ge1]
        have heq : (2 * M + 1) * (ε / (4 * M)) = ((2 * M + 1) / (4 * M)) * ε := by ring
        rw [heq]; exact (mul_lt_iff_lt_one_left hε).mpr hlt'
      have hsum : M + (M + 1) = 2 * M + 1 := by ring
      rw [hsum]; exact lt_of_le_of_lt hmul hlt
    exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add ht1 ht2)) (by linarith only [h3])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun k x _ ↦ by simp [hε]
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set N2 : ℝ := ((n : ℝ) * (n : ℝ))
  have hN2_pos : 0 < N2 := by positivity
  have hpair : ∀ p : Fin n × Fin n, ∀ᶠ k in atTop, ∀ x ∈ L,
      dist (mongeAmpereCofactor u x p.1 p.2 * mongeAmpereHessian v x p.1 p.2)
        (mongeAmpereCofactor (u_seq k) x p.1 p.2 * mongeAmpereHessian (v_seq k) x p.1 p.2) <
        ε / N2 := fun p ↦
    Metric.tendstoUniformlyOn_iff.mp (hprod_lim p.1 p.2) (ε / N2) (div_pos hε hN2_pos)
  filter_upwards [Filter.eventually_all.mpr hpair] with k hk x hx
  simp only [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left,
    add_zero, ← mongeAmpereHessian_apply]
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (∑ j : Fin n, mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
          ∑ j : Fin n, mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, (mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
          mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
            mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i : Fin n, ∑ _j : Fin n, (ε / N2) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
          simpa [Real.dist_eq] using hk (i, j) x hx
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N2]
        field_simp [hN2_pos.ne']


end Helpers

/-! ### Section 3: Global `L∞` bound and boundary Hölder estimate -/

section GlobalBounds

/-- **Global `L∞` and boundary Hölder estimates for driftless linearized Monge–Ampère equations**
on a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), with `q > n / 2` and `α ∈ (0, 1)`.
Notice that the constants `γ₀, C_sup, C_b` are completely independent of any boundary datum `φ_u`
of the convex potential `u`. -/
theorem linearizedMongeAmpere_global_sup_and_boundary_holder {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ (γ₀ C_sup C_b : ℝ), 0 < γ₀ ∧ γ₀ ≤ 1 / 2 ∧ 0 < C_sup ∧ 0 < C_b ∧
      ∀ {u v ψ f : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ Kψ : ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        0 ≤ Mψ → 0 ≤ Kψ →
        (∀ z ∈ frontier Ω, |ψ z| ≤ Mψ) →
        HolderOnWith Kψ.toNNReal α ψ (frontier Ω) →
        MemLp f q (volume.restrict Ω) →
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        Set.EqOn v ψ (frontier Ω) →
        (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        (∀ x ∈ closure Ω, |v x| ≤ Mψ + C_sup * (eLpNorm f q (volume.restrict Ω)).toReal) ∧
        (∀ x ∈ closure Ω, ∀ p₀ ∈ frontier Ω,
          |v x - ψ p₀| ≤
            C_b * (Kψ + (eLpNorm f q (volume.restrict Ω)).toReal) * ‖x - p₀‖ ^ γ₀) := by
  have hn1 : 1 ≤ n := by omega
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hq1 : 1 ≤ q := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this]
    exact (by simpa using ENNReal.ofReal_le_ofReal h2 : (1 : ℝ≥0∞) ≤ _).trans hq.le
  have hq_real_pos : 0 < q.toReal := by
    have h1 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hlt : (n : ℝ) / 2 < q.toReal := by
      rw [← ENNReal.toReal_ofReal h1.le]
      exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq
    linarith only [h1, hlt]
  have hfr_ne : (frontier Ω).Nonempty := (frontier_nonempty_and_infDist_of_uniformlyConvex hΩ).1
  set lam' : ℝ := lam / 2
  set Lam' : ℝ := Lam + lam / 2
  have hlam' : 0 < lam' := half_pos hlam
  have hlamLam' : lam' ≤ Lam' := by simp only [lam', Lam']; linarith only [hlam, hlamLam]
  obtain ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, c_d, R_ρ, t₀, C₄, C₆, C_h,
    hWo, hclW, hρ3, hc_ρ, _hC_ρ, hg_min, hg_min_le, hc_d, hR_ρ_ge1, ht₀_pos, hC₄_ge1, hC₆_pos,
    hCh_pos, hmem_ρ, hρ_bd_cl, hfr_ρ, _hgrad_ρ, hhess_ρ, hquad_ρ, hdist_ρ, hexh⟩ :=
    exists_exhaustion_subdomain_geometry hn hΩ hlam' hlamLam'
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hg_max : 0 < g_max := hg_min.trans_le hg_min_le
  have hR_ρ_pos : 0 < R_ρ := by linarith only [hR_ρ_ge1]
  obtain ⟨hσ_pos, hγ_pos, hγ_half, _hγ_le_σ, C_dec, hCdec_pos, hdecay⟩ :=
    smooth_subdomain_gamma_upper hn hlam' hlamLam' hg_max hR_ρ_ge1 hC₄_ge1 hC₆_pos hCh_pos hq hq_top
  set σ : ℝ := 1 - (n : ℝ) / (2 * q.toReal)
  set γ : ℝ := min (1 / 2) σ
  set θ : ℝ := (α : ℝ) / 2
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hθ_pos : 0 < θ := half_pos hα_pos
  have hθ_lt_half : θ < 1 / 2 := by simp only [θ]; linarith only [hα_lt1]
  have hθ_lt1 : θ < 1 := by linarith only [hθ_lt_half]
  set γ₀ : ℝ := min θ γ
  have hγ₀_pos : 0 < γ₀ := lt_min hθ_pos hγ_pos
  have hγ₀_le_θ : γ₀ ≤ θ := min_le_left _ _
  have hγ₀_le_γ : γ₀ ≤ γ := min_le_right _ _
  have hγ₀_half : γ₀ ≤ 1 / 2 := hγ₀_le_γ.trans hγ_half
  set D_Ω : ℝ := max 1 (Metric.diam (closure Ω))
  have hD_ge1 : 1 ≤ D_Ω := le_max_left _ _
  have hD_pos : 0 < D_Ω := by linarith only [hD_ge1]
  set C_α : ℝ := (2 * g_max / c_ρ) ^ θ
  have hCα_pos : 0 < C_α := Real.rpow_pos_of_pos (by positivity) θ
  set C_sup : ℝ := C_dec * R_ρ ^ γ
  have hCsup_pos : 0 < C_sup := by positivity
  set C_b : ℝ := max (C_α * D_Ω ^ (θ - γ₀)) (C_dec * g_max ^ γ * D_Ω ^ (γ - γ₀))
  have hCb_pos : 0 < C_b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set c_D : ℝ := (n : ℝ) * c_ρ * lam' ^ (((n : ℝ) - 1) / (n : ℝ))
  have hcD_pos : 0 < c_D := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  set V_Ω : ℝ := (volume Ω ^ (1 / q.toReal)).toReal
  have hV_Ω_nn : 0 ≤ V_Ω := ENNReal.toReal_nonneg
  have hvol_lt : volume Ω ^ (1 / q.toReal) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ.isBounded.measure_lt_top.ne).ne
  refine ⟨γ₀, C_sup, C_b, hγ₀_pos, hγ₀_half, hCsup_pos, hCb_pos, ?_⟩
  intro u v ψ f Mψ Kψ _hu_c hu_cd hu_conv hdet hMψ hKψ hψ_bd hψ_hol hf_mem hv_c hv_cd
    hv_fr hf_eq
  set F_norm : ℝ := (eLpNorm f q (volume.restrict Ω)).toReal
  have hF_nn : 0 ≤ F_norm := ENNReal.toReal_nonneg
  have hf_ne : eLpNorm f q (volume.restrict Ω) ≠ ⊤ := hf_mem.eLpNorm_lt_top.ne
  -- Uniform continuity of `v` on compact `closure Ω`.
  have hv_uc : UniformContinuousOn v (closure Ω) :=
    hΩ.isCompact_closure.uniformContinuousOn_of_continuous hv_c
  -- Reusable exhaustion + smooth approximation lemma at any `x₀ ∈ Ω`.
  have happrox_at : ∀ (x₀ : EuclideanSpace ℝ (Fin n)), x₀ ∈ Ω →
      ∀ (B : EuclideanSpace ℝ (Fin n) → ℝ) (m_c K_B : ℝ),
        0 ≤ K_B →
        ContinuousOn B (closure Ω) →
        ContDiffOn ℝ 2 B Ω →
        (∀ z ∈ Ω, ∀ {u' : EuclideanSpace ℝ (Fin n) → ℝ},
          (mongeAmpereHessian u' z).PosDef → linearizedMongeAmpereDriftOp u' 0 B z ≤ 0) →
        (∀ z ∈ frontier Ω, |ψ z - m_c| ≤ K_B * B z) →
        |v x₀ - m_c| ≤ K_B * B x₀ + C_dec * (-ρ x₀) ^ γ * F_norm := by
    intro x₀ hx₀ B m_c K_B hKB_nn hB_cont hB_cd hB_super hfr_bd
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hρx₀_neg : ρ x₀ < 0 := (hmem_ρ x₀ (hclW (subset_closure hx₀))).mp hx₀
    have hB_uc : UniformContinuousOn B (closure Ω) :=
      hΩ.isCompact_closure.uniformContinuousOn_of_continuous hB_cont
    obtain ⟨δ_v, hδv_pos, hδv⟩ :=
      Metric.uniformContinuousOn_iff.mp hv_uc (ε / 8) (by positivity)
    obtain ⟨δ_B, hδB_pos, hδB⟩ :=
      Metric.uniformContinuousOn_iff.mp hB_uc (ε / (8 * (K_B + 1))) (by positivity)
    set t : ℝ := min (t₀ / 2) (min (-ρ x₀ / 2) (min (c_d * δ_v / 4) (c_d * δ_B / 4)))
    have ht_pos : 0 < t :=
      lt_min (half_pos ht₀_pos) (lt_min (by linarith only [hρx₀_neg])
        (lt_min (by positivity) (by positivity)))
    have ht_lt_t₀ : t < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀_pos)
    have hρx₀_lt : ρ x₀ < -t := by
      have ht1 : t ≤ -ρ x₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [ht1, hρx₀_neg]
    have ht_dv : 2 * t / c_d < δ_v := by
      have ht2 : t ≤ c_d * δ_v / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [div_lt_iff₀ hc_d]; nlinarith only [ht2, hδv_pos, hc_d]
    have ht_dB : 2 * t / c_d < δ_B := by
      have ht3 : t ≤ c_d * δ_B / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [div_lt_iff₀ hc_d]; nlinarith only [ht3, hδB_pos, hc_d]
    set Ω_t : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | ρ x < -t}
    set ρ_t : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ x + t
    obtain ⟨hΩt_open, hΩt_bdd, hΩt_conv, hΩt_ne, hcl_sub_Ω, hcl_le, hΩt_neg, hfr_props,
      hΩt_geom⟩ := hexh t ⟨ht_pos, ht_lt_t₀⟩
    have hx₀_Ωt : x₀ ∈ Ω_t := ⟨hx₀, hρx₀_lt⟩
    -- Boundary control on `frontier Ω_t`.
    have hv_fr_Ωt : ∀ z ∈ frontier Ω_t, |v z - m_c| ≤ K_B * B z + ε / 4 := fun z hz ↦ by
      have hz_Ω : z ∈ Ω := hcl_sub_Ω (frontier_subset_closure hz)
      have hz_cl : z ∈ closure Ω := subset_closure hz_Ω
      have hρz : ρ z = -t := by linarith only [(hfr_props z hz).1]
      have hinf_le : infDist z (frontier Ω) ≤ t / c_d := by
        have h1 := (hdist_ρ z hz_cl).1
        rw [hρz, neg_neg] at h1
        exact (le_div_iff₀' hc_d).mpr h1
      have hinf_lt : infDist z (frontier Ω) < 2 * t / c_d :=
        hinf_le.trans_lt (by rw [div_lt_div_iff_of_pos_right hc_d]; linarith only [ht_pos])
      obtain ⟨pz, hpz_fr, hdist_pz⟩ := (Metric.infDist_lt_iff hfr_ne).mp hinf_lt
      have hpz_cl : pz ∈ closure Ω := frontier_subset_closure hpz_fr
      have hdv : |v z - v pz| < ε / 8 := by
        simpa [Real.dist_eq] using hδv z hz_cl pz hpz_cl (hdist_pz.trans ht_dv)
      have hdB : |B pz - B z| < ε / (8 * (K_B + 1)) := by
        rw [abs_sub_comm]
        simpa [Real.dist_eq] using hδB z hz_cl pz hpz_cl (hdist_pz.trans ht_dB)
      have hKB_err : K_B * |B pz - B z| ≤ ε / 8 := by
        have h1 : K_B * |B pz - B z| ≤ K_B * (ε / (8 * (K_B + 1))) :=
          mul_le_mul_of_nonneg_left hdB.le hKB_nn
        have h2 : K_B / (K_B + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hKB_nn]
        have h3 : K_B * (ε / (8 * (K_B + 1))) = (K_B / (K_B + 1)) * (ε / 8) := by
          field_simp [(show K_B + 1 ≠ 0 by positivity)]
        calc K_B * |B pz - B z| ≤ (K_B / (K_B + 1)) * (ε / 8) := h3 ▸ h1
          _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ε / 8 := one_mul _
      have hB_diff : K_B * B pz ≤ K_B * B z + ε / 8 := by
        have hle : B pz - B z ≤ |B pz - B z| := le_abs_self _
        have hm := mul_le_mul_of_nonneg_left hle hKB_nn
        linarith only [hm, hKB_err]
      have htri : |v z - m_c| ≤ |v z - v pz| + |ψ pz - m_c| := by
        rw [← hv_fr hpz_fr]
        simpa [sub_add_sub_cancel] using abs_add_le (v z - v pz) (v pz - m_c)
      have hpz_bd := hfr_bd pz hpz_fr
      linarith only [htri, hdv, hpz_bd, hB_diff]
    -- Smooth mollification of `u` and `v` on compact `L ⊇ U ⊇ closure Ω_t`.
    obtain ⟨U, L, u_seq, hUo, hLc, hclU, hUL, hLΩ, hu_seq_cd, hu_seq_pd, -, -, -,
      hu_seq_det, hu_seq_cof⟩ :=
      exists_smooth_mongeAmpere_approx_on_compact hn1 hΩ.isOpen hΩt_bdd.isCompact_closure
        hcl_sub_Ω hu_conv hu_cd hlam fun z hz ↦ (hdet z hz).1
    obtain ⟨v_seq, _L', -, -, hv_seq_cd, hv_seq_lim⟩ :=
      hv_cd.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hΩ.isOpen hLc hLΩ
    have hv_seq_0 : TendstoUniformlyOn v_seq v atTop L := by
      have h0 := hv_seq_lim 0 (by simp)
      rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
      intro δ hδ
      filter_upwards [h0 δ hδ] with k hk z hz
      have h1 := hk z hz
      rw [dist_eq_norm] at h1 ⊢
      have heq : v z - v_seq k z =
          (iteratedFDeriv ℝ 0 v z - iteratedFDeriv ℝ 0 (v_seq k) z) ![] := by
        simp [iteratedFDeriv_zero_apply]
      have hle : ‖v z - v_seq k z‖ ≤
          ‖iteratedFDeriv ℝ 0 v z - iteratedFDeriv ℝ 0 (v_seq k) z‖ := by
        rw [heq]
        simpa using ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 0 v z - iteratedFDeriv ℝ 0 (v_seq k) z) ![]
      exact lt_of_le_of_lt hle h1
    have hv_seq_2 : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (v_seq k))
        (iteratedFDeriv ℝ 2 v) atTop L := hv_seq_lim 2 le_rfl
    have hop_lim := tendstoUniformlyOn_linearizedOp_dec hΩ.isOpen hLc hLΩ hu_cd hv_cd
      hu_seq_cof hv_seq_2
    set δ_f : ℝ := ε / (4 * C_dec * R_ρ ^ γ * (V_Ω + 1))
    have hδf_pos : 0 < δ_f := by positivity
    have hcomb : ∀ᶠ k in atTop,
        (∀ z ∈ L, |mongeAmpereDet u z - mongeAmpereDet (u_seq k) z| < lam / 2) ∧
        (∀ z ∈ L, |v z - v_seq k z| < ε / 4) ∧
        (∀ z ∈ L, |linearizedMongeAmpereDriftOp u 0 v z -
          linearizedMongeAmpereDriftOp (u_seq k) 0 (v_seq k) z| < δ_f) := by
      filter_upwards [
        Metric.tendstoUniformlyOn_iff.mp hu_seq_det (lam / 2) (half_pos hlam),
        Metric.tendstoUniformlyOn_iff.mp hv_seq_0 (ε / 4) (by positivity),
        Metric.tendstoUniformlyOn_iff.mp hop_lim δ_f hδf_pos] with k h1 h2 h3
      exact ⟨fun z hz ↦ by simpa [Real.dist_eq] using h1 z hz,
        fun z hz ↦ by simpa [Real.dist_eq] using h2 z hz,
        fun z hz ↦ by simpa [Real.dist_eq] using h3 z hz⟩
    obtain ⟨k, hdetk, hvk, hopk⟩ := hcomb.exists
    have hcl_L : closure Ω_t ⊆ L := hclU.trans hUL
    set uk : EuclideanSpace ℝ (Fin n) → ℝ := u_seq k
    set vk : EuclideanSpace ℝ (Fin n) → ℝ := v_seq k
    set Fk : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ linearizedMongeAmpereDriftOp uk 0 vk z
    have huk_det_U : ∀ z ∈ U, lam' ≤ mongeAmpereDet uk z ∧ mongeAmpereDet uk z ≤ Lam' :=
      fun z hz ↦ by
        have h1 := abs_lt.mp (hdetk z (hUL hz))
        have h2 := hdet z (hLΩ (hUL hz))
        exact ⟨by simp only [lam']; linarith only [h1.2, h2.1],
          by simp only [Lam']; linarith only [h1.1, h2.2]⟩
    have huk_pd_U : ∀ z ∈ U, (mongeAmpereHessian uk z).PosDef := fun z hz ↦
      hu_seq_pd k z (hUL hz)
    have hFk_cd : ContDiffOn ℝ ∞ Fk U :=
      contDiffOn_linearizedOp_dec hUo (hu_seq_cd k).contDiffOn (hv_seq_cd k).1.contDiffOn
    -- Solve `L_{uk, 0} gk = Fk` on `Ω_t` with `gk = 0` on `frontier Ω_t` using barrier `ρ_t`.
    obtain ⟨MF₀, hMF₀⟩ := hΩt_bdd.isCompact_closure.exists_bound_of_continuousOn
      (hFk_cd.continuousOn.mono hclU)
    set MF : ℝ := max 0 MF₀
    have hMF_bd : ∀ z ∈ Ω_t, |Fk z| ≤ MF := fun z hz ↦ by
      have h1 := hMF₀ z (subset_closure hz)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_right _ _)
    have hU_W : U ⊆ W := (hUL.trans hLΩ).trans (subset_closure.trans hclW)
    have hρt_cd : ContDiffOn ℝ 2 ρ_t U := (hρ2.mono hU_W).add contDiffOn_const
    have hρt_op : ∀ z ∈ Ω_t, c_D ≤ linearizedMongeAmpereDriftOp uk 0 ρ_t z := fun z hz ↦ by
      have hadd : linearizedMongeAmpereDriftOp uk 0 ρ_t z =
          linearizedMongeAmpereDriftOp uk 0 ρ z := by
        have heq : ρ_t = ρ + fun _ ↦ t := rfl
        rw [heq, linearizedMongeAmpereDriftOp_add uk 0
          (hρ2.contDiffAt (hWo.mem_nhds (hU_W (hclU (subset_closure hz))))) contDiffAt_const,
          (linearizedMongeAmpereDriftOp_const uk 0 t univ 1).1 z, add_zero]
      rw [hadd]
      exact linearizedMongeAmpereDriftOp_ge_of_hess_lower hn1 hWo hlam' hc_ρ hρ2
        (hU_W (hclU (subset_closure hz))) (huk_pd_U z (hclU (subset_closure hz)))
        (huk_det_U z (hclU (subset_closure hz))).1 (hhess_ρ z (hU_W (hclU (subset_closure hz))))
    obtain ⟨gk, hgk_cd, hgk_cont, hgk_fr, hgk_pde, hgk_lin⟩ :=
      exists_classical_dirichlet_zero_of_smooth hn1 hΩt_open hΩt_bdd hUo hclU hlam'
        (le_max_left _ _) hcD_pos (hu_seq_cd k).contDiffOn (fun z hz ↦ (huk_pd_U z hz).posSemidef)
        (fun z hz ↦ (huk_det_U z hz).1) hFk_cd hMF_bd hρt_cd hΩt_neg (fun z hz ↦ (hfr_props z hz).1)
        hρt_op
    -- Apply `smooth_subdomain_gamma_upper` to `gk` and `-gk`.
    have hρt_sup : ∀ a ∈ Ω_t, ∃ g_a : EuclideanSpace ℝ (Fin n),
        ∀ z ∈ closure Ω_t, ρ_t a + ⟪g_a, z - a⟫_ℝ ≤ ρ_t z := fun a ha ↦
      ⟨∇ ρ a, fun z hz ↦ by
        have hq := hquad_ρ a (subset_closure (hcl_sub_Ω (subset_closure ha))) z
          (subset_closure (hcl_sub_Ω hz))
        have hnn : 0 ≤ (c_ρ / 2) * ‖z - a‖ ^ 2 := by positivity
        simp only [ρ_t]; linarith only [hq, hnn]⟩
    have hρt_bd : ∀ z ∈ closure Ω_t, ρ_t z ≤ 0 ∧ -ρ_t z ≤ R_ρ := fun z hz ↦
      ⟨hcl_le z hz, by
        have h1 := (hρ_bd_cl z (subset_closure (hcl_sub_Ω hz))).2
        simp only [ρ_t]; linarith only [h1, ht_pos]⟩
    have hsec_adapt : ∀ a ∈ Ω_t,
        let ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ uk x - (uk a + ⟪∇ uk a, x - a⟫_ℝ)
        let h₀ : ℝ := sInf (ut '' frontier Ω_t)
        let S₀ := TauCeti.convexSection Ω_t uk a
          (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ uk a)) h₀
        0 < h₀ ∧ h₀ ≤ C_h * (-ρ_t a) ∧
        ∃ p₀ ∈ frontier Ω_t, ut p₀ = h₀ ∧ (∀ z ∈ frontier Ω_t, h₀ ≤ ut z) ∧
          ∃ ν : EuclideanSpace ℝ (Fin n),
            let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
            (∀ z ∈ closure Ω_t, 0 ≤ -ρ_t z ∧ -ρ_t z ≤ g_max * ℓ z) ∧
            (∀ z ∈ closure S₀, ℓ z ≤ C₄ * C₆ * (-ρ_t a)) ∧
            ℓ a ≤ C₆ * (-ρ_t a) ∧
            (∀ τ ∈ Ioo (0 : ℝ) 1,
              let Sτ := TauCeti.convexSection Ω_t uk a
                (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ uk a)) ((1 - τ) * h₀)
              closure Sτ ⊆ Ω_t ∧ ∃ qτ ∈ frontier Sτ, ℓ qτ ≤ τ * ℓ a) := fun a ha ↦ by
      obtain ⟨hh₀_pos, hh₀_le, p₀, hp₀_fr, hp₀_eq, hp₀_min, h1, -, h2, h3, h4⟩ :=
        hΩt_geom hUo hclU ((hu_seq_cd k).contDiffOn.of_le (by simp)) huk_pd_U
          (fun z hz ↦ huk_det_U z (hclU (subset_closure hz))) a ha
      exact ⟨hh₀_pos, hh₀_le, p₀, hp₀_fr, hp₀_eq, hp₀_min,
        -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀), h1, h2, h3, h4⟩
    have hgk_up := hdecay hΩt_open hΩt_bdd hΩt_conv hΩt_ne hUo hclU
      (hρt_cd.continuousOn.mono hclU) hρt_bd hΩt_neg (fun z hz ↦ (hfr_props z hz).1)
      hρt_sup (hu_seq_cd k).contDiffOn huk_pd_U
      (fun z hz ↦ huk_det_U z (hclU (subset_closure hz))) hsec_adapt hFk_cd hgk_cont
      (hgk_cd.of_le (by simp)) hgk_fr hgk_pde (div_nonneg (le_max_left 0 MF₀) hcD_pos.le)
      hgk_lin x₀ hx₀_Ωt
    have hgk_lo := hdecay hΩt_open hΩt_bdd hΩt_conv hΩt_ne hUo hclU
      (hρt_cd.continuousOn.mono hclU) hρt_bd hΩt_neg (fun z hz ↦ (hfr_props z hz).1)
      hρt_sup (hu_seq_cd k).contDiffOn huk_pd_U
      (fun z hz ↦ huk_det_U z (hclU (subset_closure hz))) hsec_adapt hFk_cd.neg hgk_cont.neg
      (hgk_cd.of_le (by simp)).neg (fun z hz ↦ by simp [hgk_fr z hz])
      (fun z hz ↦ by rw [linearizedMongeAmpereDriftOp_neg, hgk_pde z hz])
      (div_nonneg (le_max_left 0 MF₀) hcD_pos.le)
      (fun z hz ↦ by simpa using hgk_lin z hz) x₀ hx₀_Ωt
    have hgk_lo' :
        -gk x₀ ≤ C_dec * (-ρ_t x₀) ^ γ * (eLpNorm Fk q (volume.restrict Ω_t)).toReal := by
      change -gk x₀ ≤ C_dec * (-ρ_t x₀) ^ γ * (eLpNorm (-Fk) q (volume.restrict Ω_t)).toReal
        at hgk_lo
      rwa [eLpNorm_neg] at hgk_lo
    have hgk_abs : |gk x₀| ≤
        C_dec * (-ρ_t x₀) ^ γ * (eLpNorm Fk q (volume.restrict Ω_t)).toReal :=
      abs_le.mpr ⟨by linarith only [hgk_lo'], hgk_up⟩
    -- Bound `(eLpNorm Fk q (volume.restrict Ω_t)).toReal ≤ F_norm + δ_f * V_Ω`.
    have hFk_norm : (eLpNorm Fk q (volume.restrict Ω_t)).toReal ≤ F_norm + δ_f * V_Ω := by
      let rk : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Fk z - f z
      have hΩt_sub : Ω_t ⊆ Ω := fun _ h ↦ h.1
      have hf_aem : AEStronglyMeasurable f (volume.restrict Ω_t) :=
        ((continuousOn_linearizedOp_dec hΩ.isOpen hu_cd hv_cd).congr
          fun z hz ↦ (hf_eq z hz).symm).mono hΩt_sub |>.aestronglyMeasurable
          hΩt_open.measurableSet
      have hFk_aem : AEStronglyMeasurable Fk (volume.restrict Ω_t) :=
        (hFk_cd.continuousOn.mono (subset_closure.trans hclU)).aestronglyMeasurable
          hΩt_open.measurableSet
      have hrk_aem : AEStronglyMeasurable rk (volume.restrict Ω_t) := hFk_aem.sub hf_aem
      have hrk_bd : ∀ᵐ z ∂volume.restrict Ω_t, ‖rk z‖ ≤ δ_f := by
        filter_upwards [ae_restrict_mem hΩt_open.measurableSet] with z hz
        have h1 := hopk z (hcl_L (subset_closure hz))
        rw [hf_eq z hz.1, abs_sub_comm] at h1
        change |Fk z - f z| < δ_f at h1
        rw [Real.norm_eq_abs]
        exact h1.le
      have hrk_lp : eLpNorm rk q (volume.restrict Ω_t) ≤
          ENNReal.ofReal δ_f * volume Ω ^ (1 / q.toReal) := by
        have h1 := eLpNorm_le_of_ae_bound (p := q) hrk_aem hrk_bd
        rw [Measure.restrict_apply_univ, mul_comm, ← one_div] at h1
        refine h1.trans ?_
        gcongr
      have hFk_eq : Fk = f + rk := by ext z; simp [rk]
      have hFk_lp : eLpNorm Fk q (volume.restrict Ω_t) ≤
          eLpNorm f q (volume.restrict Ω) + ENNReal.ofReal δ_f * volume Ω ^ (1 / q.toReal) := by
        rw [hFk_eq]
        exact (eLpNorm_add_le hq1).trans (add_le_add
          (eLpNorm_mono_measure f (Measure.restrict_mono hΩt_sub le_rfl)) hrk_lp)
      have htop : eLpNorm f q (volume.restrict Ω) +
          ENNReal.ofReal δ_f * volume Ω ^ (1 / q.toReal) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hf_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt⟩
      have h1 := ENNReal.toReal_mono htop hFk_lp
      rwa [ENNReal.toReal_add hf_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hδf_pos.le] at h1
    have hρt_le_ρ : (-ρ_t x₀) ^ γ ≤ (-ρ x₀) ^ γ :=
      Real.rpow_le_rpow (neg_nonneg.mpr (hcl_le x₀ (subset_closure hx₀_Ωt)))
        (by simp only [ρ_t]; linarith only [ht_pos]) hγ_pos.le
    have hρ_le_R : (-ρ x₀) ^ γ ≤ R_ρ ^ γ :=
      Real.rpow_le_rpow (by linarith only [hρx₀_neg])
        (hρ_bd_cl x₀ (subset_closure hx₀)).2 hγ_pos.le
    have hgk_err : C_dec * (-ρ x₀) ^ γ * (δ_f * V_Ω) ≤ ε / 4 := by
      have h1 : C_dec * (-ρ x₀) ^ γ * (δ_f * V_Ω) ≤ C_dec * R_ρ ^ γ * (δ_f * V_Ω) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le_R hCdec_pos.le) (by positivity)
      have h2 : V_Ω / (V_Ω + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hV_Ω_nn]
      have h3 : C_dec * R_ρ ^ γ * (δ_f * V_Ω) = (V_Ω / (V_Ω + 1)) * (ε / 4) := by
        simp only [δ_f]
        field_simp [hCdec_pos.ne', (Real.rpow_pos_of_pos hR_ρ_pos γ).ne',
          (show V_Ω + 1 ≠ 0 by positivity)]
      calc C_dec * (-ρ x₀) ^ γ * (δ_f * V_Ω)
          ≤ (V_Ω / (V_Ω + 1)) * (ε / 4) := h3 ▸ h1
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε / 4 := one_mul _
    have hgk_final : |gk x₀| ≤ C_dec * (-ρ x₀) ^ γ * F_norm + ε / 4 := by
      have h1 : C_dec * (-ρ_t x₀) ^ γ * (eLpNorm Fk q (volume.restrict Ω_t)).toReal ≤
          C_dec * (-ρ x₀) ^ γ * (F_norm + δ_f * V_Ω) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hρt_le_ρ hCdec_pos.le) hFk_norm
          ENNReal.toReal_nonneg
          (mul_nonneg hCdec_pos.le (Real.rpow_nonneg (by linarith only [hρx₀_neg]) γ))
      linarith only [hgk_abs, h1, hgk_err,
        (show C_dec * (-ρ x₀) ^ γ * (F_norm + δ_f * V_Ω) =
          C_dec * (-ρ x₀) ^ γ * F_norm + C_dec * (-ρ x₀) ^ γ * (δ_f * V_Ω) by ring)]
    -- Harmonic part `hk = vk - gk` satisfies `L_{uk, 0} hk = 0`,
    -- bounded by `m_c ± (K_B * B + ε / 2)`.
    let hk : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ vk z - gk z
    have hhk_cont : ContinuousOn hk (closure Ω_t) :=
      ((hv_seq_cd k).1.continuous.continuousOn).sub hgk_cont
    have hhk_cd : ContDiffOn ℝ 2 hk Ω_t :=
      ((hv_seq_cd k).1.contDiffOn.of_le (by simp)).sub (hgk_cd.of_le (by simp))
    have hhk_op : ∀ z ∈ Ω_t, linearizedMongeAmpereDriftOp uk 0 hk z = 0 := fun z hz ↦ by
      have h1_cd : ContDiffAt ℝ 2 vk z := ((hv_seq_cd k).1.of_le (by simp)).contDiffAt
      have h2_cd : ContDiffAt ℝ 2 gk z := (hgk_cd.of_le (by simp)).contDiffAt (hΩt_open.mem_nhds hz)
      change linearizedMongeAmpereDriftOp uk 0 (vk - gk) z = 0
      rw [linearizedMongeAmpereDriftOp_sub uk 0 h1_cd h2_cd, hgk_pde z hz, sub_self]
    have hhk_fr : ∀ z ∈ frontier Ω_t, |hk z - m_c| ≤ K_B * B z + ε / 2 := fun z hz ↦ by
      have h1 : hk z = vk z := by simp [hk, hgk_fr z hz]
      rw [h1]
      have h2 := hvk z (hcl_L (frontier_subset_closure hz))
      have h3 := hv_fr_Ωt z hz
      have htri : |vk z - m_c| ≤ |v z - m_c| + |v z - vk z| := by
        have h := abs_add_le (v z - m_c) (vk z - v z)
        rw [abs_sub_comm (vk z) (v z),
          show (v z - m_c) + (vk z - v z) = vk z - m_c by ring] at h
        exact h
      linarith only [htri, h2, h3]
    let hi : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ m_c + K_B * B z + ε / 2
    let lo : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ m_c - (K_B * B z + ε / 2)
    have hΩt_sub : Ω_t ⊆ Ω := fun _ h ↦ h.1
    have hΩt_sub_cl : closure Ω_t ⊆ closure Ω := hcl_sub_Ω.trans subset_closure
    have hhi_cont : ContinuousOn hi (closure Ω_t) :=
      (continuousOn_const.add (continuousOn_const.mul (hB_cont.mono hΩt_sub_cl))).add
        continuousOn_const
    have hlo_cont : ContinuousOn lo (closure Ω_t) :=
      continuousOn_const.sub ((continuousOn_const.mul (hB_cont.mono hΩt_sub_cl)).add
        continuousOn_const)
    have hhi_cd : ContDiffOn ℝ 2 hi Ω_t :=
      (contDiffOn_const.add (contDiffOn_const.mul (hB_cd.mono hΩt_sub))).add
        contDiffOn_const
    have hlo_cd : ContDiffOn ℝ 2 lo Ω_t :=
      contDiffOn_const.sub ((contDiffOn_const.mul (hB_cd.mono hΩt_sub)).add
        contDiffOn_const)
    have hhi_op : ∀ z ∈ Ω_t, linearizedMongeAmpereDriftOp uk 0 hi z ≤ 0 := fun z hz ↦ by
      have hBat : ContDiffAt ℝ 2 B z := hB_cd.contDiffAt (hΩ.isOpen.mem_nhds hz.1)
      have heq : hi = (fun _ ↦ m_c + ε / 2) + (fun w ↦ K_B • B w) := by
        ext w; simp [hi, smul_eq_mul]; ring
      have hsm : (fun w ↦ K_B • B w) = K_B • B := rfl
      rw [heq, linearizedMongeAmpereDriftOp_add uk 0 contDiffAt_const (hBat.const_smul K_B),
        (linearizedMongeAmpereDriftOp_const uk 0 (m_c + ε / 2) univ 1).1 z, zero_add, hsm,
        linearizedMongeAmpereDriftOp_smul uk 0 K_B B z]
      exact mul_nonpos_of_nonneg_of_nonpos hKB_nn
        (hB_super z hz.1 (huk_pd_U z (hclU (subset_closure hz))))
    have hlo_op : ∀ z ∈ Ω_t, 0 ≤ linearizedMongeAmpereDriftOp uk 0 lo z := fun z hz ↦ by
      have hBat : ContDiffAt ℝ 2 B z := hB_cd.contDiffAt (hΩ.isOpen.mem_nhds hz.1)
      have heq : lo = (fun _ ↦ m_c - ε / 2) - (fun w ↦ K_B • B w) := by
        ext w; simp [lo, smul_eq_mul]; ring
      have hsm : (fun w ↦ K_B • B w) = K_B • B := rfl
      rw [heq, linearizedMongeAmpereDriftOp_sub uk 0 contDiffAt_const (hBat.const_smul K_B),
        (linearizedMongeAmpereDriftOp_const uk 0 (m_c - ε / 2) univ 1).1 z, zero_sub, hsm,
        linearizedMongeAmpereDriftOp_smul uk 0 K_B B z]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hKB_nn
        (hB_super z hz.1 (huk_pd_U z (hclU (subset_closure hz)))))
    have hhk_up := le_of_linearizedMongeAmpereDriftOp_ge hn1 hΩt_open hΩt_bdd
      (fun z hz ↦ huk_pd_U z (hclU (subset_closure hz))) hhk_cont hhk_cd hhi_cont hhi_cd
      (fun z hz ↦ by have h1 := (abs_le.mp (hhk_fr z hz)).2; simp only [hi]; linarith only [h1])
      (fun z hz ↦ by rw [hhk_op z hz]; exact hhi_op z hz) x₀ (subset_closure hx₀_Ωt)
    have hhk_lo := le_of_linearizedMongeAmpereDriftOp_ge hn1 hΩt_open hΩt_bdd
      (fun z hz ↦ huk_pd_U z (hclU (subset_closure hz))) hlo_cont hlo_cd hhk_cont hhk_cd
      (fun z hz ↦ by have h1 := (abs_le.mp (hhk_fr z hz)).1; simp only [lo]; linarith only [h1])
      (fun z hz ↦ by rw [hhk_op z hz]; exact hlo_op z hz) x₀ (subset_closure hx₀_Ωt)
    have hhk_abs : |hk x₀ - m_c| ≤ K_B * B x₀ + ε / 2 :=
      abs_le.mpr ⟨by simp only [lo] at hhk_lo; linarith only [hhk_lo],
        by simp only [hi] at hhk_up; linarith only [hhk_up]⟩
    have hvk_err : |v x₀ - vk x₀| < ε / 4 := hvk x₀ (hcl_L (subset_closure hx₀_Ωt))
    have htri : |v x₀ - m_c| ≤ |v x₀ - vk x₀| + |hk x₀ - m_c| + |gk x₀| := by
      have heq : v x₀ - m_c = (v x₀ - vk x₀) + (hk x₀ - m_c) + gk x₀ := by simp only [hk]; ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith only [htri, hvk_err, hhk_abs, hgk_final]
  -- Conclusion 1: Global `L∞` bound `|v x| ≤ Mψ + C_sup * F_norm`.
  have hsup_Ω : ∀ x ∈ Ω, |v x| ≤ Mψ + C_sup * F_norm := fun x hx ↦ by
    have h1 := happrox_at x hx (fun _ ↦ 1) 0 Mψ hMψ continuousOn_const contDiffOn_const
      (fun z _ {u'} _ ↦ by rw [(linearizedMongeAmpereDriftOp_const u' 0 1 univ 1).1 z])
      (fun z hz ↦ by simpa using hψ_bd z hz)
    simp only [sub_zero, mul_one] at h1
    have hρ_le : (-ρ x) ^ γ ≤ R_ρ ^ γ :=
      Real.rpow_le_rpow (neg_nonneg.mpr (hρ_bd_cl x (subset_closure hx)).1)
        (hρ_bd_cl x (subset_closure hx)).2 hγ_pos.le
    calc |v x| ≤ Mψ + C_dec * (-ρ x) ^ γ * F_norm := h1
      _ ≤ Mψ + C_dec * R_ρ ^ γ * F_norm :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le hCdec_pos.le) hF_nn)
  have hsup_cl : ∀ x ∈ closure Ω, |v x| ≤ Mψ + C_sup * F_norm := fun x hx ↦ by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    have hcont : ContinuousWithinAt (fun z ↦ |v z|) (closure Ω) x := (hv_c x hx).abs
    have hlim' := hcont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun k ↦ subset_closure (hseq k)))
    exact le_of_tendsto hlim' (Eventually.of_forall fun k ↦ hsup_Ω (seq k) (hseq k))
  -- Conclusion 2: Boundary Hölder bound `|v x - ψ p₀| ≤ C_b * (Kψ + F_norm) * ‖x - p₀‖ ^ γ₀`.
  have hbdry_Ω : ∀ x ∈ Ω, ∀ p₀ ∈ frontier Ω,
      |v x - ψ p₀| ≤ C_b * (Kψ + F_norm) * ‖x - p₀‖ ^ γ₀ := fun x hx p₀ hp₀ ↦ by
    have hp₀_ρ := hfr_ρ p₀ hp₀
    have hgp₀_pos : 0 < ‖∇ ρ p₀‖ := lt_of_lt_of_le hg_min hp₀_ρ.2.1
    set ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
    have hν_unit : ‖ν‖ = 1 := by
      simp only [ν, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgp₀_pos.le)]
      exact inv_mul_cancel₀ hgp₀_pos.ne'
    have hquad_ν : ∀ z ∈ closure Ω, (c_ρ / (2 * g_max)) * ‖z - p₀‖ ^ 2 ≤ ⟪ν, z - p₀⟫_ℝ :=
      fun z hz ↦ by
        have hq := hquad_ρ p₀ (frontier_subset_closure hp₀) z hz
        rw [hp₀_ρ.1, zero_add] at hq
        have hρz_le0 : ρ z ≤ 0 := (hρ_bd_cl z hz).1
        have hinner : -⟪∇ ρ p₀, z - p₀⟫_ℝ = ‖∇ ρ p₀‖ * ⟪ν, z - p₀⟫_ℝ := by
          simp only [ν, inner_neg_left, real_inner_smul_left]
          field_simp [hgp₀_pos.ne']
        have h1 : (c_ρ / 2) * ‖z - p₀‖ ^ 2 ≤ ‖∇ ρ p₀‖ * ⟪ν, z - p₀⟫_ℝ := by
          linarith only [hq, hρz_le0, hinner]
        have hν_nn : 0 ≤ ⟪ν, z - p₀⟫_ℝ :=
          nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (c_ρ / 2) * ‖z - p₀‖ ^ 2).trans h1)
            hgp₀_pos
        have h2 : (c_ρ / 2) * ‖z - p₀‖ ^ 2 ≤ g_max * ⟪ν, z - p₀⟫_ℝ :=
          h1.trans (mul_le_mul_of_nonneg_right hp₀_ρ.2.2 hν_nn)
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hg_max.le)
        have heq1 : g_max⁻¹ * ((c_ρ / 2) * ‖z - p₀‖ ^ 2) = (c_ρ / (2 * g_max)) * ‖z - p₀‖ ^ 2 := by
          field_simp [hg_max.ne']
        have heq2 : g_max⁻¹ * (g_max * ⟪ν, z - p₀⟫_ℝ) = ⟪ν, z - p₀⟫_ℝ := by
          field_simp [hg_max.ne']
        linarith only [h3, heq1, heq2]
    have hν_nn : ∀ z ∈ closure Ω, 0 ≤ ⟪ν, z - p₀⟫_ℝ := fun z hz ↦
      (by positivity : 0 ≤ (c_ρ / (2 * g_max)) * ‖z - p₀‖ ^ 2).trans (hquad_ν z hz)
    have hstep_δ : ∀ δ > 0, |v x - ψ p₀| ≤
        Kψ * C_α * (⟪ν, x - p₀⟫_ℝ + δ) ^ θ + C_dec * (-ρ x) ^ γ * F_norm := fun δ hδ ↦ by
      let U_δ : Set (EuclideanSpace ℝ (Fin n)) := {z | 0 < ⟪ν, z - p₀⟫_ℝ + δ}
      have hUδ_open : IsOpen U_δ := by
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪ν, z - p₀⟫_ℝ + δ) := by
          fun_prop
        exact isOpen_Ioi.preimage hcont
      have hcl_Uδ : closure Ω ⊆ U_δ := fun z hz ↦ by
        change 0 < ⟪ν, z - p₀⟫_ℝ + δ
        linarith only [hν_nn z hz, hδ]
      let B_δ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (⟪ν, z - p₀⟫_ℝ + δ) ^ θ
      obtain ⟨hBδ_cd, hBδ_super⟩ :=
        linearizedMongeAmpereDriftOp_concave_power_nonpos hUδ_open ν p₀ hθ_pos hθ_lt1
          (fun _ hz ↦ hz)
      have hfr_bd : ∀ z ∈ frontier Ω, |ψ z - ψ p₀| ≤ (Kψ * C_α) * B_δ z := fun z hz ↦ by
        have hhol : |ψ z - ψ p₀| ≤ Kψ * ‖z - p₀‖ ^ (α : ℝ) := by
          have h1 := hψ_hol z hz p₀ hp₀
          rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal Kψ hKψ,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
            ← ENNReal.ofReal_mul hKψ] at h1
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
        have hnorm_sq : ‖z - p₀‖ ^ 2 ≤ (2 * g_max / c_ρ) * (⟪ν, z - p₀⟫_ℝ + δ) := by
          have hq := hquad_ν z (frontier_subset_closure hz)
          have h1 : (c_ρ / (2 * g_max)) * ‖z - p₀‖ ^ 2 ≤ ⟪ν, z - p₀⟫_ℝ + δ := by
            linarith only [hq, hδ]
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * g_max / c_ρ)
          have hl : (2 * g_max / c_ρ) * ((c_ρ / (2 * g_max)) * ‖z - p₀‖ ^ 2) = ‖z - p₀‖ ^ 2 := by
            field_simp [hc_ρ.ne', hg_max.ne']
          linarith only [hm, hl]
        have hpow_α : ‖z - p₀‖ ^ (α : ℝ) ≤ C_α * B_δ z := by
          have h2 : (‖z - p₀‖ ^ (2 : ℝ)) ^ θ = ‖z - p₀‖ ^ (α : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * θ = (α : ℝ) by simp only [θ]; ring]
          have hsq : ‖z - p₀‖ ^ (2 : ℝ) = ‖z - p₀‖ ^ 2 := Real.rpow_two _
          have hnn : 0 ≤ ⟪ν, z - p₀⟫_ℝ + δ := by
            linarith only [hν_nn z (frontier_subset_closure hz), hδ]
          calc ‖z - p₀‖ ^ (α : ℝ) = (‖z - p₀‖ ^ 2) ^ θ := by rw [← hsq, h2]
            _ ≤ ((2 * g_max / c_ρ) * (⟪ν, z - p₀⟫_ℝ + δ)) ^ θ :=
                Real.rpow_le_rpow (sq_nonneg _) hnorm_sq hθ_pos.le
            _ = C_α * B_δ z := Real.mul_rpow (by positivity) hnn
        calc |ψ z - ψ p₀| ≤ Kψ * ‖z - p₀‖ ^ (α : ℝ) := hhol
          _ ≤ Kψ * (C_α * B_δ z) := mul_le_mul_of_nonneg_left hpow_α hKψ
          _ = (Kψ * C_α) * B_δ z := by ring
      exact happrox_at x hx B_δ (ψ p₀) (Kψ * C_α) (by positivity)
        (hBδ_cd.continuousOn.mono hcl_Uδ) (hBδ_cd.mono (subset_closure.trans hcl_Uδ))
        (fun z hz {u'} hpd ↦ hBδ_super (hcl_Uδ (subset_closure hz)) hpd) hfr_bd
    -- Pass `δ → 0⁺`.
    have hlim0 : |v x - ψ p₀| ≤
        Kψ * C_α * ⟪ν, x - p₀⟫_ℝ ^ θ + C_dec * (-ρ x) ^ γ * F_norm := by
      have htend : Tendsto (fun δ : ℝ ↦
          Kψ * C_α * (⟪ν, x - p₀⟫_ℝ + δ) ^ θ + C_dec * (-ρ x) ^ γ * F_norm)
          (𝓝[>] (0 : ℝ))
          (𝓝 (Kψ * C_α * ⟪ν, x - p₀⟫_ℝ ^ θ + C_dec * (-ρ x) ^ γ * F_norm)) := by
        have h1 : Tendsto (fun δ : ℝ ↦ ⟪ν, x - p₀⟫_ℝ + δ) (𝓝[>] (0 : ℝ))
            (𝓝 (⟪ν, x - p₀⟫_ℝ + 0)) :=
          (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
        rw [add_zero] at h1
        have h2 := (Real.continuous_rpow_const hθ_pos.le).continuousAt.tendsto.comp h1
        exact (h2.const_mul (Kψ * C_α)).add tendsto_const_nhds
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hstep_δ δ hδ)
    -- Bound `⟪ν, x - p₀⟫ ≤ ‖x - p₀‖`, `-ρ x ≤ g_max * ‖x - p₀‖`, and `‖x - p₀‖ ≤ D_Ω`.
    have hinner_le : ⟪ν, x - p₀⟫_ℝ ≤ ‖x - p₀‖ := by
      calc ⟪ν, x - p₀⟫_ℝ ≤ |⟪ν, x - p₀⟫_ℝ| := le_abs_self _
        _ ≤ ‖ν‖ * ‖x - p₀‖ := abs_real_inner_le_norm ν (x - p₀)
        _ = ‖x - p₀‖ := by rw [hν_unit, one_mul]
    have hρ_le_norm : -ρ x ≤ g_max * ‖x - p₀‖ := by
      have h1 := (hdist_ρ x (subset_closure hx)).2
      have h2 : infDist x (frontier Ω) ≤ ‖x - p₀‖ := by
        rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hp₀
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hg_max.le)
    have hdiam : ‖x - p₀‖ ≤ D_Ω := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hΩ.isBounded.closure (subset_closure hx)
        (frontier_subset_closure hp₀)).trans (le_max_right _ _)
    have hpow_θ : ‖x - p₀‖ ^ θ ≤ D_Ω ^ (θ - γ₀) * ‖x - p₀‖ ^ γ₀ := by
      rcases eq_or_lt_of_le (norm_nonneg (x - p₀)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hθ_pos.ne', Real.zero_rpow hγ₀_pos.ne', mul_zero]
      · rw [show ‖x - p₀‖ ^ θ = ‖x - p₀‖ ^ (θ - γ₀) * ‖x - p₀‖ ^ γ₀ by
          rw [← Real.rpow_add hpos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le hdiam (sub_nonneg.mpr hγ₀_le_θ)) (by positivity)
    have hpow_γ : ‖x - p₀‖ ^ γ ≤ D_Ω ^ (γ - γ₀) * ‖x - p₀‖ ^ γ₀ := by
      rcases eq_or_lt_of_le (norm_nonneg (x - p₀)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hγ_pos.ne', Real.zero_rpow hγ₀_pos.ne', mul_zero]
      · rw [show ‖x - p₀‖ ^ γ = ‖x - p₀‖ ^ (γ - γ₀) * ‖x - p₀‖ ^ γ₀ by
          rw [← Real.rpow_add hpos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le hdiam (sub_nonneg.mpr hγ₀_le_γ)) (by positivity)
    have ht1 : Kψ * C_α * ⟪ν, x - p₀⟫_ℝ ^ θ ≤ C_b * Kψ * ‖x - p₀‖ ^ γ₀ := by
      have h1 : ⟪ν, x - p₀⟫_ℝ ^ θ ≤ ‖x - p₀‖ ^ θ :=
        Real.rpow_le_rpow (hν_nn x (subset_closure hx)) hinner_le hθ_pos.le
      have h2 := h1.trans hpow_θ
      have hcb : C_α * D_Ω ^ (θ - γ₀) ≤ C_b := le_max_left _ _
      calc Kψ * C_α * ⟪ν, x - p₀⟫_ℝ ^ θ
          ≤ Kψ * C_α * (D_Ω ^ (θ - γ₀) * ‖x - p₀‖ ^ γ₀) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (C_α * D_Ω ^ (θ - γ₀)) * Kψ * ‖x - p₀‖ ^ γ₀ := by ring
        _ ≤ C_b * Kψ * ‖x - p₀‖ ^ γ₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcb hKψ) (by positivity)
    have ht2 : C_dec * (-ρ x) ^ γ * F_norm ≤ C_b * F_norm * ‖x - p₀‖ ^ γ₀ := by
      have h1 : (-ρ x) ^ γ ≤ g_max ^ γ * ‖x - p₀‖ ^ γ := by
        calc (-ρ x) ^ γ ≤ (g_max * ‖x - p₀‖) ^ γ :=
              Real.rpow_le_rpow (neg_nonneg.mpr (hρ_bd_cl x (subset_closure hx)).1)
                hρ_le_norm hγ_pos.le
          _ = g_max ^ γ * ‖x - p₀‖ ^ γ := Real.mul_rpow hg_max.le (norm_nonneg _)
      have hcb : C_dec * g_max ^ γ * D_Ω ^ (γ - γ₀) ≤ C_b := le_max_right _ _
      calc C_dec * (-ρ x) ^ γ * F_norm
          ≤ C_dec * (g_max ^ γ * (D_Ω ^ (γ - γ₀) * ‖x - p₀‖ ^ γ₀)) * F_norm :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left hpow_γ (by positivity))) hCdec_pos.le) hF_nn
        _ = (C_dec * g_max ^ γ * D_Ω ^ (γ - γ₀)) * F_norm * ‖x - p₀‖ ^ γ₀ := by ring
        _ ≤ C_b * F_norm * ‖x - p₀‖ ^ γ₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcb hF_nn) (by positivity)
    linarith only [hlim0, ht1, ht2,
      (show C_b * (Kψ + F_norm) * ‖x - p₀‖ ^ γ₀ =
        C_b * Kψ * ‖x - p₀‖ ^ γ₀ + C_b * F_norm * ‖x - p₀‖ ^ γ₀ by ring)]
  have hbdry_cl : ∀ x ∈ closure Ω, ∀ p₀ ∈ frontier Ω,
      |v x - ψ p₀| ≤ C_b * (Kψ + F_norm) * ‖x - p₀‖ ^ γ₀ := fun x hx p₀ hp₀ ↦ by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    have hcont_l : ContinuousWithinAt (fun z ↦ |v z - ψ p₀|) (closure Ω) x :=
      ((hv_c x hx).sub continuousWithinAt_const).abs
    have hcont_r : ContinuousWithinAt (fun z ↦ C_b * (Kψ + F_norm) * ‖z - p₀‖ ^ γ₀)
        (closure Ω) x :=
      continuousWithinAt_const.mul
        ((Real.continuous_rpow_const hγ₀_pos.le).continuousAt.comp_continuousWithinAt
          ((continuous_id.sub continuous_const).norm.continuousWithinAt))
    have hsub := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun k ↦ subset_closure (hseq k))
    exact le_of_tendsto_of_tendsto (hcont_l.tendsto.comp hsub) (hcont_r.tendsto.comp hsub)
      (Eventually.of_forall fun k ↦ hbdry_Ω (seq k) (hseq k) p₀ hp₀)
  exact ⟨hsup_cl, hbdry_cl⟩

end GlobalBounds

end TauCeti.PDE
