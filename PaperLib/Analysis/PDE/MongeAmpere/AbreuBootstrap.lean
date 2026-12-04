module

public import PaperLib.Analysis.PDE.MongeAmpere.AbreuSobolev
public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.PDE.MongeAmpere.LinearizedHolderW2s
import PaperLib.Analysis.PDE.MongeAmpere.PowerAbreuBounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Fourth-Order Power-Abreu A Priori Bootstrap and Global `W^{4,q}` Regularity Upgrade

Canonical Layer-3 global a priori bootstrap and `∀ q ∈ (n, ∞)` `W^{4,q}` regularity upgrade for
fourth-order power-Abreu second boundary value problems (`0 ≤ θ < 1 / n`) on bounded uniformly
convex `C⁵` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`):

* `TauCeti.PDE.powerAbreu_apriori_bootstrap_c2beta_and_w4s` (`@[megatheorem_corollary]`):
  Unifies general dimension `n ≥ 1` (`A = 0`, `L^∞` forcing) and 2D gradient-dependent forcing
  (`n = 2`, `A ≥ 0`, `-M_f - A Δu ≤ L_u w ≤ M_plus`, via Savin's (under standard Lean axioms)
  `W^{2,1+ε}` estimate).
  From a uniform `L^∞` bound `|u| ≤ M_u`, derives universal bounds on `w`, `det D²u`,
  `C^{0,β}(closure Ω)` regularity of `w`, `C^{2,β}(Ω)` bounds on `u`, `W^{2,s}(Ω)` bounds on `w`,
  and `C³(Ω) ∩ W^{4,s}(Ω)` bounds on `u`.
* `TauCeti.PDE.powerAbreu_sbvp_upgrade_w4q` (`@[megatheorem_corollary]`):
  Upgrades a single power-Abreu solution `(u, w, wW₀)` at one exponent `s₀ ∈ (n, ∞)` to
  `wW ∈ W^{2,q}(Ω)` and `uW ∈ W^{4,q}(Ω)` for every `q ∈ (n, ∞)` with `f ∈ L^q(Ω)`.

## Main declarations

* `TauCeti.PDE.powerAbreu_apriori_bootstrap_c2beta_and_w4s`
* `TauCeti.PDE.powerAbreu_sbvp_upgrade_w4q`
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass mongeAmpereCofactor mongeAmpereDet
  mongeAmpere_global_w4p_regularity savinTrudingerWang_mongeAmpere_global_c2alpha
  savinTrudingerWang_mongeAmpere_uniformlyElliptic savin_mongeAmpere_global_laplacian_memLp)
namespace TauCeti.PDE

open Bornology Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

private lemma holderOnWith_frontier_of_contDiffOn_three {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : Convex ℝ Ω) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ : ℝ} (hMψ : 0 ≤ Mψ)
    (hψ_c : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    {αψ : ℝ≥0} (hαψ1 : αψ < 1) :
    HolderOnWith (Mψ * Metric.diam Ω ^ (1 - (αψ : ℝ))).toNNReal αψ ψ (frontier Ω) := by
  set D : ℝ := Metric.diam Ω
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hKψ_nn : 0 ≤ Mψ * D ^ (1 - (αψ : ℝ)) := by positivity
  have hlip : LipschitzOnWith Mψ.toNNReal ψ Ω := hΩc.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z hz ↦ (hψ_cd.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by norm_num))
    (fun z hz ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal Mψ hMψ, ← norm_iteratedFDeriv_one]
      exact hψ_bdd 1 (by omega) z hz)
  have hlip_cl : LipschitzOnWith Mψ.toNNReal ψ (closure Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      have : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
      have : (nhdsWithin y Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
      have h1 : ∀ w ∈ Ω, dist (ψ w) (ψ y) ≤ Mψ * dist w y := fun w hw ↦
        le_of_tendsto_of_tendsto
          (tendsto_const_nhds.dist ((hψ_c y hy).mono_left (nhdsWithin_mono y subset_closure)))
          ((tendsto_const_nhds.dist (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul Mψ)
          (eventually_nhdsWithin_of_forall fun z hz ↦ by
            simpa [Real.coe_toNNReal Mψ hMψ] using hlip.dist_le_mul w hw z hz)
      rw [Real.coe_toNNReal Mψ hMψ]
      exact le_of_tendsto_of_tendsto
        (((hψ_c x hx).mono_left (nhdsWithin_mono x subset_closure)).dist tendsto_const_nhds)
        (((tendsto_id.mono_left nhdsWithin_le_nhds).dist tendsto_const_nhds).const_mul Mψ)
        (eventually_nhdsWithin_of_forall h1)
  have hhol_cl := hlip_cl.holderOnWith.of_le (D := D.toNNReal) (fun x hx y hy ↦ by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    have hdiam : Metric.diam (closure Ω) = D := by
      simp only [D, Metric.diam, Metric.ediam_closure]
    have hle : dist x y ≤ D := hdiam ▸ Metric.dist_le_diam_of_mem hΩb.closure hx hy
    exact ENNReal.ofReal_le_ofReal (hle.trans (Real.le_coe_toNNReal D))) hαψ1.le
  refine (hhol_cl.mono frontier_subset_closure).mono_const ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal Mψ hMψ,
    Real.coe_toNNReal D hD, Real.coe_toNNReal _ hKψ_nn]
  simp

private lemma holderOnWith_det_of_w_rpow {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u w : EuclideanSpace ℝ (Fin n) → ℝ} {c_w M_w r K_w : ℝ} {β : ℝ≥0}
    (hcw : 0 < c_w) (hKw : 0 ≤ K_w)
    (hw_bnd : ∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ M_w)
    (hw_hol : HolderOnWith K_w.toNNReal β w (closure Ω))
    (hdet_eq : ∀ x ∈ Ω, mongeAmpereDet u x = (w x) ^ r) :
    HolderOnWith ((|r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1))) * K_w).toNNReal β
      (mongeAmpereDet u) Ω := by
  set L : ℝ := |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1))
  have hL : 0 ≤ L := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have h1 := holderOnWith_rpow_of_bounds hcw r hw_bnd hw_hol
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [hdet_eq x hx, hdet_eq y hy]
  have hd := h1.dist_le (subset_closure hx) (subset_closure hy)
  rw [NNReal.coe_mul, Real.coe_toNNReal L hL, Real.coe_toNNReal K_w hKw] at hd
  rwa [Real.coe_toNNReal _ (mul_nonneg hL hKw)]

private lemma uniformlyEllipticOn_extendMatrixClosure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam Lam : ℝ} (ha_eq : ∀ x ∈ Ω, extendMatrixClosure Ω a x = a x)
    (ha_ell : UniformlyEllipticOn Ω a lam Lam) :
    UniformlyEllipticOn Ω (extendMatrixClosure Ω a) lam Lam :=
  uniformlyEllipticOn_iff.mpr ⟨(uniformlyEllipticOn_iff.mp ha_ell).1,
    (uniformlyEllipticOn_iff.mp ha_ell).2.1, fun {x} hx ↦
    ⟨fun ξ ↦ by rw [ha_eq x hx]; exact ha_ell.lower_bound hx ξ,
     fun η ξ ↦ by rw [ha_eq x hx]; exact ha_ell.upper_bound hx η ξ⟩⟩

private lemma exists_forcing_lq_bound_of_abreu_case {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {Mφ M_f M_plus A lam Lam : ℝ} (hMφ : 0 ≤ Mφ) (hMf : 0 ≤ M_f)
    (hA : 0 ≤ A) (hlam_pos : 0 < lam) (hlamLam : lam ≤ Lam) (hA_case : A = 0 ∨ n = 2) :
    ∃ (q : ℝ≥0∞) (C_fq : ℝ),
      1 ≤ q ∧ ENNReal.ofReal ((n : ℝ) / 2) < q ∧ q ≤ (n : ℝ≥0∞) ∧ q ≠ ⊤ ∧ 0 ≤ C_fq ∧
      ∀ {u φ f : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        AEStronglyMeasurable f (volume.restrict Ω) →
        (∀ᵐ x ∂volume.restrict Ω, -M_f - A * Δ u x ≤ f x ∧ f x ≤ M_plus) →
        (eLpNorm f q (volume.restrict Ω)).toReal ≤ C_fq := by
  have hn : 0 < n := hΩ.dim_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : Fact (1 ≤ (n : ℝ≥0∞)) := ⟨by exact_mod_cast hn⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  rcases hA_case with rfl | rfl
  · set B_f : ℝ := max M_f M_plus
    have hBf_nn : 0 ≤ B_f := le_trans hMf (le_max_left _ _)
    set Vn : ℝ := ((volume.restrict Ω) univ ^ (1 / (n : ℝ))).toReal
    refine ⟨(n : ℝ≥0∞), B_f * Vn, Fact.out, ?_, le_rfl, ENNReal.natCast_ne_top n,
      by positivity, fun {u φ f} _ _ _ _ _ _ _ _ hf_m hf_ineq ↦ ?_⟩
    · rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff hn_pos).mpr (by linarith)
    · have hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ B_f := hf_ineq.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_le]; simp only [zero_mul, sub_zero] at hx
        exact ⟨by linarith [le_max_left M_f M_plus], hx.2.trans (le_max_right M_f M_plus)⟩
      have h1 := eLpNorm_le_of_ae_bound (p := (n : ℝ≥0∞)) hf_m hpt
      have h1' : eLpNorm f (n : ℝ≥0∞) (volume.restrict Ω) ≤
          ENNReal.ofReal B_f * (volume.restrict Ω) univ ^ (1 / (n : ℝ)) := by
        rw [mul_comm, one_div]; simpa using h1
      have hfin : ENNReal.ofReal B_f * (volume.restrict Ω) univ ^ (1 / (n : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
      exact (ENNReal.toReal_mono hfin h1').trans_eq (by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBf_nn])
  · obtain ⟨q₀, CΔ, hq₀1, hq₀top, hCΔ_pos, hSavin⟩ :=
      savin_mongeAmpere_global_laplacian_memLp hΩ hlam_pos hlamLam hMφ
    set q : ℝ≥0∞ := min q₀ (2 : ℝ≥0∞)
    have hq1 : 1 < q := lt_min hq₀1 (by norm_num)
    have hq_le2 : q ≤ (2 : ℝ≥0∞) := min_le_right _ _
    have hq_le_q₀ : q ≤ q₀ := min_le_left _ _
    have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq_le2
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
    set B_f : ℝ := max M_f M_plus
    have hBf_nn : 0 ≤ B_f := le_trans hMf (le_max_left _ _)
    set Vq : ℝ := ((volume.restrict Ω) univ ^ (1 / q.toReal)).toReal
    set Vqq₀ : ℝ := ((volume.restrict Ω) univ ^ (q.toReal⁻¹ - q₀.toReal⁻¹)).toReal
    refine ⟨q, B_f * Vq + A * CΔ * Vqq₀, hq1.le, ?_, hq_le2, hq_top, by positivity,
      fun {u φ f} hu_c hu_cd hu_conv hu_det hφ_c hφ_cd hφ_bdd hu_fr hf_m hf_ineq ↦ ?_⟩
    · simpa only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_one]
        using hq1
    · obtain ⟨hΔ_mem, hΔ_norm⟩ := hSavin hu_c hu_cd hu_conv hu_det hφ_c hφ_cd hφ_bdd hu_fr
      have hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ ‖B_f + A * |Δ u x|‖ :=
        hf_ineq.mono fun x hx ↦ by
          have habs : |f x| ≤ B_f + A * |Δ u x| := by
            rw [abs_le]
            have hle1 : -M_f - A * |Δ u x| ≤ -M_f - A * Δ u x := by
              nlinarith [le_abs_self (Δ u x)]
            have hle2 : M_plus ≤ B_f + A * |Δ u x| := by
              linarith [le_max_right M_f M_plus, mul_nonneg hA (abs_nonneg (Δ u x))]
            exact ⟨by linarith [le_max_left M_f M_plus], hx.2.trans hle2⟩
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          exact habs
      have hΔ_q : MemLp (Δ u) q (volume.restrict Ω) := hΔ_mem.mono_exponent hq_le_q₀
      have hconst_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ B_f) q (volume.restrict Ω) :=
        memLp_const B_f
      have hΔ_q_le : (eLpNorm (Δ u) q (volume.restrict Ω)).toReal ≤ CΔ * Vqq₀ := by
        have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_le_q₀ hΔ_mem.aestronglyMeasurable
        have hq_le_q₀' : q.toReal ≤ q₀.toReal := ENNReal.toReal_mono hq₀top hq_le_q₀
        have hfin : ENNReal.ofReal CΔ *
            (volume.restrict Ω) univ ^ (q.toReal⁻¹ - q₀.toReal⁻¹) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (inv_anti₀ hq_pos hq_le_q₀'))
              (measure_ne_top _ _))
        have hle : eLpNorm (Δ u) q (volume.restrict Ω) ≤
            ENNReal.ofReal CΔ * (volume.restrict Ω) univ ^ (q.toReal⁻¹ - q₀.toReal⁻¹) := by
          rw [← one_div q.toReal, ← one_div q₀.toReal]
          exact hcmp.trans (mul_le_mul_of_nonneg_right hΔ_norm zero_le)
        exact (ENNReal.toReal_mono hfin hle).trans_eq (by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCΔ_pos.le])
      have htri : eLpNorm f q (volume.restrict Ω) ≤
          eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ B_f) q (volume.restrict Ω) +
            eLpNorm (fun x ↦ A * |Δ u x|) q (volume.restrict Ω) := by
        calc eLpNorm f q (volume.restrict Ω)
            ≤ eLpNorm (fun x ↦ B_f + A * |Δ u x|) q (volume.restrict Ω) :=
              eLpNorm_mono_ae hf_m hpt
          _ ≤ _ := eLpNorm_add_le (f := fun _ ↦ B_f) (g := fun x ↦ A * |Δ u x|) hq1.le
      have hB_le : (eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ B_f) q
          (volume.restrict Ω)).toReal ≤ B_f * Vq := by
        have h1 := eLpNorm_le_of_ae_bound (p := q) (μ := volume.restrict Ω) (C := B_f)
          (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ B_f) aestronglyMeasurable_const
          (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg hBf_nn])
        have h1' : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ B_f) q (volume.restrict Ω) ≤
            ENNReal.ofReal B_f * (volume.restrict Ω) univ ^ (1 / q.toReal) := by
          rw [mul_comm, one_div]; exact h1
        have hfin : ENNReal.ofReal B_f * (volume.restrict Ω) univ ^ (1 / q.toReal) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
        exact (ENNReal.toReal_mono hfin h1').trans_eq (by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBf_nn])
      have hA_le : (eLpNorm (fun x ↦ A * |Δ u x|) q (volume.restrict Ω)).toReal ≤
          A * CΔ * Vqq₀ := by
        have heq : eLpNorm (fun x ↦ A * |Δ u x|) q (volume.restrict Ω) =
            ENNReal.ofReal A * eLpNorm (Δ u) q (volume.restrict Ω) := by
          rw [show (fun x ↦ A * |Δ u x|) = A • fun x ↦ ‖Δ u x‖ by ext x; simp [Real.norm_eq_abs],
            eLpNorm_const_smul, eLpNorm_norm (hf := hΔ_q.aestronglyMeasurable),
            Real.eNorm_eq_ofReal hA]
        rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, mul_assoc]
        exact mul_le_mul_of_nonneg_left hΔ_q_le hA
      have hA_mem : MemLp (fun x ↦ A * |Δ u x|) q (volume.restrict Ω) := by
        simpa [Pi.abs_apply] using hΔ_q.abs.const_mul A
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hconst_mem.eLpNorm_ne_top, hA_mem.eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add hconst_mem.eLpNorm_ne_top hA_mem.eLpNorm_ne_top] at htr
      linarith

private lemma memLp_and_norm_toLp_of_abreu_ineq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    {s : ℝ≥0∞} {u f : EuclideanSpace ℝ (Fin n) → ℝ} {M_f M_plus A C₂ : ℝ}
    (hMf : 0 ≤ M_f) (hA : 0 ≤ A) (hC₂ : 0 ≤ C₂)
    (hu_d2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂)
    (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_ineq : ∀ᵐ x ∂volume.restrict Ω, -M_f - A * Δ u x ≤ f x ∧ f x ≤ M_plus) :
    ∃ hmem : MemLp f s (volume.restrict Ω),
      ‖hmem.toLp f‖ ≤
        (max M_f M_plus + A * (n : ℝ) * C₂) *
          ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  set B : ℝ := max M_f M_plus + A * (n : ℝ) * C₂
  have hB_nn : 0 ≤ B := add_nonneg (le_trans hMf (le_max_left _ _))
    (mul_nonneg (mul_nonneg hA (Nat.cast_nonneg n)) hC₂)
  have hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet, hf_ineq] with x hx hpde
    have hΔ : |Δ u x| ≤ (n : ℝ) * C₂ :=
      (abs_laplacian_le_dim_mul_norm_iteratedFDeriv_two u x).trans
        (mul_le_mul_of_nonneg_left (hu_d2 x hx) (Nat.cast_nonneg n))
    have hΔ_le : Δ u x ≤ (n : ℝ) * C₂ := (abs_le.mp hΔ).2
    have h1 : -A * ((n : ℝ) * C₂) ≤ -A * Δ u x := by
      have := mul_le_mul_of_nonneg_left hΔ_le hA; linarith
    have h2 : 0 ≤ A * (n : ℝ) * C₂ := mul_nonneg (mul_nonneg hA (Nat.cast_nonneg n)) hC₂
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hpde.1, le_max_left M_f M_plus],
      hpde.2.trans (by linarith [le_max_right M_f M_plus])⟩
  have hmem : MemLp f s (volume.restrict Ω) := MemLp.of_bound hf_meas B hpt
  refine ⟨hmem, ?_⟩
  have h1 := eLpNorm_le_of_ae_bound (p := s) (μ := volume.restrict Ω) hf_meas hpt
  have h1' : eLpNorm f s (volume.restrict Ω) ≤
      ENNReal.ofReal B * (volume.restrict Ω) univ ^ (1 / s.toReal) := by
    rw [mul_comm, one_div]; exact h1
  have hfin : ENNReal.ofReal B * (volume.restrict Ω) univ ^ (1 / s.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono hfin h1').trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_nn])

/-- **Global a priori `C^{2,β}`, `W^{2,s}`, and `W^{4,s}` bootstrap for fourth-order power-Abreu
equations (`0 ≤ θ < 1 / n`)** (`@[megatheorem_corollary]`).
Unifies:
- **Case 1** (`A = 0`, any dimension `n ≥ 1`): `L^∞` two-sided forcing `-M_f ≤ L_u wW ≤ M_plus`;
- **Case 2** (`n = 2`, `A ≥ 0`): gradient-dependent forcing `-M_f - A Δu ≤ L_u wW ≤ M_plus`,
  using Savin's (under standard Lean axioms) global `W^{2, 1+ε}` estimate
  (`savin_mongeAmpere_global_laplacian_memLp`).

From a uniform `L^∞` bound `|u| ≤ M_u`, derives universal bounds (independent of `u, φ, ψ, wW`):
two-sided positive bounds on `w` and `det D²u`, a `C^{0,β}(closure Ω)` bound on `w`, global
`C^{2,β}(Ω)` bounds on `u`, a global `W^{2,s}(Ω)` bound on `wW`, and global `C³(Ω) ∩ W^{4,s}(Ω)`
bounds on `u`. -/
@[megatheorem_corollary]
theorem powerAbreu_apriori_bootstrap_c2beta_and_w4s
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / (n : ℝ))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {Mφ Mψ cψ M_u M_f M_plus A : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (hcψ : 0 < cψ)
    (hMf : 0 ≤ M_f) (hA : 0 ≤ A)
    (hA_case : A = 0 ∨ n = 2) :
    ∃ (β : ℝ≥0) (c_w M_w lam Lam K_w C₂ C_w C₄ : ℝ),
      0 < β ∧ β < 1 ∧ 0 < c_w ∧ c_w ≤ M_w ∧ 0 < lam ∧ lam ≤ Lam ∧
      0 < K_w ∧ 0 < C₂ ∧ 0 < C_w ∧ 0 < C₄ ∧
      ∀ {u φ ψ w : EuclideanSpace ℝ (Fin n) → ℝ} (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, |u x| ≤ M_u) → (∀ x ∈ Ω, 0 < mongeAmpereDet u x) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ContinuousOn ψ (closure Ω) → ContDiffOn ℝ 3 ψ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ) →
        (∀ z ∈ frontier Ω, cψ ≤ ψ z) →
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) →
        Set.EqOn w ψ (frontier Ω) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        (∀ᵐ x ∂volume.restrict Ω,
          -M_f - A * Δ u x ≤ strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x ∧
          strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x ≤ M_plus) →
        (∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ M_w) ∧
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) ∧
        HolderOnWith K_w.toNNReal β w (closure Ω) ∧
        (∀ x ∈ Ω, |u x| ≤ C₂ ∧ ‖∇ u x‖ ≤ C₂ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂) ∧
        HolderOnWith C₂.toNNReal β (iteratedFDeriv ℝ 2 u) Ω ∧
        ‖wW‖ ≤ C_w ∧
        ContDiffOn ℝ 3 u Ω ∧ (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ C₄) ∧
        ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
          ‖uW‖ ≤ C₄ := by
  have hn : 0 < n := hΩ.dim_pos
  have : Fact (1 ≤ (n : ℝ≥0∞)) := ⟨by exact_mod_cast hn⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hΩ3 : IsUniformlyConvexDomainOfClass 3 Ω := hΩ.of_le (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hθ1_neg : θ - 1 < 0 := by
    have hinv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    linarith
  set D : ℝ := Metric.diam Ω
  set V : ℝ := (volume Ω).toReal
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hvol_le : volume Ω ≤ ENNReal.ofReal V := by
    rw [ENNReal.ofReal_toReal hΩ.isBounded.measure_lt_top.ne]
  obtain ⟨M_w, hMw_pos, hMw_est⟩ := powerAbreu_w_upper_bound_of_wkp (n := n)
    (M_bdr := Mψ) hθ1 hD hV hA hMf
  set A_lo : ℝ := (max M_plus 0 + 1) / (n : ℝ) * (max 1 M_w) ^ (θ / (1 - θ))
  set c_w : ℝ := min M_w (cψ * Real.exp (-2 * A_lo * M_u))
  have hcw_pos : 0 < c_w := lt_min hMw_pos (mul_pos hcψ (Real.exp_pos _))
  have hcwMw : c_w ≤ M_w := min_le_left _ _
  set r : ℝ := 1 / (θ - 1)
  have hr_neg : r < 0 := one_div_neg.mpr hθ1_neg
  set lam : ℝ := M_w ^ r
  set Lam : ℝ := c_w ^ r
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hMw_pos r
  have hlamLam : lam ≤ Lam := Real.rpow_le_rpow_of_nonpos hcw_pos hcwMw hr_neg.le
  obtain ⟨q, C_fq, hq1, hq_gt, hq_le_n, hq_top, hCfq_nn, hfq_est⟩ :=
    exists_forcing_lq_bound_of_abreu_case hΩ3 (M_plus := M_plus) hMφ hMf hA hlam_pos hlamLam
      hA_case
  set αψ : ℝ≥0 := 1 / 2
  have hαψ : 0 < αψ := by norm_num [αψ]
  have hαψ1 : αψ < 1 := by norm_num [αψ]
  obtain ⟨β, C_ln, hβ, hβ1, hCln_pos, hLN⟩ :=
    leNguyen_linearizedMongeAmpere_global_holder_w2s hΩ3 hlam_pos hlamLam hMφ hαψ hαψ1 hq1 hq_gt
      hq_top
  set Kψ : ℝ := Mψ * D ^ (1 - (αψ : ℝ))
  have hKψ_nn : 0 ≤ Kψ := by positivity
  set N_ln : ℝ := Mψ + Kψ + C_fq
  have hNln_nn : 0 ≤ N_ln := by positivity
  set K_w : ℝ := max 1 (C_ln * N_ln)
  have hKw_pos : 0 < K_w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set L_pow : ℝ := |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1))
  have hLpow_nn : 0 ≤ L_pow := mul_nonneg (abs_nonneg r)
    (le_trans (Real.rpow_nonneg hcw_pos.le _) (le_max_left _ _))
  set K_det : ℝ := L_pow * K_w
  have hKdet_nn : 0 ≤ K_det := mul_nonneg hLpow_nn hKw_pos.le
  have hωφ : Filter.Tendsto (fun t : ℝ ↦ Mφ * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul Mφ).mono_left nhdsWithin_le_nhds
  obtain ⟨C₂, hC₂_pos, hSTW⟩ := savinTrudingerWang_mongeAmpere_global_c2alpha hΩ3 hlam_pos hlamLam
    hβ hβ1 hKdet_nn hMφ hωφ
  obtain ⟨_, _, lamU, LamU, _, _, hlamU, hlamULamU, hEll_all⟩ :=
    savinTrudingerWang_mongeAmpere_uniformlyElliptic hΩ3 hlam_pos hlamLam hβ hβ1 hKdet_nn hMφ hωφ
  obtain ⟨M_a, K_a, _, hKa_nn, hCof_hol⟩ :=
    mongeAmpereCofactor_holderOnWith_of_hessian_bounds (n := n) (β := β) C₂ hC₂_pos.le
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hn) hs
  obtain ⟨C_cz, hCcz_pos, _, hCZ_inhom⟩ := calderonZygmund_uniform_holder_w2p_estimate hn hs_gt1
    hs_top (Omega := ⟨Ω, hΩ.isOpen⟩) (hΩ.isC11Domain (by norm_num)) hlamU hlamULamU hβ hKa_nn
  set V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  have hVs_nn : 0 ≤ V_s := ENNReal.toReal_nonneg
  set B_fs : ℝ := max M_f M_plus + A * (n : ℝ) * C₂
  have hBfs_nn : 0 ≤ B_fs := by positivity
  set C_w : ℝ := max 1 (C_cz * (B_fs * V_s + 3 * Mψ * V_s))
  have hCw_pos : 0 < C_w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C_ch, hCch_pos, hChain⟩ := exists_wkp_rpow_of_bounds hn hΩ.isOpen hΩ.isBounded hΩ.convex
    hs hs_top hcw_pos (M_w := M_w) r
  set Mg : ℝ := C_ch * (1 + C_w + C_w ^ 2)
  have hMg_nn : 0 ≤ Mg := by positivity
  obtain ⟨C₄, hC₄_pos, hW4s⟩ := mongeAmpere_global_w4p_regularity hΩ hs hs_top hlam_pos hlamLam
    hMg_nn hMφ
  obtain ⟨T_qual, _, hT_qual⟩ := exists_wkp_holderEmbeddingL_of_convex hn hΩ.isOpen hΩ.isBounded
    hΩ.convex hs hs_top (γ := 1 / 2) (by norm_num)
  refine ⟨β, c_w, M_w, lam, Lam, K_w, C₂, C_w, C₄, hβ, hβ1, hcw_pos, hcwMw, hlam_pos, hlamLam,
    hKw_pos, hC₂_pos, hCw_pos, hC₄_pos,
    fun {u φ ψ w} wW hu_c hu_cd hu_conv hu_bdd hu_det_pos hφ_c hφ_cd hφ_bdd hu_fr
      hψ_c hψ_cd hψ_bdd hψ_pos hw_c hw_eq hw_fr hwW_val hwW_pde ↦ ?_⟩
  obtain ⟨wWn, hwWn_val, hwWn_op⟩ := exists_wkp_lower_exponent hΩ.isOpen hΩ.isBounded hs.le
    (mongeAmpereCofactor u) wW
  have hwWn_w : (Wkp.value 2 wWn : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w :=
    hwWn_val.trans hwW_val
  have hψ_abs_fr : ∀ z ∈ frontier Ω, |ψ z| ≤ Mψ := fun z hz ↦ by
    have : (nhdsWithin z Ω).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hz)
    exact le_of_tendsto
      (((hψ_c z (frontier_subset_closure hz)).abs).mono_left (nhdsWithin_mono z subset_closure))
      (eventually_nhdsWithin_of_forall fun y hy ↦ by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hψ_bdd 0 (by omega) y hy)
  have hw_le_Mw_Ω : ∀ x ∈ Ω, w x ≤ M_w := by
    refine hMw_est hΩ.isOpen hΩ.isBounded le_rfl hvol_le wWn hu_c hu_cd hu_conv hu_det_pos hw_c
      hw_eq (fun z hz ↦ by rw [hw_fr hz]; exact (abs_le.mp (hψ_abs_fr z hz)).2) hwWn_w ?_
    filter_upwards [hwWn_op, hwW_pde] with x hop hpde
    rw [hop]
    rcases hA_case with rfl | rfl
    · simp only [zero_mul, sub_zero, add_zero] at hpde ⊢; exact hpde.1
    · rw [mongeAmpereCofactor_trace_fin_two]; linarith [hpde.1]
  have hw_ge_cw_Ω : ∀ x ∈ Ω, c_w ≤ w x := fun x hx ↦
    (min_le_right _ _).trans <| powerAbreu_w_lower_bound_of_wkp hΩ.isOpen hΩ.isBounded hθ0 hθ1
      hcψ wWn hu_c hu_cd hu_conv hu_bdd hu_det_pos hw_c hw_eq
      (fun z hz ↦ by rw [hw_fr hz]; exact hψ_pos z hz) hw_le_Mw_Ω hwWn_w
      (by filter_upwards [hwWn_op, hwW_pde] with y hop hpde; rw [hop]; exact hpde.2) x hx
  have hw_cl_bnd : ∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ M_w := fun x hx ↦ by
    have : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact ⟨ge_of_tendsto ((hw_c x hx).mono_left (nhdsWithin_mono x subset_closure))
        (eventually_nhdsWithin_of_forall hw_ge_cw_Ω),
      le_of_tendsto ((hw_c x hx).mono_left (nhdsWithin_mono x subset_closure))
        (eventually_nhdsWithin_of_forall hw_le_Mw_Ω)⟩
  have hdet_eq_rpow : ∀ x ∈ Ω, mongeAmpereDet u x = (w x) ^ r := fun x hx ↦ by
    rw [hw_eq x hx, ← Real.rpow_mul (hu_det_pos x hx).le, mul_one_div_cancel hθ1_neg.ne,
      Real.rpow_one]
  have hdet_bnd : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam := fun x hx ↦ by
    rw [hdet_eq_rpow x hx]
    exact ⟨Real.rpow_le_rpow_of_nonpos (hcw_pos.trans_le (hw_ge_cw_Ω x hx)) (hw_le_Mw_Ω x hx)
        hr_neg.le,
      Real.rpow_le_rpow_of_nonpos hcw_pos (hw_ge_cw_Ω x hx) hr_neg.le⟩
  have hTw_eq : ∀ x (hx : x ∈ closure Ω), T_qual wW ⟨x, hx⟩ = w x := fun x hx ↦
    holderSpace_apply_eq_of_ae_eq hΩ.isOpen (T_qual wW) hw_c
      (by filter_upwards [hT_qual wW, (ae_restrict_iff' hΩ.isOpen.measurableSet).mp hwW_val]
            with y h1 h2 hy; exact (h1 hy).trans (h2 hy))
      x hx
  have hw_hol_qual : HolderOnWith ‖T_qual wW‖.toNNReal (1 / 2) w (closure Ω) :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [← hTw_eq x hx, ← hTw_eq y hy, Real.coe_toNNReal _ (norm_nonneg _)]
      simpa [Subtype.dist_eq, coe_nnNorm] using
        (T_qual wW).holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  have hdet_hol_qual : HolderOnWith (L_pow * ‖T_qual wW‖).toNNReal (1 / 2)
      (mongeAmpereDet u) Ω :=
    holderOnWith_det_of_w_rpow hcw_pos (norm_nonneg _) hw_cl_bnd hw_hol_qual hdet_eq_rpow
  have hφ_mod3 : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
      ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ Mφ * ‖x - y‖ := fun x hx y hy _ ↦
    hΩ.convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)).iteratedFDeriv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hφ_bdd 4 (by omega) z hz) hy hx
  obtain ⟨C_qual, hCqual_pos, hSTW_qual⟩ := savinTrudingerWang_mongeAmpere_global_c2alpha hΩ3
    hlam_pos hlamLam (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
    (Kf := L_pow * ‖T_qual wW‖) (by positivity) hMφ hωφ
  have hu_qual := hSTW_qual hu_c hu_cd hu_conv hdet_bnd hdet_hol_qual hφ_c
    (hφ_cd.of_le (by norm_num)) (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr
  let f : EuclideanSpace ℝ (Fin n) → ℝ := strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW
  have hf_meas : AEStronglyMeasurable f (volume.restrict Ω) := by
    have ha_cont : ContinuousOn (mongeAmpereCofactor u) Ω :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        (mongeAmpereCofactor_holderOnWith_of_hessian_bounds C_qual hCqual_pos.le
          |>.choose_spec.choose_spec.2.2 (fun x hx ↦ (hu_qual.1 x hx).2.2) hu_qual.2).2 i j
          |>.continuousOn (by norm_num)
    have heq : f = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        mongeAmpereCofactor u x i j *
          ⟪Wkp.iteratedGradient 1 wW x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ := by ext x; simp [f, strongNonDivergenceOp_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (((continuous_apply_apply i j).comp_continuousOn ha_cont).aestronglyMeasurable
          hΩ.isOpen.measurableSet).mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 wW))).inner
            aestronglyMeasurable_const)
  obtain ⟨hf_mem_s, _⟩ := memLp_and_norm_toLp_of_abreu_ineq (s := s) (M_plus := M_plus)
    hΩ.isOpen hΩ.isBounded hMf hA hCqual_pos.le (fun x hx ↦ (hu_qual.1 x hx).2.2) hf_meas hwW_pde
  have hψ_hol : HolderOnWith Kψ.toNNReal αψ ψ (frontier Ω) :=
    holderOnWith_frontier_of_contDiffOn_three hΩ.isOpen hΩ.isBounded hΩ.convex hMψ hψ_c hψ_cd
      hψ_bdd hαψ1
  have hln_res := hLN hs.le (hq_le_n.trans hs.le) hs_top wW hu_c hu_cd hu_conv hdet_bnd
    ⟨C_qual, fun x hx ↦ (hu_qual.1 x hx).2.2⟩
    ⟨1 / 2, C_qual.toNNReal, by norm_num, by norm_num, hu_qual.2⟩
    hφ_c (hφ_cd.of_le (by norm_num)) (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hu_fr
    hMψ hKψ_nn hψ_abs_fr hψ_hol hf_mem_s hw_c hwW_val hw_fr EventuallyEq.rfl
  have hfq_le : (eLpNorm f q (volume.restrict Ω)).toReal ≤ C_fq :=
    hfq_est hu_c hu_cd hu_conv hdet_bnd hφ_c (hφ_cd.of_le (by norm_num))
      (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hu_fr hf_meas hwW_pde
  have hw_hol : HolderOnWith K_w.toNNReal β w (closure Ω) := hln_res.2.mono_const <| by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal K_w hKw_pos.le]
    exact (mul_le_mul_of_nonneg_left (by linarith) hCln_pos.le).trans (le_max_right _ _)
  have hdet_hol : HolderOnWith K_det.toNNReal β (mongeAmpereDet u) Ω :=
    holderOnWith_det_of_w_rpow hcw_pos hKw_pos.le hw_cl_bnd hw_hol hdet_eq_rpow
  have hu_c2b := hSTW hu_c hu_cd hu_conv hdet_bnd hdet_hol hφ_c (hφ_cd.of_le (by norm_num))
    (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr
  have hu_ell : UniformlyEllipticOn Ω (mongeAmpereCofactor u) lamU LamU :=
    (hEll_all hu_c hu_cd hu_conv hdet_bnd hdet_hol hφ_c (hφ_cd.of_le (by norm_num))
      (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr).2
  have hcof_h := hCof_hol (fun x hx ↦ (hu_c2b.1 x hx).2.2) hu_c2b.2
  have ha_ext := extendMatrixClosure_holder_and_continuousOn hΩ.isOpen hβ hKa_nn hcof_h.1 hcof_h.2
  have ha_ext_ell := uniformlyEllipticOn_extendMatrixClosure ha_ext.1 hu_ell
  obtain ⟨ψW, hψW_val, hψW_norm⟩ := exists_wkp_of_contDiffOn_three hΩ.isOpen hΩ.isBounded hs_top
    hMψ hψ_cd hψ_bdd
  have hwψ_tr : HasZeroDirichletTrace (wW - ψW) := by
    refine hasZeroDirichletTrace_of_continuousOn_closure hs_top hΩ.isBounded (hw_c.sub hψ_c)
      (fun z hz ↦ by simp [hw_fr hz]) ?_
    have hv : Wkp.value 2 (wW - ψW) = Wkp.value 2 wW - Wkp.value 2 ψW := by
      rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
    filter_upwards [hv ▸ Lp.coeFn_sub (Wkp.value 2 wW) (Wkp.value 2 ψW), hwW_val, hψW_val] with x
      hsub h1 h2
    simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, h1, h2]
  obtain ⟨hf_mem_s', hf_Lp_norm⟩ := memLp_and_norm_toLp_of_abreu_ineq (s := s) (M_plus := M_plus)
    hΩ.isOpen hΩ.isBounded hMf hA hC₂_pos.le (fun x hx ↦ (hu_c2b.1 x hx).2.2) hf_meas hwW_pde
  have hwW_pde_ext : strongNonDivergenceOp (extendMatrixClosure Ω (mongeAmpereCofactor u)) 0 0 wW
      =ᵐ[volume.restrict Ω] hf_mem_s'.toLp f := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hf_mem_s'.coeFn_toLp] with x hx hlp
    rw [hlp]; simp only [f, strongNonDivergenceOp_apply, ha_ext.1 x hx]
  have hwW_norm : ‖wW‖ ≤ C_w := by
    have hcz := hCZ_inhom _ ha_ext_ell ha_ext.2.2.1 wW ψW (hf_mem_s'.toLp f) hwψ_tr hwW_pde_ext
    exact hcz.trans ((mul_le_mul_of_nonneg_left (add_le_add hf_Lp_norm hψW_norm) hCcz_pos.le).trans
      (le_max_right _ _))
  obtain ⟨gW, hgW_val, hgW_norm⟩ := hChain wW hw_c (fun x hx ↦ hw_cl_bnd x (subset_closure hx))
    hwW_val
  have hgW_det : (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      mongeAmpereDet u := by
    filter_upwards [hgW_val, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
    rw [hx, hdet_eq_rpow x hxΩ]
  have hgW_le : ‖gW‖ ≤ Mg := hgW_norm.trans <| mul_le_mul_of_nonneg_left
    (by nlinarith [norm_nonneg wW, pow_le_pow_left₀ (norm_nonneg wW) hwW_norm 2]) hCch_pos.le
  obtain ⟨hu_cd3, hu_bdd3, uW, huW_val, huW_norm⟩ := hW4s gW hu_c hu_cd hu_conv hdet_bnd hgW_det
    hgW_le hφ_c hφ_cd hφ_bdd hu_fr
  exact ⟨hw_cl_bnd, hdet_bnd, hw_hol, hu_c2b.1, hu_c2b.2, hwW_norm, hu_cd3, hu_bdd3,
    uW, huW_val, huW_norm⟩

/-- **Global `W^{4,q}` (`∀ q ∈ (n, ∞)`) regularity upgrade for a single power-Abreu solution**
(`@[megatheorem_corollary]`).
If `(u, w, wW₀)` solves `L_u wW₀ = f` at one exponent `s₀ ∈ (n, ∞)` with `w = (det D²u)^{θ-1}`
strictly positive and `β`-Hölder on `closure Ω`, `w = ψ ∈ C³` on `frontier Ω`, and `u = φ ∈ C⁵` on
`frontier Ω`, then for EVERY `q ∈ (n, ∞)` with `MemLp f q (volume.restrict Ω)`, the SAME function
`u` admits strong representatives `wW ∈ W^{2,q}(Ω)` (solving `L_u wW = f` a.e.) and
`uW ∈ W^{4,q}(Ω)`. -/
@[megatheorem_corollary]
theorem powerAbreu_sbvp_upgrade_w4q
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ} (hθ1 : θ < 1 / (n : ℝ))
    {s₀ q : ℝ≥0∞} [Fact (1 ≤ s₀)] [Fact (1 ≤ q)]
    (hs₀ : (n : ℝ≥0∞) < s₀)
    (hq : (n : ℝ≥0∞) < q) (hq_top : q ≠ ⊤)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {Mφ Mψ c_w M_w K_w : ℝ} (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ)
    (hcw : 0 < c_w) (hcwMw : c_w ≤ M_w) (hKw : 0 ≤ K_w)
    {u φ ψ w f : EuclideanSpace ℝ (Fin n) → ℝ} (wW₀ : Wkp volume ⟨Ω, hΩ.isOpen⟩ s₀ 2)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hu_fr : Set.EqOn u φ (frontier Ω))
    (hψ_c : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (hw_c : ContinuousOn w (closure Ω))
    (hw_bnd : ∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ M_w)
    (hw_hol : HolderOnWith K_w.toNNReal β w (closure Ω))
    (hw_eq : ∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1))
    (hu_det_pos : ∀ x ∈ Ω, 0 < mongeAmpereDet u x)
    (hw_fr : Set.EqOn w ψ (frontier Ω))
    (hwW₀_val : (Wkp.value 2 wW₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w)
    (hwW₀_pde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW₀ =ᵐ[volume.restrict Ω] f)
    (hf_mem : MemLp f q (volume.restrict Ω)) :
    (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 4,
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) ∧
    (∃ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 2,
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w ∧
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] f) := by
  classical
  have hn : 0 < n := hΩ.dim_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hθ1_neg : θ - 1 < 0 := by
    have hinv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    linarith
  set r_exp : ℝ := 1 / (θ - 1)
  have hr_neg : r_exp < 0 := one_div_neg.mpr hθ1_neg
  set lam : ℝ := M_w ^ r_exp
  set Lam : ℝ := c_w ^ r_exp
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (hcw.trans_le hcwMw) r_exp
  have hlamLam : lam ≤ Lam := Real.rpow_le_rpow_of_nonpos hcw hcwMw hr_neg.le
  have hdet_eq : ∀ x ∈ Ω, mongeAmpereDet u x = (w x) ^ r_exp := fun x hx ↦ by
    rw [hw_eq x hx, ← Real.rpow_mul (hu_det_pos x hx).le, mul_one_div_cancel hθ1_neg.ne,
      Real.rpow_one]
  have hdet_bnd : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam := fun x hx ↦ by
    rw [hdet_eq x hx]
    have hx_b := hw_bnd x (subset_closure hx)
    exact ⟨Real.rpow_le_rpow_of_nonpos (hcw.trans_le hx_b.1) hx_b.2 hr_neg.le,
      Real.rpow_le_rpow_of_nonpos hcw hx_b.1 hr_neg.le⟩
  set L_pow : ℝ := |r_exp| * max (c_w ^ (r_exp - 1)) (M_w ^ (r_exp - 1))
  have hLpow_nn : 0 ≤ L_pow := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hdet_hol : HolderOnWith (L_pow * K_w).toNNReal β (mongeAmpereDet u) Ω :=
    holderOnWith_det_of_w_rpow hcw hKw hw_bnd hw_hol hdet_eq
  have hΩ3 : IsUniformlyConvexDomainOfClass 3 Ω := hΩ.of_le (by norm_num)
  have hωφ : Filter.Tendsto (fun t : ℝ ↦ Mφ * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul Mφ).mono_left nhdsWithin_le_nhds
  have hφ_mod3 : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
      ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ Mφ * ‖x - y‖ := fun x hx y hy _ ↦
    hΩ.convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)).iteratedFDeriv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hφ_bdd 4 (by omega) z hz) hy hx
  obtain ⟨C₂, hC₂_pos, hSTW⟩ := savinTrudingerWang_mongeAmpere_global_c2alpha hΩ3 hlam_pos hlamLam
    hβ hβ1 (Kf := L_pow * K_w) (by positivity) hMφ hωφ
  have hu_c2b := hSTW hu_c hu_cd hu_conv hdet_bnd hdet_hol hφ_c (hφ_cd.of_le (by norm_num))
    (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr
  obtain ⟨_, _, lamU, LamU, _, _, hlamU, hlamULamU, hEll_all⟩ :=
    savinTrudingerWang_mongeAmpere_uniformlyElliptic hΩ3 hlam_pos hlamLam hβ hβ1
      (Kf := L_pow * K_w) (by positivity) hMφ hωφ
  have hu_ell : UniformlyEllipticOn Ω (mongeAmpereCofactor u) lamU LamU :=
    (hEll_all hu_c hu_cd hu_conv hdet_bnd hdet_hol hφ_c (hφ_cd.of_le (by norm_num))
      (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr).2
  obtain ⟨_, K_a, _, hKa_nn, hCof_hol⟩ :=
    mongeAmpereCofactor_holderOnWith_of_hessian_bounds (n := n) (β := β) C₂ hC₂_pos.le
  have hcof_h := hCof_hol (fun x hx ↦ (hu_c2b.1 x hx).2.2) hu_c2b.2
  have ha_ext := extendMatrixClosure_holder_and_continuousOn hΩ.isOpen hβ hKa_nn hcof_h.1 hcof_h.2
  have ha_ext_ell := uniformlyEllipticOn_extendMatrixClosure ha_ext.1 hu_ell
  obtain ⟨ψW_q, hψW_q_val, _⟩ := exists_wkp_of_contDiffOn_three hΩ.isOpen hΩ.isBounded hq_top
    hMψ hψ_cd hψ_bdd
  have hq_gt1 : 1 < q := lt_of_le_of_lt (by exact_mod_cast hn) hq
  obtain ⟨_, _, hCZ_q, _⟩ := calderonZygmund_dirichlet_w2p_inhomogeneous_existsUnique hn
    (mu := volume) hq_gt1 hq_top (Omega := ⟨Ω, hΩ.isOpen⟩) (hΩ.isC11Domain (by norm_num))
    ha_ext.2.2.2 ha_ext_ell (b := 0) (c := 0) (β := 0) (γ := 0)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    (Eventually.of_forall fun _ ↦ le_rfl)
  obtain ⟨wW, ⟨hwW_tr, hwW_pde_ext⟩, _⟩ := hCZ_q (hf_mem.toLp f) ψW_q
  set r_m : ℝ≥0∞ := min s₀ q
  have hr_gt_n : (n : ℝ≥0∞) < r_m := lt_min hs₀ hq
  have hr_gt1 : 1 < r_m := lt_of_le_of_lt (by exact_mod_cast hn) hr_gt_n
  have : Fact (1 ≤ r_m) := ⟨hr_gt1.le⟩
  have hr_top : r_m ≠ ⊤ := ne_top_of_le_ne_top hq_top (min_le_right _ _)
  obtain ⟨T_q, _, hT_q⟩ := exists_wkp_holderEmbeddingL_of_convex hn hΩ.isOpen hΩ.isBounded hΩ.convex
    hq hq_top (γ := 1 / 2) (by norm_num)
  have hwW_fr_zero := wkp_holderEmbeddingL_eq_zero_frontier_of_hasZeroDirichletTrace hn hΩ.isOpen
    hΩ.isBounded hΩ.convex hq hq_top T_q hT_q hwW_tr
  let w_q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : x ∈ closure Ω then T_q wW ⟨x, hx⟩ else 0
  have hw_q_cont : ContinuousOn w_q (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (closure Ω).domRestrict w_q = (T_q wW : closure Ω → ℝ) := by
      funext x; simp only [Set.domRestrict_apply, w_q, x.2, ↓reduceDIte]
    rw [hfun]; exact (T_q wW).continuous
  have hw_q_ae : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w_q := by
    refine (ae_restrict_iff' hΩ.isOpen.measurableSet).mpr ?_
    filter_upwards [hT_q wW] with x hx hxΩ
    simp only [w_q, subset_closure hxΩ, ↓reduceDIte, hx hxΩ]
  have hTψ_eq : ∀ z (hz : z ∈ frontier Ω), T_q ψW_q ⟨z, frontier_subset_closure hz⟩ = ψ z :=
    fun z hz ↦ holderSpace_apply_eq_of_ae_eq hΩ.isOpen (T_q ψW_q) hψ_c
      (by filter_upwards [hT_q ψW_q, (ae_restrict_iff' hΩ.isOpen.measurableSet).mp hψW_q_val]
            with x h1 h2 hx; exact (h1 hx).trans (h2 hx))
      z (frontier_subset_closure hz)
  have hw_q_fr : ∀ z ∈ frontier Ω, w_q z = w z := fun z hz ↦ by
    have hsub := hwW_fr_zero z hz
    rw [map_sub, HolderSpace.sub_apply, sub_eq_zero] at hsub
    have h1 : w_q z = T_q wW ⟨z, frontier_subset_closure hz⟩ := by
      simp only [w_q, frontier_subset_closure hz, ↓reduceDIte]
    rw [h1, hsub, hTψ_eq z hz, hw_fr hz]
  obtain ⟨wW₀_r, hwW₀_r_val, hwW₀_r_op⟩ := exists_wkp_lower_exponent hΩ.isOpen hΩ.isBounded
    (min_le_left s₀ q) (extendMatrixClosure Ω (mongeAmpereCofactor u)) wW₀
  obtain ⟨wW_r, hwW_r_val, hwW_r_op⟩ := exists_wkp_lower_exponent hΩ.isOpen hΩ.isBounded
    (min_le_right s₀ q) (extendMatrixClosure Ω (mongeAmpereCofactor u)) wW
  have hdiff_tr : HasZeroDirichletTrace (wW_r - wW₀_r) := by
    refine hasZeroDirichletTrace_of_continuousOn_closure hr_top hΩ.isBounded (hw_q_cont.sub hw_c)
      (fun z hz ↦ by simp [hw_q_fr z hz]) ?_
    have hv : Wkp.value 2 (wW_r - wW₀_r) = Wkp.value 2 wW_r - Wkp.value 2 wW₀_r := by
      rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
    filter_upwards [hv ▸ Lp.coeFn_sub (Wkp.value 2 wW_r) (Wkp.value 2 wW₀_r),
      hwW_r_val.trans hw_q_ae, hwW₀_r_val.trans hwW₀_val] with x hsub h1 h2
    simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, h1, h2]
  have hdiff_pde : strongNonDivergenceOp (extendMatrixClosure Ω (mongeAmpereCofactor u)) 0 0
      (wW_r - wW₀_r) =ᵐ[volume.restrict Ω] (0 : Lp ℝ r_m (volume.restrict Ω)) := by
    filter_upwards [strongNonDivergenceOp_sub_zero_ae
        (extendMatrixClosure Ω (mongeAmpereCofactor u)) wW_r wW₀_r,
      hwW_r_op, hwW₀_r_op, hwW_pde_ext, hf_mem.coeFn_toLp, ae_restrict_mem hΩ.isOpen.measurableSet,
      hwW₀_pde, Lp.coeFn_zero ℝ r_m (volume.restrict Ω)] with x h1 h2 h3 h4 h5 hxΩ h6 h7
    rw [h1, h2, h3, h4, h5, h7, Pi.zero_apply]
    have h_op_eq : strongNonDivergenceOp (extendMatrixClosure Ω (mongeAmpereCofactor u)) 0 0 wW₀ x =
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW₀ x := by
      simp only [strongNonDivergenceOp_apply, ha_ext.1 x hxΩ]
    rw [h_op_eq, h6, sub_self]
  obtain ⟨_, _, hCZ_r⟩ := calderonZygmund_global_w2p_coercive_estimate hn (mu := volume)
    hr_gt1 hr_top (Omega := ⟨Ω, hΩ.isOpen⟩) (hΩ.isC11Domain (by norm_num))
    ha_ext.2.2.2 ha_ext_ell (b := 0) (c := 0) (β := 0) (γ := 0)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    (Eventually.of_forall fun _ ↦ le_rfl)
  have hdiff_zero : wW_r - wW₀_r = 0 := by
    have hle := hCZ_r (wW_r - wW₀_r) 0 hdiff_tr hdiff_pde
    rw [norm_zero, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  have hwW_val : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w := by
    have hreq : wW_r = wW₀_r := sub_eq_zero.mp hdiff_zero
    exact hwW_r_val.symm.trans ((hreq ▸ hwW₀_r_val).trans hwW₀_val)
  have hwW_pde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hwW_pde_ext,
      hf_mem.coeFn_toLp] with x hxΩ h1 h2
    have h_op_eq : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x =
        strongNonDivergenceOp (extendMatrixClosure Ω (mongeAmpereCofactor u)) 0 0 wW x := by
      simp only [strongNonDivergenceOp_apply, ha_ext.1 x hxΩ]
    rw [h_op_eq, h1, h2]
  obtain ⟨C_ch, _, hChain⟩ := exists_wkp_rpow_of_bounds hn hΩ.isOpen hΩ.isBounded hΩ.convex
    hq hq_top hcw (M_w := M_w) r_exp
  obtain ⟨gW, hgW_val, _⟩ := hChain wW hw_c (fun x hx ↦ hw_bnd x (subset_closure hx)) hwW_val
  have hgW_det : (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      mongeAmpereDet u := by
    filter_upwards [hgW_val, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
    rw [hx, hdet_eq x hxΩ]
  obtain ⟨_, _, hW4q⟩ := mongeAmpere_global_w4p_regularity hΩ hq hq_top hlam_pos hlamLam
    (norm_nonneg gW) hMφ
  obtain ⟨_, _, uW, huW_val, _⟩ := hW4q gW hu_c hu_cd hu_conv hdet_bnd hgW_det le_rfl
    hφ_c hφ_cd hφ_bdd hu_fr
  exact ⟨⟨uW, huW_val⟩, ⟨wW, hwW_val, hwW_pde⟩⟩

end TauCeti.PDE

