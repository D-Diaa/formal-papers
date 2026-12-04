/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.BoundaryCalderonZygmund

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Uniform Calderón–Zygmund `W^{2,p}` Estimate and Stability (under standard Lean axioms)

Standard Lean axioms uniform global boundary Calderón–Zygmund `W^{2,p}` coercive estimate and
perturbation
stability across uniformly elliptic `C^{0,β}` matrix families
(`calderonZygmund_uniform_holder_w2p_estimate_sb`,
`calderonZygmund_uniform_holder_w2p_stability_sb`).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter InnerProductSpace Matrix MeasureTheory Metric Set
open TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

private lemma lp_dom_bound_of_ae_unif_sb {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (f : EuclideanSpace ℝ (Fin n) → F) (g : Lp G s (volume.restrict Ω))
    {c : ℝ} (hc : 0 ≤ c)
    (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ c * ‖g x‖) :
    ∃ v : Lp F s (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f ∧
      ‖v‖ ≤ c * ‖g‖ := by
  have hmem : MemLp f s (volume.restrict Ω) :=
    ((Lp.memLp g).norm.const_mul c).of_le hf_m
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hmem.toLp f, hmem.coeFn_toLp,
    Lp.norm_le_mul_norm_of_ae_le_mul (f := hmem.toLp f) (g := g) (c := c)
      (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])⟩

private lemma exists_lp_strongNonDivergenceOp_sub_coeff_sb
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a₁ a₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (ha₁ : ContinuousOn a₁ (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (ha₂ : ContinuousOn a₂ (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hdiff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ∀ i j : Fin n,
      |a₁ x i j - a₂ x i j| ≤ δ)
    (u : Wkp volume Omega p 2) :
    ∃ d : Lp ℝ p (volume.restrict Omega),
      (d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
        (fun x ↦ strongNonDivergenceOp a₁ 0 0 u x - strongNonDivergenceOp a₂ 0 0 u x) ∧
      ‖d‖ ≤ (n : ℝ) ^ 2 * δ * ‖u‖ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    strongNonDivergenceOp a₁ 0 0 u x - strongNonDivergenceOp a₂ 0 0 u x
  have hf_meas : AEStronglyMeasurable f (volume.restrict Omega) := by
    have h1 : ∀ a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
        ContinuousOn a (Omega : Set (EuclideanSpace ℝ (Fin n))) →
        AEStronglyMeasurable (strongNonDivergenceOp a 0 0 u) (volume.restrict Omega) :=
      fun a ha ↦ by
        have heq : strongNonDivergenceOp a 0 0 u = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
            a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ := by ext x; simp [strongNonDivergenceOp_apply]
        rw [heq]
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            (((continuous_apply_apply i j).comp_continuousOn ha).aestronglyMeasurable
              Omega.isOpen.measurableSet).mul
              (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u))).inner
                aestronglyMeasurable_const)
    exact (h1 a₁ ha₁).sub (h1 a₂ ha₂)
  have hf_pt : ∀ᵐ x ∂volume.restrict Omega,
      ‖f x‖ ≤ ((n : ℝ) ^ 2 * δ) * ‖Wkp.iteratedGradient 1 u x‖ :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦ by
      have hsub : f x = ∑ i : Fin n, ∑ j : Fin n, (a₁ x i j - a₂ x i j) *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ := by
        simp only [f, strongNonDivergenceOp_apply, Pi.zero_apply, inner_zero_left, zero_mul,
          add_zero, ← Finset.sum_sub_distrib, ← sub_mul]
      rw [hsub]
      calc ‖∑ i : Fin n, ∑ j : Fin n, (a₁ x i j - a₂ x i j) *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(a₁ x i j - a₂ x i j) *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ * ‖Wkp.iteratedGradient 1 u x‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hin : |⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                  EuclideanSpace.single j 1⟫_ℝ| ≤ ‖Wkp.iteratedGradient 1 u x‖ :=
                (abs_real_inner_le_norm _ _).trans (by
                  simpa [PiLp.norm_single] using
                    (Wkp.iteratedGradient 1 u x).le_opNorm (EuclideanSpace.single i 1))
              exact mul_le_mul (hdiff x hx i j) hin (abs_nonneg _) hδ
        _ = ((n : ℝ) ^ 2 * δ) * ‖Wkp.iteratedGradient 1 u x‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨d, hd_ae, hd_n⟩ := lp_dom_bound_of_ae_unif_sb f (Wkp.iteratedGradient 1 u)
    (by positivity) hf_meas hf_pt
  exact ⟨d, hd_ae, hd_n.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 u)
    (by positivity))⟩

private lemma exists_subseq_tendstoUniformlyOn_matrix_holder_sb
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    {β : ℝ≥0} (hβ : 0 < β) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ak : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h_bnd : ∀ k, ∀ x ∈ S, ∀ i j : Fin n, |ak k x i j| ≤ M)
    (h_hol : ∀ k, ∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ ak k x i j) S) :
    ∃ (a_lim : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℕ),
      StrictMono σ ∧ ContinuousOn a_lim S ∧
      ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ S, ∀ i j' : Fin n,
        |ak (σ j) x i j' - a_lim x i j'| < ε := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let fk : ℕ → BoundedContinuousFunction S (Fin n → Fin n → ℝ) := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x i j ↦ ak k x.1 i j, continuous_pi fun i ↦ continuous_pi fun j ↦
        continuousOn_iff_continuous_domRestrict.mp ((h_hol k i j).continuousOn hβ)⟩
  have hcomp : IsCompact (closure (range fk)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Fin n → Fin n → ℝ) M)
      (isCompact_closedBall _ _) (range fk) ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      rw [mem_closedBall_zero_iff, Pi.norm_def]
      refine le_trans (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_))
        (Real.coe_toNNReal M hM).le
      rw [Pi.nnNorm_def]
      refine Finset.sup_le fun j _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]
      simpa only [fk, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        coe_nnNorm, Real.norm_eq_abs] using h_bnd k x.1 x.2 i j
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ K * t ^ (β : ℝ)) ?_ _ ?_
      · have hc := (Real.continuousAt_rpow_const 0 (β : ℝ)
            (Or.inr (NNReal.coe_nonneg β))).tendsto.const_mul K
        simpa [Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne'] using hc
      · rintro x y ⟨_, k, rfl⟩
        rw [dist_eq_norm, Pi.norm_def]
        have hle : ∀ i : Fin n, ‖(fk k x - fk k y) i‖₊ ≤
            (K * dist x y ^ (β : ℝ)).toNNReal := fun i ↦ by
          rw [Pi.nnNorm_def]
          refine Finset.sup_le fun j _ ↦ ?_
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
          simpa only [fk, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
            Pi.sub_apply, coe_nnNorm, Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq,
            Real.coe_toNNReal K hK] using (h_hol k i j).dist_le x.2 y.2
        have hsup := Finset.univ.sup_le fun i _ ↦ hle i
        exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ (by positivity))
  obtain ⟨f_lim, -, σ, hσ, hlim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  let a_lim : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    Function.extend Subtype.val f_lim 0
  have ha_eq : ∀ x (hx : x ∈ S), a_lim x = f_lim ⟨x, hx⟩ := fun x hx ↦
    Subtype.val_injective.extend_apply f_lim 0 ⟨x, hx⟩
  have ha_cont : ContinuousOn a_lim S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S.domRestrict a_lim = (f_lim : S → Matrix (Fin n) (Fin n) ℝ) := by
      funext x; exact ha_eq x.1 x.2
    rw [hfun]; exact f_lim.continuous
  refine ⟨a_lim, σ, hσ, ha_cont, fun ε hε ↦ ?_⟩
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨J, fun j hj x hx i j' ↦ ?_⟩
  have hd : dist (fk (σ j) ⟨x, hx⟩) (f_lim ⟨x, hx⟩) < ε :=
    (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : S)).trans_lt (hJ j hj)
  have hcoord :
      |ak (σ j) x i j' - a_lim x i j'| ≤ dist (fk (σ j) ⟨x, hx⟩) (f_lim ⟨x, hx⟩) := by
    have h1 : ‖(fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩) i j'‖ ≤
        ‖fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩‖ :=
      (norm_le_pi_norm ((fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩) i) j').trans
        (norm_le_pi_norm (fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩) i)
    simpa only [fk, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      ha_eq x hx, Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using h1
  exact hcoord.trans_lt hd

/-- Scalar multiplication a.e. linearity for the pure second-order `strongNonDivergenceOp a 0 0`. -/
theorem strongNonDivergenceOp_smul_zero_ae_sb {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (v : Wkp volume Omega p 2) :
    strongNonDivergenceOp a 0 0 (s • v) =ᵐ[volume.restrict Omega]
      fun x ↦ s * strongNonDivergenceOp a 0 0 v x := by
  have hh := ((Wkp.iteratedGradientL_apply 1 (s • v)).symm.trans
    ((Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := p) 1).map_smul s v)).trans
    (congrArg (s • ·) (Wkp.iteratedGradientL_apply 1 v))
  filter_upwards [Lp.coeFn_smul s (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.smul_apply,
    smul_apply, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Subtraction a.e. linearity for the pure second-order `strongNonDivergenceOp a 0 0`. -/
theorem strongNonDivergenceOp_sub_zero_ae_sb {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Wkp volume Omega p 2) :
    strongNonDivergenceOp a 0 0 (u - v) =ᵐ[volume.restrict Omega]
      fun x ↦ strongNonDivergenceOp a 0 0 u x - strongNonDivergenceOp a 0 0 v x := by
  have hh := ((Wkp.iteratedGradientL_apply 1 (u - v)).symm.trans
    ((Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := p) 1).map_sub u v)).trans
    (congrArg₂ (· - ·) (Wkp.iteratedGradientL_apply 1 u) (Wkp.iteratedGradientL_apply 1 v))
  filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 u)
    (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.sub_apply,
    sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

/-- **Standard Lean axioms uniform global boundary Calderón–Zygmund `W^{2,p}` coercive and
  inhomogeneous
estimate over uniformly elliptic `C^{0,β}` matrix families.** -/
theorem calderonZygmund_uniform_holder_w2p_estimate_sb
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {lam Lam K : ℝ} {β : ℝ≥0} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ : 0 < β)
    (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ (v : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace v →
          strongNonDivergenceOp a 0 0 v =ᵐ[volume.restrict Omega] f →
          ‖v‖ ≤ C * ‖f‖) ∧
      (∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ (u g : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace (u - g) →
          strongNonDivergenceOp a 0 0 u =ᵐ[volume.restrict Omega] f →
          ‖u‖ ≤ C * (‖f‖ + ‖g‖)) := by
  have hhom : ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ (v : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace v →
          strongNonDivergenceOp a 0 0 v =ᵐ[volume.restrict Omega] f →
          ‖v‖ ≤ C₀ * ‖f‖ := by
    by_contra hno; push Not at hno
    have hex : ∀ k : ℕ, ∃ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (v : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam ∧
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) ∧
        HasZeroDirichletTrace v ∧
        strongNonDivergenceOp a 0 0 v =ᵐ[volume.restrict Omega] f ∧
        ‖v‖ = 1 ∧ ‖f‖ ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨a, ha_ell, ha_hol, v, f, hv0, heq, hgt⟩ := hno ((k : ℝ) + 1) (by positivity)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hgt
      let scale : ℝ := ‖v‖⁻¹
      have hs_pos : 0 < scale := inv_pos.mpr hv_pos
      refine ⟨a, scale • v, scale • f, ha_ell, ha_hol, hv0.smul scale, ?_, ?_, ?_⟩
      · filter_upwards [strongNonDivergenceOp_smul_zero_ae_sb a scale v, heq,
          Lp.coeFn_smul scale f] with x h1 h2 h3
        rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul]
      · rw [norm_smul, Real.norm_of_nonneg hs_pos.le, inv_mul_cancel₀ hv_pos.ne']
      · rw [norm_smul, Real.norm_of_nonneg hs_pos.le, one_div, inv_mul_le_iff₀ hv_pos, mul_comm]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact (le_inv_mul_iff₀ hk_pos).mpr hgt.le
    choose ak vk fk hak_ell hak_hol hvk0 hvk_pde hvk_norm hfk_norm using hex
    have hak_bnd : ∀ k, ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ∀ i j : Fin n, |ak k x i j| ≤ Lam := fun k x hx i j ↦ by
      have : (nhdsWithin x (Omega : Set (EuclideanSpace ℝ (Fin n)))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hx
      exact le_of_tendsto
        ((((hak_hol k i j).continuousOn hβ x hx).abs).mono_left (nhdsWithin_mono x subset_closure))
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hak_ell k).abs_apply_le hy i j)
    obtain ⟨a_lim, σ, hσ, ha_lim_cont, hlim_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_matrix_holder_sb hΩ.isCompact_closure hβ
        (hlam.trans_le hlamLam).le hK ak hak_bnd hak_hol
    have hbil_tend : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ∀ η ξ : EuclideanSpace ℝ (Fin n),
          Tendsto (fun m ↦ WithLp.ofLp η ⬝ᵥ (ak (σ m) x *ᵥ WithLp.ofLp ξ)) atTop
            (𝓝 (WithLp.ofLp η ⬝ᵥ (a_lim x *ᵥ WithLp.ofLp ξ))) := fun x hx η ξ ↦ by
      have hts : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ → ℝ) (l : Fin n → ℝ),
          (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) →
          Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, l i)) := fun s f l ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hf; simp only [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simp only [dotProduct, Matrix.mulVec]
      refine hts _ _ _ fun i _ ↦ tendsto_const_nhds.mul
        (hts _ _ _ fun j _ ↦ Tendsto.mul ?_ tendsto_const_nhds)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨J, hJ⟩ := hlim_unif ε hε
      exact ⟨J, fun m hm ↦ by simpa [Real.dist_eq] using hJ m hm x (subset_closure hx) i j⟩
    have ha_lim_ell :
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a_lim lam Lam :=
      uniformlyEllipticOn_iff.mpr ⟨hlam, hlamLam, fun {x} hx ↦
        ⟨fun ξ ↦ ge_of_tendsto
            (by simpa [Matrix.toQuadraticForm'_apply] using hbil_tend x hx ξ ξ)
          (Eventually.of_forall fun m ↦ (hak_ell (σ m)).lower_bound hx ξ),
         fun η ξ ↦ le_of_tendsto (hbil_tend x hx η ξ).abs
          (Eventually.of_forall fun m ↦ (hak_ell (σ m)).upper_bound hx η ξ)⟩⟩
    obtain ⟨C_lim, hC_lim_pos, hC_lim⟩ := calderonZygmund_global_w2p_coercive_estimate
      hn (mu := volume) hp hp_top hΩ ha_lim_cont ha_lim_ell
      (b := 0) (c := 0) (β := 0) (γ := 0)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun _ ↦ le_rfl)
    set ε : ℝ := 1 / (4 * C_lim * ((n : ℝ) ^ 2 + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨J₁, hJ₁⟩ := hlim_unif ε hε
    obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (4 * C_lim)
    let m : ℕ := max J₁ J₂
    have hak_cont : ContinuousOn (ak (σ m)) (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        ((hak_hol (σ m) i j).continuousOn hβ).mono subset_closure
    obtain ⟨d, hd_ae, hd_norm⟩ := exists_lp_strongNonDivergenceOp_sub_coeff_sb hε.le
      (ha_lim_cont.mono subset_closure) hak_cont
      (fun x hx i j ↦ by
        rw [abs_sub_comm]; exact (hJ₁ m (le_max_left _ _) x (subset_closure hx) i j).le)
      (vk (σ m))
    have hLlim_eq : strongNonDivergenceOp a_lim 0 0 (vk (σ m)) =ᵐ[volume.restrict Omega]
        ((fk (σ m) + d : Lp ℝ p (volume.restrict Omega)) :
          EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [hvk_pde (σ m), hd_ae, Lp.coeFn_add (fk (σ m)) d] with x h1 h2 h3
      rw [h3, Pi.add_apply, ← h1, h2]; ring
    have hbound := hC_lim (vk (σ m)) (fk (σ m) + d) (hvk0 (σ m)) hLlim_eq
    have hfk_small : ‖fk (σ m)‖ ≤ 1 / (4 * C_lim) := by
      have hm_le : (J₂ : ℝ) ≤ (σ m : ℝ) := by
        exact_mod_cast (le_max_right J₁ J₂).trans (hσ.id_le m)
      exact (hfk_norm (σ m)).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hd_small : ‖d‖ ≤ 1 / (4 * C_lim) := by
      rw [hvk_norm (σ m), mul_one] at hd_norm
      calc ‖d‖ ≤ (n : ℝ) ^ 2 * ε := hd_norm
        _ ≤ ((n : ℝ) ^ 2 + 1) * (1 / (4 * C_lim * ((n : ℝ) ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) hε.le
        _ = 1 / (4 * C_lim) := by field_simp [hC_lim_pos.ne']
    have hsum_le : ‖fk (σ m) + d‖ ≤ 1 / (2 * C_lim) := by
      calc ‖fk (σ m) + d‖ ≤ ‖fk (σ m)‖ + ‖d‖ := norm_add_le _ _
        _ ≤ 1 / (4 * C_lim) + 1 / (4 * C_lim) := add_le_add hfk_small hd_small
        _ = 1 / (2 * C_lim) := by ring
    have hcontra : (1 : ℝ) ≤ 1 / 2 := by
      rw [hvk_norm (σ m)] at hbound
      calc (1 : ℝ) ≤ C_lim * ‖fk (σ m) + d‖ := hbound
        _ ≤ C_lim * (1 / (2 * C_lim)) := mul_le_mul_of_nonneg_left hsum_le hC_lim_pos.le
        _ = 1 / 2 := by field_simp [hC_lim_pos.ne']
    norm_num at hcontra
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hhom
  set M_op : ℝ := (n : ℝ) ^ 2 * Lam
  set C : ℝ := max C₀ (C₀ * M_op + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos,
    fun a ha_ell ha_hol v f hv0 heq ↦
      (hC₀ a ha_ell ha_hol v f hv0 heq).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)),
    fun a ha_ell ha_hol u g f hug heq ↦ ?_⟩
  have ha_cont : ContinuousOn a (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((ha_hol i j).continuousOn hβ).mono subset_closure
  obtain ⟨Lg, hLg_ae, hLg_norm⟩ :=
    exists_lp_strongNonDivergenceOp_sub_coeff_sb (a₁ := a) (a₂ := 0)
      (hlam.trans_le hlamLam).le ha_cont continuousOn_const
      (fun x hx i j ↦ by simpa using ha_ell.abs_apply_le hx i j) g
  have hLg_eq : strongNonDivergenceOp a 0 0 g =ᵐ[volume.restrict Omega]
      (Lg : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [hLg_ae] with x hx
    have h0 : strongNonDivergenceOp (0 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        0 0 g x = 0 := by simp [strongNonDivergenceOp_apply]
    rw [h0, sub_zero] at hx; exact hx.symm
  have hsub_pde : strongNonDivergenceOp a 0 0 (u - g) =ᵐ[volume.restrict Omega]
      ((f - Lg : Lp ℝ p (volume.restrict Omega)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [strongNonDivergenceOp_sub_zero_ae_sb a u g, heq, hLg_eq,
      Lp.coeFn_sub f Lg] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, Pi.sub_apply]
  have hdiff := hC₀ a ha_ell ha_hol (u - g) (f - Lg) hug hsub_pde
  have h1 : C₀ * ‖f - Lg‖ ≤ C₀ * ‖f‖ + C₀ * M_op * ‖g‖ :=
    (mul_le_mul_of_nonneg_left (show ‖f - Lg‖ ≤ ‖f‖ + M_op * ‖g‖ by
      linarith [norm_sub_le f Lg]) hC₀_pos.le).trans_eq (by ring)
  have hu_le : ‖u‖ ≤ ‖u - g‖ + ‖g‖ := by
    simpa [sub_add_cancel] using norm_add_le (u - g) g
  linarith [mul_le_mul_of_nonneg_right (le_max_left C₀ (C₀ * M_op + 1)) (norm_nonneg f),
    mul_le_mul_of_nonneg_right (le_max_right C₀ (C₀ * M_op + 1)) (norm_nonneg g)]

/-- **Standard Lean axioms uniform `W^{2,p}` perturbation stability across varying uniformly
  elliptic
`C^{0,β}` coefficient matrices.** -/
theorem calderonZygmund_uniform_holder_w2p_stability_sb
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {lam Lam K : ℝ} {β : ℝ≥0} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ : 0 < β)
    (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a₁ a₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        {δ : ℝ}, 0 ≤ δ →
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a₁ lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a₁ x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ContinuousOn a₂ (Omega : Set (EuclideanSpace ℝ (Fin n))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ∀ i j : Fin n,
          |a₁ x i j - a₂ x i j| ≤ δ) →
        ∀ (u₁ u₂ : Wkp volume Omega p 2)
          (f₁ f₂ : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace (u₁ - u₂) →
          strongNonDivergenceOp a₁ 0 0 u₁ =ᵐ[volume.restrict Omega] f₁ →
          strongNonDivergenceOp a₂ 0 0 u₂ =ᵐ[volume.restrict Omega] f₂ →
          ‖u₁ - u₂‖ ≤ C * (‖f₁ - f₂‖ + (n : ℝ) ^ 2 * δ * ‖u₂‖) := by
  obtain ⟨C, hC, hhom, _⟩ := calderonZygmund_uniform_holder_w2p_estimate_sb hn hp hp_top hΩ
    hlam hlamLam hβ hK
  refine ⟨C, hC, fun a₁ a₂ {δ} hδ ha₁_ell ha₁_hol ha₂_cont hdiff
      u₁ u₂ f₁ f₂ hu12 heq₁ heq₂ ↦ ?_⟩
  have ha₁_cont : ContinuousOn a₁ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((ha₁_hol i j).continuousOn hβ).mono subset_closure
  obtain ⟨d, hd_ae, hd_norm⟩ :=
    exists_lp_strongNonDivergenceOp_sub_coeff_sb hδ ha₂_cont ha₁_cont
      (fun x hx i j ↦ by rw [abs_sub_comm]; exact hdiff x hx i j) u₂
  have hpde : strongNonDivergenceOp a₁ 0 0 (u₁ - u₂) =ᵐ[volume.restrict Omega]
      ((f₁ - f₂ + d : Lp ℝ p (volume.restrict Omega)) :
        EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [strongNonDivergenceOp_sub_zero_ae_sb a₁ u₁ u₂, heq₁, heq₂, hd_ae,
      Lp.coeFn_add (f₁ - f₂) d, Lp.coeFn_sub f₁ f₂] with x h1 h2 h3 h4 h5 h6
    rw [h5, Pi.add_apply, h6, Pi.sub_apply, h1, h2, ← h3, h4]; ring
  calc ‖u₁ - u₂‖ ≤ C * ‖f₁ - f₂ + d‖ :=
        hhom a₁ ha₁_ell ha₁_hol (u₁ - u₂) (f₁ - f₂ + d) hu12 hpde
    _ ≤ C * (‖f₁ - f₂‖ + ‖d‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hC.le
    _ ≤ C * (‖f₁ - f₂‖ + (n : ℝ) ^ 2 * δ * ‖u₂‖) := by gcongr

end TauCeti.PDE

end
