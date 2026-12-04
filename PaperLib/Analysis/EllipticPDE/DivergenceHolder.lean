/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.Liouville

import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic

/-!
# Interior De Giorgi--Nash--Moser Regularity and Constant-Coefficient Base Cases

This file extends `PaperLib.Analysis.EllipticPDE.Liouville` with quantitative interior
De Giorgi--Nash--Moser $C^{0,\alpha}$ regularity and pointwise local $L^\infty$ boundedness for
locally $H^1$ weak divergence solutions of $-\mathrm{div}(a \nabla u) = 0$ with measurable bounded
uniformly elliptic coefficients, together with constant-coefficient 1D and arbitrary-dimensional
harmonic affine solutions exhibiting explicit Lipschitz constants and Harnack ratios under standard
Lean axioms.

## Main declarations

* `PaperLib.PDE.IsLocallyWeakSolution.exists_holderOnWith_preciseRepresentative_closedBall`,
  `PaperLib.PDE.IsLocallyWeakSolution.exists_holderOnWith_preciseRepresentative_of_isCompact`, and
  `PaperLib.PDE.IsLocallyWeakSolution.exists_abs_preciseRepresentative_le_ball`: interior
  De Giorgi $C^{0,\alpha}$ and pointwise $L^\infty$ estimates for `IsLocallyWeakSolution`.
* `PaperLib.PDE.IsLocallyWeakSolution.smul_matrix`,
  `PaperLib.PDE.isLocallyWeakSolution_affine_oneDim`, and
  `PaperLib.PDE.isLocallyWeakSolution_harmonic_affine`: constant-coefficient 1D and harmonic
  affine solutions with explicit Lipschitz constants and Harnack ratios.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. 80 (1958),
  931--954.
* J. Moser, *A new proof of de Giorgi's theorem concerning the regularity problem for elliptic
  differential equations*, Comm. Pure Appl. Math. 13 (1960), 457--468.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math. 14
  (1961), 577--591.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
* E. Giusti, *Direct Methods in the Calculus of Variations*, World Scientific, 2003.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
  TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.PDE

/-! ### Interior De Giorgi--Nash--Moser $C^{0,\alpha}$ regularity and local boundedness -/

section PointwiseUpgrade

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private lemma abs_le_on_ball_of_continuousOn_of_ae_le {x₀ : EuclideanSpace ℝ ι} {r M : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f (ball x₀ r))
    (hle : ∀ᵐ z ∂mu.restrict (ball x₀ r), |f z| ≤ M) :
    ∀ z ∈ ball x₀ r, |f z| ≤ M := by
  intro z hz
  by_contra! hgt
  have hcont : ContinuousAt (fun w ↦ |f w| - M) z :=
    (hf.abs.sub continuousOn_const).continuousAt (isOpen_ball.mem_nhds hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 <| inter_mem (isOpen_ball.mem_nhds hz)
    (hcont.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.2 hgt)))
  have : NeBot (ae (mu.restrict (ball z δ))) :=
    ae_restrict_neBot.2 (isOpen_ball.measure_ne_zero mu ⟨z, mem_ball_self hδ⟩)
  obtain ⟨w, hfw, hw⟩ :=
    ((ae_restrict_of_ae_restrict_of_subset (fun w hw ↦ (hball hw).1) hle).and
      (self_mem_ae_restrict measurableSet_ball)).exists
  have h2 : 0 < |f w| - M := (hball hw).2
  linarith

end PointwiseUpgrade

section InteriorRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {lam Lam : ℝ}

/-- **Quantitative De Giorgi interior $C^{0,\alpha}$ estimate for locally $H^1$ weak solutions.**
In any finite dimension `n ≥ 0`, there exist universal `α ∈ (0, 1]` and `C > 0` depending only on
`ι`, `mu`, `lam`, and `Lam` such that for every locally $H^1$ weak divergence solution `u` of
`-div(a ∇u) = 0` on `Ω` with `a` uniformly elliptic on `Ω` and `mu`-measurable on `B_R(x₀)` where
`closedBall x₀ R ⊆ Ω`, and every concentric radius `0 < r < R`, the precise representative of `u`
is `α`-Hölder continuous on `closedBall x₀ r` with constant
`C (R - r)^(-α - n/2) ‖u‖_{L²(B_R(x₀))}`. -/
theorem IsLocallyWeakSolution.exists_holderOnWith_preciseRepresentative_closedBall :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r R : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        AEStronglyMeasurable a (mu.restrict (ball x₀ R)) →
        IsLocallyWeakSolution mu Ω a u →
        0 < r → r < R → closedBall x₀ R ⊆ Ω →
        HolderOnWith (C * (R - r) ^ (-(α : ℝ)) *
            ((R - r) ^ (-(Fintype.card ι : ℝ) / 2) *
              √(∫ y in ball x₀ R, u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu u) (closedBall x₀ r) := by
  obtain ⟨α, C₀, hα, hα1, hC₀, hhol⟩ := TauCeti.PDE.exists_holderOnWith_preciseRepresentative
    (ι := ι) (mu := mu) (lam := lam) (Lam := Lam)
  set C : ℝ := C₀ * (2 : ℝ) ^ (α : ℝ) * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)
  refine ⟨α, C, hα, hα1, by positivity, ?_⟩
  intro Ω a u x₀ r R h ha hu hr hrR hball
  have hRr : 0 < R - r := sub_pos.2 hrR
  have hball_open : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  obtain ⟨w, hw, heq⟩ := (isLocallyWeakSolution_iff.1 hu) x₀ R (hr.trans hrR) hball
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have hcthick : cthickening ((R - r) / 2) (closedBall x₀ r) ⊆ (B : Set (EuclideanSpace ℝ ι)) := by
    rw [(isCompact_closedBall x₀ r).cthickening_eq_biUnion_closedBall (half_pos hRr).le]
    refine iUnion₂_subset fun z hz y hy ↦ mem_ball.2 ?_
    rw [mem_closedBall] at hz hy
    linarith [dist_triangle y z x₀]
  have hw_hol := hhol (Omega := B) (h.mono_set hball_open) ha heq (half_pos hRr) hcthick
  dsimp only [B, Opens.coe_mk] at hw_hol
  have hint : ∫ y in ball x₀ R, W1p.value w y ^ 2 ∂mu = ∫ y in ball x₀ R, u y ^ 2 ∂mu :=
    integral_congr_ae (hw.mono fun _ hy ↦ congrArg (· ^ 2) hy)
  have hconst : C₀ * ((R - r) / 2) ^ (-(α : ℝ)) *
      (((R - r) / 2) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, W1p.value w y ^ 2 ∂mu)) =
      C * (R - r) ^ (-(α : ℝ)) *
        ((R - r) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, u y ^ 2 ∂mu)) := by
    rw [hint, Real.div_rpow hRr.le zero_le_two, Real.div_rpow hRr.le zero_le_two,
      Real.rpow_neg zero_le_two, neg_div, Real.rpow_neg zero_le_two]
    simp only [C, div_inv_eq_mul]; ring
  rw [hconst] at hw_hol
  have hpr_eq : EqOn (preciseRepresentative mu (W1p.value w)) (preciseRepresentative mu u)
      (closedBall x₀ r) := fun y hy ↦
    preciseRepresentative_congr_ae_nhds (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hy)) hw
  intro x hx y hy
  rw [← hpr_eq hx, ← hpr_eq hy]
  exact hw_hol x hx y hy

/-- **Interior De Giorgi Hölder continuity on compact sets for locally $H^1$ weak solutions.**
In every finite dimension `n`, there exists a universal exponent `α ∈ (0, 1]` depending only on
`ι`, `mu`, `lam`, and `Lam` such that for every open set `Ω`, uniformly elliptic ball-measurable
coefficient field `a`, locally $H^1$ weak divergence solution `u` on `Ω`, and compact subset
`K ⊆ Ω`, the precise representative of `u` is `α`-Hölder continuous on `K`. -/
theorem IsLocallyWeakSolution.exists_holderOnWith_preciseRepresentative_of_isCompact :
    ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
      ∀ {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {u : EuclideanSpace ℝ ι → ℝ} {K : Set (EuclideanSpace ℝ ι)},
        IsOpen Ω →
        UniformlyEllipticOn Ω a lam Lam →
        (∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω →
          AEStronglyMeasurable a (mu.restrict (ball x₀ R))) →
        IsLocallyWeakSolution mu Ω a u →
        IsCompact K → K ⊆ Ω →
        ∃ C : ℝ≥0, HolderOnWith C α (preciseRepresentative mu u) K := by
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    let : IsEmpty ι := hEmpty
    exact ⟨1, zero_lt_one, le_rfl, fun _ _ _ _ _ _ ↦
      ⟨0, Set.subsingleton_of_subsingleton.holderOnWith 0 1 _⟩⟩
  | inr hNonempty =>
    let : Nonempty ι := hNonempty
    obtain ⟨α, C₀, hα, hα1, -, hball_hol⟩ :=
      IsLocallyWeakSolution.exists_holderOnWith_preciseRepresentative_closedBall
        (ι := ι) (mu := mu) (lam := lam) (Lam := Lam)
    refine ⟨α, hα, hα1, ?_⟩
    intro Ω a u K hΩ h ha hu hK hKΩ
    obtain ⟨R₀, hR₀, hR₀K⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
    set δ := R₀ / 4 with hδ_def
    have hδ : 0 < δ := by positivity
    obtain ⟨s, hsK, hs_fin, hscov⟩ := hK.elim_finite_subcover_image
      (fun _ _ ↦ isOpen_ball) (fun x hx ↦ mem_biUnion hx (mem_ball_self hδ))
    let sf : Finset (EuclideanSpace ℝ ι) := hs_fin.toFinset
    have hclosed_sub : ∀ x ∈ K, closedBall x R₀ ⊆ Ω := fun x hx ↦
      (closedBall_subset_cthickening hx R₀).trans hR₀K
    set localC : EuclideanSpace ℝ ι → ℝ≥0 := fun x ↦
      (C₀ * (R₀ - R₀ / 2) ^ (-(α : ℝ)) *
        ((R₀ - R₀ / 2) ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ y in ball x R₀, u y ^ 2 ∂mu))).toNNReal
    have hloc : ∀ x ∈ K,
        HolderOnWith (localC x) α (preciseRepresentative mu u) (closedBall x (R₀ / 2)) :=
      fun x hx ↦ hball_hol h (ha x R₀ hR₀ (hclosed_sub x hx)) hu (half_pos hR₀)
        (half_lt_self hR₀) (hclosed_sub x hx)
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn
      ((hu.continuousOn_preciseRepresentative hΩ h ha).mono hKΩ)).isBounded.subset_closedBall 0
    set M' : ℝ := max M 0
    have hM' : ∀ x ∈ K, |preciseRepresentative mu u x| ≤ M' := fun x hx ↦
      (Real.norm_eq_abs _ ▸ mem_closedBall_zero_iff.1 (hM ⟨x, hx, rfl⟩)).trans (le_max_left M 0)
    set C_glob : ℝ≥0 := max (sf.sup localC) (2 * M' / δ ^ (α : ℝ)).toNNReal
    refine ⟨C_glob, fun x hx y hy ↦ ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.1 (hscov hx)
      have hxB : x ∈ closedBall z (R₀ / 2) :=
        mem_closedBall.2 (by linarith [mem_ball.1 hxz, hδ_def])
      have hyB : y ∈ closedBall z (R₀ / 2) :=
        mem_closedBall.2 (by linarith [dist_triangle y x z, dist_comm x y, mem_ball.1 hxz, hδ_def])
      refine (hloc z (hsK hzs) x hxB y hyB).trans <| mul_le_mul_of_nonneg_right
        (ENNReal.coe_le_coe.2 ((Finset.le_sup (hs_fin.mem_toFinset.2 hzs)).trans (le_max_left _ _)))
        (by positivity)
    · push Not at hxy
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdist_u :
          dist (preciseRepresentative mu u x) (preciseRepresentative mu u y) ≤ 2 * M' := by
        rw [Real.dist_eq, abs_le]
        have hx' := abs_le.1 (hM' x hx)
        have hy' := abs_le.1 (hM' y hy)
        constructor <;> linarith
      have hCfar_le : 2 * M' / δ ^ (α : ℝ) ≤ (C_glob : ℝ) :=
        (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_right _ _))
      calc dist (preciseRepresentative mu u x) (preciseRepresentative mu u y)
          ≤ 2 * M' := hdist_u
        _ = (2 * M' / δ ^ (α : ℝ)) * δ ^ (α : ℝ) :=
            (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne').symm
        _ ≤ (C_glob : ℝ) * dist x y ^ (α : ℝ) :=
            mul_le_mul hCfar_le (Real.rpow_le_rpow hδ.le hxy (NNReal.coe_nonneg α))
              (Real.rpow_nonneg hδ.le _) (NNReal.coe_nonneg _)

/-- **Pointwise De Giorgi interior local $L^\infty$ bound for locally $H^1$ weak solutions.**
In dimension `n ≥ 1`, there exists a universal constant `D > 0` depending only on `ι`, `mu`,
`lam`, and `Lam` such that for every locally $H^1$ weak divergence solution `u` of
`-div(a ∇u) = 0` on `Ω` with `a` uniformly elliptic on `Ω` and `mu`-measurable on `B_R(x₀)` where
`closedBall x₀ R ⊆ Ω` (`R > 0`), the continuous precise representative satisfies
`|ũ(x)| ≤ D R^(-n/2) (∫_{B_R(x₀)} u²)^{1/2}` at every point `x ∈ B_{R/2}(x₀)`. -/
theorem IsLocallyWeakSolution.exists_abs_preciseRepresentative_le_ball [Nonempty ι] :
    ∃ D : ℝ, 0 < D ∧
      ∀ {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        AEStronglyMeasurable a (mu.restrict (ball x₀ R)) →
        IsLocallyWeakSolution mu Ω a u →
        0 < R → closedBall x₀ R ⊆ Ω →
        ∀ x ∈ ball x₀ (R / 2),
          |preciseRepresentative mu u x| ≤ D * R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ := TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral
    (ι := ι) (mu := mu) (lam := lam) (Lam := Lam)
  refine ⟨D, hD, ?_⟩
  intro Ω a u x₀ R h ha hu hR hball
  have hball_open : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  obtain ⟨w, hw, heq⟩ := (isLocallyWeakSolution_iff.1 hu) x₀ R hR hball
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have hae_w := hbound (Omega := B) (h.mono_set hball_open) ha heq hR subset_rfl
  have hint : ∫ y in ball x₀ R, W1p.value w y ^ 2 ∂mu = ∫ y in ball x₀ R, u y ^ 2 ∂mu :=
    integral_congr_ae (hw.mono fun _ hy ↦ congrArg (· ^ 2) hy)
  have hcont : ContinuousOn (preciseRepresentative mu u) (ball x₀ R) :=
    (hu.mono hball_open).continuousOn_preciseRepresentative isOpen_ball (h.mono_set hball_open)
      (fun _ _ _ hsub ↦ ha.mono_measure
        (Measure.restrict_mono (ball_subset_closedBall.trans hsub) le_rfl))
  have hhalf : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  refine abs_le_on_ball_of_continuousOn_of_ae_le (mu := mu) (hcont.mono hhalf) ?_
  filter_upwards [hae_w, ae_restrict_of_ae_restrict_of_subset hhalf
    (hw.trans ((hu.mono hball_open).ae_eq_preciseRepresentative isOpen_ball))] with z hzw hzeq
  rwa [← hzeq, ← hint]

end InteriorRegularity

/-! ### Constant-coefficient 1D and harmonic affine base-case witnesses -/

section BaseCases

/-- Scaling the coefficient matrix field `a` by any real constant `a₀` preserves locally $H^1$ weak
divergence solutions. -/
theorem IsLocallyWeakSolution.smul_matrix {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (hu : IsLocallyWeakSolution mu Ω a u) (a₀ : ℝ) :
    IsLocallyWeakSolution mu Ω (fun x ↦ a₀ • a x) u := by
  rw [isLocallyWeakSolution_iff] at hu ⊢
  intro x₀ R hR hsub
  obtain ⟨w, hw, heq⟩ := hu x₀ R hR hsub
  refine ⟨w, hw, fun v ↦ ?_⟩
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hsmul : ∫ x in (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)),
      matrixBilinearForm (a₀ • a x) (W1p.gradient (v : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) x)
        (W1p.gradient w x) ∂mu =
      a₀ * energyFormH1 a 0 0 w (v : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) := by
    rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul]
    exact congrArg _ (funext fun x ↦ matrixBilinearForm_smul_apply a₀ (a x) _ _)
  rw [hsmul, heq v, mul_zero]

/-- **Harmonic affine solution in arbitrary finite dimension.** For any vector `e ∈ ℝⁿ`, constant
`c ∈ ℝ`, and radius `R > 0` with `‖e‖ R < c`, `u(x) = ⟪e, x⟫_ℝ + c` is a global locally $H^1$ weak
harmonic solution (`a ≡ 1`), coincides with its precise representative, satisfies
`HolderWith ‖e‖₊ 1 u`, is positive on `B_R(0)`, and obeys the Harnack ratio
`(c + ‖e‖ R) / (c - ‖e‖ R)` on `B_R(0)`. -/
theorem isLocallyWeakSolution_harmonic_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : EuclideanSpace ℝ ι) {c R : ℝ} (hR : 0 < R) (hpos : ‖e‖ * R < c) :
    let u : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪e, x⟫_ℝ + c
    IsLocallyWeakSolution volume Set.univ (fun _ ↦ (1 : Matrix ι ι ℝ)) u ∧
      preciseRepresentative volume u = u ∧
      HolderWith ‖e‖₊ 1 u ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R, ∀ y ∈ ball (0 : EuclideanSpace ℝ ι) R,
        0 < u x ∧ u y ≤ ((c + ‖e‖ * R) / (c - ‖e‖ * R)) * u x) ∧
      sSup (u '' ball (0 : EuclideanSpace ℝ ι) R) ≤
        ((c + ‖e‖ * R) / (c - ‖e‖ * R)) * sInf (u '' ball (0 : EuclideanSpace ℝ ι) R) := by
  intro u
  have hu_cont : Continuous u := (innerSL ℝ e).continuous.add continuous_const
  have hu_hol : HolderWith ‖e‖₊ 1 u := fun x y ↦ by
    rw [NNReal.coe_one, ENNReal.rpow_one, edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, coe_nnNorm, dist_eq_norm, show u x - u y = ⟪e, x - y⟫_ℝ by
      simp [u, inner_sub_right]]
    exact abs_real_inner_le_norm e (x - y)
  have hdenom : 0 < c - ‖e‖ * R := sub_pos.2 hpos
  have hnum_nonneg : 0 ≤ c + ‖e‖ * R := by nlinarith [norm_nonneg e]
  have hbounds : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) R,
      c - ‖e‖ * R ≤ u x ∧ u x ≤ c + ‖e‖ * R := fun x hx ↦ by
    have hcs := abs_le.1 ((abs_real_inner_le_norm e x).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le (norm_nonneg e)))
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  refine ⟨(isLocallyWeakSolution_inner_const e).add_const c,
    preciseRepresentative_eq_self_of_continuous hu_cont.locallyIntegrable hu_cont, hu_hol,
    fun x hx y hy ↦ ⟨lt_of_lt_of_le hdenom (hbounds x hx).1, ?_⟩, ?_⟩
  · calc u y ≤ c + ‖e‖ * R := (hbounds y hy).2
      _ = ((c + ‖e‖ * R) / (c - ‖e‖ * R)) * (c - ‖e‖ * R) := (div_mul_cancel₀ _ hdenom.ne').symm
      _ ≤ ((c + ‖e‖ * R) / (c - ‖e‖ * R)) * u x :=
          mul_le_mul_of_nonneg_left (hbounds x hx).1 (div_nonneg hnum_nonneg hdenom.le)
  · have hne : (u '' ball (0 : EuclideanSpace ℝ ι) R).Nonempty := ⟨u 0, 0, mem_ball_self hR, rfl⟩
    calc sSup (u '' ball (0 : EuclideanSpace ℝ ι) R)
        ≤ c + ‖e‖ * R := csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; exact (hbounds y hy).2)
      _ = ((c + ‖e‖ * R) / (c - ‖e‖ * R)) * (c - ‖e‖ * R) := (div_mul_cancel₀ _ hdenom.ne').symm
      _ ≤ ((c + ‖e‖ * R) / (c - ‖e‖ * R)) * sInf (u '' ball (0 : EuclideanSpace ℝ ι) R) :=
          mul_le_mul_of_nonneg_left
            (le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact (hbounds x hx).1))
            (div_nonneg hnum_nonneg hdenom.le)

/-- **One-dimensional constant-coefficient affine solution.** On `ℝ¹` with constant positive scalar
matrix `a(x) = a₀ • 1` (`0 < a₀`), every affine function `u(x) = m * x 0 + c` with `|m| R < c`
(`R > 0`) is a locally $H^1$ weak divergence solution for `a`, equals its precise representative,
satisfies `HolderWith ‖m‖₊ 1 u`, and obeys the Harnack ratio `(c + |m| R) / (c - |m| R)` on
`B_R(0)`. -/
theorem isLocallyWeakSolution_affine_oneDim {a₀ m c R : ℝ} (ha₀ : 0 < a₀) (hR : 0 < R)
    (hpos : |m| * R < c) :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ m * x 0 + c
    UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ a₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) a₀ a₀ ∧
      IsLocallyWeakSolution volume Set.univ (fun _ ↦ a₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) u ∧
      preciseRepresentative volume u = u ∧
      HolderWith ‖m‖₊ 1 u ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R,
          0 < u x ∧ u y ≤ ((c + |m| * R) / (c - |m| * R)) * u x) ∧
      sSup (u '' ball (0 : EuclideanSpace ℝ (Fin 1)) R) ≤
        ((c + |m| * R) / (c - |m| * R)) * sInf (u '' ball (0 : EuclideanSpace ℝ (Fin 1)) R) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 m
  have he_norm : ‖e‖ = |m| := by simp [e, Real.norm_eq_abs]
  have he_nnnorm : ‖e‖₊ = ‖m‖₊ := by ext; simp [e]
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪e, x⟫_ℝ + c) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ m * x 0 + c :=
    funext fun x ↦ by simp [e, EuclideanSpace.inner_single_left]
  obtain ⟨hsol, hpr, hhol, hpt, hratio⟩ :=
    isLocallyWeakSolution_harmonic_affine e hR (he_norm.symm ▸ hpos)
  rw [hu_eq] at hsol hpr hhol hpt hratio
  rw [he_nnnorm] at hhol
  rw [he_norm] at hpt hratio
  exact ⟨uniformlyEllipticOn_const_smul_one Set.univ ha₀ le_rfl le_rfl,
    hsol.smul_matrix a₀, hpr, hhol, hpt, hratio⟩

end BaseCases

end PaperLib.PDE

end
