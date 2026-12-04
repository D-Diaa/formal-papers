module

public import PaperLib.Dynamics.AubryMather.TonelliRegularity
public import PaperLib.Dynamics.AubryMather.ViscosityCell

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Action Kernel Regularity and Weak KAM–Viscosity Equivalence

Regularity of the minimal action kernel `Dynamics.minimalAction` for periodic `C²` Tonelli
Lagrangians on `EuclideanSpace ℝ (Fin d)` and Fathi's equivalence between periodic viscosity
solutions of the Hamilton–Jacobi cell equation and fixed points of the backward Lax–Oleinik
semigroup:

- Identification of `Dynamics.backwardLaxOleinik` with the min-plus convolution against
  `Dynamics.minimalAction` (`IsTonelliLagrangian.backwardLaxOleinik_eq_iInf_minimalAction`).
- Uniform semiconcavity, uniform Lipschitz continuity on bounded velocity cones, joint continuity,
  and quadratic short-time discrete-action approximation for `Dynamics.minimalAction`.
- Fathi's equivalence between `Dynamics.IsPeriodicViscosityCellSolution` and backward Lax–Oleinik
  invariance (`IsTonelliHamiltonian.isPeriodicViscosityCellSolution_iff_backwardLaxOleinik`),
  yielding uniqueness of Mañé's critical value / effective Hamiltonian
  (`IsTonelliHamiltonian.eq_of_isPeriodicViscosityCellSolution`).

## Main declarations

- `Dynamics.IsTonelliLagrangian.backwardLaxOleinik_eq_iInf_minimalAction`: representation of
  `backwardLaxOleinik L t u y` as `⨅ x, (u x + minimalAction L t x y)`.
- `Dynamics.IsTonelliLagrangian.minimalAction_uniform_semiconcave`: uniform `O(τ⁻¹)` semiconcavity
  of `minimalAction L τ` in each endpoint on bounded velocity cones for `τ ∈ (0, 1]`.
- `Dynamics.IsTonelliLagrangian.minimalAction_uniform_lipschitz`: uniform Lipschitz continuity of
  `minimalAction L τ` in each endpoint on bounded velocity cones for `τ ∈ (0, 1]`.
- `Dynamics.IsTonelliLagrangian.minimalAction_continuous`: joint continuity of
  `(x, y) ↦ minimalAction L τ x y` for every `τ > 0`.
- `Dynamics.IsTonelliLagrangian.minimalAction_sub_discrete_le`: uniform `O(τ²)` comparison between
  `minimalAction L τ x y` and the discrete action `τ * L (x, τ⁻¹ • (y - x))`.
- `Dynamics.IsTonelliHamiltonian.isPeriodicViscosityCellSolution_iff_backwardLaxOleinik`: Fathi's
  equivalence between periodic viscosity cell solutions and backward Lax–Oleinik invariance.
- `Dynamics.IsTonelliHamiltonian.eq_of_isPeriodicViscosityCellSolution`: uniqueness of the
  effective Hamiltonian / Mañé critical constant `c`.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-! ### Action kernel representation, semiconcavity, Lipschitz, continuity, and discretization -/

section ActionKernel

variable {d : ℕ} {L : 𝔼 d × 𝔼 d → ℝ}

/-- Representation of the backward Lax–Oleinik semigroup as the infimal convolution of `u` with
the variational minimal action `Dynamics.minimalAction`. -/
theorem IsTonelliLagrangian.backwardLaxOleinik_eq_iInf_minimalAction (hL : IsTonelliLagrangian L)
    {t : ℝ} (ht : 0 < t) {u : 𝔼 d → ℝ} (hu : BddBelow (Set.range u)) (y : 𝔼 d) :
    backwardLaxOleinik L t u y = ⨅ x : 𝔼 d, (u x + minimalAction L t x y) := by
  have hbdd : BddBelow (Set.range fun x : 𝔼 d ↦ u x + minimalAction L t x y) := by
    obtain ⟨bu, hbu⟩ := hu
    obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
    refine ⟨bu + t * m₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact add_le_add (hbu ⟨x, rfl⟩) (hL.mul_le_minimalAction ht hm₀ x y)
  rw [backwardLaxOleinik_of_pos ht]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun x ↦ ?_
    obtain ⟨γ, hγ_adm, hγ_cd2, hγ_min⟩ := hL.exists_c2_minimizer ht x y
    have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 t :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (by rw [uIcc_of_le ht.le]; exact hγ_cd2.of_le (by norm_num))
    refine csInf_le
      (bddBelow_laxOleinikActionSet hL.contDiff.continuous hL.exists_lower_bound hu ht.le y) ?_
    exact ⟨γ, hγ_pw, hγ_adm.2.2.1, by rw [hγ_adm.2.1, hγ_min]⟩
  · refine le_csInf (nonempty_laxOleinikActionSet L u t y) ?_
    rintro _ ⟨γ, hγ_pw, hγ_end, rfl⟩
    have hγ_adm : IsAdmissibleActionCurve L t (γ 0) y γ :=
      hγ_end ▸ isAdmissibleActionCurve_of_isPiecewiseC1On hL hγ_pw
    exact (ciInf_le hbdd (γ 0)).trans
      (add_le_add le_rfl (hL.minimalAction_le_integral_of_isAdmissibleActionCurve ht hγ_adm))

private lemma abs_sub_le_of_fderiv_bound {f : 𝔼 d × 𝔼 d → ℝ} (hf : ContDiff ℝ 2 f)
    {z w : 𝔼 d × 𝔼 d} {B : ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (z + s • w)‖ ≤ B) :
    |f (z + w) - f z| ≤ B * ‖w‖ := by
  let g : ℝ → ℝ := fun s ↦ f (z + s • w)
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ z + r • w) w s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add z
  have hg : ∀ s : ℝ, HasDerivAt g (fderiv ℝ f (z + s • w) w) s := fun s ↦
    ((hf.differentiable (by norm_num)) (z + s • w)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1) (f := g)
    (f' := fun s ↦ fderiv ℝ f (z + s • w) w) (C := B * ‖w‖) (x := 0) (y := 1)
    (fun s _ ↦ (hg s).hasDerivWithinAt)
    (fun s hs ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg w)))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [g, Real.norm_eq_abs] using hmvt

private lemma second_diff_le_of_iteratedFDeriv_bound {f : 𝔼 d × 𝔼 d → ℝ} (hf : ContDiff ℝ 2 f)
    {z w : 𝔼 d × 𝔼 d} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc (-1 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (z + s • w)‖ ≤ B) :
    f (z + w) + f (z - w) - 2 * f z ≤ 2 * B * ‖w‖ ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ f (z + s • w)
  let ψ : ℝ → ℝ := fun s ↦ fderiv ℝ f (z + s • w) w
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ z + r • w) w s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add z
  have hφ : ∀ s : ℝ, HasDerivAt φ (ψ s) s := fun s ↦
    ((hf.differentiable (by norm_num)) (z + s • w)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hψ : ∀ s : ℝ, HasDerivAt ψ (iteratedFDeriv ℝ 2 f (z + s • w) ![w, w]) s := fun s ↦ by
    have h1 := (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
      (z + s • w)).hasFDerivAt.comp_hasDerivAt s (hline s)
    exact (h1.clm_apply (hasDerivAt_const s w)).congr_deriv (by simp [iteratedFDeriv_two_apply])
  have hψ_diff : ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ s - ψ (-s)‖ ≤ 2 * B * ‖w‖ ^ 2 := fun s hs ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-1 : ℝ) 1) (f := ψ)
      (f' := fun r ↦ iteratedFDeriv ℝ 2 f (z + r • w) ![w, w]) (C := B * ‖w‖ ^ 2)
      (x := -s) (y := s)
      (fun r _ ↦ (hψ r).hasDerivWithinAt)
      (fun r hr ↦ by
        have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f (z + r • w)) ![w, w]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hle
        calc ‖iteratedFDeriv ℝ 2 f (z + r • w) ![w, w]‖
            ≤ ‖iteratedFDeriv ℝ 2 f (z + r • w)‖ * ‖w‖ * ‖w‖ := by
              simpa only [mul_assoc] using hle
          _ ≤ B * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg w)) (norm_nonneg w)
          _ = B * ‖w‖ ^ 2 := by ring)
      (convex_Icc (-1) 1) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs.1], hs.2⟩
    have hnorm : ‖s - -s‖ ≤ 2 := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    exact hmvt.trans (by nlinarith [mul_nonneg hB (sq_nonneg ‖w‖)])
  let g : ℝ → ℝ := fun s ↦ φ s + φ (-s)
  have hg : ∀ s : ℝ, HasDerivAt g (ψ s - ψ (-s)) s := fun s ↦ by
    have hneg : HasDerivAt (fun r : ℝ ↦ φ (-r)) (-ψ (-s)) s := by
      simpa only [Function.comp_def, mul_neg_one, neg_mul, one_mul] using
        (hφ (-s)).comp s (hasDerivAt_neg s)
    exact ((hφ s).add hneg).congr_deriv (by ring)
  have hmvt_g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1) (f := g)
    (f' := fun s ↦ ψ s - ψ (-s)) (C := 2 * B * ‖w‖ ^ 2) (x := 0) (y := 1)
    (fun s _ ↦ (hg s).hasDerivWithinAt) hψ_diff (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hval : g 1 - g 0 = f (z + w) + f (z - w) - 2 * f z := by
    simp only [g, φ, one_smul, neg_smul, zero_smul, neg_zero, add_zero, sub_eq_add_neg]; ring
  rw [hval, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hmvt_g
  exact (le_abs_self _).trans hmvt_g

private lemma isAdmissibleActionCurve_add_affine (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) {x y : 𝔼 d} {γ : ℝ → 𝔼 d}
    (hγ : IsAdmissibleActionCurve L τ x y γ) (hcd : ContDiffOn ℝ 2 γ (Icc 0 τ))
    (a b : ℝ) (h : 𝔼 d) :
    IsAdmissibleActionCurve L τ (x + b • h) (y + (a * τ + b) • h)
      (fun t ↦ γ t + (a * t + b) • h) ∧
    ∀ t ∈ Ioo 0 τ, deriv (fun s ↦ γ s + (a * s + b) • h) t = deriv γ t + a • h := by
  have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 τ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      (by rw [uIcc_of_le hτ.le]; exact hcd.of_le (by norm_num))
  have haff_pw : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ (a * t + b) • h) 0 τ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      (((contDiff_const.mul contDiff_id).add contDiff_const).smul contDiff_const).contDiffOn
  have hadm := isAdmissibleActionCurve_of_isPiecewiseC1On hL (hγ_pw.add haff_pw)
  simp only [mul_zero, zero_add, hγ.2.1, hγ.2.2.1] at hadm
  refine ⟨hadm, fun t ht ↦ ?_⟩
  have hγd : DifferentiableAt ℝ γ t :=
    (hcd.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hlin : HasDerivAt (fun s : ℝ ↦ (a * s + b) • h) (a • h) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul a).add_const b).smul_const h
  exact (hγd.hasDerivAt.add hlin).deriv

private lemma minimalAction_second_diff_affine (hL : IsTonelliLagrangian L)
    {R M B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ {τ : ℝ}, 0 < τ → ∀ {x y : 𝔼 d}, ‖y - x‖ ≤ τ * R →
      ∀ {γ : ℝ → 𝔼 d}, IsAdmissibleActionCurve L τ x y γ →
        (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y →
        ContDiffOn ℝ 2 γ (Icc 0 τ) ∧ ∀ t ∈ Ioo 0 τ, ‖deriv γ t‖ ≤ M)
    (hB_bound : ∀ q v : 𝔼 d, ‖v‖ ≤ M + R → ‖iteratedFDeriv ℝ 2 L (q, v)‖ ≤ B)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {x y h : 𝔼 d} (hxy : ‖y - x‖ ≤ τ * R) (hh : ‖h‖ ≤ τ * R)
    {a b : ℝ} (ha : |a| = τ⁻¹) (hab : ∀ t ∈ Ioo 0 τ, |a * t + b| ≤ 1) :
    minimalAction L τ (x + b • h) (y + (a * τ + b) • h) +
      minimalAction L τ (x - b • h) (y - (a * τ + b) • h) -
      2 * minimalAction L τ x y ≤ (2 * B / τ) * ‖h‖ ^ 2 := by
  have hτ_pos : 0 < τ := hτ.1
  obtain ⟨γ, hγ_adm, hγ_min⟩ := hL.exists_isAdmissibleActionCurve_eq_minimalAction hτ_pos x y
  obtain ⟨hγ_cd2, hγ_v⟩ := hM hτ_pos hxy hγ_adm hγ_min
  obtain ⟨hη1_adm, hη1_d⟩ := isAdmissibleActionCurve_add_affine hL hτ_pos hγ_adm hγ_cd2 a b h
  obtain ⟨hη2_adm, hη2_d⟩ := isAdmissibleActionCurve_add_affine hL hτ_pos hγ_adm hγ_cd2 (-a) (-b) h
  have hη2_adm' : IsAdmissibleActionCurve L τ (x - b • h) (y - (a * τ + b) • h)
      (fun t ↦ γ t + (-a * t + -b) • h) := by
    have hx' : x + (-b) • h = x - b • h := by rw [neg_smul, sub_eq_add_neg]
    have hy' : y + (-a * τ + -b) • h = y - (a * τ + b) • h := by
      rw [neg_mul, ← neg_add, neg_smul, sub_eq_add_neg]
    rwa [hx', hy'] at hη2_adm
  have h1 := hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ_pos hη1_adm
  have h2 := hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ_pos hη2_adm'
  have hint_comb :
      (∫ t in (0 : ℝ)..τ, L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t)) +
      (∫ t in (0 : ℝ)..τ, L (γ t + (-a * t + -b) • h, deriv (fun s ↦ γ s + (-a * s + -b) • h) t)) -
      2 * (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) =
      ∫ t in (0 : ℝ)..τ,
        (L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t) +
         L (γ t + (-a * t + -b) • h, deriv (fun s ↦ γ s + (-a * s + -b) • h) t) -
         2 * L (γ t, deriv γ t)) := by
    rw [← intervalIntegral.integral_add hη1_adm.2.2.2 hη2_adm'.2.2.2,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hη1_adm.2.2.2.add hη2_adm'.2.2.2)
        (hγ_adm.2.2.2.const_mul 2)]
  have hae_le : ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t) +
      L (γ t + (-a * t + -b) • h, deriv (fun s ↦ γ s + (-a * s + -b) • h) t) -
      2 * L (γ t, deriv γ t) ≤ 2 * B * (τ⁻¹ * ‖h‖) ^ 2 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff],
      show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff]] with t hne0 hneτ ht
    have ht_ioo : t ∈ Ioo 0 τ := ⟨lt_of_le_of_ne ht.1 (Ne.symm hne0), lt_of_le_of_ne ht.2 hneτ⟩
    rw [hη1_d t ht_ioo, hη2_d t ht_ioo]
    set w : 𝔼 d × 𝔼 d := ((a * t + b) • h, a • h)
    have hw_sub : (γ t + (-a * t + -b) • h, deriv γ t + (-a) • h) = (γ t, deriv γ t) - w :=
      Prod.ext
        (by rw [Prod.fst_sub]; dsimp only [w]; rw [neg_mul, ← neg_add, neg_smul, sub_eq_add_neg])
        (by rw [Prod.snd_sub]; dsimp only [w]; rw [neg_smul, sub_eq_add_neg])
    rw [hw_sub]
    have hw_norm : ‖w‖ ≤ τ⁻¹ * ‖h‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [norm_smul, Real.norm_eq_abs]
        have h1_le_inv : (1 : ℝ) ≤ τ⁻¹ := (one_le_inv₀ hτ_pos).mpr hτ.2
        calc |a * t + b| * ‖h‖ ≤ 1 * ‖h‖ :=
              mul_le_mul_of_nonneg_right (hab t ht_ioo) (norm_nonneg h)
          _ ≤ τ⁻¹ * ‖h‖ := mul_le_mul_of_nonneg_right h1_le_inv (norm_nonneg h)
      · rw [norm_smul, Real.norm_eq_abs, ha]
    have hv_ball : ∀ s ∈ Icc (-1 : ℝ) 1, ‖((γ t, deriv γ t) + s • w).2‖ ≤ M + R := fun s hs ↦ by
      have hs_abs : |s| ≤ 1 := abs_le.mpr hs
      have hah : ‖a • h‖ ≤ R := by
        rw [norm_smul, Real.norm_eq_abs, ha]
        exact (inv_mul_le_iff₀ hτ_pos).mpr hh
      calc ‖deriv γ t + s • (a • h)‖ ≤ ‖deriv γ t‖ + ‖s • (a • h)‖ := norm_add_le _ _
        _ = ‖deriv γ t‖ + |s| * ‖a • h‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + 1 * R := add_le_add (hγ_v t ht_ioo)
            (mul_le_mul hs_abs hah (norm_nonneg _) zero_le_one)
        _ = M + R := by ring
    exact (second_diff_le_of_iteratedFDeriv_bound hL.contDiff hB
      (fun s hs ↦ hB_bound _ _ (hv_ball s hs))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (by positivity))
  have hint_le :
      (∫ t in (0 : ℝ)..τ,
        (L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t) +
         L (γ t + (-a * t + -b) • h, deriv (fun s ↦ γ s + (-a * s + -b) • h) t) -
         2 * L (γ t, deriv γ t))) ≤ (2 * B / τ) * ‖h‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_ae_restrict hτ_pos.le
      ((hη1_adm.2.2.2.add hη2_adm'.2.2.2).sub (hγ_adm.2.2.2.const_mul 2))
      intervalIntegrable_const hae_le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans_eq (by field_simp [hτ_pos.ne'])
  linarith [h1, h2, hγ_min, hint_comb, hint_le]

/-- **Uniform semiconcavity of the minimal action kernel**: for every `R > 0`, there exists
`C > 0` such that for all `τ ∈ (0, 1]` and `x, y, h` with `‖y - x‖ ≤ τ R` and `‖h‖ ≤ τ R`,
the symmetric second differences of `minimalAction L τ` in each endpoint are bounded above by
`(C / τ) ‖h‖²`. -/
theorem IsTonelliLagrangian.minimalAction_uniform_semiconcave (hL : IsTonelliLagrangian L)
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {τ : ℝ}, τ ∈ Ioc (0 : ℝ) 1 → ∀ x y h : 𝔼 d,
      ‖y - x‖ ≤ τ * R → ‖h‖ ≤ τ * R →
      minimalAction L τ x (y + h) + minimalAction L τ x (y - h) -
          2 * minimalAction L τ x y ≤ (C / τ) * ‖h‖ ^ 2 ∧
      minimalAction L τ (x + h) y + minimalAction L τ (x - h) y -
          2 * minimalAction L τ x y ≤ (C / τ) * ‖h‖ ^ 2 := by
  obtain ⟨M, hM_pos, hM⟩ := hL.exists_apriori_c2_bound hR
  obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_ball (R := M + R) (by positivity)
  refine ⟨2 * B + 1, by positivity, fun {τ} hτ x y h hxy hh ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ.1
  have hM' : ∀ {σ : ℝ}, 0 < σ → ∀ {a b : 𝔼 d}, ‖b - a‖ ≤ σ * R →
      ∀ {γ : ℝ → 𝔼 d}, IsAdmissibleActionCurve L σ a b γ →
        (∫ t in (0 : ℝ)..σ, L (γ t, deriv γ t)) = minimalAction L σ a b →
        ContDiffOn ℝ 2 γ (Icc 0 σ) ∧ ∀ t ∈ Ioo 0 σ, ‖deriv γ t‖ ≤ M :=
    fun {_} hσ {_ _} hab {_} hγ hmin ↦
      let ⟨hcd, _, hioo⟩ := hM hσ hab hγ hmin; ⟨hcd, fun t ht ↦ (hioo t ht).1⟩
  have hB' : ∀ q v : 𝔼 d, ‖v‖ ≤ M + R → ‖iteratedFDeriv ℝ 2 L (q, v)‖ ≤ B :=
    fun q v hv ↦ (hB q v hv).2.2
  have hmono_C : (2 * B / τ) * ‖h‖ ^ 2 ≤ ((2 * B + 1) / τ) * ‖h‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hτ_pos.le) (sq_nonneg _)
  constructor
  · have hstep := minimalAction_second_diff_affine hL hB_nn hM' hB' hτ hxy hh
      (a := τ⁻¹) (b := 0) (abs_of_pos (inv_pos.mpr hτ_pos)) fun t ht ↦ by
        rw [add_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hτ_pos.le) ht.1.le)]
        exact (inv_mul_le_iff₀ hτ_pos).mpr (by simpa using ht.2.le)
    simp only [zero_smul, add_zero, sub_zero, inv_mul_cancel₀ hτ_pos.ne', one_smul] at hstep
    exact hstep.trans hmono_C
  · have hstep := minimalAction_second_diff_affine hL hB_nn hM' hB' hτ hxy hh
      (a := -τ⁻¹) (b := 1) (by rw [abs_neg, abs_of_pos (inv_pos.mpr hτ_pos)]) fun t ht ↦ by
        have hle : τ⁻¹ * t ≤ 1 := (inv_mul_le_iff₀ hτ_pos).mpr (by simpa using ht.2.le)
        rw [neg_mul, abs_of_nonneg (by linarith)]
        linarith [mul_nonneg (inv_nonneg.mpr hτ_pos.le) ht.1.le]
    simp only [one_smul, neg_mul, inv_mul_cancel₀ hτ_pos.ne', neg_add_cancel, zero_smul,
      add_zero, sub_zero] at hstep
    exact hstep.trans hmono_C

private lemma minimalAction_first_diff_affine (hL : IsTonelliLagrangian L)
    {R M B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ {τ : ℝ}, 0 < τ → ∀ {x y : 𝔼 d}, ‖y - x‖ ≤ τ * R →
      ∀ {γ : ℝ → 𝔼 d}, IsAdmissibleActionCurve L τ x y γ →
        (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y →
        ContDiffOn ℝ 2 γ (Icc 0 τ) ∧ ∀ t ∈ Ioo 0 τ, ‖deriv γ t‖ ≤ M)
    (hB_bound : ∀ q v : 𝔼 d, ‖v‖ ≤ M + 2 * R → ‖fderiv ℝ L (q, v)‖ ≤ B)
    {τ : ℝ} (hτ : 0 < τ) {x y h : 𝔼 d} (hxy : ‖y - x‖ ≤ τ * R) (hh : ‖h‖ ≤ 2 * (τ * R))
    {a b : ℝ} (ha : |a| = τ⁻¹) (hab : ∀ t ∈ Ioo 0 τ, |a * t + b| ≤ 1) :
    minimalAction L τ (x + b • h) (y + (a * τ + b) • h) - minimalAction L τ x y ≤
      max τ 1 * B * ‖h‖ := by
  obtain ⟨γ, hγ_adm, hγ_min⟩ := hL.exists_isAdmissibleActionCurve_eq_minimalAction hτ x y
  obtain ⟨hγ_cd2, hγ_v⟩ := hM hτ hxy hγ_adm hγ_min
  obtain ⟨hη_adm, hη_d⟩ := isAdmissibleActionCurve_add_affine hL hτ hγ_adm hγ_cd2 a b h
  have h1 := hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ hη_adm
  have hint_sub :
      (∫ t in (0 : ℝ)..τ, L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t)) -
      (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) =
      ∫ t in (0 : ℝ)..τ,
        (L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t) -
         L (γ t, deriv γ t)) :=
    (intervalIntegral.integral_sub hη_adm.2.2.2 hγ_adm.2.2.2).symm
  have hae_le : ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t) -
      L (γ t, deriv γ t) ≤ B * (max 1 τ⁻¹ * ‖h‖) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff],
      show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff]] with t hne0 hneτ ht
    have ht_ioo : t ∈ Ioo 0 τ := ⟨lt_of_le_of_ne ht.1 (Ne.symm hne0), lt_of_le_of_ne ht.2 hneτ⟩
    rw [hη_d t ht_ioo]
    set w : 𝔼 d × 𝔼 d := ((a * t + b) • h, a • h)
    have hw_norm : ‖w‖ ≤ max 1 τ⁻¹ * ‖h‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hab t ht_ioo).trans (le_max_left 1 τ⁻¹)) (norm_nonneg h)
      · rw [norm_smul, Real.norm_eq_abs, ha]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 τ⁻¹) (norm_nonneg h)
    have hv_ball : ∀ s ∈ Icc (0 : ℝ) 1, ‖((γ t, deriv γ t) + s • w).2‖ ≤ M + 2 * R := fun s hs ↦ by
      have hah : ‖a • h‖ ≤ 2 * R := by
        rw [norm_smul, Real.norm_eq_abs, ha]
        exact (inv_mul_le_iff₀ hτ).mpr (by linarith)
      calc ‖deriv γ t + s • (a • h)‖ ≤ ‖deriv γ t‖ + ‖s • (a • h)‖ := norm_add_le _ _
        _ = ‖deriv γ t‖ + s * ‖a • h‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ M + 1 * (2 * R) := add_le_add (hγ_v t ht_ioo)
            (mul_le_mul hs.2 hah (norm_nonneg _) zero_le_one)
        _ = M + 2 * R := by ring
    exact ((le_abs_self _).trans (abs_sub_le_of_fderiv_bound hL.contDiff
      (fun s hs ↦ hB_bound _ _ (hv_ball s hs)))).trans
      (mul_le_mul_of_nonneg_left hw_norm hB)
  have hint_le :
      (∫ t in (0 : ℝ)..τ,
        (L (γ t + (a * t + b) • h, deriv (fun s ↦ γ s + (a * s + b) • h) t) -
         L (γ t, deriv γ t))) ≤ max τ 1 * B * ‖h‖ := by
    have hmono := intervalIntegral.integral_mono_ae_restrict hτ.le
      (hη_adm.2.2.2.sub hγ_adm.2.2.2) intervalIntegrable_const hae_le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hmax : τ * max 1 τ⁻¹ = max τ 1 := by
      rw [mul_max_of_nonneg _ _ hτ.le, mul_one, mul_inv_cancel₀ hτ.ne']
    exact hmono.trans_eq (calc τ * (B * (max 1 τ⁻¹ * ‖h‖))
        = (τ * max 1 τ⁻¹) * B * ‖h‖ := by ring
      _ = max τ 1 * B * ‖h‖ := by rw [hmax])
  linarith [h1, hγ_min, hint_sub, hint_le]

private lemma minimalAction_lipschitz_cone (hL : IsTonelliLagrangian L) {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {τ : ℝ}, 0 < τ → ∀ x y z : 𝔼 d,
      (‖y - x‖ ≤ τ * R → ‖z - x‖ ≤ τ * R →
        |minimalAction L τ x z - minimalAction L τ x y| ≤ max τ 1 * C * ‖z - y‖) ∧
      (‖z - x‖ ≤ τ * R → ‖z - y‖ ≤ τ * R →
        |minimalAction L τ x z - minimalAction L τ y z| ≤ max τ 1 * C * ‖y - x‖) := by
  obtain ⟨M, hM_pos, hM⟩ := hL.exists_apriori_c2_bound hR
  obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_ball (R := M + 2 * R) (by positivity)
  refine ⟨B + 1, by positivity, fun {τ} hτ x y z ↦ ?_⟩
  have hM' : ∀ {σ : ℝ}, 0 < σ → ∀ {a b : 𝔼 d}, ‖b - a‖ ≤ σ * R →
      ∀ {γ : ℝ → 𝔼 d}, IsAdmissibleActionCurve L σ a b γ →
        (∫ t in (0 : ℝ)..σ, L (γ t, deriv γ t)) = minimalAction L σ a b →
        ContDiffOn ℝ 2 γ (Icc 0 σ) ∧ ∀ t ∈ Ioo 0 σ, ‖deriv γ t‖ ≤ M :=
    fun {_} hσ {_ _} hab {_} hγ hmin ↦
      let ⟨hcd, _, hioo⟩ := hM hσ hab hγ hmin; ⟨hcd, fun t ht ↦ (hioo t ht).1⟩
  have hB' : ∀ q v : 𝔼 d, ‖v‖ ≤ M + 2 * R → ‖fderiv ℝ L (q, v)‖ ≤ B :=
    fun q v hv ↦ (hB q v hv).2.1
  have hstep_y : ∀ a b : 𝔼 d, ‖a - x‖ ≤ τ * R → ‖b - x‖ ≤ τ * R →
      minimalAction L τ x b - minimalAction L τ x a ≤ max τ 1 * (B + 1) * ‖b - a‖ :=
    fun a b ha hb ↦ by
      have hh : ‖b - a‖ ≤ 2 * (τ * R) := by
        rw [show b - a = (b - x) - (a - x) by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hdiff := minimalAction_first_diff_affine hL hB_nn hM' hB' hτ ha hh
        (a := τ⁻¹) (b := 0) (abs_of_pos (inv_pos.mpr hτ)) fun t ht ↦ by
          rw [add_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hτ.le) ht.1.le)]
          exact (inv_mul_le_iff₀ hτ).mpr (by simpa using ht.2.le)
      simp only [zero_smul, add_zero, inv_mul_cancel₀ hτ.ne', one_smul, add_sub_cancel] at hdiff
      exact hdiff.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one (le_max_right τ 1)))
        (norm_nonneg _))
  have hstep_x : ∀ a b : 𝔼 d, ‖z - a‖ ≤ τ * R → ‖z - b‖ ≤ τ * R →
      minimalAction L τ b z - minimalAction L τ a z ≤ max τ 1 * (B + 1) * ‖b - a‖ :=
    fun a b ha hb ↦ by
      have hh : ‖b - a‖ ≤ 2 * (τ * R) := by
        rw [show b - a = (z - a) - (z - b) by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hdiff := minimalAction_first_diff_affine hL hB_nn hM' hB' hτ ha hh
        (a := -τ⁻¹) (b := 1) (by rw [abs_neg, abs_of_pos (inv_pos.mpr hτ)]) fun t ht ↦ by
          have hle : τ⁻¹ * t ≤ 1 := (inv_mul_le_iff₀ hτ).mpr (by simpa using ht.2.le)
          rw [neg_mul, abs_of_nonneg (by linarith)]
          linarith [mul_nonneg (inv_nonneg.mpr hτ.le) ht.1.le]
      simp only [one_smul, neg_mul, inv_mul_cancel₀ hτ.ne', neg_add_cancel, zero_smul,
        add_zero, add_sub_cancel] at hdiff
      exact hdiff.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one (le_max_right τ 1)))
        (norm_nonneg _))
  refine ⟨fun hy hz ↦ abs_le.mpr ⟨?_, hstep_y y z hy hz⟩,
    fun hx hy ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have := hstep_y z y hz hy; rw [norm_sub_rev] at this; linarith
  · have := hstep_x x y hx hy; linarith
  · have := hstep_x y x hy hx; rw [norm_sub_rev] at this; linarith

/-- **Uniform Lipschitz continuity of the minimal action kernel**: for every `R > 0`, there exists
`C > 0` such that for all `τ ∈ (0, 1]`, `minimalAction L τ` is uniformly `C`-Lipschitz in each
endpoint on the bounded velocity cone `‖y - x‖ ≤ τ R`. -/
theorem IsTonelliLagrangian.minimalAction_uniform_lipschitz (hL : IsTonelliLagrangian L)
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {τ : ℝ}, τ ∈ Ioc (0 : ℝ) 1 → ∀ x y z : 𝔼 d,
      (‖y - x‖ ≤ τ * R → ‖z - x‖ ≤ τ * R →
        |minimalAction L τ x z - minimalAction L τ x y| ≤ C * ‖z - y‖) ∧
      (‖z - x‖ ≤ τ * R → ‖z - y‖ ≤ τ * R →
        |minimalAction L τ x z - minimalAction L τ y z| ≤ C * ‖y - x‖) := by
  obtain ⟨C, hC, hlip⟩ := minimalAction_lipschitz_cone hL hR
  refine ⟨C, hC, fun {τ} hτ x y z ↦ ?_⟩
  have hmax : max τ 1 = 1 := max_eq_right hτ.2
  simpa only [hmax, one_mul] using hlip hτ.1 x y z

/-- **Joint continuity of the minimal action kernel**: for every `τ > 0`, the map
`(x, y) ↦ minimalAction L τ x y` is continuous on `𝔼 d × 𝔼 d`. -/
theorem IsTonelliLagrangian.minimalAction_continuous (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun xy : 𝔼 d × 𝔼 d ↦ minimalAction L τ xy.1 xy.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  set R : ℝ := (‖y₀ - x₀‖ + 2) / τ + 1
  have hR : 0 < R := by positivity
  obtain ⟨C, hC, hlip⟩ := minimalAction_lipschitz_cone hL hR
  set K : ℝ := max τ 1 * C
  have hK : 0 < K := mul_pos (lt_of_lt_of_le one_pos (le_max_right τ 1)) hC
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (2 * K)), lt_min one_pos (by positivity), fun ⟨x, y⟩ hxy ↦ ?_⟩
  have hx_lt : ‖x - x₀‖ < min 1 (ε / (2 * K)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_left _ _).trans_lt hxy
  have hy_lt : ‖y - y₀‖ < min 1 (ε / (2 * K)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hxy
  have hx1 : ‖x - x₀‖ ≤ 1 := (hx_lt.trans_le (min_le_left _ _)).le
  have hy1 : ‖y - y₀‖ ≤ 1 := (hy_lt.trans_le (min_le_left _ _)).le
  have hτR : τ * R = ‖y₀ - x₀‖ + 2 + τ := by dsimp only [R]; field_simp [hτ.ne']
  have h00 : ‖y₀ - x₀‖ ≤ τ * R := by linarith
  have h0y : ‖y - x₀‖ ≤ τ * R := by
    rw [show y - x₀ = (y - y₀) + (y₀ - x₀) by abel]
    exact (norm_add_le (y - y₀) (y₀ - x₀)).trans (by linarith)
  have hxy' : ‖y - x‖ ≤ τ * R := by
    rw [show y - x = ((y - y₀) + (y₀ - x₀)) - (x - x₀) by abel]
    have h1 := norm_sub_le ((y - y₀) + (y₀ - x₀)) (x - x₀)
    have h2 := norm_add_le (y - y₀) (y₀ - x₀)
    linarith
  have h1 := (hlip hτ x₀ y₀ y).1 h00 h0y
  have h2 := (hlip hτ x x₀ y).2 hxy' h0y
  rw [Real.dist_eq]
  have htri : |minimalAction L τ x y - minimalAction L τ x₀ y₀| ≤
      |minimalAction L τ x y - minimalAction L τ x₀ y| +
      |minimalAction L τ x₀ y - minimalAction L τ x₀ y₀| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (minimalAction L τ x y - minimalAction L τ x₀ y)
        (minimalAction L τ x₀ y - minimalAction L τ x₀ y₀)
  have hlt1 : K * ‖x₀ - x‖ < ε / 2 := by
    rw [norm_sub_rev]
    calc K * ‖x - x₀‖ < K * (ε / (2 * K)) :=
          mul_lt_mul_of_pos_left (hx_lt.trans_le (min_le_right _ _)) hK
      _ = ε / 2 := by field_simp [hK.ne']
  have hlt2 : K * ‖y - y₀‖ < ε / 2 := by
    calc K * ‖y - y₀‖ < K * (ε / (2 * K)) :=
          mul_lt_mul_of_pos_left (hy_lt.trans_le (min_le_right _ _)) hK
      _ = ε / 2 := by field_simp [hK.ne']
  dsimp only [K] at hlt1 hlt2
  linarith

/-- **Short-time discrete action approximation**: for every `R > 0`, there exists `C > 0` such that
for all `τ > 0` and `x, y` with `‖y - x‖ ≤ τ R`,
`|minimalAction L τ x y - τ * L (x, τ⁻¹ • (y - x))| ≤ τ² * C`. -/
theorem IsTonelliLagrangian.minimalAction_sub_discrete_le (hL : IsTonelliLagrangian L)
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {τ : ℝ}, 0 < τ → ∀ x y : 𝔼 d, ‖y - x‖ ≤ τ * R →
      |minimalAction L τ x y - τ * L (x, τ⁻¹ • (y - x))| ≤ τ ^ 2 * C := by
  obtain ⟨M, hM_pos, hM⟩ := hL.exists_apriori_c2_bound hR
  obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_ball (R := max M R) (by positivity)
  refine ⟨B * M + 1, by positivity, fun {τ} hτ x y hxy ↦ ?_⟩
  obtain ⟨γ, hγ_adm, hγ_min⟩ := hL.exists_isAdmissibleActionCurve_eq_minimalAction hτ x y
  obtain ⟨hγ_cd2, hγ_icc, _⟩ := hM hτ hxy hγ_adm hγ_min
  set v : 𝔼 d := τ⁻¹ • (y - x)
  have hv_norm : ‖v‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    exact (inv_mul_le_iff₀ hτ).mpr hxy
  set w : ℝ → 𝔼 d := derivWithin γ (Icc 0 τ)
  have hw_cd1 : ContDiffOn ℝ 1 w (Icc 0 τ) := by
    have hsucc := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ)).mp
      (show ContDiffOn ℝ ((1 : ℕ) + 1) γ (Icc 0 τ) by
        rw [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]; exact hγ_cd2)
    exact hsucc.2.2
  have hw_lip : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ‖w t - w s‖ ≤ M * τ := fun s hs t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 τ) (f := w)
      (f' := derivWithin w (Icc 0 τ)) (C := M) (x := s) (y := t)
      (fun r hr ↦ (hw_cd1.differentiableOn one_ne_zero r hr).hasDerivWithinAt)
      (fun r hr ↦ (hγ_icc r hr).2) (convex_Icc 0 τ) hs ht
    have hts : ‖t - s‖ ≤ τ := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left hts hM_pos.le)
  have hγ_dist : ∀ t ∈ Icc 0 τ, ‖γ t - x‖ ≤ M * τ := fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 τ) (f := γ)
      (f' := w) (C := M) (x := 0) (y := t)
      (fun r hr ↦ ((hγ_cd2.of_le (by norm_num)).differentiableOn one_ne_zero r hr).hasDerivWithinAt)
      (fun r hr ↦ (hγ_icc r hr).1) (convex_Icc 0 τ) ⟨le_rfl, hτ.le⟩ ht
    rw [hγ_adm.2.1, sub_zero, Real.norm_of_nonneg ht.1] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left ht.2 hM_pos.le)
  have hw_int : (∫ s in (0 : ℝ)..τ, w s) = y - x := by
    have hcongr : (∫ s in (0 : ℝ)..τ, w s) = ∫ s in (0 : ℝ)..τ, deriv γ s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ τ by simp [ae_iff]] with s hne hs
      rw [uIoc_of_le hτ.le] at hs
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (lt_of_le_of_ne hs.2 hne))
    rw [hcongr, hγ_adm.1.integral_deriv_eq_sub_of_finiteDimensional, hγ_adm.2.1, hγ_adm.2.2.1]
  have hw_v : ∀ t ∈ Icc 0 τ, ‖w t - v‖ ≤ M * τ := fun t ht ↦ by
    have hw_ii : IntervalIntegrable w volume 0 τ :=
      (hw_cd1.continuousOn.mono (by rw [uIcc_of_le hτ.le])).intervalIntegrable
    have heq : τ • (w t - v) = ∫ s in (0 : ℝ)..τ, (w t - w s) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hw_ii,
        intervalIntegral.integral_const, sub_zero, hw_int, smul_sub,
        show τ • v = y - x by simp only [v, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]]
    have hnorm : τ * ‖w t - v‖ ≤ τ * (M * τ) := by
      calc τ * ‖w t - v‖ = ‖τ • (w t - v)‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.le]
        _ = ‖∫ s in (0 : ℝ)..τ, (w t - w s)‖ := by rw [heq]
        _ ≤ ∫ s in (0 : ℝ)..τ, ‖w t - w s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hτ.le
        _ ≤ ∫ _ in (0 : ℝ)..τ, M * τ :=
            intervalIntegral.integral_mono_on hτ.le
              (intervalIntegrable_const.sub hw_ii).norm intervalIntegrable_const
              fun s hs ↦ hw_lip s hs t ht
        _ = τ * (M * τ) := by simp; ring
    exact le_of_mul_le_mul_left hnorm hτ
  have hdiff_eq : minimalAction L τ x y - τ * L (x, v) =
      ∫ t in (0 : ℝ)..τ, (L (γ t, deriv γ t) - L (x, v)) := by
    rw [← hγ_min, intervalIntegral.integral_sub hγ_adm.2.2.2 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hae_le : ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      ‖L (γ t, deriv γ t) - L (x, v)‖ ≤ B * (M * τ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff],
      show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff]] with t hne0 hneτ ht
    have ht_ioo : t ∈ Ioo 0 τ := ⟨lt_of_le_of_ne ht.1 (Ne.symm hne0), lt_of_le_of_ne ht.2 hneτ⟩
    have hdw : deriv γ t = w t := (derivWithin_of_mem_nhds (Icc_mem_nhds ht_ioo.1 ht_ioo.2)).symm
    rw [hdw, Real.norm_eq_abs]
    set z : 𝔼 d × 𝔼 d := (x, v)
    set δ : 𝔼 d × 𝔼 d := (γ t - x, w t - v)
    have hpt : (γ t, w t) = z + δ := by ext1 <;> simp [z, δ]
    rw [hpt]
    have hball : ∀ s ∈ Icc (0 : ℝ) 1, ‖(z + s • δ).2‖ ≤ max M R := fun s hs ↦ by
      have hconv : v + s • (w t - v) = (1 - s) • v + s • w t := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      change ‖v + s • (w t - v)‖ ≤ max M R
      rw [hconv]
      calc ‖(1 - s) • v + s • w t‖ ≤ ‖(1 - s) • v‖ + ‖s • w t‖ := norm_add_le _ _
        _ = (1 - s) * ‖v‖ + s * ‖w t‖ := by
            rw [norm_smul (1 - s) v, norm_smul s (w t),
              Real.norm_of_nonneg (sub_nonneg.mpr hs.2), Real.norm_of_nonneg hs.1]
        _ ≤ (1 - s) * max M R + s * max M R :=
            add_le_add (mul_le_mul_of_nonneg_left (hv_norm.trans (le_max_right M R))
                (sub_nonneg.mpr hs.2))
              (mul_le_mul_of_nonneg_left ((hγ_icc t ht).1.trans (le_max_left M R)) hs.1)
        _ = max M R := by ring
    have hδ_le : ‖δ‖ ≤ M * τ := by
      rw [Prod.norm_def]; exact max_le (hγ_dist t ht) (hw_v t ht)
    exact (abs_sub_le_of_fderiv_bound hL.contDiff
      (fun s hs ↦ (hB _ _ (hball s hs)).2.1)).trans (mul_le_mul_of_nonneg_left hδ_le hB_nn)
  rw [hdiff_eq, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..τ, (L (γ t, deriv γ t) - L (x, v))‖
      ≤ ∫ t in (0 : ℝ)..τ, ‖L (γ t, deriv γ t) - L (x, v)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hτ.le
    _ ≤ ∫ _ in (0 : ℝ)..τ, B * (M * τ) :=
        intervalIntegral.integral_mono_ae_restrict hτ.le
          (hγ_adm.2.2.2.sub intervalIntegrable_const).norm intervalIntegrable_const hae_le
    _ = τ ^ 2 * (B * M) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    _ ≤ τ ^ 2 * (B * M + 1) := by nlinarith [sq_nonneg τ]

end ActionKernel

/-! ### Fathi's weak KAM ↔ viscosity cell equivalence and uniqueness of the effective Hamiltonian -/

section WeakKAMViscosity

variable {d : ℕ} {H : 𝔼 d × 𝔼 d → ℝ}

private lemma IsTonelliLagrangian.norm_sub_le_minimalAction_add
    {L : 𝔼 d × 𝔼 d → ℝ} (hL : IsTonelliLagrangian L) :
    ∃ C : ℝ, ∀ {τ : ℝ}, 0 < τ → ∀ x y : 𝔼 d, ‖y - x‖ - τ * C ≤ minimalAction L τ x y := by
  obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound 1
  refine ⟨C, fun {τ} hτ x y ↦ ?_⟩
  rw [minimalAction_apply]
  refine le_csInf (hL.nonempty_admissibleActionValueSet hτ x y) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have h1 : ‖y - x‖ ≤ ∫ t in (0 : ℝ)..τ, ‖deriv γ t‖ := by
    rw [← hγ.2.1, ← hγ.2.2.1, ← hγ.1.integral_deriv_eq_sub_of_finiteDimensional]
    exact intervalIntegral.norm_integral_le_integral_norm hτ.le
  have h2 : (∫ t in (0 : ℝ)..τ, ‖deriv γ t‖) ≤ (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) + τ * C := by
    have hmono := intervalIntegral.integral_mono_on hτ.le
      hγ.1.intervalIntegrable_deriv_of_finiteDimensional.norm
      (hγ.2.2.2.add (intervalIntegrable_const (c := C)))
      fun t _ ↦ by linarith [hC (γ t) (deriv γ t)]
    rw [intervalIntegral.integral_add hγ.2.2.2 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  linarith

private lemma IsTonelliHamiltonian.coercive (hH : IsTonelliHamiltonian H) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x p : 𝔼 d, R ≤ ‖p‖ → M ≤ H (x, p) := by
  obtain ⟨C, hC⟩ := hH.exists_linear_lower_bound 1
  refine ⟨max 1 (M + C), lt_of_lt_of_le one_pos (le_max_left _ _), fun x p hp ↦ ?_⟩
  linarith [hC x p, le_trans (le_max_right 1 (M + C)) hp]

private lemma IsTonelliHamiltonian.hamToDual_eq_tonelliDualHamiltonian
    (hH : IsTonelliHamiltonian H) :
    hamToDual H = tonelliDualHamiltonian (fenchelLagrangian H) := by
  funext x p
  rw [hamToDual_apply,
    ← tonelliDualHamiltonian_fenchelLagrangian (hH.isLocallyUniformlyConvex_fiber x)
      (hH.isSuperlinear_fiber x) ((toDual ℝ (𝔼 d)).symm p),
    LinearIsometryEquiv.apply_symm_apply]

private lemma isBackwardWeakKAM_of_backwardLaxOleinik_eq {L : 𝔼 d × 𝔼 d → ℝ}
    {u : 𝔼 d → ℝ} {c : ℝ} (hu_bdd : BddBelow (Set.range u))
    (hLO : ∀ t : ℝ, 0 < t → backwardLaxOleinik L t u = fun x ↦ u x - t * c) :
    IsBackwardWeakKAM L u c := by
  refine ⟨hu_bdd, fun t ht x ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · have hx := congrFun (hLO t hpos) x
    linarith

private lemma isHJViscositySupersolution_of_backwardLaxOleinik_eq
    (hH : IsTonelliHamiltonian H) {u : 𝔼 d → ℝ} (hu_cont : Continuous u)
    (hu_per : IsLatticePeriodic u) {c : ℝ}
    (hLO : ∀ t : ℝ, 0 < t → backwardLaxOleinik (fenchelLagrangian H) t u = fun x ↦ u x - t * c) :
    IsHJViscositySupersolution (hamToDual H) Set.univ u c := by
  set L : 𝔼 d × 𝔼 d → ℝ := fenchelLagrangian H
  have hL : IsTonelliLagrangian L := hH.isTonelliLagrangian_fenchelLagrangian
  have hu_bdd : BddBelow (Set.range u) := hu_per.bddBelow_range hu_cont
  rw [isHJViscositySupersolution_hamToDual_iff]
  intro x₀ _ ψ hψ hmin
  -- Step 1: Attain the infimum in `backwardLaxOleinik L 1 u x₀ = u x₀ - c`.
  have hinf1 : ⨅ x : 𝔼 d, (u x + minimalAction L 1 x x₀) = u x₀ - c := by
    rw [← hL.backwardLaxOleinik_eq_iInf_minimalAction one_pos hu_bdd x₀,
      congrFun (hLO 1 one_pos) x₀, one_mul]
  obtain ⟨Bu, _, hBu⟩ := hu_per.exists_abs_le hu_cont
  obtain ⟨C₁, hC₁⟩ := hL.norm_sub_le_minimalAction_add
  set f : 𝔼 d → ℝ := fun x ↦ u x + minimalAction L 1 x x₀
  have hf_cont : Continuous f := hu_cont.add
    ((hL.minimalAction_continuous one_pos).comp (continuous_id.prodMk continuous_const))
  set R : ℝ := max 0 (f x₀ + Bu + C₁ + 1)
  obtain ⟨x₁, _, hx₁_min⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
    ⟨x₀, mem_closedBall_self (le_max_left _ _)⟩ hf_cont.continuousOn
  have hx₁_glob : ∀ x : 𝔼 d, f x₁ ≤ f x := fun x ↦ by
    by_cases hx : x ∈ closedBall x₀ R
    · exact hx₁_min hx
    · have hgt : R < ‖x₀ - x‖ := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hx; exact hx
      have hfx₀ : f x₁ ≤ f x₀ := hx₁_min (mem_closedBall_self (le_max_left _ _))
      have hlow : ‖x₀ - x‖ - 1 * C₁ ≤ minimalAction L 1 x x₀ := hC₁ one_pos x x₀
      have hu_low : -Bu ≤ u x := (abs_le.mp (hBu x)).1
      have hR_ge : f x₀ + Bu + C₁ + 1 ≤ R := le_max_right _ _
      dsimp only [f] at hfx₀ ⊢; linarith
  have hf_x₁ : f x₁ = u x₀ - c := by
    rw [← hinf1]
    exact le_antisymm (le_ciInf hx₁_glob)
      (ciInf_le ⟨f x₁, by rintro _ ⟨x, rfl⟩; exact hx₁_glob x⟩ x₁)
  -- Step 2: Take a `C²` minimizer `γ` on `[0, 1]` from `x₁` to `x₀`.
  obtain ⟨γ, hγ_adm, hγ_cd2, hγ_min⟩ := hL.exists_c2_minimizer one_pos x₁ x₀
  have hcal_total : u x₁ + (∫ s in (0 : ℝ)..1, L (γ s, deriv γ s)) = u x₀ - c := by
    rw [hγ_min]; exact hf_x₁
  have hγ_cd1 : ContDiffOn ℝ 1 γ (Icc 0 1) := hγ_cd2.of_le (by norm_num)
  set w : ℝ → 𝔼 d := derivWithin γ (Icc 0 1)
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    hγ_cd1.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) le_rfl
  have hγ_hdw1 : HasDerivWithinAt γ (w 1) (Icc 0 1) 1 :=
    (hγ_cd1.differentiableOn one_ne_zero 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
  -- Step 3: Differentiate the test function and action integral along `γ(1 - t)` as `t → 0⁺`.
  set cl : ℝ → ℝ := fun τ ↦ max 0 (min (1 - τ) 1)
  have hcl_cont : Continuous cl :=
    continuous_const.max ((continuous_const.sub continuous_id).min continuous_const)
  have hcl_mem : ∀ τ : ℝ, cl τ ∈ Icc (0 : ℝ) 1 := fun τ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  set g : ℝ → ℝ := fun τ ↦ L (γ (cl τ), w (cl τ))
  have hg_cont : Continuous g := hL.contDiff.continuous.comp
    ((hγ_cd1.continuousOn.comp_continuous hcl_cont hcl_mem).prodMk
      (hw_cont.comp_continuous hcl_cont hcl_mem))
  have hI_slope :
      Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ τ in (0 : ℝ)..t, g τ) (𝓝[>] 0) (𝓝 (L (x₀, w 1))) := by
    have hI_deriv : HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, g τ) (L (x₀, w 1)) 0 := by
      simpa [g, cl, hγ_adm.2.2.1] using (hg_cont.integral_hasStrictDerivAt 0 0).hasDerivAt
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hI_deriv).mono_left (nhdsGT_le_nhdsNE 0)
  have hψ_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ x₀ - ψ (γ (1 - t))))
      (𝓝[>] 0) (𝓝 (fderiv ℝ ψ x₀ (w 1))) := by
    have h1sub : HasDerivWithinAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1 : ℝ) (Icc 0 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).hasDerivWithinAt
    have hγ_comp : HasDerivWithinAt (fun t : ℝ ↦ γ (1 - t)) (-(w 1)) (Icc 0 1) 0 := by
      have hc := HasDerivWithinAt.scomp (t' := Icc (0 : ℝ) 1) (0 : ℝ)
        (by simpa only [sub_zero] using hγ_hdw1) h1sub
        (fun t ht ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩)
      simpa only [neg_one_smul, Function.comp_def] using hc
    have hψ_comp : HasDerivWithinAt (fun t : ℝ ↦ ψ x₀ - ψ (γ (1 - t)))
        (fderiv ℝ ψ x₀ (w 1)) (Icc 0 1) 0 := by
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ ψ (γ (1 - t)))
          (fderiv ℝ ψ x₀ (-(w 1))) (Icc 0 1) 0 := by
        simpa only [Function.comp_def] using
          (by simpa only [sub_zero, hγ_adm.2.2.1] using hψ.hasFDerivAt :
            HasFDerivAt ψ (fderiv ℝ ψ x₀) (γ (1 - 0))).comp_hasDerivWithinAt 0 hγ_comp
      simpa only [map_neg, neg_neg] using h1.const_sub (ψ x₀)
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 := by
      rw [nhdsWithin_le_iff]
      exact mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, one_pos, fun t ht ↦
        ⟨⟨ht.2.le, ht.1.le⟩, ht.2.ne'⟩⟩
    have hts := (hasDerivWithinAt_iff_tendsto_slope.mp hψ_comp).mono_left hle_nhds
    exact hts.congr fun t ↦ by
      simp [slope_def_field, hγ_adm.2.2.1, div_eq_inv_mul]
  have htend_γ : Tendsto (fun t : ℝ ↦ γ (1 - t)) (𝓝[>] 0) (𝓝 x₀) := by
    have h1cont : Continuous (fun t : ℝ ↦ (1 : ℝ) - t) := continuous_const.sub continuous_id
    have hmaps : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[>] 0) (𝓝[Icc 0 1] 1) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (h1cont.tendsto 0).mono_left nhdsWithin_le_nhds,
          by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
             exact ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    simpa only [Function.comp_def, hγ_adm.2.2.1] using
      (hγ_cd1.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hmaps
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      c ≤ t⁻¹ * (ψ x₀ - ψ (γ (1 - t))) - t⁻¹ * (∫ τ in (0 : ℝ)..t, g τ) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, htend_γ.eventually hmin] with t ht hmin_t
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 (1 - t) :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn (hγ_cd1.mono (by
        rw [uIcc_of_le h1t_pos.le]; exact Icc_subset_Icc_right (by linarith [ht.1])))
    have hlo_le : u (γ (1 - t)) - (1 - t) * c ≤
        u x₁ + ∫ s in (0 : ℝ)..(1 - t), L (γ s, deriv γ s) := by
      rw [← congrFun (hLO (1 - t) h1t_pos) (γ (1 - t)), backwardLaxOleinik_of_pos h1t_pos]
      exact csInf_le (bddBelow_laxOleinikActionSet hL.contDiff.continuous hL.exists_lower_bound
        hu_bdd h1t_pos.le (γ (1 - t))) ⟨γ, hγ_pw, rfl, by rw [hγ_adm.2.1]⟩
    have hsplit : (∫ s in (0 : ℝ)..(1 - t), L (γ s, deriv γ s)) +
        (∫ s in (1 - t)..1, L (γ s, deriv γ s)) = ∫ s in (0 : ℝ)..1, L (γ s, deriv γ s) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hγ_adm.2.2.2.mono_set (by
          rw [uIcc_of_le h1t_pos.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right (by linarith [ht.1])))
        (hγ_adm.2.2.2.mono_set (by
          rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left h1t_pos.le))
    have hint_eq : (∫ s in (1 - t)..1, L (γ s, deriv γ s)) = ∫ τ in (0 : ℝ)..t, g τ := by
      have hsub_int := intervalIntegral.integral_comp_sub_left
        (fun s ↦ L (γ s, w s)) (1 : ℝ) (a := (0 : ℝ)) (b := t)
      rw [sub_zero] at hsub_int
      have hg_eq : (∫ τ in (0 : ℝ)..t, g τ) = ∫ τ in (0 : ℝ)..t, L (γ (1 - τ), w (1 - τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht.1.le] at hτ
        have hcl_eq : cl τ = 1 - τ := by
          simp only [cl, min_eq_left (by linarith [hτ.1] : 1 - τ ≤ 1),
            max_eq_right (by linarith [hτ.2, ht.2] : 0 ≤ 1 - τ)]
        simp only [g, hcl_eq]
      rw [hg_eq, hsub_int]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ 1 by simp [ae_iff]] with s hne hs
      rw [uIoc_of_le (by linarith [ht.1])] at hs
      dsimp only [w]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hs.1, ht.2])
        (lt_of_le_of_ne hs.2 hne))]
    have hcomb : c * t ≤ (ψ x₀ - ψ (γ (1 - t))) - ∫ τ in (0 : ℝ)..t, g τ := by
      linarith [hcal_total, hlo_le, hsplit, hint_eq,
        show u x₀ - ψ x₀ ≤ u (γ (1 - t)) - ψ (γ (1 - t)) from hmin_t]
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr ht.1.le)
    have htc : t⁻¹ * (c * t) = c := by field_simp [ht.1.ne']
    linarith
  have hlim := ge_of_tendsto (hψ_slope.sub hI_slope) hev
  rw [← inner_gradient_left] at hlim
  have hYF := inner_le_add_fenchelDual (hH.isLocallyUniformlyConvex_fiber x₀)
    (hH.isSuperlinear_fiber x₀) (gradient ψ x₀) (w 1)
  change ⟪gradient ψ x₀, w 1⟫_ℝ ≤ H (x₀, gradient ψ x₀) + L (x₀, w 1) at hYF
  linarith

/-- **Fathi's equivalence between periodic viscosity cell solutions and backward Lax–Oleinik
invariance**: for a periodic `C²` Tonelli Hamiltonian `H` and a continuous `ℤ^d`-periodic function
`u`, `u` is a viscosity solution of `H(x, ∇u(x)) = c` if and only if
`T_t⁻ u = u - t c` for all `t > 0`, where `T_t⁻` is the backward Lax–Oleinik semigroup of
`fenchelLagrangian H`. -/
theorem IsTonelliHamiltonian.isPeriodicViscosityCellSolution_iff_backwardLaxOleinik
    (hH : IsTonelliHamiltonian H) {u : 𝔼 d → ℝ} (hu_cont : Continuous u)
    (hu_per : IsLatticePeriodic u) (c : ℝ) :
    IsPeriodicViscosityCellSolution H u c ↔
      ∀ t : ℝ, 0 < t → backwardLaxOleinik (fenchelLagrangian H) t u = fun x ↦ u x - t * c := by
  set L : 𝔼 d × 𝔼 d → ℝ := fenchelLagrangian H
  have hL : IsTonelliLagrangian L := hH.isTonelliLagrangian_fenchelLagrangian
  have hu_bdd : BddBelow (Set.range u) := hu_per.bddBelow_range hu_cont
  have hHL : ∀ x p : 𝔼 d, H (x, p) = tonelliDualHamiltonian L x (toDual ℝ (𝔼 d) p) := fun x p ↦
    (tonelliDualHamiltonian_fenchelLagrangian (hH.isLocallyUniformlyConvex_fiber x)
      (hH.isSuperlinear_fiber x) p).symm
  constructor
  · intro hsol t ht
    ext y
    refine le_antisymm ?_ ?_
    · have hsup := backwardLaxOleinik_add_mul_le_of_isHJViscositySupersolution
        hH.contDiff.continuous hH.isPhaseLatticePeriodic hH.coercive
        hL.contDiff.continuous hL.exists_lower_bound hL.isPhaseLatticePeriodic hHL
        hu_cont hu_per hsol.2.2.2 ht.le y
      linarith
    · rw [backwardLaxOleinik_of_pos ht]
      refine le_csInf (nonempty_laxOleinikActionSet L u t y) ?_
      rintro _ ⟨γ, hγ_pw, hγ_end, rfl⟩
      have hγ_adm := isAdmissibleActionCurve_of_isPiecewiseC1On hL hγ_pw
      have hsub := sub_le_action_of_isHJViscositySubsolution
        hH.contDiff.continuous hH.isPhaseLatticePeriodic
        (fun x ↦ IsTonelliLagrangian.convexOn_fiber hH x) hH.coercive
        (fun x v p ↦ by
          have := inner_le_add_fenchelDual (hH.isLocallyUniformlyConvex_fiber x)
            (hH.isSuperlinear_fiber x) p v
          change ⟪p, v⟫_ℝ ≤ H (x, p) + L (x, v) at this; linarith)
        hu_cont hu_per hsol.2.2.1 ht.le hγ_adm.1 hγ_adm.2.2.2
      rw [hγ_end] at hsub
      linarith
  · intro hLO
    have hKAM : IsBackwardWeakKAM L u c := isBackwardWeakKAM_of_backwardLaxOleinik_eq hu_bdd hLO
    refine ⟨hu_cont, hu_per, ?_,
      isHJViscositySupersolution_of_backwardLaxOleinik_eq hH hu_cont hu_per hLO⟩
    rw [hH.hamToDual_eq_tonelliDualHamiltonian]
    exact hKAM.isHJViscositySubsolution hL.contDiff.continuous hL.exists_lower_bound

/-- **Uniqueness of the effective Hamiltonian / Mañé critical value**: if `u₁` and `u₂` are
periodic viscosity cell solutions for the same periodic `C²` Tonelli Hamiltonian `H` at levels
`c₁` and `c₂`, then `c₁ = c₂`. -/
theorem IsTonelliHamiltonian.eq_of_isPeriodicViscosityCellSolution (hH : IsTonelliHamiltonian H)
    {u₁ u₂ : 𝔼 d → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsPeriodicViscosityCellSolution H u₁ c₁)
    (h₂ : IsPeriodicViscosityCellSolution H u₂ c₂) :
    c₁ = c₂ := by
  have hL := hH.isTonelliLagrangian_fenchelLagrangian
  have hKAM₁ := isBackwardWeakKAM_of_backwardLaxOleinik_eq (h₁.2.1.bddBelow_range h₁.1)
    ((hH.isPeriodicViscosityCellSolution_iff_backwardLaxOleinik h₁.1 h₁.2.1 c₁).mp h₁)
  have hKAM₂ := isBackwardWeakKAM_of_backwardLaxOleinik_eq (h₂.2.1.bddBelow_range h₂.1)
    ((hH.isPeriodicViscosityCellSolution_iff_backwardLaxOleinik h₂.1 h₂.2.1 c₂).mp h₂)
  obtain ⟨B₁, _, hB₁⟩ := h₁.2.1.exists_abs_le h₁.1
  obtain ⟨B₂, _, hB₂⟩ := h₂.2.1.exists_abs_le h₂.1
  exact hKAM₁.eq_of_abs_sub_le hL.contDiff.continuous hL.exists_lower_bound hKAM₂
    ⟨B₁ + B₂, fun x ↦ (abs_sub (u₁ x) (u₂ x)).trans (add_le_add (hB₁ x) (hB₂ x))⟩

end WeakKAMViscosity

end Dynamics
