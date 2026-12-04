module

public import PaperLib.Analysis.FractionalSobolev.WeightedSpace
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.FractionalSobolev.Truncation
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Fractional `s`-Gradient and Fractional Divergence on `RealFracSobolev`

Canonical Shieh--Spector / Šilhavý fractional `s`-gradient `∇^s` and fractional divergence `div^s`
on `PaperLib.RealFracSobolev E s`:

1. **Riesz directional symbol & `L²` Hermitian symmetry**: `rieszDirSymbol e : Lp ℂ ∞ volume`
   (`ξ ↦ I * (⟪ξ, e⟫ / ‖ξ‖)`, norm `≤ ‖e‖`); `𝓕 (ofReal ∘ f)` is Hermitian-symmetric a.e., and
   Hermitian-symmetric `G ∈ L²(E, ℂ)` has `(𝓕⁻ G x).im = 0` a.e.
2. **Fourier fractional `s`-gradient (`fracGrad`, `fracGradCLM`) & Plancherel**: real-linear,
   continuous, basis-independent (`𝓕 (ofReal ∘ ⟪e, fracGrad u⟫) = rieszDirSymbol e •
   u.weightedFourier` for `0 ≤ s`), satisfying `⟪fracGrad u, fracGrad v⟫ = u.fracDirichletForm v`,
   `‖fracGrad u‖² = u.fracSeminormSq`, `‖u‖² = ‖fracGrad u‖² + ‖u.toLp‖²`, and
   `fracGrad u = 0 ↔ u = 0` when `[Nontrivial E]` and `0 ≤ s`.
3. **Pointwise representation, duality, and exterior non-vanishing (`0 < s < 1`)**: positive
   constant `fracGradConst E s > 0`, absolutely convergent `fracGradPointwise` / `fracDivPointwise`
   on smooth compactly supported functions, a.e. agreement with `fracGrad (ofCompactSupport hf hc)`,
   integration by parts `∫ φ * div^s ψ = -∫ ⟪ψ, ∇^s φ⟫`, and strict exterior non-vanishing on
   nonempty bounded open sets `Ω ⊆ E`.

## Main declarations

* `rieszDirSymbol`, `coeFn_rieszDirSymbol`, `norm_rieszDirSymbol_le`,
  `fourier_ofReal_hermitian_ae`, `im_fourierInv_eq_zero_ae_of_hermitian`,
  `ofReal_compLp_re_fourierInv_of_hermitian`
* `fracGrad`, `fracGrad_def`, `fracGradCLM`, `fracGradCLM_apply`, `fourier_inner_fracGrad`,
  `fourier_inner_fracGrad_ae`, `fourier_inner_fracGrad_ae_expanded`
* `inner_fracGrad_eq_fracDirichletForm`, `integral_inner_fracGrad_eq_fracDirichletForm`,
  `norm_fracGrad_sq_eq_fracSeminormSq`, `integral_norm_fracGrad_sq_eq_fracSeminormSq`,
  `norm_fracGrad_le`, `norm_sq_eq_norm_fracGrad_sq_add`, `fracGrad_eq_zero_iff`
* `fracGradConst`, `fracGradConst_eq`, `fracGradConst_pos`, `fracGradPointwise`,
  `fracDivPointwise`, `integrable_fracGradPointwise_kernel`,
  `integrable_fracDivPointwise_kernel`, `integrable_fracGradPointwise`,
  `memLp_fracGradPointwise`, `fracGrad_ofCompactSupport_ae_eq_fracGradPointwise`,
  `integral_mul_fracDivPointwise_eq_neg_integral_inner_fracGradPointwise`,
  `exists_setIntegral_norm_fracGrad_sq_lt_full`
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter Function MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

section RealOneDimHelpers

private theorem norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℝ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℝ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  exact le_of_sq_le_sq (by rw [hsq, sq_abs]; nlinarith) (abs_nonneg θ)

private theorem integral_sin_div_rpow_Ioi_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.sin (2 * π * t) / t ^ (s + 1)) (Ioi 0) volume) :
    0 < ∫ t in Ioi (0 : ℝ), Real.sin (2 * π * t) / t ^ (s + 1) := by
  set f : ℝ → ℝ := fun t ↦ Real.sin (2 * π * t) / t ^ (s + 1)
  have hiUnion : (⋃ k : ℕ, Ioc (k : ℝ) ((k : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨k, hk1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg k) hk1, fun ht ↦ ?_⟩
    have hc : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne'
    refine ⟨Nat.ceil t - 1, ?_,
      by rw [Nat.cast_sub hc, Nat.cast_one, sub_add_cancel]; exact Nat.le_ceil t⟩
    rw [Nat.cast_sub hc, Nat.cast_one]; by_contra hle; push Not at hle
    have : Nat.ceil t ≤ Nat.ceil t - 1 :=
      Nat.ceil_le.mpr (by rw [Nat.cast_sub hc, Nat.cast_one]; exact hle)
    omega
  have hsum := hiUnion ▸ hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) (fun i j hij ↦
    Set.disjoint_left.mpr fun t hi hj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hi.2, hj.1, (by exact_mod_cast hlt : (i : ℝ) + 1 ≤ (j : ℝ))]
      · linarith [hi.1, hj.2, (by exact_mod_cast hgt : (j : ℝ) + 1 ≤ (i : ℝ))])
    (hiUnion.symm ▸ hf_int)
  have hpair : ∀ k : ℕ,
      IntegrableOn (fun u : ℝ ↦ Real.sin (2 * π * u) * (u ^ (-(s + 1)) - (u + 1 / 2) ^ (-(s + 1))))
        (Ioc (k : ℝ) ((k : ℝ) + 1 / 2)) volume ∧
      (∫ t in Ioc (k : ℝ) ((k : ℝ) + 1), f t) = ∫ u in Ioc (k : ℝ) ((k : ℝ) + 1 / 2),
          Real.sin (2 * π * u) * (u ^ (-(s + 1)) - (u + 1 / 2) ^ (-(s + 1))) := fun k ↦ by
    have hpre : (fun u : ℝ ↦ u + 1 / 2) ⁻¹' Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) =
        Ioc (k : ℝ) ((k : ℝ) + 1 / 2) := by
      ext u; simp only [mem_preimage, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hpeq : ∀ u ∈ Ioc (k : ℝ) ((k : ℝ) + 1 / 2), f u + f (u + 1 / 2) =
        Real.sin (2 * π * u) * (u ^ (-(s + 1)) - (u + 1 / 2) ^ (-(s + 1))) := fun u hu ↦ by
      have hu0 : 0 < u := lt_of_le_of_lt (Nat.cast_nonneg k) hu.1
      have hsin : Real.sin (2 * π * (u + 1 / 2)) = -Real.sin (2 * π * u) := by
        rw [show 2 * π * (u + 1 / 2) = 2 * π * u + π by ring, Real.sin_add_pi]
      dsimp only [f]; rw [hsin, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hu0.le,
        ← Real.rpow_neg (by linarith : 0 ≤ u + 1 / 2)]; ring
    have h1 : IntegrableOn f (Ioc (k : ℝ) ((k : ℝ) + 1 / 2)) volume :=
      hf_int.mono_set fun t ht ↦ mem_Ioi.mpr (lt_of_le_of_lt (Nat.cast_nonneg k) ht.1)
    have h2 : IntegrableOn f (Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1)) volume :=
      hf_int.mono_set fun t ht ↦ mem_Ioi.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k, ht.1])
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (1 / 2 : ℝ)
    have hemb := (MeasurableEquiv.addRight (1 / 2 : ℝ)).measurableEmbedding
    have h2' : IntegrableOn (fun u : ℝ ↦ f (u + 1 / 2)) (Ioc (k : ℝ) ((k : ℝ) + 1 / 2)) volume :=
      hpre ▸ (hmp.integrableOn_comp_preimage hemb).mpr h2
    refine ⟨(h1.add h2').congr_fun hpeq measurableSet_Ioc, ?_⟩
    rw [← Ioc_union_Ioc_eq_Ioc (b := (k : ℝ) + 1 / 2) (by linarith) (by linarith),
      setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc h1 h2,
      ← hmp.setIntegral_preimage_emb hemb f (Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1)),
      hpre, ← integral_add h1 h2']
    exact setIntegral_congr_fun measurableSet_Ioc hpeq
  have hpos_on : ∀ (k : ℕ) (u : ℝ), u ∈ Ioo (k : ℝ) ((k : ℝ) + 1 / 2) →
      0 < Real.sin (2 * π * u) * (u ^ (-(s + 1)) - (u + 1 / 2) ^ (-(s + 1))) := fun k u hu ↦ by
    have hper : Real.sin (2 * π * u) = Real.sin (2 * π * (u - k)) := by
      rw [← Real.sin_add_nat_mul_two_pi (2 * π * (u - k)) k]; congr 1; ring
    exact mul_pos (hper ▸ Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
        (by nlinarith [Real.pi_pos, hu.2]))
      (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (lt_of_le_of_lt (Nat.cast_nonneg k) hu.1)
        (by linarith) (by linarith)))
  have h0_pos : 0 < ∫ t in Ioc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1), f t := by
    rw [(hpair 0).2, integral_Ioc_eq_integral_Ioo, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ (hpos_on 0 u hu).le))
      ((hpair 0).1.mono_set Ioo_subset_Ioc_self)]
    exact (by simp [Real.volume_Ioo] :
        0 < volume (Ioo ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1 / 2))).trans_le
      (measure_mono fun u hu ↦ ⟨Function.mem_support.mpr (hpos_on 0 u hu).ne', hu⟩)
  have htail : HasSum (fun k : ℕ ↦ ∫ t in Ioc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1), f t)
      ((∫ t in Ioi (0 : ℝ), f t) - ∫ t in Ioc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1), f t) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hsum
  linarith [htail.nonneg fun k ↦ by
    rw [(hpair (k + 1)).2, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦ (hpos_on (k + 1) u hu).le]

end RealOneDimHelpers

section GeometryHelpers
variable {E : Type*} [NormedAddCommGroup E]
private theorem exists_bound_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {g : E → F} (hg : Continuous g) (hcg : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖g x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hcg.isCompact.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hM₀ x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
private theorem exists_bound_and_lipschitz [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖f x‖ ≤ M) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, ‖f y - f x‖ ≤ L * ‖y - x‖) := by
  refine ⟨exists_bound_of_hasCompactSupport hf.continuous hc, ?_⟩
  obtain ⟨L, hL_nn, hL⟩ :=
    exists_bound_of_hasCompactSupport (hf.continuous_fderiv (by simp)) (hc.fderiv ℝ)
  exact ⟨L, hL_nn, fun x y ↦ Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf.differentiable (by simp)).differentiableAt)
    (fun z _ ↦ hL z) convex_univ trivial trivial⟩
private theorem norm_smul_div_rpow_eq [NormedSpace ℝ E] {α : ℝ} (hα : 0 < α) (r : ℝ) (h : E) :
    ‖(r / ‖h‖ ^ (α + 1)) • h‖ = |r| / ‖h‖ ^ α := by
  by_cases h0 : h = 0
  · subst h0; simp [Real.zero_rpow hα.ne']
  have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp _),
    Real.rpow_add hnp, Real.rpow_one]; field_simp [hnp.ne']
private theorem abs_inner_div_rpow_le [InnerProductSpace ℝ E] {α : ℝ} (hα : 0 < α) (h v : E) :
    |⟪h, v⟫_ℝ / ‖h‖ ^ (α + 1)| ≤ ‖v‖ / ‖h‖ ^ α := by
  by_cases h0 : h = 0
  · subst h0; simp [Real.zero_rpow hα.ne']
  have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp _), Real.rpow_add hnp, Real.rpow_one]
  calc |⟪h, v⟫_ℝ| / (‖h‖ ^ α * ‖h‖)
      ≤ (‖h‖ * ‖v‖) / (‖h‖ ^ α * ‖h‖) := by gcongr; exact abs_real_inner_le_norm _ _
    _ = ‖v‖ / ‖h‖ ^ α := by rw [mul_comm ‖h‖, mul_div_mul_right _ _ hnp.ne']
private theorem exists_unit_vec [InnerProductSpace ℝ E] [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
private theorem sum_inner_div_norm_sq_eq_one [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ξ : E} (hξ : ξ ≠ 0) : ∑ j, (⟪ξ, stdOrthonormalBasis ℝ E j⟫_ℝ / ‖ξ‖) ^ 2 = 1 := by
  set b := stdOrthonormalBasis ℝ E
  simp_rw [div_pow, ← Finset.sum_div]
  have hparseval : ∑ j, ⟪ξ, b j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right ξ
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]).trans h
  rw [hparseval, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))]
end GeometryHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Riesz Directional Symbol and `L²` Hermitian Symmetry -/

section RieszSymbolAndHermitian

/-- The directional Riesz symbol `ξ ↦ I * (⟪ξ, e⟫_ℝ / ‖ξ‖)` (vanishing at `ξ = 0`) in `Lp ℂ ∞`. -/
def rieszDirSymbol (e : E) : Lp ℂ ∞ (volume : Measure E) := -TauCeti.rieszSymbolLp e
/-- Definitional formula for `rieszDirSymbol`. -/
theorem rieszDirSymbol_def (e : E) : rieszDirSymbol e = -TauCeti.rieszSymbolLp e := by rfl
/-- Almost-everywhere evaluation of `rieszDirSymbol e` as `ξ ↦ I * (⟪ξ, e⟫_ℝ / ‖ξ‖)`. -/
theorem coeFn_rieszDirSymbol (e : E) :
    rieszDirSymbol e =ᵐ[volume] fun ξ : E ↦ Complex.I * ((⟪ξ, e⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) := by
  rw [rieszDirSymbol_def]
  filter_upwards [Lp.coeFn_neg (TauCeti.rieszSymbolLp e), TauCeti.coeFn_rieszSymbolLp e]
    with ξ h1 h2; rw [h1, Pi.neg_apply, h2, TauCeti.rieszSymbol_apply]; ring
/-- The `L^∞` norm of `rieszDirSymbol e` is at most `‖e‖`. -/
theorem norm_rieszDirSymbol_le (e : E) : ‖rieszDirSymbol e‖ ≤ ‖e‖ := by
  rw [rieszDirSymbol_def, norm_neg]; exact TauCeti.norm_rieszSymbolLp_le e
@[simp] theorem rieszDirSymbol_zero : rieszDirSymbol (0 : E) = 0 := by simp [rieszDirSymbol_def]
theorem rieszDirSymbol_add (e₁ e₂ : E) :
    rieszDirSymbol (e₁ + e₂) = rieszDirSymbol e₁ + rieszDirSymbol e₂ := by
  rw [rieszDirSymbol_def, rieszDirSymbol_def, rieszDirSymbol_def, TauCeti.rieszSymbolLp_add,
    neg_add]
theorem rieszDirSymbol_smul (c : ℝ) (e : E) :
    rieszDirSymbol (c • e) = (c : ℂ) • rieszDirSymbol e := by
  rw [rieszDirSymbol_def, rieszDirSymbol_def, TauCeti.rieszSymbolLp_smul, smul_neg]
private theorem rieszDirSymbol_sum {ι : Type*} (s : Finset ι) (f : ι → E) :
    rieszDirSymbol (∑ i ∈ s, f i) = ∑ i ∈ s, rieszDirSymbol (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, rieszDirSymbol_add, ih]

private def conjLp : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure E)
private theorem coeFn_conjLp (g : Lp ℂ 2 (volume : Measure E)) :
    conjLp g =ᵐ[volume] fun x : E ↦ star (g x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g
private def compNegLp (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  ((Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_neg volume)).toLp _
private theorem coeFn_compNegLp (g : Lp ℂ 2 (volume : Measure E)) :
    compNegLp g =ᵐ[volume] fun x : E ↦ g (-x) :=
  ((Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_neg volume)).coeFn_toLp
private theorem compNegLp_compNegLp (g : Lp ℂ 2 (volume : Measure E)) :
    compNegLp (compNegLp g) = g := Lp.ext <| by
  filter_upwards [coeFn_compNegLp (compNegLp g),
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_compNegLp g)] with x h1 h2
  simpa only [Function.comp_apply, neg_neg] using h1.trans h2

private theorem conjLp_fourier_eq (g : Lp ℂ 2 (volume : Measure E)) :
    conjLp (𝓕 g) = compNegLp (𝓕 (conjLp g)) := by
  have hcont_neg : Continuous (compNegLp (E := E)) := Isometry.continuous fun f₁ f₂ ↦ by
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Lp.eNorm_def, Lp.eNorm_def]
    have hsub : (compNegLp f₁ - compNegLp f₂ : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
        fun x : E ↦ (f₁ - f₂ : Lp ℂ 2 (volume : Measure E)) (-x) := by
      filter_upwards [Lp.coeFn_sub (compNegLp f₁) (compNegLp f₂), coeFn_compNegLp f₁,
        coeFn_compNegLp f₂, (Measure.measurePreserving_neg
          (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub f₁ f₂)]
        with x h1 h2 h3 h4
      simpa only [Function.comp_apply, Pi.sub_apply] using
        (h1.trans (congrArg₂ (· - ·) h2 h3)).trans h4.symm
    rw [eLpNorm_congr_ae hsub]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (f₁ - f₂))
      (Measure.measurePreserving_neg volume)
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer
    (conjLp.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
    (hcont_neg.comp ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp conjLp.continuous))
    (funext fun φ ↦ ?_)) g
  change conjLp (𝓕 (φ.toLp 2)) = compNegLp (𝓕 (conjLp (φ.toLp 2)))
  have hint_c : Integrable (fun x : E ↦ star (φ x)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (φ.integrable (μ := volume))
  have hmem_c : MemLp (fun x : E ↦ star (φ x)) 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (φ.memLp 2 volume)
  have hconj_eq : conjLp (φ.toLp 2) = hmem_c.toLp _ := Lp.ext <| by
    filter_upwards [coeFn_conjLp (φ.toLp 2), hmem_c.coeFn_toLp, φ.coeFn_toLp 2 volume]
      with x h1 h2 h3; rw [h1, h2, h3]
  have hf_conj : ∀ ξ : E, star (𝓕 (φ : E → ℂ) ξ) = 𝓕 (fun x : E ↦ star (φ x)) (-ξ) := fun ξ ↦ by
    rw [Real.fourier_eq', Real.fourier_eq']
    change Complex.conjCLE.toContinuousLinearMap
      (∫ x : E, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • φ x) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm]
    · exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul,
          ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, inner_neg_right, mul_neg,
          neg_mul, Complex.star_def, neg_neg]; congr 2; push_cast; ring)
    · exact (φ.integrable (μ := volume)).norm.mono'
        (by fun_prop : Continuous fun x : E ↦
          Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • φ x).aestronglyMeasurable
        (.of_forall fun x ↦ by rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (𝓕 (φ.toLp 2)),
    SchwartzMap.toLp_fourier_eq φ ▸ (𝓕 φ).coeFn_toLp 2 volume,
    coeFn_compNegLp (𝓕 (conjLp (φ.toLp 2))),
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
      (hconj_eq ▸ hint_c.coeFn_fourier_toLp hmem_c)] with ξ h1 h2 h3 h4
  simp only [Function.comp_apply] at h4; rw [h1, h2, h3, h4, SchwartzMap.fourier_coe, hf_conj]

/-- **Hermitian symmetry of the `L²` Fourier transform of a real function**: for every
`f : Lp ℝ 2 volume`, `star (𝓕 (ofReal ∘ f) ξ) = 𝓕 (ofReal ∘ f) (-ξ)` almost everywhere. -/
theorem fourier_ofReal_hermitian_ae (f : Lp ℝ 2 (volume : Measure E)) :
    ∀ᵐ ξ : E ∂volume,
      star ((𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ) =
        (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) (-ξ) := by
  set g : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp f
  have hg : conjLp g = g := Lp.ext <| by
    filter_upwards [coeFn_conjLp g, Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
    rw [h1, h2]; simp
  have h : conjLp (𝓕 g) = compNegLp (𝓕 g) := by simpa only [hg] using conjLp_fourier_eq g
  filter_upwards [h ▸ coeFn_conjLp (𝓕 g), coeFn_compNegLp (𝓕 g)] with ξ h1 h2
  exact h1.symm.trans h2
/-- **Real-valuedness of `𝓕⁻ G` under Hermitian symmetry**: if `G : Lp ℂ 2 volume` satisfies
`star (G ξ) = G (-ξ)` almost everywhere, then `(𝓕⁻ G x).im = 0` almost everywhere. -/
theorem im_fourierInv_eq_zero_ae_of_hermitian {G : Lp ℂ 2 (volume : Measure E)}
    (hG : ∀ᵐ ξ : E ∂volume, star (G ξ) = G (-ξ)) :
    ∀ᵐ x : E ∂volume, ((𝓕⁻ G : Lp ℂ 2 (volume : Measure E)) x).im = 0 := by
  have hfix : compNegLp (conjLp G) = G := Lp.ext <| by
    filter_upwards [coeFn_compNegLp (conjLp G),
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_conjLp G),
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae hG]
      with ξ h1 h2 h3
    simp only [Function.comp_apply, neg_neg] at h2 h3; exact h1.trans (h2.trans h3)
  have hconj : conjLp (𝓕⁻ G) = 𝓕⁻ G := by
    have h := conjLp_fourier_eq (𝓕⁻ G); rw [FourierTransform.fourier_fourierInv_eq] at h
    have h2 := congrArg (fun H : Lp ℂ 2 (volume : Measure E) ↦ 𝓕⁻ (compNegLp H)) h
    rw [compNegLp_compNegLp, FourierTransform.fourierInv_fourier_eq, hfix] at h2; exact h2.symm
  filter_upwards [hconj ▸ coeFn_conjLp (𝓕⁻ G)] with x hx
  have him := congrArg Complex.im hx.symm; simp only [Complex.star_def, Complex.conj_im] at him
  linarith
/-- If `G : Lp ℂ 2 volume` satisfies `star (G ξ) = G (-ξ)` a.e., then `ofReal ∘ Re (𝓕⁻ G) = 𝓕⁻ G`
in `Lp ℂ 2 volume`. -/
theorem ofReal_compLp_re_fourierInv_of_hermitian {G : Lp ℂ 2 (volume : Measure E)}
    (hG : ∀ᵐ ξ : E ∂volume, star (G ξ) = G (-ξ)) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp (𝓕⁻ G)) = 𝓕⁻ G := Lp.ext <| by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp (𝓕⁻ G)),
    Complex.reCLM.coeFn_compLp (𝓕⁻ G), im_fourierInv_eq_zero_ae_of_hermitian hG] with x h1 h2 h3
  rw [h1, h2]; exact Complex.ext rfl (by simp [h3])

end RieszSymbolAndHermitian

/-! ### Part 2: Fourier-Analytic Fractional `s`-Gradient and Plancherel Identities -/

section FourierFracGrad

variable {s : ℝ}

/-- Shieh--Spector / Šilhavý Fourier-analytic fractional `s`-gradient `∇^s u ∈ Lp E 2 volume`,
assembled along `stdOrthonormalBasis ℝ E` via `rieszDirSymbol (b j) • u.weightedFourier`. -/
def fracGrad (u : RealFracSobolev E s) : Lp E 2 (volume : Measure E) :=
  let b := stdOrthonormalBasis ℝ E
  ∑ j, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLp
    (Complex.reCLM.compLp (𝓕⁻ (rieszDirSymbol (b j) • u.weightedFourier)))
/-- Definitional formula for `RealFracSobolev.fracGrad`. -/
theorem fracGrad_def (u : RealFracSobolev E s) :
    fracGrad u =
      ∑ j, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (stdOrthonormalBasis ℝ E j)).compLp
        (Complex.reCLM.compLp
          (𝓕⁻ (rieszDirSymbol (stdOrthonormalBasis ℝ E j) • u.weightedFourier))) := by rfl

private def fracGradCompCLM (e : E) :
    Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp E 2 (volume : Measure E) :=
  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).compLpL 2 volume) ∘L
    (Complex.reCLM.compLpL 2 volume) ∘L
    ((FourierTransform.fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure E))).restrictScalars ℝ) ∘L
    (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
      (volume : Measure E) ∞ 2 2 (rieszDirSymbol e)).restrictScalars ℝ)
private theorem fracGrad_eq_sum_compCLM (u : RealFracSobolev E s) :
    fracGrad u = ∑ j, fracGradCompCLM (stdOrthonormalBasis ℝ E j) u.weightedFourier := by
  rw [fracGrad_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) _).compLp
    (Complex.reCLM.compLp (𝓕⁻ (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
      (volume : Measure E) ∞ 2 2 (rieszDirSymbol _)) u.weightedFourier)))
  congr 3
/-- For `s < 0`, `fracGrad` defaults to `0` (matching `weightedFourier_of_neg`). -/
theorem fracGrad_of_neg (hs : s < 0) (u : RealFracSobolev E s) : fracGrad u = 0 := by
  rw [fracGrad_eq_sum_compCLM, weightedFourier_of_neg hs u]; simp
@[simp] theorem fracGrad_zero : fracGrad (0 : RealFracSobolev E s) = 0 := by
  rw [fracGrad_eq_sum_compCLM, weightedFourier_zero]; simp
@[simp] theorem fracGrad_add (u v : RealFracSobolev E s) :
    fracGrad (u + v) = fracGrad u + fracGrad v := by
  rw [fracGrad_eq_sum_compCLM, fracGrad_eq_sum_compCLM, fracGrad_eq_sum_compCLM,
    weightedFourier_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ map_add _ _ _
@[simp] theorem fracGrad_neg (u : RealFracSobolev E s) : fracGrad (-u) = -fracGrad u := by
  rw [fracGrad_eq_sum_compCLM, fracGrad_eq_sum_compCLM, weightedFourier_neg,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ map_neg _ _
@[simp] theorem fracGrad_sub (u v : RealFracSobolev E s) :
    fracGrad (u - v) = fracGrad u - fracGrad v := by
  rw [sub_eq_add_neg, fracGrad_add, fracGrad_neg, ← sub_eq_add_neg]
@[simp] theorem fracGrad_smul (c : ℝ) (u : RealFracSobolev E s) :
    fracGrad (c • u) = c • fracGrad u := by
  rw [fracGrad_eq_sum_compCLM, fracGrad_eq_sum_compCLM, weightedFourier_smul,
    Complex.coe_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

/-- **Basis-independent directional Fourier symbol of `fracGrad`** (`Lp` equality form):
for `0 ≤ s`, every direction `e : E`, and `u : RealFracSobolev E s`,
`𝓕 (ofReal ∘ ⟪e, fracGrad u⟫) = rieszDirSymbol e • u.weightedFourier`. -/
theorem fourier_inner_fracGrad (hs : 0 ≤ s) (e : E) (u : RealFracSobolev E s) :
    𝓕 (Complex.ofRealCLM.compLp ((innerSL ℝ e).compLp (fracGrad u))) =
      (rieszDirSymbol e • u.weightedFourier : Lp ℂ 2 (volume : Measure E)) := by
  set b := stdOrthonormalBasis ℝ E
  set c : Fin (Module.finrank ℝ E) → Lp ℝ 2 (volume : Measure E) := fun j ↦
    Complex.reCLM.compLp (𝓕⁻ (rieszDirSymbol (b j) • u.weightedFourier))
  have hinner : (innerSL ℝ e).compLp (fracGrad u) = ∑ j, ⟪e, b j⟫_ℝ • c j := Lp.ext <| by
    filter_upwards [(innerSL ℝ e).coeFn_compLp (fracGrad u),
      Lp.coeFn_finsetSum Finset.univ (fun j ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLp (c j)),
      ae_all_iff.mpr fun j ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).coeFn_compLp (c j),
      Lp.coeFn_finsetSum Finset.univ (fun j ↦ ⟪e, b j⟫_ℝ • c j),
      ae_all_iff.mpr fun j ↦ Lp.coeFn_smul ⟪e, b j⟫_ℝ (c j)] with x h1 h2 h3 h4 h5
    rw [h1, fracGrad_def, h2, Finset.sum_apply, h4, Finset.sum_apply, innerSL_apply_apply,
      inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [h3 j, h5 j, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        real_inner_smul_right, smul_eq_mul, mul_comm]
  have hherm : ∀ v : E, ∀ᵐ ξ : E ∂volume,
      star ((rieszDirSymbol v • u.weightedFourier : Lp ℂ 2 (volume : Measure E)) ξ) =
        (rieszDirSymbol v • u.weightedFourier : Lp ℂ 2 (volume : Measure E)) (-ξ) := fun v ↦ by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszDirSymbol v) u.weightedFourier,
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_lpSMul (r := 2) (rieszDirSymbol v) u.weightedFourier),
      coeFn_rieszDirSymbol v,
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_rieszDirSymbol v),
      weightedFourier_ae hs u,
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        (weightedFourier_ae hs u),
      fourier_ofReal_hermitian_ae u.toLp] with ξ h1 h2 h3 h4 h5 h6 h7
    simp only [Function.comp_apply, Pi.smul_apply', smul_eq_mul, Pi.mul_apply] at h1 h2 h4 h6
    have hw : star (u.weightedFourier ξ) = u.weightedFourier (-ξ) := by
      rw [h5, h6, norm_neg, star_smul, star_trivial, fourierLp_def, h7]
    rw [h1, h2, h3, h4, star_mul', hw]; congr 1
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left,
      norm_neg, neg_div, Complex.ofReal_neg]; ring
  have hofReal : Complex.ofRealCLM.compLp ((innerSL ℝ e).compLp (fracGrad u)) =
      ∑ j, (⟪e, b j⟫_ℝ : ℂ) • 𝓕⁻ (rieszDirSymbol (b j) • u.weightedFourier) := by
    rw [hinner]; change (Complex.ofRealCLM.compLpL 2 volume) (∑ j, ⟪e, b j⟫_ℝ • c j) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Complex.coe_smul]
    exact congrArg _ (ofReal_compLp_re_fourierInv_of_hermitian (hherm (b j)))
  rw [hofReal]; change (Lp.fourierTransformₗᵢ E ℂ) (∑ j, _) = _; rw [map_sum]
  simp_rw [map_smul]
  change ∑ j : Fin (Module.finrank ℝ E),
    (⟪e, b j⟫_ℝ : ℂ) • 𝓕 (𝓕⁻ (rieszDirSymbol (b j) • u.weightedFourier)) = _
  simp_rw [FourierTransform.fourier_fourierInv_eq]
  have hsym : ∑ j, (⟪e, b j⟫_ℝ : ℂ) • rieszDirSymbol (b j) = rieszDirSymbol e := by
    conv_rhs => rw [← (by simpa only [real_inner_comm e] using b.sum_repr' e :
      ∑ j, ⟪e, b j⟫_ℝ • b j = e), rieszDirSymbol_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (rieszDirSymbol_smul _ _).symm
  rw [← hsym]; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦
      (⟪e, b j⟫_ℝ : ℂ) • (rieszDirSymbol (b j) • u.weightedFourier : Lp ℂ 2 (volume : Measure E))),
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (⟪e, b j⟫_ℝ : ℂ)
      (rieszDirSymbol (b j) • u.weightedFourier : Lp ℂ 2 (volume : Measure E)),
    ae_all_iff.mpr fun j ↦ Lp.coeFn_lpSMul (r := 2) (rieszDirSymbol (b j)) u.weightedFourier,
    Lp.coeFn_lpSMul (r := 2) (∑ j, (⟪e, b j⟫_ℝ : ℂ) • rieszDirSymbol (b j)) u.weightedFourier,
    Lp.coeFn_finsetSum Finset.univ (fun j ↦ (⟪e, b j⟫_ℝ : ℂ) • rieszDirSymbol (b j)),
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (⟪e, b j⟫_ℝ : ℂ) (rieszDirSymbol (b j))]
    with ξ h1 h2 h3 h4 h5 h6
  rw [h1, Finset.sum_apply, h4, Pi.smul_apply', h5, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [h2 j, Pi.smul_apply, h3 j, Pi.smul_apply', h6 j, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
/-- **Directional Fourier characterization (`weightedFourier` form)** (`0 ≤ s`). -/
theorem fourier_inner_fracGrad_ae (hs : 0 ≤ s) (e : E) (u : RealFracSobolev E s) :
    (𝓕 (Complex.ofRealCLM.compLp ((innerSL ℝ e).compLp (fracGrad u))) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ Complex.I * ((⟪ξ, e⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * u.weightedFourier ξ := by
  rw [fourier_inner_fracGrad hs e u]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszDirSymbol e) u.weightedFourier,
    coeFn_rieszDirSymbol e] with ξ h1 h2; rw [h1, Pi.smul_apply', h2, smul_eq_mul]
/-- **Expanded directional Fourier characterization** (`0 ≤ s`). -/
theorem fourier_inner_fracGrad_ae_expanded (hs : 0 ≤ s) (e : E) (u : RealFracSobolev E s) :
    (𝓕 (Complex.ofRealCLM.compLp ((innerSL ℝ e).compLp (fracGrad u))) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ Complex.I * ((⟪ξ, e⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) *
        (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * u.fourierLp ξ := by
  filter_upwards [fourier_inner_fracGrad_ae hs e u, weightedFourier_ae hs u] with ξ h1 h2
  rw [h1, h2, Complex.real_smul]; ring

private theorem inner_fracGrad_eq_integral_sum (hs : 0 ≤ s) (u v : RealFracSobolev E s) :
    ⟪fracGrad u, fracGrad v⟫_ℝ =
      ∫ ξ : E, (∑ j, (⟪ξ, stdOrthonormalBasis ℝ E j⟫_ℝ / ‖ξ‖) ^ 2) *
        RCLike.re ⟪u.weightedFourier ξ, v.weightedFourier ξ⟫_ℂ := by
  set b := stdOrthonormalBasis ℝ E
  have hre_ae : ∀ j,
      (fun ξ : E ↦ Complex.reCLM
        ⟪(rieszDirSymbol (b j) • u.weightedFourier : Lp ℂ 2 (volume : Measure E)) ξ,
          (rieszDirSymbol (b j) • v.weightedFourier : Lp ℂ 2 (volume : Measure E)) ξ⟫_ℂ) =ᵐ[volume]
      fun ξ : E ↦ (⟪ξ, b j⟫_ℝ / ‖ξ‖) ^ 2 *
        RCLike.re ⟪u.weightedFourier ξ, v.weightedFourier ξ⟫_ℂ := fun j ↦ by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszDirSymbol (b j)) u.weightedFourier,
      Lp.coeFn_lpSMul (r := 2) (rieszDirSymbol (b j)) v.weightedFourier,
      coeFn_rieszDirSymbol (b j)] with ξ h1 h2 h3
    rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, inner_smul_left, inner_smul_right,
      Complex.reCLM_apply, ← mul_assoc,
      show starRingEnd ℂ (Complex.I * ((⟪ξ, b j⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)) *
        (Complex.I * ((⟪ξ, b j⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)) = (((⟪ξ, b j⟫_ℝ / ‖ξ‖) ^ 2 : ℝ) : ℂ) by
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_pow]
          calc _ = -(Complex.I * Complex.I) * ((⟪ξ, b j⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) ^ 2 := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring,
      Complex.re_ofReal_mul, RCLike.re_to_complex]
  have hterm_ae : ∀ j, (fun x : E ↦ ⟪(innerSL ℝ (b j)).compLp (fracGrad u) x,
        (innerSL ℝ (b j)).compLp (fracGrad v) x⟫_ℝ) =ᵐ[volume]
      fun x : E ↦ ⟪b j, (fracGrad u) x⟫_ℝ * ⟪b j, (fracGrad v) x⟫_ℝ := fun j ↦ by
    filter_upwards [(innerSL ℝ (b j)).coeFn_compLp (fracGrad u),
      (innerSL ℝ (b j)).coeFn_compLp (fracGrad v)] with x h1 h2; simp [h1, h2, mul_comm]
  have hdecomp : ⟪fracGrad u, fracGrad v⟫_ℝ =
      ∑ j, ⟪(innerSL ℝ (b j)).compLp (fracGrad u), (innerSL ℝ (b j)).compLp (fracGrad v)⟫_ℝ := by
    rw [L2.inner_def]; simp_rw [L2.inner_def, integral_congr_ae (hterm_ae _)]
    rw [← integral_finsetSum _ fun j _ ↦ (L2.integrable_inner _ _).congr (hterm_ae j)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [← b.sum_inner_mul_inner ((fracGrad u) x) ((fracGrad v) x)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm ((fracGrad u) x) (b j)]
  have hcomp : ∀ j, ⟪(innerSL ℝ (b j)).compLp (fracGrad u),
      (innerSL ℝ (b j)).compLp (fracGrad v)⟫_ℝ =
      ∫ ξ : E, (⟪ξ, b j⟫_ℝ / ‖ξ‖) ^ 2 *
        RCLike.re ⟪u.weightedFourier ξ, v.weightedFourier ξ⟫_ℂ := fun j ↦ by
    set fj := (innerSL ℝ (b j)).compLp (fracGrad u); set gj := (innerSL ℝ (b j)).compLp (fracGrad v)
    have href : ⟪fj, gj⟫_ℝ =
        RCLike.re ⟪Complex.ofRealCLM.compLp fj, Complex.ofRealCLM.compLp gj⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def, RCLike.re_to_complex]; change _ = Complex.reCLM (∫ x : E, _)
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp fj, Complex.ofRealCLM.coeFn_compLp gj]
        with x h1 h2; simp [h1, h2]
    rw [href, ← Lp.inner_fourier_eq, fourier_inner_fracGrad hs, fourier_inner_fracGrad hs,
      L2.inner_def, RCLike.re_to_complex]; change Complex.reCLM (∫ ξ : E, _) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    exact integral_congr_ae (hre_ae j)
  rw [hdecomp]; simp_rw [hcomp]
  rw [← integral_finsetSum _ fun j _ ↦
    (Complex.reCLM.integrable_comp (L2.integrable_inner _ _)).congr (hre_ae j)]
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [← Finset.sum_mul])

/-- **Exact Plancherel inner product identity** (`[Nontrivial E]`, `0 ≤ s`). -/
theorem inner_fracGrad_eq_fracDirichletForm [Nontrivial E] (hs : 0 ≤ s)
    (u v : RealFracSobolev E s) : ⟪fracGrad u, fracGrad v⟫_ℝ = u.fracDirichletForm v := by
  rw [inner_fracGrad_eq_integral_sum hs u v, fracDirichletForm_def, L2.inner_def,
    RCLike.re_to_complex]; change _ = Complex.reCLM (∫ ξ : E, _)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  exact integral_congr_ae ((Measure.ae_ne volume 0).mono fun ξ hξ ↦ by
    dsimp only; rw [sum_inner_div_norm_sq_eq_one hξ, one_mul, Complex.reCLM_apply,
      RCLike.re_to_complex])
/-- **Integral Plancherel inner product identity** (`[Nontrivial E]`, `0 ≤ s`). -/
theorem integral_inner_fracGrad_eq_fracDirichletForm [Nontrivial E] (hs : 0 ≤ s)
    (u v : RealFracSobolev E s) :
    ∫ x : E, ⟪(fracGrad u) x, (fracGrad v) x⟫_ℝ = u.fracDirichletForm v := by
  rw [← L2.inner_def, inner_fracGrad_eq_fracDirichletForm hs u v]
/-- **Exact Plancherel energy identity** (`[Nontrivial E]`, `0 ≤ s`). -/
theorem norm_fracGrad_sq_eq_fracSeminormSq [Nontrivial E] (hs : 0 ≤ s)
    (u : RealFracSobolev E s) : ‖fracGrad u‖ ^ 2 = u.fracSeminormSq := by
  rw [← real_inner_self_eq_norm_sq, inner_fracGrad_eq_fracDirichletForm hs u u, fracSeminormSq_def]
/-- **Integral Plancherel energy identity** (`[Nontrivial E]`, `0 ≤ s`). -/
theorem integral_norm_fracGrad_sq_eq_fracSeminormSq [Nontrivial E] (hs : 0 ≤ s)
    (u : RealFracSobolev E s) : ∫ x : E, ‖(fracGrad u) x‖ ^ 2 = u.fracSeminormSq := by
  simp_rw [← real_inner_self_eq_norm_sq]; rw [fracSeminormSq_def]
  exact integral_inner_fracGrad_eq_fracDirichletForm hs u u
/-- Boundedness of `fracGrad`: `‖fracGrad u‖ ≤ ‖u‖` for `0 ≤ s`. -/
theorem norm_fracGrad_le (hs : 0 ≤ s) (u : RealFracSobolev E s) : ‖fracGrad u‖ ≤ ‖u‖ := by
  have hsq : ‖fracGrad u‖ ^ 2 ≤ u.fracSeminormSq := by
    rw [← real_inner_self_eq_norm_sq, inner_fracGrad_eq_integral_sum hs u u,
      fracSeminormSq_def, fracDirichletForm_def, L2.inner_def, RCLike.re_to_complex]
    change _ ≤ Complex.reCLM (∫ ξ : E, _)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hdom : Integrable (fun ξ : E ↦ RCLike.re ⟪u.weightedFourier ξ, u.weightedFourier ξ⟫_ℂ)
        volume := Complex.reCLM.integrable_comp (L2.integrable_inner _ _)
    have hle_one : ∀ ξ : E, ∑ j, (⟪ξ, stdOrthonormalBasis ℝ E j⟫_ℝ / ‖ξ‖) ^ 2 ≤ 1 := fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · exact (sum_inner_div_norm_sq_eq_one hξ).le
    refine integral_mono (hdom.mono' ((Finset.measurable_sum _ fun j _ ↦ by
      fun_prop).aestronglyMeasurable.mul hdom.aestronglyMeasurable) (.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          inner_self_nonneg)]
        exact mul_le_of_le_one_left inner_self_nonneg (hle_one ξ))) hdom fun ξ ↦
      mul_le_of_le_one_left inner_self_nonneg (hle_one ξ)
  exact le_of_sq_le_sq (hsq.trans (fracSeminormSq_le_norm_sq u)) (norm_nonneg u)
/-- Hilbert norm decomposition via `fracGrad` (`[Nontrivial E]`, `0 ≤ s`). -/
theorem norm_sq_eq_norm_fracGrad_sq_add [Nontrivial E] (hs : 0 ≤ s)
    (u : RealFracSobolev E s) : ‖u‖ ^ 2 = ‖fracGrad u‖ ^ 2 + ‖u.toLp‖ ^ 2 := by
  rw [norm_sq_eq, norm_fracGrad_sq_eq_fracSeminormSq hs u]
/-- Strict kernel characterization of `fracGrad` (`[Nontrivial E]`, `0 ≤ s`). -/
theorem fracGrad_eq_zero_iff [Nontrivial E] (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    fracGrad u = 0 ↔ u = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖fracGrad u‖),
    norm_fracGrad_sq_eq_fracSeminormSq hs u, fracSeminormSq_eq_zero_iff hs u]
variable (E s) in
/-- Continuous real-linear fractional `s`-gradient `RealFracSobolev E s →L[ℝ] Lp E 2 volume`. -/
def fracGradCLM : RealFracSobolev E s →L[ℝ] Lp E 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fracGrad (E := E) (s := s), map_add' := fracGrad_add, map_smul' := fracGrad_smul }
    1 (fun u ↦ by
      change ‖fracGrad u‖ ≤ 1 * ‖u‖; rw [one_mul]
      by_cases hs : 0 ≤ s
      · exact norm_fracGrad_le hs u
      · rw [fracGrad_of_neg (lt_of_not_ge hs) u, norm_zero]; exact norm_nonneg u)
@[simp] theorem fracGradCLM_apply (u : RealFracSobolev E s) :
    fracGradCLM E s u = fracGrad u := by rfl

end FourierFracGrad

/-! ### Part 3: Normalization Constant `fracGradConst` and Positivity (`0 < s < 1`) -/

section FracGradConst

private theorem integrable_of_rpow_bounds [Nontrivial E] {F : Type*} [NormedAddCommGroup F]
    {s C₁ C₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {f : E → F}
    (hf_meas : AEStronglyMeasurable f volume)
    (h1 : ∀ h ∈ ball (0 : E) 1, h ≠ 0 → ‖f h‖ ≤ C₁ * ‖h‖ ^ (1 - (Module.finrank ℝ E : ℝ) - s))
    (h2 : ∀ h : E, h ≠ 0 → ‖f h‖ ≤ C₂ * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) :
    Integrable f volume := by
  have hcov : ball (0 : E) 1 ∪ (closedBall (0 : E) (1 / 2))ᶜ = univ := by
    ext h; simp only [mem_union, mem_ball, mem_compl_iff, mem_closedBall, dist_zero_right,
      mem_univ, iff_true]
    by_cases hh : ‖h‖ ≤ 1 / 2
    · exact Or.inl (by linarith)
    · exact Or.inr hh
  rw [← integrableOn_univ, ← hcov]
  refine IntegrableOn.union
    (((TauCeti.integrableOn_norm_rpow_ball (mu := (volume : Measure E))
      (s := 1 - (Module.finrank ℝ E : ℝ) - s) (by linarith)).const_mul C₁).mono'
      hf_meas.restrict ?_)
    ((((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E)
      (mu := (volume : Measure E)) (s := -((Module.finrank ℝ E : ℝ) + s))
      (by norm_num)).mpr (by linarith)).const_mul C₂).mono' hf_meas.restrict ?_)
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with h hh h0; exact h1 h hh h0
  · filter_upwards [ae_restrict_mem isClosed_closedBall.isOpen_compl.measurableSet] with h hh
    exact h2 h (norm_pos_iff.mp (by linarith [show 1 / 2 < ‖h‖ by simpa [mem_closedBall] using hh]))

private theorem integrable_cexp_sub_one_mul_inner_div_rpow [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (e ξ : E) :
    Integrable (fun h : E ↦
      (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1) *
        ((⟪h, e⟫_ℝ / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1) : ℝ) : ℂ)) volume := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hNs : 0 < N + s := by have : 0 < Module.finrank ℝ E := Module.finrank_pos; positivity
  have hmeas : AEStronglyMeasurable (fun h : E ↦
      (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1) *
        ((⟪h, e⟫_ℝ / ‖h‖ ^ (N + s + 1) : ℝ) : ℂ)) volume :=
    ((by fun_prop : Measurable fun h : E ↦
        Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1).mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_id.inner continuous_const).measurable.div
          (measurable_norm.pow_const (N + s + 1))))).aestronglyMeasurable
  have hbd : ∀ h : E, h ≠ 0 →
      ‖((⟪h, e⟫_ℝ / ‖h‖ ^ (N + s + 1) : ℝ) : ℂ)‖ ≤ ‖e‖ * ‖h‖ ^ (-(N + s)) := fun h _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg (norm_nonneg h), ← div_eq_mul_inv]
    exact abs_inner_div_rpow_le hNs h e
  refine integrable_of_rpow_bounds (C₁ := 2 * π * ‖ξ‖ * ‖e‖) (C₂ := 2 * ‖e‖) hs₀ hs₁ hmeas
    (fun h _ h0 ↦ ?_) (fun h h0 ↦ ?_)
  · have h1 : ‖Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1‖ ≤ 2 * π * ‖ξ‖ * ‖h‖ :=
      (norm_cexp_mul_I_sub_one_le _).trans <| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h ξ) (by positivity)).trans_eq
          (by ring)
    rw [norm_mul]
    calc _ ≤ (2 * π * ‖ξ‖ * ‖h‖) * (‖e‖ * ‖h‖ ^ (-(N + s))) :=
          mul_le_mul h1 (hbd h h0) (norm_nonneg _) (by positivity)
      _ = (2 * π * ‖ξ‖ * ‖e‖) * (‖h‖ ^ (1 : ℝ) * ‖h‖ ^ (-(N + s))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add (norm_pos_iff.mpr h0)]; congr 2; ring
  · have h1 : ‖Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1‖ ≤ 2 := by
      have := norm_sub_le (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I)) 1
      rw [Complex.norm_exp_ofReal_mul_I, norm_one] at this; linarith
    rw [norm_mul]
    exact (mul_le_mul h1 (hbd h h0) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem integrable_inner_mul_sin_div_rpow [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (e ξ : E) :
    Integrable (fun h : E ↦
      ⟪h, e⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) volume :=
  (Complex.imCLM.integrable_comp (integrable_cexp_sub_one_mul_inner_div_rpow hs₀ hs₁ e ξ)).congr
    (.of_forall fun h ↦ by
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.exp_ofReal_mul_I_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, sub_zero]; ring)

private def gradSinIntegral (s : ℝ) (e : E) : ℝ :=
  ∫ h : E, ⟪h, e⟫_ℝ * Real.sin (2 * π * ⟪h, e⟫_ℝ) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)

private theorem gradSinIntegral_eq_of_norm_eq_one {s : ℝ} {e₁ e₂ : E}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) : gradSinIntegral s e₁ = gradSinIntegral s e₂ := by
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₂ - e₁))ᗮ.reflection
  have hR : R e₂ = e₁ := Submodule.reflection_sub (h2.trans h1.symm)
  rw [gradSinIntegral, gradSinIntegral,
    ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun h ↦ by dsimp only; rw [R.norm_map, ← hR, R.inner_map_map])

private theorem gradSinIntegral_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) : 0 < gradSinIntegral s e₀ := by
  set d : ℕ := Module.finrank ℝ E
  set V := (ℝ ∙ e₀)ᗮ
  have hdim : (Module.finrank ℝ V : ℝ) + 1 = (d : ℝ) := by
    have hspan : Module.finrank ℝ (ℝ ∙ e₀) = 1 :=
      finrank_span_singleton (fun h0 ↦ by simp [h0] at he₀)
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
    exact_mod_cast (show Module.finrank ℝ V + 1 = d by linarith)
  set S : WithLp 2 (ℝ × V) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.toSpanUnitSingleton e₀ he₀)
      (LinearIsometryEquiv.refl ℝ V)).trans (Submodule.orthogonalDecomposition (ℝ ∙ e₀)).symm
  set Φ : ℝ × V ≃ᵐ E := (MeasurableEquiv.toLp 2 (ℝ × V)).trans S.toMeasurableEquiv
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    S.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ V)
  have hcongr : (fun p : ℝ × V ↦
      ⟪Φ p, e₀⟫_ℝ * Real.sin (2 * π * ⟪Φ p, e₀⟫_ℝ) / ‖Φ p‖ ^ ((d : ℝ) + s + 1)) =
      fun p : ℝ × V ↦ p.1 * Real.sin (2 * π * p.1) /
        (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (((d : ℝ) + s + 1) / 2) := by
    ext p
    have h1 : ⟪Φ p, e₀⟫_ℝ = p.1 := by
      have hS : Φ p = p.1 • e₀ + (p.2 : E) := by
        simp [Φ, S, LinearIsometryEquiv.withLpProdCongr, LinearIsometryEquiv.toSpanUnitSingleton]
        rfl
      rw [hS, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀,
        ← real_inner_comm (p.2 : E) e₀, p.2.2 e₀ (Submodule.mem_span_singleton_self e₀)]; simp
    have h2 : ‖Φ p‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (Φ p))]; congr 1
      change ‖S (WithLp.toLp 2 p)‖ ^ 2 = _
      rw [S.norm_map, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rfl
    rw [h1, h2, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 2; ring
  have hint_prod : Integrable (fun p : ℝ × V ↦ p.1 * Real.sin (2 * π * p.1) /
      (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (((d : ℝ) + s + 1) / 2)) (volume.prod volume) :=
    ((hmp.integrable_comp_emb Φ.measurableEmbedding).mpr
      (integrable_inner_mul_sin_div_rpow hs₀ hs₁ e₀ e₀)).congr (.of_forall (congrFun hcongr))
  set c : ℝ := ∫ u : V, (1 + ‖u‖ ^ 2) ^ (-(((d : ℝ) + s + 1) / 2))
  have hc_pos : 0 < c := by
    have hc_int : Integrable (fun u : V ↦ (1 + ‖u‖ ^ 2) ^ (-(((d : ℝ) + s + 1) / 2))) volume := by
      simpa only [neg_div] using integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume)
        (r := (d : ℝ) + s + 1) (by linarith)
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hc_int,
      show Function.support (fun u : V ↦ (1 + ‖u‖ ^ 2) ^ (-(((d : ℝ) + s + 1) / 2))) = univ by
        ext u; simp only [Function.mem_support, mem_univ, iff_true]
        exact (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖u‖ ^ 2) _).ne']
    exact isOpen_univ.measure_pos volume univ_nonempty
  set g : ℝ → ℝ := fun t ↦ t * Real.sin (2 * π * t) * |t| ^ (-(s + 2))
  have hslice_ae : (fun t : ℝ ↦
      ∫ h' : V, t * Real.sin (2 * π * t) / (t ^ 2 + ‖h'‖ ^ 2) ^ (((d : ℝ) + s + 1) / 2)) =ᵐ[volume]
      fun t : ℝ ↦ c * g t := (Measure.ae_ne volume 0).mono fun t ht ↦ by
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure V))
      (fun h' : V ↦ (t ^ 2 + ‖h'‖ ^ 2) ^ (-(((d : ℝ) + s + 1) / 2))) |t| (hR := ht_pos.le)
    rw [show (fun u : V ↦ (t ^ 2 + ‖|t| • u‖ ^ 2) ^ (-(((d : ℝ) + s + 1) / 2))) =
        fun u : V ↦ |t| ^ (-((d : ℝ) + s + 1)) * (1 + ‖u‖ ^ 2) ^ (-(((d : ℝ) + s + 1) / 2)) by
      ext u; rw [norm_smul, Real.norm_eq_abs, abs_abs, mul_pow, ← sq_abs t,
        show |t| ^ 2 + |t| ^ 2 * ‖u‖ ^ 2 = |t| ^ 2 * (1 + ‖u‖ ^ 2) by ring,
        Real.mul_rpow (sq_nonneg |t|) (by positivity), ← Real.rpow_natCast |t| 2,
        ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring,
      integral_const_mul, smul_eq_mul] at hscale
    have hmul := congrArg (fun x : ℝ ↦ |t| ^ Module.finrank ℝ V * x) hscale
    simp_rw [← mul_assoc] at hmul
    rw [mul_inv_cancel₀ (pow_ne_zero _ ht_pos.ne'), one_mul,
      ← Real.rpow_natCast |t| (Module.finrank ℝ V), ← Real.rpow_add ht_pos] at hmul
    have hinner : (∫ h' : V, (t ^ 2 + ‖h'‖ ^ 2) ^ (-(((d : ℝ) + s + 1) / 2))) =
        |t| ^ (-(s + 2)) * c := by rw [← hmul]; congr 2; linarith
    dsimp only [g]
    rw [show (∫ h' : V, t * Real.sin (2 * π * t) / (t ^ 2 + ‖h'‖ ^ 2) ^ (((d : ℝ) + s + 1) / 2)) =
        t * Real.sin (2 * π * t) * (|t| ^ (-(s + 2)) * c) by
      rw [← hinner, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun h' ↦ by
        dsimp only; rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)])]; ring
  have hstep : gradSinIntegral s e₀ = c * ∫ t : ℝ, g t := by
    rw [gradSinIntegral, ← hmp.integral_comp Φ.measurableEmbedding, hcongr,
      integral_prod _ hint_prod, integral_congr_ae hslice_ae, integral_const_mul]
  have hg_int : Integrable g volume :=
    ((hint_prod.integral_prod_left.congr hslice_ae).const_mul c⁻¹).congr (.of_forall fun t ↦ by
      simp [inv_mul_cancel_left₀ hc_pos.ne'])
  have hg_eq_Ioi : EqOn g (fun t : ℝ ↦ Real.sin (2 * π * t) / t ^ (s + 1)) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    simp only [g, abs_of_pos ht0, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    calc _ = Real.sin (2 * π * t) * (t ^ (1 : ℝ) * t ^ (-(s + 2))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by simp [g, mul_neg, Real.sin_neg, abs_neg]
  have heven : (∫ t : ℝ, g t) = 2 * ∫ t in Ioi (0 : ℝ), Real.sin (2 * π * t) / t ^ (s + 1) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
    rw [← integral_add_compl measurableSet_Ioi hg_int, compl_Ioi, integral_Iic_eq_integral_Iio,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iio 0), hpre,
      setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hg_even t),
      setIntegral_congr_fun measurableSet_Ioi hg_eq_Ioi]; ring
  rw [hstep, heven]
  exact mul_pos hc_pos (mul_pos zero_lt_two
    (integral_sin_div_rpow_Ioi_pos hs₀ hs₁
      (hg_int.integrableOn.congr_fun hg_eq_Ioi measurableSet_Ioi)))
variable (E) in
/-- Normalization constant `c_{d,s} = (2π)^s / I_{d,s}` (`0 < s < 1`, `[Nontrivial E]`), where
`I_{d,s} = ∫ h, ⟪h, e₀⟫ * sin (2π ⟪h, e₀⟫) / ‖h‖^{d + s + 1}` for any unit vector `e₀ : E`. -/
def fracGradConst (s : ℝ) : ℝ := by
  classical exact if h : ∃ e : E, ‖e‖ = 1 then (2 * π) ^ s / gradSinIntegral s h.choose else 0
/-- Evaluation of `fracGradConst E s` using any unit vector `e : E`. -/
theorem fracGradConst_eq {s : ℝ} {e : E} (he : ‖e‖ = 1) :
    fracGradConst E s = (2 * π) ^ s /
      ∫ h : E, ⟪h, e⟫_ℝ * Real.sin (2 * π * ⟪h, e⟫_ℝ) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1) := by
  have hex : ∃ e₀ : E, ‖e₀‖ = 1 := ⟨e, he⟩; classical
  simp only [fracGradConst, hex, ↓reduceDIte]
  rw [gradSinIntegral_eq_of_norm_eq_one hex.choose_spec he, gradSinIntegral]
/-- Positivity of `fracGradConst E s` for `[Nontrivial E]` and `0 < s < 1`. -/
theorem fracGradConst_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < fracGradConst E s := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vec (E := E); rw [fracGradConst_eq he₀]
  exact div_pos (Real.rpow_pos_of_pos (by positivity) s) (gradSinIntegral_pos hs₀ hs₁ he₀)

private theorem integral_cexp_sub_one_mul_inner_div_rpow [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (e ξ : E) :
    (fracGradConst E s : ℂ) *
        ∫ h : E,
          (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1) *
            ((⟪h, e⟫_ℝ / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1) : ℝ) : ℂ) =
      Complex.I * ((⟪ξ, e⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set F : E → ℂ := fun h ↦
    (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1) *
      ((⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1) : ℝ) : ℂ)
  have hintF : Integrable F volume := integrable_cexp_sub_one_mul_inner_div_rpow hs₀ hs₁ e ξ
  have hre_zero : (∫ h : E, F h).re = 0 := by
    change Complex.reCLM (∫ h : E, F h) = 0
    rw [← Complex.reCLM.integral_comp_comm hintF]
    refine MeasureTheory.integral_eq_zero_of_odd fun h ↦ ?_
    simp only [Complex.reCLM_apply, F, Complex.mul_re, Complex.sub_re,
      Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, inner_neg_left, norm_neg, neg_div]
    rw [show 2 * π * -⟪h, ξ⟫_ℝ = -(2 * π * ⟪h, ξ⟫_ℝ) by ring, Real.cos_neg]; ring
  have him_eq : (∫ h : E, F h).im =
      ∫ h : E, ⟪h, e⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1) := by
    change Complex.imCLM (∫ h : E, F h) = _
    rw [← Complex.imCLM.integral_comp_comm hintF]
    exact integral_congr_ae (.of_forall fun h ↦ by
      simp only [Complex.imCLM_apply, F, Complex.mul_im, Complex.sub_im,
        Complex.exp_ofReal_mul_I_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, sub_zero]; ring)
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set u : E := ‖ξ‖⁻¹ • ξ; set coeff : ℝ := ⟪ξ, e⟫_ℝ / ‖ξ‖; set eperp : E := e - coeff • u
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hperp_zero :
      (∫ h : E, ⟪h, eperp⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1)) = 0 := by
    have heperp_orth : ⟪eperp, ξ⟫_ℝ = 0 := by
      simp only [eperp, u, coeff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm e ξ]; field_simp [hnorm_pos.ne']; ring
    set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ eperp)ᗮ.reflection
    have hRξ : R ξ = ξ := Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (by rw [real_inner_comm]; exact heperp_orth))
    have hRp : R eperp = -eperp := Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
      (Submodule.mem_span_singleton_self eperp)
    have hcomp := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun h : E ↦ ⟪h, eperp⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1))
    have hneg : (∫ h : E, ⟪R h, eperp⟫_ℝ * Real.sin (2 * π * ⟪R h, ξ⟫_ℝ) / ‖R h‖ ^ (d + s + 1)) =
        -(∫ h : E, ⟪h, eperp⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1)) := by
      rw [← integral_neg]; refine integral_congr_ae (.of_forall fun h ↦ ?_); dsimp only
      have h1 : ⟪R h, eperp⟫_ℝ = -⟪h, eperp⟫_ℝ := by
        calc ⟪R h, eperp⟫_ℝ = ⟪R h, R (R eperp)⟫_ℝ := by rw [Submodule.reflection_reflection]
          _ = -⟪h, eperp⟫_ℝ := by rw [R.inner_map_map, hRp, inner_neg_right]
      have h2 : ⟪R h, ξ⟫_ℝ = ⟪h, ξ⟫_ℝ := by conv_lhs => rw [← hRξ]; exact R.inner_map_map h ξ
      rw [h1, h2, R.norm_map]; ring
    linarith
  have hpar_eval :
      (∫ h : E, ⟪h, u⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1)) =
        ‖ξ‖ ^ s * gradSinIntegral s u := by
    have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E))
      (fun h : E ↦ ⟪h, u⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1)) hnorm_pos.le
    rw [show (fun y : E ↦ ⟪‖ξ‖⁻¹ • y, u⟫_ℝ * Real.sin (2 * π * ⟪‖ξ‖⁻¹ • y, ξ⟫_ℝ) /
          ‖‖ξ‖⁻¹ • y‖ ^ (d + s + 1)) = fun y : E ↦ ‖ξ‖ ^ (d + s) *
            (⟪y, u⟫_ℝ * Real.sin (2 * π * ⟪y, u⟫_ℝ) / ‖y‖ ^ (d + s + 1)) by
      ext y; by_cases hy : y = 0
      · subst hy; simp
      rw [show ⟪‖ξ‖⁻¹ • y, ξ⟫_ℝ = ⟪y, u⟫_ℝ by simp [u, inner_smul_left, inner_smul_right],
        show ⟪‖ξ‖⁻¹ • y, u⟫_ℝ = ‖ξ‖⁻¹ * ⟪y, u⟫_ℝ by simp [inner_smul_left],
        show ‖‖ξ‖⁻¹ • y‖ ^ (d + s + 1) = (‖ξ‖ ^ (d + s + 1))⁻¹ * ‖y‖ ^ (d + s + 1) by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            Real.mul_rpow (inv_nonneg.mpr hnorm_pos.le) (norm_nonneg y),
            Real.inv_rpow hnorm_pos.le],
        div_mul_eq_div_div, div_inv_eq_mul, ← Real.rpow_neg_one ‖ξ‖]
      calc _ = (‖ξ‖ ^ (-1 : ℝ) * ‖ξ‖ ^ (d + s + 1)) *
              (⟪y, u⟫_ℝ * Real.sin (2 * π * ⟪y, u⟫_ℝ) / ‖y‖ ^ (d + s + 1)) := by ring
        _ = _ := by rw [← Real.rpow_add hnorm_pos]; congr 2; ring,
      integral_const_mul, smul_eq_mul] at hscale
    have hmul := congrArg (fun x : ℝ ↦ (‖ξ‖ ^ Module.finrank ℝ E)⁻¹ * x) hscale
    simp_rw [← mul_assoc] at hmul
    rw [inv_mul_cancel₀ (pow_ne_zero _ hnorm_pos.ne'), one_mul,
      ← Real.rpow_natCast ‖ξ‖ (Module.finrank ℝ E), ← Real.rpow_neg hnorm_pos.le,
      ← Real.rpow_add hnorm_pos] at hmul
    rw [← hmul]; change ‖ξ‖ ^ (-d + (d + s)) * gradSinIntegral s u = _; congr 2; ring
  have hreal_eval : (∫ h : E, ⟪h, e⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1)) =
      coeff * (‖ξ‖ ^ s * gradSinIntegral s u) := by
    rw [show (fun h : E ↦ ⟪h, e⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1)) =
        fun h : E ↦ coeff * (⟪h, u⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1)) +
          ⟪h, eperp⟫_ℝ * Real.sin (2 * π * ⟪h, ξ⟫_ℝ) / ‖h‖ ^ (d + s + 1) by
      ext h; conv_lhs => rw [show e = coeff • u + eperp by simp [eperp]]
      rw [inner_add_right, real_inner_smul_right]; ring,
      integral_add ((integrable_inner_mul_sin_div_rpow hs₀ hs₁ u ξ).const_mul coeff)
      (integrable_inner_mul_sin_div_rpow hs₀ hs₁ eperp ξ),
      integral_const_mul, hpar_eval, hperp_zero, add_zero]
  rw [(Complex.ext (by simp [hre_zero]) (by simp [him_eq, hreal_eval]) :
      ∫ h : E, F h = Complex.I * ((coeff * (‖ξ‖ ^ s * gradSinIntegral s u) : ℝ) : ℂ)),
    fracGradConst_eq hu]
  have hpos : gradSinIntegral s u ≠ 0 := (gradSinIntegral_pos hs₀ hs₁ hu).ne'
  change ((((2 * π) ^ s / gradSinIntegral s u : ℝ) : ℂ)) *
      (Complex.I * ((coeff * (‖ξ‖ ^ s * gradSinIntegral s u) : ℝ) : ℂ)) =
    Complex.I * (coeff : ℂ) * (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ)
  rw [mul_left_comm, mul_assoc Complex.I, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2; rw [Real.mul_rpow (by positivity) hnorm_pos.le]; field_simp [hpos]

end FracGradConst

/-! ### Part 4: Pointwise Fractional Gradient, Divergence, Fourier Agreement, and IBP -/

section PointwiseAndDuality

/-- Pointwise integral fractional `s`-gradient (`0 < s < 1`). -/
def fracGradPointwise (s : ℝ) (φ : E → ℝ) (x : E) : E :=
  fracGradConst E s •
    ∫ y : E, ((φ y - φ x) / ‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) • (y - x)
/-- Definitional formula for `fracGradPointwise`. -/
theorem fracGradPointwise_def (s : ℝ) (φ : E → ℝ) (x : E) :
    fracGradPointwise s φ x = fracGradConst E s •
      ∫ y : E, ((φ y - φ x) / ‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) • (y - x) := by rfl
@[simp] theorem fracGradPointwise_zero (s : ℝ) (x : E) :
    fracGradPointwise s (0 : E → ℝ) x = 0 := by simp [fracGradPointwise_def]
/-- Pointwise integral fractional `s`-divergence (`0 < s < 1`). -/
def fracDivPointwise (s : ℝ) (ψ : E → E) (x : E) : ℝ :=
  fracGradConst E s *
    ∫ y : E, ⟪y - x, ψ y - ψ x⟫_ℝ / ‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)
/-- Definitional formula for `fracDivPointwise`. -/
theorem fracDivPointwise_def (s : ℝ) (ψ : E → E) (x : E) :
    fracDivPointwise s ψ x = fracGradConst E s *
      ∫ y : E, ⟪y - x, ψ y - ψ x⟫_ℝ / ‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1) := by rfl
@[simp] theorem fracDivPointwise_zero (s : ℝ) (x : E) :
    fracDivPointwise s (0 : E → E) x = 0 := by simp [fracDivPointwise_def]

private theorem integrable_norm_sub_div_rpow [Nontrivial E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E,
      Integrable (fun h : E ↦ ‖f (x + h) - f x‖ / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s)) volume ∧
      (∫ h : E, ‖f (x + h) - f x‖ / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s)) ≤ K := by
  obtain ⟨⟨M, hM_nn, hM⟩, ⟨L, hL_nn, hL⟩⟩ := exists_bound_and_lipschitz hf hc
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set D : E → ℝ := fun h ↦ min (L * ‖h‖ ^ (1 - d - s)) ((2 * M) * ‖h‖ ^ (-(d + s)))
  have hD_nn : ∀ h : E, 0 ≤ D h := fun _ ↦ le_min (by positivity) (by positivity)
  have hD_int : Integrable D volume := integrable_of_rpow_bounds (C₁ := L) (C₂ := 2 * M) hs₀ hs₁
    ((measurable_const.mul (measurable_norm.pow_const _)).min
      (measurable_const.mul (measurable_norm.pow_const _))).aestronglyMeasurable
    (fun h _ _ ↦ by rw [Real.norm_of_nonneg (hD_nn h)]; exact min_le_left _ _)
    (fun h _ ↦ by rw [Real.norm_of_nonneg (hD_nn h)]; exact min_le_right _ _)
  refine ⟨∫ h : E, D h, integral_nonneg hD_nn, fun x ↦ ?_⟩
  have hle : ∀ h : E, ‖f (x + h) - f x‖ / ‖h‖ ^ (d + s) ≤ D h := fun h ↦ by
    by_cases h0 : h = 0
    · subst h0; simp only [add_zero, sub_self, norm_zero, zero_div]; exact hD_nn 0
    have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
    rw [div_eq_mul_inv, ← Real.rpow_neg hnp.le]
    refine le_min ?_ (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith [hM (x + h), hM x])) (by positivity))
    calc _ ≤ (L * ‖(x + h) - x‖) * ‖h‖ ^ (-(d + s)) :=
          mul_le_mul_of_nonneg_right (hL x (x + h)) (by positivity)
      _ = L * (‖h‖ ^ (1 : ℝ) * ‖h‖ ^ (-(d + s))) := by rw [add_sub_cancel_left, Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hnp]; congr 2; ring
  have hint : Integrable (fun h : E ↦ ‖f (x + h) - f x‖ / ‖h‖ ^ (d + s)) volume :=
    hD_int.mono' ((((hf.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).norm.measurable.div
      (measurable_norm.pow_const (d + s))).aestronglyMeasurable)
      (.of_forall fun h ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hle h)
  exact ⟨hint, integral_mono hint hD_int hle⟩
/-- Absolute integrability of the pointwise fractional `s`-gradient kernel (`0 < s < 1`). -/
theorem integrable_fracGradPointwise_kernel [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (x : E) :
    Integrable (fun y : E ↦
      ((φ y - φ x) / ‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) • (y - x)) volume := by
  have hds : 0 < (Module.finrank ℝ E : ℝ) + s := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos; positivity
  obtain ⟨_, _, hK⟩ := integrable_norm_sub_div_rpow hs₀ hs₁ hf hc
  refine ((measurePreserving_add_left (volume : Measure E) x).integrable_comp_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding).mp ?_
  have hmeas : AEStronglyMeasurable (fun h : E ↦
      ((φ (x + h) - φ x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) • h) volume :=
    ((((hf.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).measurable.div (measurable_norm.pow_const _)).smul
      measurable_id).aestronglyMeasurable
  exact ((hK x).1.mono' hmeas (.of_forall fun h ↦ by
    rw [norm_smul_div_rpow_eq hds, ← Real.norm_eq_abs])).congr (.of_forall fun h ↦ by simp)
/-- Absolute integrability of the pointwise fractional `s`-divergence kernel (`0 < s < 1`). -/
theorem integrable_fracDivPointwise_kernel [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {ψ : E → E} (hf : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (x : E) :
    Integrable (fun y : E ↦
      ⟪y - x, ψ y - ψ x⟫_ℝ / ‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) volume := by
  have hds : 0 < (Module.finrank ℝ E : ℝ) + s := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos; positivity
  obtain ⟨_, _, hK⟩ := integrable_norm_sub_div_rpow hs₀ hs₁ hf hc
  refine ((measurePreserving_add_left (volume : Measure E) x).integrable_comp_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding).mp ?_
  have hmeas : AEStronglyMeasurable (fun h : E ↦
      ⟪h, ψ (x + h) - ψ x⟫_ℝ / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) volume :=
    (((continuous_id.inner ((hf.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const)).measurable).div (measurable_norm.pow_const _)).aestronglyMeasurable
  exact ((hK x).1.mono' hmeas (.of_forall fun h ↦ by
    rw [Real.norm_eq_abs]; exact abs_inner_div_rpow_le hds _ _)).congr (.of_forall fun h ↦ by simp)
private theorem integrable_prod_diff_div_rpow [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun p : E × E ↦
      |φ (p.1 + p.2) - φ p.1| / ‖p.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)) (volume.prod volume) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball (0 : E)
  set R : ℝ := max R₀ 1
  have hsupp : tsupport φ ⊆ ball (0 : E) R := hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨_, ⟨L, hL_nn, hL⟩⟩ := exists_bound_and_lipschitz hf hc
  have hφ_int : Integrable (fun x : E ↦ |φ x|) volume :=
    hf.continuous.abs.integrable_of_hasCompactSupport (hc.comp_left abs_zero)
  have hmeas_sm : StronglyMeasurable (fun p : E × E ↦ |φ (p.1 + p.2) - φ p.1| / ‖p.2‖ ^ (d + s)) :=
    (((hf.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hf.continuous.comp continuous_fst)).abs.measurable.div
      (measurable_snd.norm.pow_const (d + s))).stronglyMeasurable
  rw [integrable_prod_iff' hmeas_sm.aestronglyMeasurable]
  have hslice_int : ∀ h : E, Integrable (fun x : E ↦ |φ (x + h) - φ x| / ‖h‖ ^ (d + s)) volume :=
    fun h ↦ (((hφ_int.comp_add_right h).add hφ_int).div_const (‖h‖ ^ (d + s))).mono'
      (((hf.continuous.comp (continuous_id.add continuous_const)).sub
        hf.continuous).abs.div_const _).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity))
  refine ⟨.of_forall hslice_int, integrable_of_rpow_bounds
    (C₁ := L * volume.real (ball (0 : E) (R + 1))) (C₂ := 2 * ∫ x : E, |φ x|) hs₀ hs₁
    hmeas_sm.norm.integral_prod_left'.aestronglyMeasurable (fun h hh h0 ↦ ?_) (fun h _ ↦ ?_)⟩
  · have hh1 : ‖h‖ < 1 := by simpa [mem_ball, dist_zero_right] using hh
    have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hpt : ∀ x : E, ‖|φ (x + h) - φ x| / ‖h‖ ^ (d + s)‖ ≤
        (ball (0 : E) (R + 1)).indicator (fun _ ↦ L * ‖h‖ ^ (1 - d - s)) x := fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hx : x ∈ ball (0 : E) (R + 1)
      · rw [Set.indicator_of_mem hx, div_eq_mul_inv, ← Real.rpow_neg hnp.le]
        calc _ ≤ (L * ‖(x + h) - x‖) * ‖h‖ ^ (-(d + s)) := mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hL x (x + h)) (by positivity)
          _ = L * (‖h‖ ^ (1 : ℝ) * ‖h‖ ^ (-(d + s))) := by
              rw [add_sub_cancel_left, Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hnp]; congr 2; ring
      · rw [Set.indicator_of_notMem hx]
        have hxge : R + 1 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using hx
        have h1 : x ∉ tsupport φ := fun hm ↦ by
          have := hsupp hm; simp [mem_ball, dist_zero_right] at this; linarith
        have h2 : x + h ∉ tsupport φ := fun hm ↦ by
          have := hsupp hm; simp [mem_ball, dist_zero_right] at this
          linarith [show ‖x‖ ≤ ‖x + h‖ + ‖h‖ by
            calc ‖x‖ = ‖(x + h) - h‖ := by abel_nf
              _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _]
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_self,
          abs_zero, zero_div]
    refine (integral_mono (hslice_int h).norm ((integrableOn_const
      measure_ball_lt_top.ne).integrable_indicator isOpen_ball.measurableSet) hpt).trans_eq ?_
    rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]; ring
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono (hslice_int h).norm (((hφ_int.comp_add_right h).add hφ_int).div_const _)
      fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]
                 exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)).trans_eq ?_
    rw [integral_div]; simp only [Pi.add_apply]
    rw [integral_add (hφ_int.comp_add_right h) hφ_int,
      integral_add_right_eq_self (fun x : E ↦ |φ x|) h, div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg h)]; ring
/-- Global `L¹` integrability of `fracGradPointwise s φ` (`[Nontrivial E]`, `0 < s < 1`). -/
theorem integrable_fracGradPointwise [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fracGradPointwise s φ) volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hds : 0 < d + s := by have : 0 < Module.finrank ℝ E := Module.finrank_pos; positivity
  have hprod_int : Integrable (fun p : E × E ↦
      ((φ (p.1 + p.2) - φ p.1) / ‖p.2‖ ^ (d + s + 1)) • p.2) (volume.prod volume) :=
    (integrable_prod_diff_div_rpow hs₀ hs₁ hf hc).mono'
      (((((hf.continuous.comp (continuous_fst.add continuous_snd)).sub
        (hf.continuous.comp continuous_fst)).measurable.div
        (measurable_snd.norm.pow_const (d + s + 1))).smul measurable_snd).aestronglyMeasurable)
      (.of_forall fun p ↦ (norm_smul_div_rpow_eq hds _ _).le)
  refine (hprod_int.integral_prod_left.smul (fracGradConst E s)).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, fracGradPointwise_def]; congr 1
  rw [← integral_add_left_eq_self (μ := (volume : Measure E))
    (fun y : E ↦ ((φ y - φ x) / ‖y - x‖ ^ (d + s + 1)) • (y - x)) x]
  exact integral_congr_ae (.of_forall fun h ↦ by dsimp only; simp)
/-- Global `L²` membership of `fracGradPointwise s φ` (`[Nontrivial E]`, `0 < s < 1`). -/
theorem memLp_fracGradPointwise [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    MemLp (fracGradPointwise s φ) 2 volume := by
  have hds : 0 < (Module.finrank ℝ E : ℝ) + s := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos; positivity
  obtain ⟨K, _, hK⟩ := integrable_norm_sub_div_rpow hs₀ hs₁ hf hc
  have hint := integrable_fracGradPointwise hs₀ hs₁ hf hc
  have hbd : ∀ x : E, ‖fracGradPointwise s φ x‖ ≤ fracGradConst E s * K := fun x ↦ by
    have hc_pos : 0 < fracGradConst E s := fracGradConst_pos hs₀ hs₁
    rw [fracGradPointwise_def, norm_smul, Real.norm_of_nonneg hc_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [← integral_add_left_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ ((φ y - φ x) / ‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + s + 1)) • (y - x)) x]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hK x).1 (.of_forall fun h ↦ by
        simp only [add_sub_cancel_left]; rw [norm_smul_div_rpow_eq hds, ← Real.norm_eq_abs])).trans
      (hK x).2)
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  exact (hint.norm.const_mul (fracGradConst E s * K)).mono' (hint.aestronglyMeasurable.norm.pow 2)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))
/-- **Exact agreement between the Fourier and pointwise integral fractional gradients**
(`[Nontrivial E]`, `0 < s < 1`, smooth compactly supported `φ : E → ℝ`). -/
theorem fracGrad_ofCompactSupport_ae_eq_fracGradPointwise [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {φ : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    fracGrad (ofCompactSupport (s := s) hf hc) =ᵐ[volume] fracGradPointwise s φ := by
  set u : RealFracSobolev E s := ofCompactSupport (s := s) hf hc
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hds : 0 < d + s := by have : 0 < Module.finrank ℝ E := Module.finrank_pos; positivity
  have hφ_int : Integrable (fun x : E ↦ (φ x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hf.continuous).integrable_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have hφ_mem : MemLp (fun x : E ↦ (φ x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hf.continuous).memLp_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have hu_four : u.fourierLp =ᵐ[volume] 𝓕 (fun x : E ↦ (φ x : ℂ)) := by
    have hof : Complex.ofRealCLM.compLp u.toLp = hφ_mem.toLp _ := Lp.ext <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp,
        ofCompactSupport_toLp_ae (s := s) hf hc, hφ_mem.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    rw [fourierLp_def, hof]; exact hφ_int.coeFn_fourier_toLp hφ_mem
  have hdir : ∀ e : E, ((innerSL ℝ e).compLp (fracGrad u) : E → ℝ) =ᵐ[volume]
        fun x : E ↦ ⟪e, fracGradPointwise s φ x⟫_ℝ := fun e ↦ by
    set g : E → ℂ := fun x ↦ (⟪e, fracGradPointwise s φ x⟫_ℝ : ℂ)
    have hg_int : Integrable g volume :=
      (Complex.ofRealCLM.comp (innerSL ℝ e)).integrable_comp
        (integrable_fracGradPointwise hs₀ hs₁ hf hc)
    have hg_mem : MemLp g 2 volume :=
      (Complex.ofRealCLM.comp (innerSL ℝ e)).comp_memLp' (memLp_fracGradPointwise hs₀ hs₁ hf hc)
    have hg_four_pt : ∀ ξ : E, 𝓕 g ξ = Complex.I * ((⟪ξ, e⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) *
          (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * 𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := fun ξ ↦ by
      rw [Real.fourier_eq']
      set H : E × E → ℂ := fun p ↦ Complex.exp (↑(-2 * π * ⟪p.1, ξ⟫_ℝ) * Complex.I) *
        (((φ (p.1 + p.2) - φ p.1) * ⟪p.2, e⟫_ℝ / ‖p.2‖ ^ (d + s + 1) : ℝ) : ℂ)
      have hH_int : Integrable H (volume.prod volume) :=
        ((integrable_prod_diff_div_rpow hs₀ hs₁ hf hc).const_mul ‖e‖).mono'
          (((by fun_prop : Measurable fun p : E × E ↦
              Complex.exp (↑(-2 * π * ⟪p.1, ξ⟫_ℝ) * Complex.I)).mul
            (Complex.continuous_ofReal.measurable.comp
              ((((hf.continuous.comp (continuous_fst.add continuous_snd)).sub
                (hf.continuous.comp continuous_fst)).measurable.mul
                (continuous_snd.inner continuous_const).measurable).div
                (measurable_snd.norm.pow_const (d + s + 1))))).aestronglyMeasurable)
          (.of_forall fun p ↦ by
            simp only [H, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_div_assoc]
            exact (mul_le_mul_of_nonneg_left (abs_inner_div_rpow_le hds p.2 e)
              (abs_nonneg _)).trans_eq (by ring))
      have hgx : ∀ x : E, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • g x =
            (fracGradConst E s : ℂ) * ∫ h : E, H (x, h) := fun x ↦ by
        have hker := integrable_fracGradPointwise_kernel hs₀ hs₁ hf hc x
        have h1 : ⟪e, fracGradPointwise s φ x⟫_ℝ = fracGradConst E s *
            ∫ h : E, ((φ (x + h) - φ x) * ⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1)) := by
          rw [fracGradPointwise_def, real_inner_smul_right]; congr 1
          have hcomm := ((innerSL ℝ e).integral_comp_comm hker).symm
          rw [innerSL_apply_apply] at hcomm
          rw [hcomm, ← integral_add_left_eq_self (μ := (volume : Measure E))
            (fun y : E ↦ (innerSL ℝ e) (((φ y - φ x) / ‖y - x‖ ^ (d + s + 1)) • (y - x))) x]
          exact integral_congr_ae (.of_forall fun h ↦ by
            simp only [innerSL_apply_apply, add_sub_cancel_left, real_inner_smul_right,
              real_inner_comm e h]; ring)
        have hker_int : Integrable (fun h : E ↦
            (φ (x + h) - φ x) * ⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1)) volume :=
          (((measurePreserving_add_left (volume : Measure E) x).integrable_comp_emb
            (MeasurableEquiv.addLeft x).measurableEmbedding).mpr
            ((innerSL ℝ e).integrable_comp hker)).congr (.of_forall fun h ↦ by
              simp only [Function.comp_apply, innerSL_apply_apply, add_sub_cancel_left,
                real_inner_smul_right, real_inner_comm e h]; ring)
        have hcm : ((∫ h : E, (φ (x + h) - φ x) * ⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1) : ℝ) : ℂ) =
            ∫ h : E, (((φ (x + h) - φ x) * ⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1) : ℝ) : ℂ) :=
          (Complex.ofRealCLM.integral_comp_comm hker_int).symm
        rw [smul_eq_mul, show g x = (fracGradConst E s : ℂ) *
            ((∫ h : E, (φ (x + h) - φ x) * ⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1) : ℝ) : ℂ) by
              simp only [g, h1, Complex.ofReal_mul],
          hcm, mul_left_comm, ← integral_const_mul]
      simp_rw [hgx]; rw [integral_const_mul, integral_integral_swap hH_int]
      have hexp_int : ∀ {ψ : E → ℂ}, Integrable ψ volume →
          Integrable (fun x : E ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * ψ x) volume :=
        fun hψ ↦ hψ.norm.mono' ((by fun_prop : Continuous fun x : E ↦
            Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I)).aestronglyMeasurable.mul
            hψ.aestronglyMeasurable)
          (.of_forall fun x ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hinner_x : ∀ h : E, (∫ x : E, H (x, h)) =
            (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1) *
              ((⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1) : ℝ) : ℂ) * 𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := fun h ↦ by
        have h1 : (fun x : E ↦ H (x, h)) = fun x : E ↦
            ((⟪h, e⟫_ℝ / ‖h‖ ^ (d + s + 1) : ℝ) : ℂ) *
              (Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * (φ (x + h) : ℂ) -
                Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * (φ x : ℂ)) := by
          ext x; simp only [H]; push_cast; ring
        have hshift_x :
            (∫ x : E, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * (φ (x + h) : ℂ)) =
            Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) * 𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := by
          rw [Real.fourier_eq', ← integral_add_right_eq_self (μ := (volume : Measure E))
              (fun x : E ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * (φ (x + h) : ℂ)) (-h),
            ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          simp only [neg_add_cancel_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
          congr 2; rw [inner_add_left, inner_neg_left]; push_cast; ring
        rw [h1, integral_const_mul, integral_sub (hexp_int (hφ_int.comp_add_right h))
          (hexp_int hφ_int), hshift_x,
          show (∫ x : E, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * (φ x : ℂ)) =
            𝓕 (fun x : E ↦ (φ x : ℂ)) ξ by rw [Real.fourier_eq']; rfl]; ring
      simp_rw [hinner_x]
      rw [integral_mul_const, ← mul_assoc, integral_cexp_sub_one_mul_inner_div_rpow hs₀ hs₁ e ξ]
    have hfour : 𝓕 (Complex.ofRealCLM.compLp ((innerSL ℝ e).compLp (fracGrad u))) =
        𝓕 (hg_mem.toLp g) := Lp.ext <| by
      filter_upwards [fourier_inner_fracGrad_ae_expanded hs₀.le e u, hu_four,
        hg_int.coeFn_fourier_toLp hg_mem] with ξ h1 h2 h3; rw [h1, h2, h3, hg_four_pt]
    have hlp_eq := (Lp.fourierTransformₗᵢ E ℂ).injective hfour
    filter_upwards [hlp_eq ▸ Complex.ofRealCLM.coeFn_compLp ((innerSL ℝ e).compLp (fracGrad u)),
      hg_mem.coeFn_toLp] with x h1 h2; exact Complex.ofReal_injective (h1.symm.trans h2)
  set b := stdOrthonormalBasis ℝ E
  filter_upwards [ae_all_iff.mpr fun j ↦ hdir (b j),
    ae_all_iff.mpr fun j ↦ (innerSL ℝ (b j)).coeFn_compLp (fracGrad u)] with x h1 h2
  apply b.repr.injective; ext j; rw [b.repr_apply_apply, b.repr_apply_apply]
  simpa only [innerSL_apply_apply] using (h2 j).symm.trans (h1 j)

/-- **Fractional integration by parts / duality**: for `[Nontrivial E]`, `0 < s < 1`, and smooth
compactly supported `φ : E → ℝ` and `ψ : E → E`,
`∫ x : E, φ x * fracDivPointwise s ψ x = - ∫ x : E, ⟪ψ x, fracGradPointwise s φ x⟫_ℝ`. -/
theorem integral_mul_fracDivPointwise_eq_neg_integral_inner_fracGradPointwise [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) {ψ : E → E} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) :
    ∫ x : E, φ x * fracDivPointwise s ψ x = - ∫ x : E, ⟪ψ x, fracGradPointwise s φ x⟫_ℝ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hds : 0 < d + s := by have : 0 < Module.finrank ℝ E := Module.finrank_pos; positivity
  set F : E × E → ℝ := fun p ↦ φ p.1 * ⟪p.2 - p.1, ψ p.2 - ψ p.1⟫_ℝ / ‖p.2 - p.1‖ ^ (d + s + 1)
  set G : E × E → ℝ := fun p ↦ (φ p.2 - φ p.1) * ⟪ψ p.1, p.2 - p.1⟫_ℝ / ‖p.2 - p.1‖ ^ (d + s + 1)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((hφ.continuous.comp continuous_fst).mul ((continuous_snd.sub continuous_fst).inner
      ((hψ.continuous.comp continuous_snd).sub (hψ.continuous.comp continuous_fst)))).measurable.div
      ((continuous_snd.sub continuous_fst).norm.measurable.pow_const _)).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
    ((((hφ.continuous.comp continuous_snd).sub (hφ.continuous.comp continuous_fst)).mul
      ((hψ.continuous.comp continuous_fst).inner
        (continuous_snd.sub continuous_fst))).measurable.div
      ((continuous_snd.sub continuous_fst).norm.measurable.pow_const _)).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod volume) := by
    obtain ⟨Kψ, _, hKψ⟩ := integrable_norm_sub_div_rpow hs₀ hs₁ hψ hcψ
    rw [integrable_prod_iff hF_meas]
    refine ⟨.of_forall fun x ↦ ((integrable_fracDivPointwise_kernel hs₀ hs₁ hψ hcψ x).const_mul
        (φ x)).congr (.of_forall fun y ↦ by dsimp only [F]; ring),
      ((hφ.continuous.abs.integrable_of_hasCompactSupport (hcφ.comp_left abs_zero)).mul_const
        Kψ).mono' hF_meas.norm.integral_prod_right' (.of_forall fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      ← integral_add_left_eq_self (μ := (volume : Measure E)) (fun y : E ↦ ‖F (x, y)‖) x]
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ((hKψ x).1.const_mul |φ x|)
      (.of_forall fun h ↦ by
        simp only [F, add_sub_cancel_left, Real.norm_eq_abs, mul_div_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_inner_div_rpow_le hds h _) (abs_nonneg _))).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hKψ x).2 (abs_nonneg _))
  have hG_int : Integrable G (volume.prod volume) := by
    obtain ⟨Kφ, _, hKφ⟩ := integrable_norm_sub_div_rpow hs₀ hs₁ hφ hcφ
    rw [integrable_prod_iff hG_meas]
    refine ⟨.of_forall fun x ↦ ((innerSL ℝ (ψ x)).integrable_comp
        (integrable_fracGradPointwise_kernel hs₀ hs₁ hφ hcφ x)).congr
        (.of_forall fun y ↦ by simp only [innerSL_apply_apply, real_inner_smul_right, G]; ring),
      ((hψ.continuous.norm.integrable_of_hasCompactSupport (hcψ.comp_left norm_zero)).mul_const
        Kφ).mono' hG_meas.norm.integral_prod_right' (.of_forall fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      ← integral_add_left_eq_self (μ := (volume : Measure E)) (fun y : E ↦ ‖G (x, y)‖) x]
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ((hKφ x).1.const_mul ‖ψ x‖)
      (.of_forall fun h ↦ by
        simp only [G, add_sub_cancel_left, Real.norm_eq_abs, mul_div_assoc]
        rw [abs_mul, ← real_inner_comm (ψ x) h]
        exact (mul_le_mul_of_nonneg_left (abs_inner_div_rpow_le hds h (ψ x))
          (abs_nonneg _)).trans_eq (by ring))).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hKφ x).2 (norm_nonneg _))
  have hLHS : (∫ x : E, φ x * fracDivPointwise s ψ x) =
      fracGradConst E s * ∫ p : E × E, F p ∂(volume.prod volume) := by
    rw [integral_prod _ hF_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [fracDivPointwise_def, mul_left_comm, ← integral_const_mul]
    congr 1; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [F]; ring)
  have hRHS : (∫ x : E, ⟪ψ x, fracGradPointwise s φ x⟫_ℝ) =
      fracGradConst E s * ∫ p : E × E, G p ∂(volume.prod volume) := by
    rw [integral_prod _ hG_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [fracGradPointwise_def, real_inner_smul_right]
    change fracGradConst E s * (innerSL ℝ (ψ x)) (∫ y : E, _) = _
    rw [← (innerSL ℝ (ψ x)).integral_comp_comm
      (integrable_fracGradPointwise_kernel hs₀ hs₁ hφ hcφ x)]
    congr 1; exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right, G]; ring)
  have hsum_zero : (∫ p : E × E, F p ∂(volume.prod volume)) +
      (∫ p : E × E, G p ∂(volume.prod volume)) = 0 := by
    have hG_swap : (∫ p : E × E, G p ∂(volume.prod volume)) =
        ∫ p : E × E, G p.swap ∂(volume.prod volume) :=
      (Measure.measurePreserving_swap.integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding G).symm
    have hG_swap_int : Integrable (fun p : E × E ↦ G p.swap) (volume.prod volume) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hG_int
    let eShear : E × E ≃ᵐ E × E :=
      { toFun := fun q ↦ (q.1, q.2 + q.1), invFun := fun q ↦ (q.1, q.2 - q.1)
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
        measurable_toFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)
        measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
    have hmp : MeasurePreserving eShear (volume.prod volume) (volume.prod volume) :=
      measurePreserving_prod_add_right volume volume
    have hshear_int : Integrable (fun q : E × E ↦ F (q.1, q.2 + q.1) + G (q.2 + q.1, q.1))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb eShear.measurableEmbedding).mpr (hF_int.add hG_swap_int)
    rw [hG_swap, ← integral_add hF_int hG_swap_int, ← hmp.integral_comp eShear.measurableEmbedding,
      show (fun q : E × E ↦ F (eShear q) + G (eShear q).swap) =
        fun q : E × E ↦ F (q.1, q.2 + q.1) + G (q.2 + q.1, q.1) from rfl,
      integral_prod_symm _ hshear_int]
    refine integral_eq_zero_of_ae (.of_forall fun h ↦ ?_)
    change (∫ x : E, F (x, h + x) + G (h + x, x)) = 0
    have hw_int : Integrable (fun x : E ↦ φ x * ⟪h, ψ x⟫_ℝ) volume :=
      (hφ.continuous.mul (continuous_const.inner hψ.continuous)).integrable_of_hasCompactSupport
        hcφ.mul_right
    rw [show (fun x : E ↦ F (x, h + x) + G (h + x, x)) = fun x : E ↦
        (φ (x + h) * ⟪h, ψ (x + h)⟫_ℝ - φ x * ⟪h, ψ x⟫_ℝ) / ‖h‖ ^ (d + s + 1) by
          ext x; dsimp only [F, G]
          rw [show (h + x) - x = h by abel, show x - (h + x) = -h by abel, norm_neg,
            inner_neg_right, inner_sub_right, real_inner_comm h (ψ (h + x)), add_comm h x]; ring,
      integral_div, integral_sub (hw_int.comp_add_right h) hw_int,
      integral_add_right_eq_self (fun x : E ↦ φ x * ⟪h, ψ x⟫_ℝ) h, sub_self, zero_div]
  rw [hLHS, hRHS, eq_neg_iff_add_eq_zero, ← mul_add, hsum_zero, mul_zero]

end PointwiseAndDuality

/-! ### Part 5: Exterior Non-Vanishing Witness -/

section ExteriorWitness

/-- **Exterior non-vanishing of `fracGrad`**: for `[Nontrivial E]`, `0 < s < 1`, and any nonempty
bounded open `Ω ⊆ E`, there exists `u ∈ zeroOutsideSubmodule E s Ω` (smooth compactly supported,
nonnegative, nonzero) with `∫ x in Ω, ‖(fracGrad u) x‖ ^ 2 < ∫ x : E, ‖(fracGrad u) x‖ ^ 2`. -/
theorem exists_setIntegral_norm_fracGrad_sq_lt_full [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ u ∈ zeroOutsideSubmodule E s Ω, u ≠ 0 ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∫ x in Ω, ‖(fracGrad u) x‖ ^ 2) < ∫ x : E, ‖(fracGrad u) x‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr, hball_in⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball x₀
  set R : ℝ := max R₀ r; have hR_pos : 0 < R := lt_of_lt_of_le hr (le_max_right R₀ r)
  have hΩ_sub : Ω ⊆ ball x₀ R := hR₀.trans (ball_subset_ball (le_max_left R₀ r))
  let b : ContDiffBump x₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hsupp_sub : tsupport (b : E → ℝ) ⊆ Ω :=
    b.tsupport_eq ▸ (closedBall_subset_ball (by dsimp [b]; linarith)).trans hball_in
  let u : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hu_ae : u.toLp =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hu_mem : u ∈ zeroOutsideSubmodule E s Ω := mem_zeroOutsideSubmodule_iff.mpr <| by
    filter_upwards [hu_ae] with x hx hxΩ
    exact hx.trans (image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (hsupp_sub hm))
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hnull : ∀ᵐ x ∂volume, x ∉ ball x₀ (r / 4) := by
      filter_upwards [hu_ae, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hbx hz hx_in
      linarith [b.one_of_mem_closedBall (ball_subset_closedBall hx_in),
        show u.toLp x = 0 by rw [h0, toLp_zero, hz, Pi.zero_apply]]
    have hmeas0 : volume (ball x₀ (r / 4)) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    exact (measure_ball_pos volume x₀ (by positivity)).ne' hmeas0
  obtain ⟨e, he⟩ := exists_unit_vec (E := E)
  set c_ext : E := x₀ + (3 * R) • e; set B : Set E := ball c_ext R
  have hB_sub : B ⊆ Ωᶜ := fun x hxB hxΩ ↦ by
    have h1 : ‖x - c_ext‖ < R := by simpa [B, mem_ball, dist_eq_norm] using hxB
    have h2 : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hΩ_sub hxΩ
    have h3 : ‖(3 * R) • e‖ ≤ ‖x - x₀‖ + ‖x - c_ext‖ :=
      (by congr 1; simp [c_ext] : ‖(3 * R) • e‖ = ‖(x - x₀) - (x - c_ext)‖) ▸ norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at h3; linarith
  have hsep : ∀ x ∈ B, ∀ y ∈ Ω, ⟪e, y - x⟫_ℝ ≤ -R ∧ ‖y - x‖ ≤ 5 * R := fun x hxB y hyΩ ↦ by
    have h1 : ‖y - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hΩ_sub hyΩ
    have h2 : ‖x - c_ext‖ < R := by simpa [B, mem_ball, dist_eq_norm] using hxB
    have hde : y - x = (y - x₀) - (x - c_ext) - (3 * R) • e := by simp only [c_ext]; abel
    have ha : ⟪e, y - x₀⟫_ℝ ≤ R := (le_abs_self _).trans
      ((abs_real_inner_le_norm e (y - x₀)).trans (by rw [he, one_mul]; exact h1.le))
    have hb : -⟪e, x - c_ext⟫_ℝ ≤ R := (neg_le_abs _).trans
      ((abs_real_inner_le_norm e (x - c_ext)).trans (by rw [he, one_mul]; exact h2.le))
    refine ⟨by rw [hde, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he]; linarith, ?_⟩
    rw [hde]; calc _ ≤ ‖y - x₀‖ + ‖x - c_ext‖ + ‖(3 * R) • e‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ 5 * R := by rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]; linarith
  set d : ℝ := (Module.finrank ℝ E : ℝ); set A : Set E := ball x₀ (r / 4)
  have hA_pos : 0 < volume.real A :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume c_ext hR_pos).ne' measure_ball_lt_top.ne
  have hc_pos : 0 < fracGradConst E s := fracGradConst_pos hs₀ hs₁
  set δ : ℝ := fracGradConst E s * (R / (5 * R) ^ (d + s + 1) * volume.real A)
  have hδ_pos : 0 < δ := by positivity
  have hgrad_lb : ∀ x ∈ B, δ ≤ ‖fracGradPointwise s b x‖ := fun x hxB ↦ by
    have hx_notΩ : x ∉ Ω := hB_sub hxB
    have hbx0 : b x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx_notΩ (hsupp_sub hm)
    have hker := integrable_fracGradPointwise_kernel hs₀ hs₁ b.contDiff b.hasCompactSupport x
    have hinner_x : ⟪e, fracGradPointwise s b x⟫_ℝ =
        fracGradConst E s * ∫ y : E, b y * ⟪e, y - x⟫_ℝ / ‖y - x‖ ^ (d + s + 1) := by
      rw [fracGradPointwise_def, real_inner_smul_right]
      change fracGradConst E s * (innerSL ℝ e) (∫ y : E, _) = _
      rw [← (innerSL ℝ e).integral_comp_comm hker]; congr 1
      exact integral_congr_ae (.of_forall fun y ↦ by
        simp only [innerSL_apply_apply, real_inner_smul_right, hbx0, sub_zero]; ring)
    have hint_y : Integrable (fun y : E ↦ b y * ⟪e, y - x⟫_ℝ / ‖y - x‖ ^ (d + s + 1)) volume :=
      ((innerSL ℝ e).integrable_comp hker).congr (.of_forall fun y ↦ by
        simp only [innerSL_apply_apply, real_inner_smul_right, hbx0, sub_zero]; ring)
    have hnonpos : ∀ y : E, b y * ⟪e, y - x⟫_ℝ / ‖y - x‖ ^ (d + s + 1) ≤ 0 := fun y ↦ by
      by_cases hy : y ∈ tsupport (b : E → ℝ)
      · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos b.nonneg
          (by linarith [(hsep x hxB y (hsupp_sub hy)).1])) (by positivity)
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_div]
    have hint_neg : (∫ y : E, b y * ⟪e, y - x⟫_ℝ / ‖y - x‖ ^ (d + s + 1)) ≤
        -(R / (5 * R) ^ (d + s + 1) * volume.real A) := by
      have hneg_ge : R / (5 * R) ^ (d + s + 1) * volume.real A ≤
          ∫ y : E, -(b y * ⟪e, y - x⟫_ℝ / ‖y - x‖ ^ (d + s + 1)) := by
        calc _ = ∫ _ in A, R / (5 * R) ^ (d + s + 1) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in A, -(b y * ⟪e, y - x⟫_ℝ / ‖y - x‖ ^ (d + s + 1)) := by
                refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
                  hint_y.neg.integrableOn isOpen_ball.measurableSet fun y hyA ↦ ?_
                have hyΩ : y ∈ Ω := hball_in (ball_subset_ball (by linarith) hyA)
                have ⟨hin, hnorm_le⟩ := hsep x hxB y hyΩ
                have hnorm_pos : 0 < ‖y - x‖ := by
                  by_contra h0; push Not at h0
                  exact hx_notΩ (sub_eq_zero.mp (norm_le_zero_iff.mp h0) ▸ hyΩ)
                rw [b.one_of_mem_closedBall (ball_subset_closedBall hyA), one_mul, ← neg_div]
                exact (div_le_div_of_nonneg_left hR_pos.le (Real.rpow_pos_of_pos hnorm_pos _)
                  (Real.rpow_le_rpow hnorm_pos.le hnorm_le (by positivity))).trans
                  (div_le_div_of_nonneg_right (by linarith) (by positivity))
          _ ≤ _ := setIntegral_le_integral hint_y.neg (.of_forall fun y ↦ by
                change 0 ≤ -(b y * ⟪e, y - x⟫_ℝ / ‖y - x‖ ^ (d + s + 1)); linarith [hnonpos y])
      rw [integral_neg] at hneg_ge; linarith
    have hcs : -⟪e, fracGradPointwise s b x⟫_ℝ ≤ ‖fracGradPointwise s b x‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by rw [he, one_mul]))
    have hmul : ⟪e, fracGradPointwise s b x⟫_ℝ ≤ -δ := by
      rw [hinner_x]
      exact (mul_le_mul_of_nonneg_left hint_neg hc_pos.le).trans_eq (by dsimp only [δ]; ring)
    linarith
  have hfg_int : Integrable (fun x : E ↦ ‖(fracGrad u) x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (fracGrad u)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hcompl_pos : 0 < ∫ x in Ωᶜ, ‖(fracGrad u) x‖ ^ 2 := by
    have hB_lb : δ ^ 2 * volume.real B ≤ ∫ x in B, ‖(fracGrad u) x‖ ^ 2 := by
      calc _ = ∫ _ in B, δ ^ 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := by
            refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
              hfg_int.integrableOn ?_
            filter_upwards [ae_restrict_of_ae (fracGrad_ofCompactSupport_ae_eq_fracGradPointwise
                hs₀ hs₁ b.contDiff b.hasCompactSupport),
              ae_restrict_mem isOpen_ball.measurableSet] with x hx hxB
            rw [hx]; exact pow_le_pow_left₀ hδ_pos.le (hgrad_lb x hxB) 2
    exact (mul_pos (sq_pos_of_pos hδ_pos) hB_pos).trans_le
      (hB_lb.trans (setIntegral_mono_set hfg_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall fun _ hx ↦ hB_sub hx)))
  refine ⟨u, hu_mem, hu_ne, hu_ae.mono fun _ hx ↦ hx ▸ b.nonneg, ?_⟩
  rw [← integral_add_compl hΩ_open.measurableSet hfg_int]; linarith

end ExteriorWitness

end TauCeti.RealFracSobolev
