/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.WeakStarRaikov

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

/-!
# Raikov's Theorem and Milman Extreme-Point Approximation

This module establishes the topological bridge between the weak-$\star$ topology on
$(L^1(G, \mu))^*$ and the topology of uniform convergence on compact subsets of $G$ for
sub-normalized continuous positive-definite functions $\mathcal{P}_{\le 1}(G)$.

1. **Raikov's theorem**: at any normalized positive-definite function
   $\varphi_0 \in \mathcal{P}_1(G)$, weak-$\star$ convergence in $\mathcal{P}_{\le 1}(G)$ implies
   uniform convergence on every compact subset $K \subseteq G$, for any left Haar measure $\mu$
   (without inner regularity).
2. **Converse direction**: when $\mu$ satisfies `InnerRegularCompactLTTop`, compact-uniform
   convergence in $\mathcal{P}_{\le 1}(G)$ implies weak-$\star$ convergence in $(L^1(G, \mu))^*$.
3. **Milman extreme-point approximation**: combining Banach--Alaoglu compactness of
   $\Lambda(\mathcal{P}_{\le 1}(G))$, Milman's converse to the Krein--Milman theorem, and Raikov's
   theorem yields compact-uniform approximation of pure normalized positive-definite functions
   $\varphi \in \mathrm{Ext}(\mathcal{P}_1(G))$ from any subset $S \subseteq \mathcal{P}_{\le 1}(G)$
   whose closed convex hull in $(L^1(G, \mu))^*$ contains $\Lambda_\varphi$.

All results are proved under standard Lean axioms.

## Main definitions

* None (operates on `NormalizedContinuousPosDef`, `ContinuousPosDefLeOne`, `posDefToWeakDual`,
  and `posDefLeOneWeakDualSet` from `WeakStarRaikov`).

## Main results

All main results live in `PaperLib.RepresentationTheory.FellUnitaryDualTop`:

* `mem_continuousPosDefLeOne_of_mem_normalized`
* `raikov_weakStar_to_compactUniform`, `exists_weakDual_nhds_compactUniform_lt`,
  `tendsto_compactUniform_of_tendsto_posDefToWeakDual`
* `tendsto_posDefToWeakDual_of_compactUniform`, `mem_closure_posDefToWeakDual_of_compactUniform`
* `purePosDef_mem_closure_of_mem_closure_convexHull`,
  `purePosDef_compactUniform_of_mem_closure_convexHull`,
  `purePosDef_compactUniform_normalized_of_mem_closure_convexHull`
* `exists_weakDual_nhds_sep_re_le_half`

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., Chapman and Hall/CRC, 2015,
  doi:10.1201/b19172.
* T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*, Cambridge University Press,
  2001, doi:10.1017/cbo9780511574757.
* J. M. G. Fell, *The Dual Spaces of C*-Algebras*, Trans. Amer. Math. Soc. **94** (1960), no. 3,
  365--403, doi:10.2307/1993431.
* J. M. G. Fell, *Weak Containment and Induced Representations of Groups*, Canad. J. Math. **14**
  (1962), 237--268, doi:10.4153/cjm-1962-016-6.

## Tags

Raikov theorem, positive-definite function, weak-star topology, compact-uniform convergence,
Milman converse, extreme points, locally compact group
-/

public section

open Filter MeasureTheory Set Topology
open RepresentationTheory.FellUnitaryDualTop
open scoped CompactlySupported ComplexOrder ENNReal NNReal Pointwise

namespace PaperLib.RepresentationTheory.FellUnitaryDualTop

universe u

section HelperConversions

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Every normalized continuous positive-definite function belongs to $\mathcal{P}_{\le 1}(G)$. -/
theorem mem_continuousPosDefLeOne_of_mem_normalized {φ : G → ℂ}
    (hφ : φ ∈ NormalizedContinuousPosDef G) : φ ∈ ContinuousPosDefLeOne G := by
  rcases mem_normalizedContinuousPosDef_iff.mp hφ with ⟨hcont, hpd, h1⟩
  exact mem_continuousPosDefLeOne_iff.mpr ⟨hcont, hpd, by simp [h1]⟩

private lemma re_sub_le_norm_sub (z w : ℂ) : w.re - z.re ≤ ‖z - w‖ := by
  rw [norm_sub_rev, ← Complex.sub_re]
  exact Complex.re_le_norm (w - z)

end HelperConversions

section CompactSupportHelpers

section BasicL1

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

private noncomputable abbrev ccToL1 (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    Lp ℂ 1 μ := CompactlySupportedContinuousMap.toLp 1 μ ℂ f

private lemma ccToL1_coeFn (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    ccToL1 μ f =ᵐ[μ] (f : G → ℂ) := CompactlySupportedContinuousMap.coeFn_toLp ℂ f

private lemma norm_ccToL1_eq (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    ‖ccToL1 μ f‖ = ∫ g : G, ‖f g‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae <| (ccToL1_coeFn μ f).mono fun _ hx ↦ congrArg norm hx

private lemma norm_posDefToWeakDual_sub_le (μ : Measure G)
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (f₁ f₂ : Lp ℂ 1 μ) :
    ‖posDefToWeakDual μ ψ hψ f₁ - posDefToWeakDual μ ψ hψ f₂‖ ≤ ‖f₁ - f₂‖ := by
  have hsub : posDefToWeakDual μ ψ hψ f₁ - posDefToWeakDual μ ψ hψ f₂ =
      (posDefToWeakDual μ ψ hψ).toStrongDual (f₁ - f₂) := by
    rw [map_sub]; rfl
  rw [hsub]
  exact ((posDefToWeakDual μ ψ hψ).toStrongDual.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_posDefToWeakDual_le_one μ ψ hψ))

end BasicL1

section LeftTranslation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def leftTranslateCc (g : G) : C_c(G, ℂ) →ₗ[ℂ] C_c(G, ℂ) where
  toFun f :=
    { toFun := fun x ↦ f (g⁻¹ * x)
      continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma leftTranslateCc_apply (g : G) (f : C_c(G, ℂ)) (x : G) :
    leftTranslateCc g f x = f (g⁻¹ * x) := rfl

private lemma ccToL1_leftTranslateCc [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (g : G) (f : C_c(G, ℂ)) :
    ccToL1 μ (leftTranslateCc g f) = μ.leftRegular ℂ ℂ 1 g (ccToL1 μ f) := by
  refine Lp.ext ?_
  have h1 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) 1 g (ccToL1 μ f)
  have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (ccToL1_coeFn μ f)
  filter_upwards [ccToL1_coeFn μ (leftTranslateCc g f), h1, h2] with x hx1 hx2 hx3
  exact hx1.trans (hx3.symm.trans hx2.symm)

private lemma tendsto_integral_norm_mul_left_sub [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    Tendsto (fun u : G ↦ ∫ x : G, ‖f (u * x) - f x‖ ∂μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let Wsym : Set G := W ∪ W⁻¹
  have hcont : ContinuousOn (Function.uncurry fun u x : G ↦ ‖f (u * x) - f x‖) (Wsym ×ˢ univ) :=
    (((f.continuous.comp (continuous_fst.mul continuous_snd)).sub
      (f.continuous.comp continuous_snd)).norm).continuousOn
  have hsupp : ∀ u x : G, u ∈ Wsym → x ∉ Wsym * tsupport f → ‖f (u * x) - f x‖ = 0 :=
    fun u x hu hxC ↦ by
      have hx : x ∉ tsupport f :=
        fun h ↦ hxC ⟨1, Or.inl (mem_of_mem_nhds hW_nhds), x, h, one_mul x⟩
      have hux : u * x ∉ tsupport f := fun h ↦
        hxC ⟨u⁻¹, hu.elim (fun h' ↦ Or.inr (Set.inv_mem_inv.mpr h'))
          (fun h' ↦ Or.inl (Set.mem_inv.mp h')), u * x, h, inv_mul_cancel_left u x⟩
      simp [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hux]
  simpa using ((continuousOn_integral_of_compact_support (s := Wsym)
    ((hW_comp.union hW_comp.inv).mul f.hasCompactSupport) hcont hsupp).continuousAt
    (mem_of_superset hW_nhds subset_union_left)).tendsto

private lemma continuous_leftRegular_ccToL1 [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    Continuous fun g : G ↦ μ.leftRegular ℂ ℂ 1 g (ccToL1 μ f) := by
  rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have htend : Tendsto (fun g : G ↦ g⁻¹ * g₀) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuousAt_inv (G := G) (x := g₀)).tendsto.mul
      (tendsto_const_nhds (x := g₀))
  refine ((tendsto_integral_norm_mul_left_sub μ f).comp htend).congr fun g ↦ ?_
  rw [← ccToL1_leftTranslateCc, ← ccToL1_leftTranslateCc, ← map_sub, norm_ccToL1_eq,
    Function.comp_apply, show (fun x : G ↦ ‖(leftTranslateCc g f - leftTranslateCc g₀ f) x‖) =
      fun x : G ↦ ‖f ((g⁻¹ * g₀) * (g₀⁻¹ * x)) - f (g₀⁻¹ * x)‖ from by
        ext x; simp [leftTranslateCc_apply, mul_assoc],
    integral_mul_left_eq_self (fun x ↦ ‖f ((g⁻¹ * g₀) * x) - f x‖) g₀⁻¹]

end LeftTranslation

section LocallyCompactBumps

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

private lemma denseRange_ccToL1 (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] : DenseRange (ccToL1 μ) :=
  CompactlySupportedContinuousMap.denseRange_toLp (p := 1) (hp := by norm_num) μ ℂ

private lemma exists_cc_bump_subset (μ : Measure G) [μ.IsHaarMeasure] {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ r : C_c(G, ℝ), (∀ x, 0 ≤ r x) ∧ tsupport r ⊆ U ∧ ∫ x : G, r x ∂μ = 1 := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨b, hb1, hb_comp, hb_supp, hb01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hVo
      (singleton_subset_iff.mpr h1V)
  have hb_pos : 0 < ∫ x : G, b x ∂μ :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hb_comp (fun x ↦ (hb01 x).1)
      (x := 1) (by simp [hb1 (mem_singleton 1)])
  let I : ℝ := ∫ x : G, b x ∂μ
  let r : C_c(G, ℝ) := ⟨⟨fun x ↦ I⁻¹ * b x, continuous_const.mul b.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact hb_comp fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
  refine ⟨r, fun x ↦ mul_nonneg (inv_nonneg.mpr hb_pos.le) (hb01 x).1,
    (closure_minimal (fun x hx ↦ by
      simp only [Function.mem_support, r, ne_eq] at hx
      exact subset_tsupport _ fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport _)).trans
      (hb_supp.trans hVU), ?_⟩
  change ∫ x : G, I⁻¹ * b x ∂μ = 1; rw [integral_const_mul, inv_mul_cancel₀ hb_pos.ne']

end LocallyCompactBumps

end CompactSupportHelpers

section BumpHelpers

private noncomputable def bumpToComplex {G : Type u} [TopologicalSpace G] [T2Space G]
    (r : C_c(G, ℝ)) : C_c(G, ℂ) :=
  ⟨⟨fun x ↦ (r x : ℂ), Complex.continuous_ofReal.comp r.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact r.hasCompactSupport fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hx
      exact subset_tsupport _ hx⟩

@[simp] private lemma bumpToComplex_apply {G : Type u} [TopologicalSpace G] [T2Space G]
    (r : C_c(G, ℝ)) (x : G) : bumpToComplex r x = (r x : ℂ) := rfl

end BumpHelpers

section RaikovTheorem

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] in
private lemma posDefToWeakDual_bump_eval (μ : Measure G) [μ.IsHaarMeasure]
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (r : C_c(G, ℝ)) (g : G) :
    posDefToWeakDual μ ψ hψ (μ.leftRegular ℂ ℂ 1 g (ccToL1 μ (bumpToComplex r))) =
      ∫ x : G, (r x : ℂ) * ψ (g * x) ∂μ := by
  rw [← ccToL1_leftTranslateCc, posDefToWeakDual_apply]
  have h1 : (∫ y : G, (ccToL1 μ (leftTranslateCc g (bumpToComplex r))) y * ψ y ∂μ) =
      ∫ y : G, (r (g⁻¹ * y) : ℂ) * ψ y ∂μ :=
    integral_congr_ae <| (ccToL1_coeFn μ (leftTranslateCc g (bumpToComplex r))).mono
      fun y hy ↦ by dsimp only; rw [hy, leftTranslateCc_apply, bumpToComplex_apply]
  rw [h1, ← integral_mul_left_eq_self (fun y ↦ (r (g⁻¹ * y) : ℂ) * ψ y) g]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [inv_mul_cancel_left])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private lemma re_posDefToWeakDual_bump (μ : Measure G) [μ.IsHaarMeasure]
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (r : C_c(G, ℝ)) :
    (posDefToWeakDual μ ψ hψ (ccToL1 μ (bumpToComplex r))).re =
      ∫ x : G, r x * (ψ x).re ∂μ := by
  have hcont : Continuous ψ := (mem_continuousPosDefLeOne_iff.mp hψ).1
  rw [posDefToWeakDual_apply]
  have h1 : (∫ x : G, (ccToL1 μ (bumpToComplex r)) x * ψ x ∂μ) =
      ∫ x : G, (r x : ℂ) * ψ x ∂μ :=
    integral_congr_ae <| (ccToL1_coeFn μ (bumpToComplex r)).mono
      fun x hx ↦ by dsimp only; rw [hx, bumpToComplex_apply]
  rw [h1]
  have hint : Integrable (fun x : G ↦ (r x : ℂ) * ψ x) μ :=
    ((Complex.continuous_ofReal.comp r.continuous).mul hcont).integrable_of_hasCompactSupport
      ((r.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
  change RCLike.re (∫ x : G, (r x : ℂ) * ψ x ∂μ) = _
  rw [← integral_re hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)

omit [LocallyCompactSpace G] in
private lemma raikov_bump_approx_bound (μ : Measure G) [μ.IsHaarMeasure]
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (r : C_c(G, ℝ))
    (hr_nn : ∀ x, 0 ≤ r x) (hr_int : ∫ x : G, r x ∂μ = 1)
    {η : ℝ} (hη : 0 < η) (g : G) :
    ‖posDefToWeakDual μ ψ hψ (μ.leftRegular ℂ ℂ 1 g (ccToL1 μ (bumpToComplex r))) - ψ g‖ ≤
      η + (1 - (posDefToWeakDual μ ψ hψ (ccToL1 μ (bumpToComplex r))).re) / (2 * η) := by
  rcases mem_continuousPosDefLeOne_iff.mp hψ with ⟨hcont, hpd, h1le⟩
  rw [posDefToWeakDual_bump_eval μ hψ r g]
  have hψg_eq : ψ g = ∫ x : G, (r x : ℂ) * ψ g ∂μ := by
    rw [integral_mul_const, integral_complex_ofReal, hr_int, Complex.ofReal_one, one_mul]
  have hint1 : Integrable (fun x : G ↦ (r x : ℂ) * ψ (g * x)) μ :=
    ((Complex.continuous_ofReal.comp r.continuous).mul
      (hcont.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      ((r.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
  have hint2 : Integrable (fun x : G ↦ (r x : ℂ) * ψ g) μ :=
    ((Complex.continuous_ofReal.comp r.continuous).mul
      continuous_const).integrable_of_hasCompactSupport
      ((r.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
  have hsub : (∫ x : G, (r x : ℂ) * ψ (g * x) ∂μ) - ψ g =
      ∫ x : G, (r x : ℂ) * (ψ (g * x) - ψ g) ∂μ := by
    conv_lhs => rhs; rw [hψg_eq]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  rw [hsub]
  have hpt : ∀ x : G, ‖(r x : ℂ) * (ψ (g * x) - ψ g)‖ ≤
      r x * (η + (1 - (ψ x).re) / (2 * η)) := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn x)]
    refine mul_le_mul_of_nonneg_left ?_ (hr_nn x)
    have hkrein : ‖ψ (g * x) - ψ g‖ ^ 2 ≤ 2 * (1 - (ψ x).re) := by
      have hk := hpd.norm_sub_sq_le (g * x) g
      rw [inv_mul_cancel_left] at hk
      have hre_le : (ψ x).re ≤ (ψ 1).re := (Complex.re_le_norm _).trans (hpd.norm_le x)
      have hprod : (ψ 1).re * ((ψ 1).re - (ψ x).re) ≤ 1 * (1 - (ψ x).re) :=
        mul_le_mul h1le (sub_le_sub_right h1le _) (sub_nonneg.mpr hre_le) zero_le_one
      linarith
    have hlin : ‖ψ (g * x) - ψ g‖ ≤ η + ‖ψ (g * x) - ψ g‖ ^ 2 / (4 * η) := by
      have h4η : 0 < 4 * η := by positivity
      have hnn : 0 ≤ (‖ψ (g * x) - ψ g‖ - 2 * η) ^ 2 / (4 * η) := by positivity
      have hrew : η + ‖ψ (g * x) - ψ g‖ ^ 2 / (4 * η) - ‖ψ (g * x) - ψ g‖ =
          (‖ψ (g * x) - ψ g‖ - 2 * η) ^ 2 / (4 * η) := by field_simp [h4η.ne']; ring
      linarith
    have hdiv : ‖ψ (g * x) - ψ g‖ ^ 2 / (4 * η) ≤ (1 - (ψ x).re) / (2 * η) := by
      have hrew : (1 - (ψ x).re) / (2 * η) = (2 * (1 - (ψ x).re)) / (4 * η) := by
        field_simp [hη.ne']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right hkrein (by positivity)
    linarith
  have hint_rhs : Integrable (fun x : G ↦ r x * (η + (1 - (ψ x).re) / (2 * η))) μ :=
    (r.continuous.mul (continuous_const.add ((continuous_const.sub
      (Complex.continuous_re.comp hcont)).div_const _))).integrable_of_hasCompactSupport
      r.hasCompactSupport.mul_right
  have hcalc := (norm_integral_le_integral_norm _).trans <|
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_rhs
      (Filter.Eventually.of_forall hpt)
  have hint_r : Integrable (fun x : G ↦ r x) μ :=
    r.continuous.integrable_of_hasCompactSupport r.hasCompactSupport
  have hint_rψ : Integrable (fun x : G ↦ r x * (ψ x).re) μ :=
    (r.continuous.mul (Complex.continuous_re.comp hcont)).integrable_of_hasCompactSupport
      r.hasCompactSupport.mul_right
  have heq_rhs : (∫ x : G, r x * (η + (1 - (ψ x).re) / (2 * η)) ∂μ) =
      η + (1 - (posDefToWeakDual μ ψ hψ (ccToL1 μ (bumpToComplex r))).re) / (2 * η) := by
    have hsplit : (fun x : G ↦ r x * (η + (1 - (ψ x).re) / (2 * η))) =
        fun x : G ↦ (r x * η) + (r x - r x * (ψ x).re) / (2 * η) := funext fun x ↦ by ring
    have hint_sub : Integrable (fun x : G ↦ r x - r x * (ψ x).re) μ := hint_r.sub hint_rψ
    rw [hsplit, integral_add (hint_r.mul_const η) (hint_sub.div_const (2 * η)),
      integral_mul_const, integral_div, integral_sub hint_r hint_rψ, hr_int, one_mul,
      re_posDefToWeakDual_bump μ hψ r]
  exact hcalc.trans_eq heq_rhs

/-- **Raikov's theorem** (explicit finite-functional neighborhood form): at any normalized
continuous positive-definite function $\varphi_0 \in \mathcal{P}_1(G)$, every compact-uniform
tolerance $(K, \varepsilon)$ is controlled by finitely many $L^1(G, \mu)$ test functions across
all $\psi \in \mathcal{P}_{\le 1}(G)$. Works for any left Haar measure $\mu$. -/
theorem raikov_weakStar_to_compactUniform (μ : Measure G) [μ.IsHaarMeasure]
    {φ₀ : G → ℂ} (hφ₀ : φ₀ ∈ NormalizedContinuousPosDef G)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Lp ℂ 1 μ)) (δ : ℝ), 0 < δ ∧
      ∀ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G),
        (∀ f ∈ s,
          ‖posDefToWeakDual μ ψ hψ f -
            posDefToWeakDual μ φ₀ (mem_continuousPosDefLeOne_of_mem_normalized hφ₀) f‖ < δ) →
        ∀ g ∈ K, ‖ψ g - φ₀ g‖ < ε := by
  -- Step 1: Choose a nonnegative unit-mass bump supported where `1 - Re (φ₀ u) < δ₀`.
  have hφ₀_le1 : φ₀ ∈ ContinuousPosDefLeOne G := mem_continuousPosDefLeOne_of_mem_normalized hφ₀
  rcases mem_normalizedContinuousPosDef_iff.mp hφ₀ with ⟨hcont₀, _, h1₀⟩
  let η : ℝ := ε / 8
  have hη : 0 < η := by positivity
  let δ₀ : ℝ := ε ^ 2 / 64
  have hδ₀ : 0 < δ₀ := by positivity
  have hU_nhds : {u : G | 1 - (φ₀ u).re < δ₀} ∈ 𝓝 (1 : G) := by
    have hcont_re : Continuous fun u : G ↦ 1 - (φ₀ u).re :=
      continuous_const.sub (Complex.continuous_re.comp hcont₀)
    exact (isOpen_Iio.preimage hcont_re).mem_nhds (by simpa [h1₀] using hδ₀)
  obtain ⟨r, hr_nn, hr_supp, hr_int⟩ := exists_cc_bump_subset μ hU_nhds
  let f₀ : Lp ℂ 1 μ := ccToL1 μ (bumpToComplex r)
  let F : G → Lp ℂ 1 μ := fun g ↦ μ.leftRegular ℂ ℂ 1 g f₀
  have hF_cont : Continuous F := continuous_leftRegular_ccToL1 μ (bumpToComplex r)
  have hφ₀_bump : 1 - (posDefToWeakDual μ φ₀ hφ₀_le1 f₀).re ≤ δ₀ := by
    rw [re_posDefToWeakDual_bump μ hφ₀_le1 r]
    have hint_r : Integrable (fun x : G ↦ r x) μ :=
      r.continuous.integrable_of_hasCompactSupport r.hasCompactSupport
    have hint_rφ : Integrable (fun x : G ↦ r x * (φ₀ x).re) μ :=
      (r.continuous.mul (Complex.continuous_re.comp hcont₀)).integrable_of_hasCompactSupport
        r.hasCompactSupport.mul_right
    have hrew : 1 - ∫ x : G, r x * (φ₀ x).re ∂μ = ∫ x : G, r x * (1 - (φ₀ x).re) ∂μ := by
      have h1 : (fun x : G ↦ r x * (1 - (φ₀ x).re)) = fun x : G ↦ r x - r x * (φ₀ x).re :=
        funext fun x ↦ by ring
      rw [h1, integral_sub hint_r hint_rφ, hr_int]
    rw [hrew]
    calc ∫ x : G, r x * (1 - (φ₀ x).re) ∂μ
        ≤ ∫ x : G, r x * δ₀ ∂μ := by
          refine integral_mono ((hint_r.sub hint_rφ).congr (Filter.Eventually.of_forall
            fun x ↦ by simp only [Pi.sub_apply]; ring)) (hint_r.mul_const _) fun x ↦ ?_
          by_cases hx : x ∈ tsupport r
          · exact mul_le_mul_of_nonneg_left (hr_supp hx).le (hr_nn x)
          · simp [image_eq_zero_of_notMem_tsupport hx]
      _ = δ₀ := by rw [integral_mul_const, hr_int, one_mul]
  -- Step 2: Cover the compact orbit image `F '' K` by finitely many `L¹`-balls of radius `ε / 8`.
  obtain ⟨t, ht_cov⟩ := (hK.image hF_cont).elim_finite_subcover
    (fun h : Lp ℂ 1 μ ↦ Metric.ball h (ε / 8)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  classical
  refine ⟨insert f₀ t, min δ₀ (ε / 8), lt_min hδ₀ (by positivity), fun ψ hψ hclose g hgK ↦ ?_⟩
  -- Step 3: Combine bump approximation bounds with the finite net via a 5-term triangle bound.
  have hf₀_close : ‖posDefToWeakDual μ ψ hψ f₀ - posDefToWeakDual μ φ₀ hφ₀_le1 f₀‖ < δ₀ :=
    (hclose f₀ (Finset.mem_insert_self _ _)).trans_le (min_le_left _ _)
  have hψ_re : 1 - (posDefToWeakDual μ ψ hψ f₀).re < 2 * δ₀ := by
    have hre_diff :=
      re_sub_le_norm_sub (posDefToWeakDual μ ψ hψ f₀) (posDefToWeakDual μ φ₀ hφ₀_le1 f₀)
    linarith
  have hbd_ψ : ‖posDefToWeakDual μ ψ hψ (F g) - ψ g‖ < ε / 4 := by
    have h1 := raikov_bump_approx_bound μ hψ r hr_nn hr_int hη g
    have hdiv : (1 - (posDefToWeakDual μ ψ hψ f₀).re) / (2 * η) < (2 * δ₀) / (2 * η) :=
      div_lt_div_of_pos_right hψ_re (by positivity)
    have hval : η + (2 * δ₀) / (2 * η) = ε / 4 := by
      dsimp only [η, δ₀]; field_simp [hε.ne']; ring
    linarith
  have hbd_φ₀ : ‖posDefToWeakDual μ φ₀ hφ₀_le1 (F g) - φ₀ g‖ ≤ 3 * ε / 16 := by
    have h1 := raikov_bump_approx_bound μ hφ₀_le1 r hr_nn hr_int hη g
    have hdiv : (1 - (posDefToWeakDual μ φ₀ hφ₀_le1 f₀).re) / (2 * η) ≤ δ₀ / (2 * η) :=
      div_le_div_of_nonneg_right hφ₀_bump (by positivity)
    have hval : η + δ₀ / (2 * η) = 3 * ε / 16 := by
      dsimp only [η, δ₀]; field_simp [hε.ne']; ring
    linarith
  obtain ⟨h, hh_mem, hh_ball⟩ := by
    simpa only [Set.mem_iUnion, exists_prop] using ht_cov (Set.mem_image_of_mem F hgK)
  rw [Metric.mem_ball, dist_eq_norm] at hh_ball
  have hh_close : ‖posDefToWeakDual μ ψ hψ h - posDefToWeakDual μ φ₀ hφ₀_le1 h‖ < ε / 8 :=
    (hclose h (Finset.mem_insert_of_mem hh_mem)).trans_le (min_le_right _ _)
  have htr1 : ‖posDefToWeakDual μ ψ hψ (F g) - posDefToWeakDual μ ψ hψ h‖ < ε / 8 :=
    (norm_posDefToWeakDual_sub_le μ hψ (F g) h).trans_lt hh_ball
  have htr2 : ‖posDefToWeakDual μ φ₀ hφ₀_le1 h - posDefToWeakDual μ φ₀ hφ₀_le1 (F g)‖ < ε / 8 := by
    rw [norm_sub_rev]
    exact (norm_posDefToWeakDual_sub_le μ hφ₀_le1 (F g) h).trans_lt hh_ball
  let a₁ : ℂ := -(posDefToWeakDual μ ψ hψ (F g) - ψ g)
  let a₂ : ℂ := posDefToWeakDual μ ψ hψ (F g) - posDefToWeakDual μ ψ hψ h
  let a₃ : ℂ := posDefToWeakDual μ ψ hψ h - posDefToWeakDual μ φ₀ hφ₀_le1 h
  let a₄ : ℂ := posDefToWeakDual μ φ₀ hφ₀_le1 h - posDefToWeakDual μ φ₀ hφ₀_le1 (F g)
  let a₅ : ℂ := posDefToWeakDual μ φ₀ hφ₀_le1 (F g) - φ₀ g
  have hdecomp : ψ g - φ₀ g = a₁ + a₂ + a₃ + a₄ + a₅ := by dsimp only [a₁, a₂, a₃, a₄, a₅]; ring
  rw [hdecomp]
  have hn1 := norm_add_le (a₁ + a₂ + a₃ + a₄) a₅
  have hn2 := norm_add_le (a₁ + a₂ + a₃) a₄
  have hn3 := norm_add_le (a₁ + a₂) a₃
  have hn4 := norm_add_le a₁ a₂
  have ha1 : ‖a₁‖ = ‖posDefToWeakDual μ ψ hψ (F g) - ψ g‖ := norm_neg _
  linarith

/-- **Raikov's theorem** (weak-$\star$ neighborhood form): at any $\varphi_0 \in \mathcal{P}_1(G)$,
every compact-uniform tolerance $(K, \varepsilon)$ is enforced by a weak-$\star$ neighborhood of
$\Lambda_{\varphi_0}$ in $(L^1(G, \mu))^*$. -/
theorem exists_weakDual_nhds_compactUniform_lt (μ : Measure G) [μ.IsHaarMeasure]
    {φ₀ : G → ℂ} (hφ₀ : φ₀ ∈ NormalizedContinuousPosDef G)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (posDefToWeakDual μ φ₀ (mem_continuousPosDefLeOne_of_mem_normalized hφ₀)),
      ∀ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G),
        posDefToWeakDual μ ψ hψ ∈ U → ∀ g ∈ K, ‖ψ g - φ₀ g‖ < ε := by
  obtain ⟨s, δ, hδ, hs⟩ := raikov_weakStar_to_compactUniform μ hφ₀ hK hε
  let L₀ := posDefToWeakDual μ φ₀ (mem_continuousPosDefLeOne_of_mem_normalized hφ₀)
  refine ⟨⋂ f ∈ s, {L : WeakDual ℂ (Lp ℂ 1 μ) | ‖L f - L₀ f‖ < δ}, ?_, fun ψ hψ hmem ↦
    hs ψ hψ fun f hf ↦ Set.mem_iInter₂.mp hmem f hf⟩
  refine (Filter.biInter_finset_mem s).mpr fun f _ ↦ ?_
  have hcont : Continuous fun L : WeakDual ℂ (Lp ℂ 1 μ) ↦ ‖L f - L₀ f‖ :=
    ((WeakDual.eval_continuous f).sub continuous_const).norm
  exact (isOpen_Iio.preimage hcont).mem_nhds (by simpa [L₀] using hδ)

/-- **Raikov's theorem** (filter convergence form): weak-$\star$ convergence of a net in
$\mathcal{P}_{\le 1}(G)$ to $\Lambda_{\varphi_0}$ ($\varphi_0 \in \mathcal{P}_1(G)$) implies
uniform convergence on every compact subset $K \subseteq G$. -/
theorem tendsto_compactUniform_of_tendsto_posDefToWeakDual (μ : Measure G) [μ.IsHaarMeasure]
    {ι : Type*} {l : Filter ι} {φ₀ : G → ℂ} (hφ₀ : φ₀ ∈ NormalizedContinuousPosDef G)
    {ψ : ι → G → ℂ} (hψ : ∀ i, ψ i ∈ ContinuousPosDefLeOne G)
    (htend : Tendsto (fun i ↦ posDefToWeakDual μ (ψ i) (hψ i)) l
      (𝓝 (posDefToWeakDual μ φ₀ (mem_continuousPosDefLeOne_of_mem_normalized hφ₀))))
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ g ∈ K, ‖ψ i g - φ₀ g‖ < ε := by
  obtain ⟨U, hU_nhds, hU_bd⟩ := exists_weakDual_nhds_compactUniform_lt μ hφ₀ hK hε
  exact (htend.eventually hU_nhds).mono fun i hi ↦ hU_bd (ψ i) (hψ i) hi

end RaikovTheorem

section CompactUniformToWeakStar

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- Compact-uniform convergence of a net in $\mathcal{P}_{\le 1}(G)$ implies weak-$\star$
convergence in $(L^1(G, \mu))^*$ when $\mu$ satisfies `InnerRegularCompactLTTop`. -/
theorem tendsto_posDefToWeakDual_of_compactUniform (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop]
    {ι : Type*} {l : Filter ι} {φ₀ : G → ℂ} (hφ₀ : φ₀ ∈ ContinuousPosDefLeOne G)
    {ψ : ι → G → ℂ} (hψ : ∀ i, ψ i ∈ ContinuousPosDefLeOne G)
    (hunif : ∀ (K : Set G), IsCompact K → ∀ ε > 0, ∀ᶠ i in l, ∀ g ∈ K, ‖ψ i g - φ₀ g‖ < ε) :
    Tendsto (fun i ↦ posDefToWeakDual μ (ψ i) (hψ i)) l (𝓝 (posDefToWeakDual μ φ₀ hφ₀)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro f
  rw [Metric.tendsto_nhds]; intro ε hε
  -- Step 1: Approximate `f ∈ L¹(G, μ)` by a compactly supported continuous function `h`.
  obtain ⟨h, hh_close⟩ := (denseRange_ccToL1 μ).exists_dist_lt f (by positivity : 0 < ε / 4)
  rw [dist_eq_norm] at hh_close
  let M : ℝ := ‖ccToL1 μ h‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [hunif (tsupport h) h.hasCompactSupport δ hδ_pos] with i hi
  change dist (posDefToWeakDual μ (ψ i) (hψ i) f) (posDefToWeakDual μ φ₀ hφ₀ f) < ε
  rw [dist_eq_norm]
  -- Step 2: Bound the functional difference on the compactly supported test function `h`.
  have hcont₀ : Continuous φ₀ := (mem_continuousPosDefLeOne_iff.mp hφ₀).1
  have hconti : Continuous (ψ i) := (mem_continuousPosDefLeOne_iff.mp (hψ i)).1
  have hcc_diff : ‖posDefToWeakDual μ (ψ i) (hψ i) (ccToL1 μ h) -
      posDefToWeakDual μ φ₀ hφ₀ (ccToL1 μ h)‖ < ε / 2 := by
    rw [posDefToWeakDual_apply, posDefToWeakDual_apply]
    have hinti : Integrable (fun g : G ↦ h g * ψ i g) μ :=
      (h.continuous.mul hconti).integrable_of_hasCompactSupport h.hasCompactSupport.mul_right
    have hint₀ : Integrable (fun g : G ↦ h g * φ₀ g) μ :=
      (h.continuous.mul hcont₀).integrable_of_hasCompactSupport h.hasCompactSupport.mul_right
    have hi_eq : (∫ g : G, (ccToL1 μ h) g * ψ i g ∂μ) = ∫ g : G, h g * ψ i g ∂μ :=
      integral_congr_ae <| (ccToL1_coeFn μ h).mono fun g hg ↦ by dsimp only; rw [hg]
    have h0_eq : (∫ g : G, (ccToL1 μ h) g * φ₀ g ∂μ) = ∫ g : G, h g * φ₀ g ∂μ :=
      integral_congr_ae <| (ccToL1_coeFn μ h).mono fun g hg ↦ by dsimp only; rw [hg]
    rw [hi_eq, h0_eq, ← integral_sub hinti hint₀]
    have hint_dom : Integrable (fun g : G ↦ ‖h g‖ * δ) μ :=
      (h.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
        h.hasCompactSupport.norm.mul_right
    calc ‖∫ g : G, (h g * ψ i g - h g * φ₀ g) ∂μ‖
        ≤ ∫ g : G, ‖h g * ψ i g - h g * φ₀ g‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ g : G, ‖h g‖ * δ ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint_dom (Filter.Eventually.of_forall fun g ↦ ?_)
          by_cases hg : g ∈ tsupport h
          · dsimp only; rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_left (hi g hg).le (norm_nonneg _)
          · simp [image_eq_zero_of_notMem_tsupport hg]
      _ = (∫ g : G, ‖h g‖ ∂μ) * δ := integral_mul_const _ _
      _ = ‖ccToL1 μ h‖ * δ := by rw [norm_ccToL1_eq]
      _ < M * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos
      _ = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
  -- Step 3: Transfer from `h` back to `f` using the uniform operator norm bound `≤ 1`.
  have h1 : ‖posDefToWeakDual μ (ψ i) (hψ i) f - posDefToWeakDual μ (ψ i) (hψ i) (ccToL1 μ h)‖ <
      ε / 4 :=
    (norm_posDefToWeakDual_sub_le μ (hψ i) f (ccToL1 μ h)).trans_lt hh_close
  have h2 : ‖posDefToWeakDual μ φ₀ hφ₀ (ccToL1 μ h) - posDefToWeakDual μ φ₀ hφ₀ f‖ < ε / 4 := by
    rw [norm_sub_rev]
    exact (norm_posDefToWeakDual_sub_le μ hφ₀ f (ccToL1 μ h)).trans_lt hh_close
  let b₁ : ℂ := posDefToWeakDual μ (ψ i) (hψ i) f - posDefToWeakDual μ (ψ i) (hψ i) (ccToL1 μ h)
  let b₂ : ℂ := posDefToWeakDual μ (ψ i) (hψ i) (ccToL1 μ h) -
    posDefToWeakDual μ φ₀ hφ₀ (ccToL1 μ h)
  let b₃ : ℂ := posDefToWeakDual μ φ₀ hφ₀ (ccToL1 μ h) - posDefToWeakDual μ φ₀ hφ₀ f
  have hdecomp : posDefToWeakDual μ (ψ i) (hψ i) f - posDefToWeakDual μ φ₀ hφ₀ f =
      b₁ + b₂ + b₃ := by dsimp only [b₁, b₂, b₃]; ring
  rw [hdecomp]
  have hn1 := norm_add_le (b₁ + b₂) b₃
  have hn2 := norm_add_le b₁ b₂
  linarith

/-- If $\varphi_0 \in \mathcal{P}_{\le 1}(G)$ can be approximated uniformly on every compact subset
of $G$ by elements of $S \subseteq \mathcal{P}_{\le 1}(G)$, then $\Lambda_{\varphi_0}$ belongs to
the weak-$\star$ closure of $\Lambda(S)$ in $(L^1(G, \mu))^*$. -/
theorem mem_closure_posDefToWeakDual_of_compactUniform (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop]
    {S : Set (G → ℂ)} (hS : S ⊆ ContinuousPosDefLeOne G)
    {φ₀ : G → ℂ} (hφ₀ : φ₀ ∈ ContinuousPosDefLeOne G)
    (happrox : ∀ (K : Set G), IsCompact K → ∀ ε > 0, ∃ ψ ∈ S, ∀ g ∈ K, ‖ψ g - φ₀ g‖ < ε) :
    posDefToWeakDual μ φ₀ hφ₀ ∈
      closure {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ S) (hψ : ψ ∈ ContinuousPosDefLeOne G),
        posDefToWeakDual μ ψ hψ = L} := by
  let ι := {p : Set G × ℝ // IsCompact p.1 ∧ 0 < p.2}
  let F : ι → Set S := fun p ↦ {ψ : S | ∀ g ∈ p.1.1, ‖ψ.1 g - φ₀ g‖ < p.1.2}
  let l : Filter S := ⨅ p : ι, 𝓟 (F p)
  have hι_ne : Nonempty ι := ⟨⟨(∅, 1), isCompact_empty, zero_lt_one⟩⟩
  have hdir : Directed (fun s₁ s₂ : Set S ↦ s₁ ⊇ s₂) F := fun p₁ p₂ ↦ by
    refine ⟨⟨(p₁.1.1 ∪ p₂.1.1, min p₁.1.2 p₂.1.2), p₁.2.1.union p₂.2.1,
      lt_min p₁.2.2 p₂.2.2⟩, ?_, ?_⟩
    · intro ψ hψ g hg
      exact (hψ g (Set.mem_union_left _ hg)).trans_le (min_le_left _ _)
    · intro ψ hψ g hg
      exact (hψ g (Set.mem_union_right _ hg)).trans_le (min_le_right _ _)
  have hl_neBot : l.NeBot :=
    (Filter.hasBasis_iInf_principal hdir).neBot_iff.mpr fun {p} _ ↦ by
      obtain ⟨ψ, hψS, hψ_bd⟩ := happrox p.1.1 p.2.1 p.1.2 p.2.2
      exact ⟨⟨ψ, hψS⟩, hψ_bd⟩
  have hunif : ∀ (K : Set G), IsCompact K → ∀ ε > 0,
      ∀ᶠ ψ : S in l, ∀ g ∈ K, ‖ψ.1 g - φ₀ g‖ < ε := fun K hK ε hε ↦
    Filter.mem_iInf_of_mem ⟨(K, ε), hK, hε⟩ (Filter.mem_principal_self _)
  have htend := tendsto_posDefToWeakDual_of_compactUniform μ hφ₀
    (fun ψ : S ↦ hS ψ.2) hunif
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun ψ ↦ ⟨ψ.1, ψ.2, hS ψ.2, rfl⟩)

end CompactUniformToWeakStar

section MilmanConverse

private lemma locallyConvexSpace_real_weakDual {G : Type u} [MeasurableSpace G] (μ : Measure G) :
    LocallyConvexSpace ℝ (WeakDual ℂ (Lp ℂ 1 μ)) :=
  (LinearMap.weakBilin_withSeminorms (topDualPairing ℂ (Lp ℂ 1 μ))).toLocallyConvexSpace

private lemma convexHull_union_convexHull_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Set E) : convexHull ℝ (A ∪ B) = convexHull ℝ (A ∪ convexHull ℝ B) :=
  subset_antisymm (convexHull_mono (union_subset_union_right _ (subset_convexHull _ _)))
    (convexHull_min (union_subset (subset_union_left.trans (subset_convexHull _ _))
      (convexHull_mono subset_union_right)) (convex_convexHull _ _))

private lemma convexHull_union_eq_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) (hAe : A.Nonempty) (hBe : B.Nonempty) :
    convexHull ℝ (A ∪ B) =
      {z | ∃ x ∈ A, ∃ y ∈ B, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • x + b • y = z} := by
  let S : Set E :=
    {z | ∃ x ∈ A, ∃ y ∈ B, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • x + b • y = z}
  have hS_conv : Convex ℝ S := by
    rintro z₁ ⟨x₁, hx₁, y₁, hy₁, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
      z₂ ⟨x₂, hx₂, y₂, hy₂, a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ t₁ t₂ ht₁ ht₂ ht12
    let A' : ℝ := t₁ * a₁ + t₂ * a₂
    let B' : ℝ := t₁ * b₁ + t₂ * b₂
    have hA'_nn : 0 ≤ A' := by positivity
    have hB'_nn : 0 ≤ B' := by positivity
    have hAB' : A' + B' = 1 := by
      dsimp only [A', B']
      calc t₁ * a₁ + t₂ * a₂ + (t₁ * b₁ + t₂ * b₂)
          = t₁ * (a₁ + b₁) + t₂ * (a₂ + b₂) := by ring
        _ = 1 := by rw [hab₁, hab₂]; linarith
    rcases eq_or_lt_of_le hA'_nn with hA0 | hApos
    · have hta1 : t₁ * a₁ = 0 := by nlinarith
      have hta2 : t₂ * a₂ = 0 := by nlinarith
      have hB1 : B' = 1 := by linarith
      refine ⟨x₁, hx₁, (t₁ * b₁) • y₁ + (t₂ * b₂) • y₂,
        hB hy₁ hy₂ (by positivity) (by positivity) hB1, 0, 1, le_rfl, zero_le_one, zero_add 1, ?_⟩
      simp only [zero_smul, zero_add, smul_add, smul_smul, one_mul, hta1, hta2]
    · rcases eq_or_lt_of_le hB'_nn with hB0 | hBpos
      · have htb1 : t₁ * b₁ = 0 := by nlinarith
        have htb2 : t₂ * b₂ = 0 := by nlinarith
        have hA1 : A' = 1 := by linarith
        refine ⟨(t₁ * a₁) • x₁ + (t₂ * a₂) • x₂,
          hA hx₁ hx₂ (by positivity) (by positivity) hA1, y₁, hy₁, 1, 0, zero_le_one, le_rfl,
          add_zero 1, ?_⟩
        simp only [zero_smul, add_zero, smul_add, smul_smul, one_mul, htb1, htb2]
      · refine ⟨(t₁ * a₁ / A') • x₁ + (t₂ * a₂ / A') • x₂,
          hA hx₁ hx₂ (by positivity) (by positivity) (by field_simp [hApos.ne']; rfl),
          (t₁ * b₁ / B') • y₁ + (t₂ * b₂ / B') • y₂,
          hB hy₁ hy₂ (by positivity) (by positivity) (by field_simp [hBpos.ne']; rfl),
          A', B', hA'_nn, hB'_nn, hAB', ?_⟩
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ hApos.ne', mul_div_cancel₀ _ hBpos.ne']
        abel
  refine subset_antisymm (convexHull_min ?_ hS_conv) ?_
  · rintro z (hzA | hzB)
    · obtain ⟨y, hy⟩ := hBe
      exact ⟨z, hzA, y, hy, 1, 0, zero_le_one, le_rfl, add_zero 1, by simp⟩
    · obtain ⟨x, hx⟩ := hAe
      exact ⟨x, hx, z, hzB, 0, 1, le_rfl, zero_le_one, zero_add 1, by simp⟩
  · rintro z ⟨x, hx, y, hy, a, b, ha, hb, hab, rfl⟩
    exact (convex_convexHull ℝ (A ∪ B))
      (subset_convexHull ℝ _ (Set.mem_union_left _ hx))
      (subset_convexHull ℝ _ (Set.mem_union_right _ hy)) ha hb hab

private lemma isCompact_convexHull_union_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A B : Set E} (hAc : IsCompact A) (hBc : IsCompact B)
    (hA : Convex ℝ A) (hB : Convex ℝ B) : IsCompact (convexHull ℝ (A ∪ B)) := by
  by_cases hAe : A.Nonempty
  · by_cases hBe : B.Nonempty
    · have heq : convexHull ℝ (A ∪ B) =
          (fun p : ℝ × E × E ↦ p.1 • p.2.1 + (1 - p.1) • p.2.2) ''
            (Icc (0 : ℝ) 1 ×ˢ (A ×ˢ B)) := by
        rw [convexHull_union_eq_of_convex hA hB hAe hBe]
        ext z; constructor
        · rintro ⟨x, hx, y, hy, a, b, ha, hb, hab, rfl⟩
          exact ⟨(a, x, y), ⟨⟨ha, by linarith⟩, hx, hy⟩, by
            dsimp only; rw [show 1 - a = b by linarith]⟩
        · rintro ⟨⟨t, x, y⟩, ⟨⟨ht0, ht1⟩, hx, hy⟩, rfl⟩
          exact ⟨x, hx, y, hy, t, 1 - t, ht0, sub_nonneg.mpr ht1, add_sub_cancel _ _, rfl⟩
      rw [heq]
      have hcont : Continuous fun p : ℝ × E × E ↦ p.1 • p.2.1 + (1 - p.1) • p.2.2 :=
        (continuous_fst.smul (continuous_fst.comp continuous_snd)).add
          ((continuous_const.sub continuous_fst).smul (continuous_snd.comp continuous_snd))
      exact (isCompact_Icc.prod (hAc.prod hBc)).image hcont
    · rw [Set.not_nonempty_iff_eq_empty.mp hBe, union_empty, hA.convexHull_eq]; exact hAc
  · rw [Set.not_nonempty_iff_eq_empty.mp hAe, empty_union, hB.convexHull_eq]; exact hBc

private lemma isCompact_convexHull_biUnion_finset {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (s : Finset ι) {C : ι → Set E}
    (hcomp : ∀ i ∈ s, IsCompact (C i)) (hconv : ∀ i ∈ s, Convex ℝ (C i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ s, C i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ha ih =>
    have hrew : (⋃ i ∈ insert a t, C i) = C a ∪ (⋃ i ∈ t, C i) := by
      ext x; simp
    have hcomp_t : IsCompact (convexHull ℝ (⋃ i ∈ t, C i)) :=
      ih (fun i hi ↦ hcomp i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
    rw [hrew, convexHull_union_convexHull_right]
    exact isCompact_convexHull_union_of_convex (hcomp a (Finset.mem_insert_self _ _)) hcomp_t
      (hconv a (Finset.mem_insert_self _ _)) (convex_convexHull ℝ _)

private lemma extremePoint_mem_of_mem_convexHull_biUnion {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {x : E} (hx : x ∈ K.extremePoints ℝ) (s : Finset ι)
    {C : ι → Set E} (hsub : ∀ i ∈ s, C i ⊆ K) (hconv : ∀ i ∈ s, Convex ℝ (C i))
    (hmem : x ∈ convexHull ℝ (⋃ i ∈ s, C i)) : ∃ i ∈ s, x ∈ C i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hmem
  | insert a t _ha ih =>
    have hrew : (⋃ i ∈ insert a t, C i) = C a ∪ (⋃ i ∈ t, C i) := by
      ext z; simp
    rw [hrew, convexHull_union_convexHull_right] at hmem
    have hca_conv : Convex ℝ (C a) := hconv a (Finset.mem_insert_self _ _)
    have hca_sub : C a ⊆ K := hsub a (Finset.mem_insert_self _ _)
    have hct_sub : convexHull ℝ (⋃ i ∈ t, C i) ⊆ K :=
      convexHull_min (iUnion₂_subset fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)) hK_conv
    by_cases hAe : (C a).Nonempty
    · by_cases hBe : (convexHull ℝ (⋃ i ∈ t, C i)).Nonempty
      · rw [convexHull_union_eq_of_convex hca_conv (convex_convexHull ℝ _) hAe hBe] at hmem
        rcases hmem with ⟨y, hy, z, hz, c, d, hc, hd, hcd, hxyz⟩
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · have hd1 : d = 1 := by linarith
          subst hd1; simp only [zero_smul, zero_add, one_smul] at hxyz
          obtain ⟨i, hit, hxi⟩ := ih (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi)) (hxyz ▸ hz)
          exact ⟨i, Finset.mem_insert_of_mem hit, hxi⟩
        · rcases eq_or_lt_of_le hd with rfl | hd_pos
          · have hc1 : c = 1 := by linarith
            subst hc1; simp only [zero_smul, add_zero, one_smul] at hxyz
            exact ⟨a, Finset.mem_insert_self _ _, hxyz ▸ hy⟩
          · have hyx : y = x := hx.2 (hca_sub hy) (hct_sub hz) ⟨c, d, hc_pos, hd_pos, hcd, hxyz⟩
            exact ⟨a, Finset.mem_insert_self _ _, hyx ▸ hy⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hBe, union_empty, hca_conv.convexHull_eq] at hmem
        exact ⟨a, Finset.mem_insert_self _ _, hmem⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hAe, empty_union,
        (convex_convexHull ℝ _).convexHull_eq] at hmem
      obtain ⟨i, hit, hxi⟩ := ih (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi)) hmem
      exact ⟨i, Finset.mem_insert_of_mem hit, hxi⟩

private lemma milman_converse_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {K A : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hAK : A ⊆ K)
    (hcl : closure (convexHull ℝ A) = K) : K.extremePoints ℝ ⊆ closure A := by
  intro x hx
  by_contra hxA
  -- Step 1: Choose a symmetric convex neighborhood `W₀` of `0` separating `x` from `closure A`.
  have hU_nhds : (fun y : E ↦ x + y) ⁻¹' (closure A)ᶜ ∈ 𝓝 (0 : E) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds (by simpa using hxA))
  obtain ⟨V, ⟨hV_nhds, hV_closed⟩, hV_sub⟩ := (closed_nhds_basis (0 : E)).mem_iff.mp hU_nhds
  have hV_symm : V ∩ -V ∈ 𝓝 (0 : E) :=
    Filter.inter_mem hV_nhds ((Homeomorph.neg E).continuous.continuousAt.preimage_mem_nhds
      (by simpa using hV_nhds))
  obtain ⟨W, ⟨hW_nhds, hW_conv⟩, hW_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp hV_symm
  let W₀ : Set E := W ∩ -W
  have hW₀_nhds : W₀ ∈ 𝓝 (0 : E) :=
    Filter.inter_mem hW_nhds ((Homeomorph.neg E).continuous.continuousAt.preimage_mem_nhds
      (by simpa using hW_nhds))
  have hW₀_conv : Convex ℝ W₀ := hW_conv.inter hW_conv.neg
  have hclW₀_sub : closure W₀ ⊆ V ∩ -V :=
    closure_minimal (inter_subset_left.trans hW_sub) (hV_closed.inter hV_closed.neg)
  have hx_not_trans : ∀ a ∈ closure A, x ∉ ({a} : Set E) + closure W₀ := by
    rintro a ha ⟨y, hy_mem, b, hb_cl, hab⟩
    rw [mem_singleton_iff.mp hy_mem] at hab
    have hnb_V : -b ∈ V := mem_neg.mp (hclW₀_sub hb_cl).2
    have hnb_U : x + -b ∈ (closure A)ᶜ := hV_sub hnb_V
    have hxa : x + -b = a := by rw [← hab, add_neg_cancel_right]
    exact hnb_U (hxa ▸ ha)
  -- Step 2: Cover the compact set `closure A` by finitely many translates `a + interior W₀`.
  have hclA_sub : closure A ⊆ K := closure_minimal hAK hK_comp.isClosed
  have hclA_comp : IsCompact (closure A) :=
    hK_comp.of_isClosed_subset isClosed_closure hclA_sub
  have h0_int : (0 : E) ∈ interior W₀ := mem_interior_iff_mem_nhds.mpr hW₀_nhds
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hclA_comp.elim_finite_subcover_image
    (fun a _ ↦ ((Homeomorph.addLeft a).isOpenMap _ isOpen_interior))
    fun a ha ↦ mem_biUnion ha ⟨0, h0_int, by simp⟩
  let s : Finset E := hF_fin.toFinset
  let C : E → Set E := fun a ↦ closure (convexHull ℝ (closure A ∩ (({a} : Set E) + closure W₀)))
  -- Step 3: Show `K ⊆ convexHull (⋃ a ∈ s, C a)` and contradict extremality of `x`.
  have htrans_closed : ∀ a : E, IsClosed (({a} : Set E) + closure W₀) := fun a ↦ by
    have heq : ({a} : Set E) + closure W₀ = (Homeomorph.addLeft a) '' closure W₀ := by
      ext z; simp
    rw [heq]; exact (Homeomorph.addLeft a).isClosedMap _ isClosed_closure
  have htrans_conv : ∀ a : E, Convex ℝ (({a} : Set E) + closure W₀) := fun a ↦
    (convex_singleton a).add hW₀_conv.closure
  have hC_sub_trans : ∀ a : E, C a ⊆ ({a} : Set E) + closure W₀ := fun a ↦
    closure_minimal (convexHull_min inter_subset_right (htrans_conv a)) (htrans_closed a)
  have hC_sub_K : ∀ a : E, C a ⊆ K := fun a ↦
    closure_minimal (convexHull_min (inter_subset_left.trans hclA_sub) hK_conv) hK_comp.isClosed
  have hC_comp : ∀ a ∈ s, IsCompact (C a) := fun a _ ↦
    hK_comp.of_isClosed_subset isClosed_closure (hC_sub_K a)
  have hC_conv : ∀ a ∈ s, Convex ℝ (C a) := fun a _ ↦ (convex_convexHull ℝ _).closure
  have hhull_comp : IsCompact (convexHull ℝ (⋃ a ∈ s, C a)) :=
    isCompact_convexHull_biUnion_finset s hC_comp hC_conv
  have hA_sub : A ⊆ ⋃ a ∈ s, C a := fun y hy ↦ by
    have hy_cl : y ∈ closure A := subset_closure hy
    obtain ⟨a, haF, hy_tr⟩ := mem_iUnion₂.mp (hF_cov hy_cl)
    have ha_s : a ∈ s := hF_fin.mem_toFinset.mpr haF
    refine mem_iUnion₂.mpr ⟨a, ha_s, subset_closure (subset_convexHull ℝ _ ⟨hy_cl, ?_⟩)⟩
    rcases hy_tr with ⟨w, hw, rfl⟩
    exact ⟨a, mem_singleton a, w, subset_closure (interior_subset hw), rfl⟩
  have hK_sub : K ⊆ convexHull ℝ (⋃ a ∈ s, C a) := by
    rw [← hcl]
    exact closure_minimal (convexHull_mono hA_sub) hhull_comp.isClosed
  obtain ⟨a, has, hxa⟩ := extremePoint_mem_of_mem_convexHull_biUnion hK_conv hx s
    (fun a _ ↦ hC_sub_K a) hC_conv (hK_sub hx.1)
  exact hx_not_trans a (hF_sub (hF_fin.mem_toFinset.mp has)) (hC_sub_trans a hxa)

end MilmanConverse

section MilmanExtremeApproximation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Milman converse in $\Lambda(\mathcal{P}_{\le 1}(G))$**: if $D \subseteq
\Lambda(\mathcal{P}_{\le 1}(G))$ and a pure normalized positive-definite function
$\varphi \in \mathrm{Ext}(\mathcal{P}_1(G))$ satisfies $\Lambda_\varphi \in
\overline{\mathrm{conv}}(D)$, then $\Lambda_\varphi \in \overline{D}$ in the weak-$\star$
topology. -/
theorem purePosDef_mem_closure_of_mem_closure_convexHull (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop]
    {D : Set (WeakDual ℂ (Lp ℂ 1 μ))} (hD : D ⊆ posDefLeOneWeakDualSet μ)
    {φ : G → ℂ} (hφ : φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ)
    (hmem : posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈
      closure (convexHull ℝ D)) :
    posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈ closure D := by
  have : IsScalarTower ℝ ℂ (WeakDual ℂ (Lp ℂ 1 μ)) :=
    inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ (Lp ℂ 1 μ)))
  have hcs : ContinuousSMul ℝ (WeakDual ℂ (Lp ℂ 1 μ)) := IsScalarTower.continuousSMul ℂ
  have hccs : ContinuousConstSMul ℝ (WeakDual ℂ (Lp ℂ 1 μ)) :=
    ContinuousSMul.continuousConstSMul
  have hloc : LocallyConvexSpace ℝ (WeakDual ℂ (Lp ℂ 1 μ)) := locallyConvexSpace_real_weakDual μ
  let K : Set (WeakDual ℂ (Lp ℂ 1 μ)) := closure (convexHull ℝ D)
  have hK_sub : K ⊆ posDefLeOneWeakDualSet μ :=
    closure_minimal (convexHull_min hD (convex_posDefLeOneWeakDualSet μ))
      (isClosed_posDefLeOneWeakDualSet μ)
  have hK_comp : IsCompact K :=
    (isCompact_posDefLeOneWeakDualSet μ).of_isClosed_subset isClosed_closure hK_sub
  have hK_conv : Convex ℝ K :=
    @Convex.closure ℝ (WeakDual ℂ (Lp ℂ 1 μ)) _ _ _ _ _ _ hccs _ (convex_convexHull ℝ D)
  have hDK : D ⊆ K := (subset_convexHull ℝ D).trans subset_closure
  have hL_extr : posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈
      (posDefLeOneWeakDualSet μ).extremePoints ℝ := by
    rw [extremePoints_posDefLeOneWeakDualSet μ]
    exact Or.inr ⟨φ, hφ, rfl⟩
  have hL_extrK : posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈
      K.extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset hK_sub ⟨hmem, hL_extr⟩
  exact @milman_converse_extremePoints (WeakDual ℂ (Lp ℂ 1 μ)) _ _ _ _ _ hcs hloc K D
    hK_comp hK_conv hDK rfl _ hL_extrK

private lemma purePosDef_mem_closure_image_of_mem_closure_convexHull (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] {S : Set (G → ℂ)}
    {φ : G → ℂ} (hφ : φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ)
    (hmem : posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈
      closure (convexHull ℝ
        {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ S) (hψ : ψ ∈ ContinuousPosDefLeOne G),
          posDefToWeakDual μ ψ hψ = L})) :
    posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈
      closure {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ S) (hψ : ψ ∈ ContinuousPosDefLeOne G),
        posDefToWeakDual μ ψ hψ = L} := by
  refine purePosDef_mem_closure_of_mem_closure_convexHull μ ?_ hφ hmem
  rintro L ⟨ψ, _, hψ, rfl⟩
  exact (mem_posDefLeOneWeakDualSet_iff μ).mpr ⟨ψ, hψ, rfl⟩

/-- **Milman--Raikov compact-uniform approximation**: if $S \subseteq \mathbb{C}^G$ and
$\varphi \in \mathrm{Ext}(\mathcal{P}_1(G))$ satisfies $\Lambda_\varphi \in
\overline{\mathrm{conv}}(\Lambda(S \cap \mathcal{P}_{\le 1}(G)))$, then $\varphi$ can be
approximated uniformly on every compact subset $K \subseteq G$ by elements of $S$. -/
theorem purePosDef_compactUniform_of_mem_closure_convexHull (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop]
    {S : Set (G → ℂ)}
    {φ : G → ℂ} (hφ : φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ)
    (hmem : posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈
      closure (convexHull ℝ
        {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ S) (hψ : ψ ∈ ContinuousPosDefLeOne G),
          posDefToWeakDual μ ψ hψ = L}))
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ S, ∀ g ∈ K, ‖ψ g - φ g‖ < ε := by
  have hcl := purePosDef_mem_closure_image_of_mem_closure_convexHull μ hφ hmem
  obtain ⟨U, hU_nhds, hU_bd⟩ := exists_weakDual_nhds_compactUniform_lt μ hφ.1 hK hε
  obtain ⟨L, hLU, ψ, hψS, hψ, rfl⟩ := mem_closure_iff_nhds.mp hcl U hU_nhds
  exact ⟨ψ, hψS, hU_bd ψ hψ hLU⟩

/-- **Normalized Milman--Raikov compact-uniform approximation**: under the hypotheses of
`purePosDef_compactUniform_of_mem_closure_convexHull`, one may choose $\psi \in S$ with
$\mathrm{Re}\,\psi(1) > 0$ so that the renormalized element $(\mathrm{Re}\,\psi(1))^{-1} \psi
\in \mathcal{P}_1(G)$ approximates $\varphi$ uniformly on $K$ within $\varepsilon$. -/
theorem purePosDef_compactUniform_normalized_of_mem_closure_convexHull (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {S : Set (G → ℂ)}
    {φ : G → ℂ} (hφ : φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ)
    (hmem : posDefToWeakDual μ φ (mem_continuousPosDefLeOne_of_mem_normalized hφ.1) ∈
      closure (convexHull ℝ
        {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ S) (hψ : ψ ∈ ContinuousPosDefLeOne G),
          posDefToWeakDual μ ψ hψ = L}))
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ S, 0 < (ψ 1).re ∧
      ((ψ 1).re)⁻¹ • ψ ∈ NormalizedContinuousPosDef G ∧
      ∀ g ∈ K, ‖(((ψ 1).re)⁻¹ • ψ) g - φ g‖ < ε := by
  -- Step 1: Approximate `φ` uniformly on `insert 1 K` within `δ = min (1 / 2) (ε / 2)`.
  have hcl := purePosDef_mem_closure_image_of_mem_closure_convexHull μ hφ hmem
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
  obtain ⟨U, hU_nhds, hU_bd⟩ := exists_weakDual_nhds_compactUniform_lt μ hφ.1 (hK.insert 1) hδ
  obtain ⟨L, hLU, ψ, hψS, hψ, rfl⟩ := mem_closure_iff_nhds.mp hcl U hU_nhds
  have hψ_close : ∀ g ∈ insert 1 K, ‖ψ g - φ g‖ < δ := hU_bd ψ hψ hLU
  -- Step 2: Deduce `0 < (ψ 1).re` and renormalize `ψ` into `NormalizedContinuousPosDef G`.
  rcases mem_continuousPosDefLeOne_iff.mp hψ with ⟨hψ_cont, hψ_pd, hψ_le1⟩
  have hφ1 : φ 1 = 1 := (mem_normalizedContinuousPosDef_iff.mp hφ.1).2.2
  have h1_diff : ‖ψ 1 - 1‖ < δ := by
    simpa [hφ1] using hψ_close 1 (Set.mem_insert 1 K)
  have h1_sub : 1 - (ψ 1).re < δ := (re_sub_le_norm_sub (ψ 1) 1).trans_lt h1_diff
  have hψ1_pos : 0 < (ψ 1).re := by linarith [min_le_left (1 / 2) (ε / 2)]
  have hψ1_im : (ψ 1).im = 0 := by
    have hc := congrArg Complex.im (hψ_pd.inv_eq_conj 1)
    simp only [inv_one, Complex.conj_im] at hc
    linarith
  have hψ1_eq : ψ 1 = ((ψ 1).re : ℂ) := Complex.ext rfl (by simp [hψ1_im])
  have hnorm_mem : ((ψ 1).re)⁻¹ • ψ ∈ NormalizedContinuousPosDef G := by
    have hcpd : ((ψ 1).re)⁻¹ • ψ ∈ ContinuousPosDef G :=
      ContinuousPosDef.real_smul (inv_nonneg.mpr hψ1_pos.le)
        (mem_continuousPosDef_iff.mpr ⟨hψ_cont, hψ_pd⟩)
    rcases mem_continuousPosDef_iff.mp hcpd with ⟨hc, hp⟩
    refine mem_normalizedContinuousPosDef_iff.mpr ⟨hc, hp, ?_⟩
    rw [Pi.smul_apply, Complex.real_smul]
    conv_lhs => rhs; rw [hψ1_eq]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hψ1_pos.ne', Complex.ofReal_one]
  -- Step 3: Control the renormalization error on `K` by `1 - (ψ 1).re + ‖ψ g - φ g‖ < 2δ ≤ ε`.
  refine ⟨ψ, hψS, hψ1_pos, hnorm_mem, fun g hgK ↦ ?_⟩
  have hdecomp : (((ψ 1).re)⁻¹ • ψ) g - φ g =
      ((((ψ 1).re)⁻¹ - 1 : ℝ) : ℂ) * ψ g + (ψ g - φ g) := by
    simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hdecomp]
  have hinv_ge : 1 ≤ ((ψ 1).re)⁻¹ := one_le_inv₀ hψ1_pos |>.mpr hψ_le1
  have hterm1 : ‖((((ψ 1).re)⁻¹ - 1 : ℝ) : ℂ) * ψ g‖ ≤ 1 - (ψ 1).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hinv_ge)]
    calc (((ψ 1).re)⁻¹ - 1) * ‖ψ g‖
        ≤ (((ψ 1).re)⁻¹ - 1) * (ψ 1).re :=
          mul_le_mul_of_nonneg_left (hψ_pd.norm_le g) (sub_nonneg.mpr hinv_ge)
      _ = 1 - (ψ 1).re := by field_simp [hψ1_pos.ne']
  have hterm2 : ‖ψ g - φ g‖ < δ := hψ_close g (Set.mem_insert_of_mem 1 hgK)
  have htri := norm_add_le (((((ψ 1).re)⁻¹ - 1 : ℝ) : ℂ) * ψ g) (ψ g - φ g)
  linarith [min_le_right (1 / 2) (ε / 2)]

end MilmanExtremeApproximation

section SeparationAndWitnesses

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Sharpness separation for Raikov's theorem: for any normalized positive-definite function
$\varphi_0 \in \mathcal{P}_1(G)$, there is a weak-$\star$ neighborhood of $\Lambda_{\varphi_0}$
disjoint from $\{\Lambda_\psi \mid \psi \in \mathcal{P}_{\le 1}(G),\ \mathrm{Re}\,\psi(1) \le
1/2\}$ (and in particular separating $\Lambda_{\varphi_0}$ from $0$). -/
theorem exists_weakDual_nhds_sep_re_le_half (μ : Measure G) [μ.IsHaarMeasure]
    {φ₀ : G → ℂ} (hφ₀ : φ₀ ∈ NormalizedContinuousPosDef G) :
    ∃ U ∈ 𝓝 (posDefToWeakDual μ φ₀ (mem_continuousPosDefLeOne_of_mem_normalized hφ₀)),
      (0 : WeakDual ℂ (Lp ℂ 1 μ)) ∉ U ∧
        ∀ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G),
          (ψ 1).re ≤ 1 / 2 → posDefToWeakDual μ ψ hψ ∉ U := by
  obtain ⟨U, hU_nhds, hU_bd⟩ := exists_weakDual_nhds_compactUniform_lt μ hφ₀
    isCompact_singleton (by norm_num : (0 : ℝ) < 1 / 2)
  have hφ1 : φ₀ 1 = 1 := (mem_normalizedContinuousPosDef_iff.mp hφ₀).2.2
  have hsep : ∀ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G),
      (ψ 1).re ≤ 1 / 2 → posDefToWeakDual μ ψ hψ ∉ U := fun ψ hψ hle hmem ↦ by
    have hlt := hU_bd ψ hψ hmem 1 (Set.mem_singleton 1)
    rw [hφ1] at hlt
    have hre : 1 - (ψ 1).re ≤ ‖ψ 1 - 1‖ := re_sub_le_norm_sub (ψ 1) 1
    linarith
  refine ⟨U, hU_nhds, ?_, hsep⟩
  rw [← posDefToWeakDual_zero μ]
  exact hsep 0 (mem_continuousPosDefLeOne_iff.mpr ⟨continuous_const, isGroupPosDef_zero, by simp⟩)
    (by simp)

/-- Private non-trivial separation witness on $\mathbb{Z}/2\mathbb{Z}$ (equipped with any left Haar
measure): the sign character $\chi$ is an extreme point of $\mathcal{P}_1(\mathbb{Z}/2\mathbb{Z})$
whose weak-$\star$ functional $\Lambda_\chi$ does not belong to the weak-$\star$ closed convex
hull of $\{0, \Lambda_1\}$. -/
private theorem zmodTwo_raikov_milman_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : MeasurableSpace G := borel G
    let _ : BorelSpace G := ⟨rfl⟩
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let χ : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
    χ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ ∧
      ∀ (μ : Measure G) [μ.IsHaarMeasure] (hχ : χ ∈ ContinuousPosDefLeOne G),
        posDefToWeakDual μ χ hχ ∉
          closure (convexHull ℝ
            ({(0 : WeakDual ℂ (Lp ℂ 1 μ)),
              posDefToWeakDual μ (fun _ : G ↦ (1 : ℂ))
                (mem_continuousPosDefLeOne_of_mem_normalized
                  const_one_mem_normalizedContinuousPosDef)})) := by
  intro G _ _ _ _ _ χ
  have hχ_extr : χ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ :=
    zmodTwo_pure_and_reducible_witness.1
  refine ⟨hχ_extr, fun μ _ hχ hmem ↦ ?_⟩
  let S : Set (G → ℂ) := {(0 : G → ℂ), fun _ : G ↦ (1 : ℂ)}
  have hS : S ⊆ ContinuousPosDefLeOne G := by
    rintro ψ (rfl | rfl)
    · exact mem_continuousPosDefLeOne_iff.mpr ⟨continuous_const, isGroupPosDef_zero, by simp⟩
    · exact mem_continuousPosDefLeOne_of_mem_normalized const_one_mem_normalizedContinuousPosDef
  have hD_eq : ({(0 : WeakDual ℂ (Lp ℂ 1 μ)),
      posDefToWeakDual μ (fun _ : G ↦ (1 : ℂ))
        (mem_continuousPosDefLeOne_of_mem_normalized const_one_mem_normalizedContinuousPosDef)} :
      Set (WeakDual ℂ (Lp ℂ 1 μ))) ⊆
      {L | ∃ (ψ : G → ℂ) (_ : ψ ∈ S) (hψ : ψ ∈ ContinuousPosDefLeOne G),
        posDefToWeakDual μ ψ hψ = L} := by
    rintro L (rfl | rfl)
    · exact ⟨0, Or.inl rfl, hS (Or.inl rfl), posDefToWeakDual_zero μ⟩
    · exact ⟨fun _ ↦ 1, Or.inr rfl, hS (Or.inr rfl), rfl⟩
  have hmem' := closure_mono (convexHull_mono hD_eq) hmem
  have : μ.InnerRegularCompactLTTop :=
    ⟨fun s _ r hr ↦ ⟨s, Subset.rfl, (Set.toFinite s).isCompact, hr⟩⟩
  obtain ⟨ψ, hψS, hψ_close⟩ := purePosDef_compactUniform_of_mem_closure_convexHull μ hχ_extr
    hmem' isCompact_univ (by norm_num : (0 : ℝ) < 1 / 2)
  rcases hψS with rfl | rfl
  · have h1 := hψ_close 1 (Set.mem_univ _)
    simp only [Pi.zero_apply, zero_sub, norm_neg, χ, toAdd_one, ↓reduceIte, norm_one] at h1
    norm_num at h1
  · have h2 := hψ_close (Multiplicative.ofAdd (1 : ZMod 2)) (Set.mem_univ _)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [χ, toAdd_ofAdd, h10, ↓reduceIte, sub_neg_eq_add] at h2
    have hnorm : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [hnorm] at h2
    norm_num at h2

end SeparationAndWitnesses

end PaperLib.RepresentationTheory.FellUnitaryDualTop
