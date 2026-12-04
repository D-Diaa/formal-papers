/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Normed.Module.TensorProduct.Series
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Pointwise Multiplication Closure of the Fourier Algebra

This module proves Eymard's submultiplicative pointwise multiplication theorem for
`PaperLib.TopologicalGroup.FourierAlgebra G μ` on any locally compact Hausdorff group `G` with
regular left Haar measure `μ`, strictly under standard Lean axioms.

## Main results

- `PaperLib.TopologicalGroup.continuous_integral_of_compact_support`: continuity of parameter
  integrals `x ↦ ∫ y, f x y ∂ν` when `f : X → Y → E` is continuous and uniformly supported in a
  compact set `K₂ ⊆ Y`.
- `PaperLib.TopologicalGroup.integral_integral_swap_of_compact_support`: Fubini theorem for
  continuous compactly supported functions on arbitrary Hausdorff Borel spaces with measures finite
  on compact sets (via Stone–Weierstrass on compact products, without second countability or
  `SigmaFinite`).
- `PaperLib.TopologicalGroup.FourierAlgebra.exists_hasSum_coeff_of_norm_lt`: series expansion of
  elements of `FourierAlgebra G μ` into left-regular coefficients with cost arbitrarily close to
  `‖u‖`.
- `PaperLib.TopologicalGroup.FourierAlgebra.exists_cc_norm_sub_lt`: density of compactly supported
  continuous functions in `Lp ℂ 2 μ`.
- `PaperLib.TopologicalGroup.FourierAlgebra.exists_mul_norm_le`: for `u, v : FourierAlgebra G μ`,
  there exists `w : FourierAlgebra G μ` with `∀ g, w g = u g * v g` and `‖w‖ ≤ ‖u‖ * ‖v‖`.

## References

- P. Eymard, *L'algèbre de Fourier d'un groupe localement compact*, Bull. Soc. Math. France **92**
  (1964), 181–236, §3, Proposition 3.4, doi:10.24033/bsmf.1607.
- E. Kaniuth and A. T.-M. Lau, *Fourier and Fourier-Stieltjes Algebras on Locally Compact Groups*,
  Mathematical Surveys and Monographs, vol. 231, Amer. Math. Soc., 2018, Theorem 2.3.2,
  doi:10.1090/surv/231.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise ZeroAtInfty

namespace PaperLib

namespace TopologicalGroup

/-! ### Compactly supported parameter integrals and Stone–Weierstrass Fubini -/

section CompactFubini

/-- Continuity of `x ↦ ∫ y, f x y ∂ν` when `f : X → Y → E` is jointly continuous and vanishes
outside a fixed compact set `K₂ ⊆ Y` (with no second-countability or `SigmaFinite` assumptions). -/
theorem continuous_integral_of_compact_support
    {X Y E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    {K₂ : Set Y} (hK₂ : IsCompact K₂)
    {f : X → Y → E} (hf : Continuous (Function.uncurry f))
    (hsupp : ∀ x y, y ∉ K₂ → f x y = 0) :
    Continuous (fun x ↦ ∫ y, f x y ∂ν) := by
  have hint : ∀ x : X, Integrable (fun y ↦ f x y) ν := fun x ↦
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₂ fun y hy ↦ by
        by_contra h; exact hy (hsupp x y h))
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let mν : ℝ := (ν K₂).toReal
  let δ : ℝ := ε / (mν + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcover : ∀ y : K₂, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y,
      ∀ x ∈ U, ∀ y' : K₂, y' ∈ V → ‖f x y'.1 - f x₀ y'.1‖ < δ := fun y ↦ by
    have hcontK : Continuous (fun p : X × K₂ ↦ f p.1 p.2.1) :=
      hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have h1 : ∀ᶠ p : X × K₂ in 𝓝 (x₀, y), dist (f p.1 p.2.1) (f x₀ y.1) < δ / 2 :=
      (hcontK.continuousAt (x := (x₀, y))).tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
    obtain ⟨U, hU, V, hV, hUV⟩ := h1
    refine ⟨{x | U x}, hU, {y' | V y'}, hV, fun x hx y' hy' ↦ ?_⟩
    have hxy' : ‖f x y'.1 - f x₀ y.1‖ < δ / 2 := by simpa [dist_eq_norm] using hUV hx hy'
    have hx0y' : ‖f x₀ y'.1 - f x₀ y.1‖ < δ / 2 := by
      simpa [dist_eq_norm] using hUV (mem_of_mem_nhds hU) hy'
    calc ‖f x y'.1 - f x₀ y'.1‖
        = ‖(f x y'.1 - f x₀ y.1) - (f x₀ y'.1 - f x₀ y.1)‖ := by abel_nf
      _ ≤ ‖f x y'.1 - f x₀ y.1‖ + ‖f x₀ y'.1 - f x₀ y.1‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hxy' hx0y'
      _ = δ := add_halves δ
  choose U hU V hV hUV using hcover
  have _ : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover V (fun y _ ↦ hV y)
  have hU_mem : (⋂ y ∈ s, U y) ∈ 𝓝 x₀ := (Filter.biInter_finset_mem s).mpr fun y _ ↦ hU y
  refine Filter.mem_of_superset hU_mem fun x hx ↦ ?_
  change dist (∫ y, f x y ∂ν) (∫ y, f x₀ y ∂ν) < ε
  rw [dist_eq_norm, ← integral_sub (hint x) (hint x₀),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₂) fun y hy ↦ by
      simp [hsupp x y hy, hsupp x₀ y hy]]
  have hpt : ∀ y ∈ K₂, ‖f x y - f x₀ y‖ ≤ δ := fun y hy ↦ by
    have hyu : (⟨y, hy⟩ : K₂) ∈ ⋃ y₀ ∈ s, V y₀ := hs.2 (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hyu
    obtain ⟨y₀, hy₀s, hyV⟩ := hyu
    exact (hUV y₀ x (Set.mem_iInter₂.mp hx y₀ hy₀s) ⟨y, hy⟩ hyV).le
  have hfin : ν K₂ < ⊤ := hK₂.measure_lt_top
  calc ‖∫ y in K₂, (f x y - f x₀ y) ∂ν‖
      ≤ ∫ y in K₂, ‖f x y - f x₀ y‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in K₂, δ ∂ν := setIntegral_mono_on ((hint x).sub (hint x₀)).norm.integrableOn
          (integrableOn_const hfin.ne) hK₂.isClosed.measurableSet hpt
    _ = mν * δ := by simp [mν, Measure.real]
    _ < (mν + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma integral_integral_swap_compact_real
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (f : C(X × Y, ℝ)) :
    ∫ x, (∫ y, f (x, y) ∂ν) ∂μ = ∫ y, (∫ x, f (x, y) ∂μ) ∂ν := by
  let S : Set C(X × Y, ℝ) :=
    Set.range (fun a : C(X, ℝ) ↦ a.comp ContinuousMap.fst) ∪
    Set.range (fun b : C(Y, ℝ) ↦ b.comp ContinuousMap.snd)
  let A : Subalgebra ℝ C(X × Y, ℝ) := Algebra.adjoin ℝ S
  have hsep : A.SeparatesPoints := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ ≠ x₂
    · obtain ⟨a, ha1, ha2, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := x₁)) (isClosed_singleton (x := x₂))
        (Set.disjoint_singleton.mpr hx)
      refine ⟨_, ⟨a.comp ContinuousMap.fst, Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩), rfl⟩, ?_⟩
      change a x₁ ≠ a x₂
      rw [ha1 (Set.mem_singleton x₁), ha2 (Set.mem_singleton x₂)]
      exact zero_ne_one
    · push Not at hx
      have hy : y₁ ≠ y₂ := fun h ↦ hne (Prod.ext hx h)
      obtain ⟨b, hb1, hb2, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := y₁)) (isClosed_singleton (x := y₂))
        (Set.disjoint_singleton.mpr hy)
      refine ⟨_, ⟨b.comp ContinuousMap.snd, Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩), rfl⟩, ?_⟩
      change b y₁ ≠ b y₂
      rw [hb1 (Set.mem_singleton y₁), hb2 (Set.mem_singleton y₂)]
      exact zero_ne_one
  let P : Set C(X × Y, ℝ) :=
    {g | ∃ (n : ℕ) (a : Fin n → C(X, ℝ)) (b : Fin n → C(Y, ℝ)),
      ∀ p : X × Y, g p = ∑ i : Fin n, a i p.1 * b i p.2}
  have hP_sub : ∀ g ∈ A, g ∈ P := by
    intro g hg
    refine Algebra.adjoin_induction (p := fun g _ ↦ g ∈ P) ?_ ?_ ?_ ?_ hg
    · rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨1, fun _ ↦ a, fun _ ↦ 1, fun p ↦ by simp⟩
      · exact ⟨1, fun _ ↦ 1, fun _ ↦ b, fun p ↦ by simp⟩
    · intro r
      exact ⟨1, fun _ ↦ ContinuousMap.const X r, fun _ ↦ 1, fun p ↦ by simp⟩
    · rintro g₁ g₂ _ _ ⟨n₁, a₁, b₁, h₁⟩ ⟨n₂, a₂, b₂, h₂⟩
      refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun p ↦ ?_⟩
      change g₁ p + g₂ p = _
      rw [h₁ p, h₂ p, Fin.sum_univ_add]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [Fin.append]
    · rintro g₁ g₂ _ _ ⟨n₁, a₁, b₁, h₁⟩ ⟨n₂, a₂, b₂, h₂⟩
      let e : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
      refine ⟨n₁ * n₂,
        fun k ↦ a₁ (e.symm k).1 * a₂ (e.symm k).2,
        fun k ↦ b₁ (e.symm k).1 * b₂ (e.symm k).2, fun p ↦ ?_⟩
      change g₁ p * g₂ p = _
      rw [h₁ p, h₂ p, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
        ← e.sum_comp (fun k ↦ (a₁ (e.symm k).1 * a₂ (e.symm k).2) p.1 *
          (b₁ (e.symm k).1 * b₂ (e.symm k).2) p.2)]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      simp only [Equiv.symm_apply_apply, ContinuousMap.mul_apply]; ring
  have hswap_A : ∀ g ∈ A, ∫ x, (∫ y, g (x, y) ∂ν) ∂μ = ∫ y, (∫ x, g (x, y) ∂μ) ∂ν := by
    intro g hg
    obtain ⟨n, a, b, hgab⟩ := hP_sub g hg
    simp_rw [hgab]
    have hL : ∀ x : X, ∫ y, ∑ i : Fin n, a i x * b i y ∂ν =
        ∑ i : Fin n, a i x * ∫ y, b i y ∂ν := fun x ↦ by
      rw [integral_finsetSum _ fun i _ ↦
        ((b i).continuous.const_mul (a i x)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    have hR : ∀ y : Y, ∫ x, ∑ i : Fin n, a i x * b i y ∂μ =
        ∑ i : Fin n, (∫ x, a i x ∂μ) * b i y := fun y ↦ by
      rw [integral_finsetSum _ fun i _ ↦
        ((a i).continuous.mul_const (b i y)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
    simp_rw [hL, hR]
    rw [integral_finsetSum _ fun i _ ↦
        ((a i).continuous.mul_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _),
      integral_finsetSum _ fun i _ ↦
        ((b i).continuous.const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
  have hcont_innerY : ∀ h : C(X × Y, ℝ), Continuous (fun x : X ↦ ∫ y, h (x, y) ∂ν) := fun h ↦
    continuous_integral_of_compact_support ν isCompact_univ h.continuous
      (fun _ _ hy ↦ (hy (Set.mem_univ _)).elim)
  have hcont_innerX : ∀ h : C(X × Y, ℝ), Continuous (fun y : Y ↦ ∫ x, h (x, y) ∂μ) := fun h ↦
    continuous_integral_of_compact_support μ isCompact_univ
      (h.continuous.comp continuous_swap) (fun _ _ hx ↦ (hx (Set.mem_univ _)).elim)
  have hdiff : ∀ ε : ℝ, 0 < ε →
      |∫ x, (∫ y, f (x, y) ∂ν) ∂μ - ∫ y, (∫ x, f (x, y) ∂μ) ∂ν| < ε := by
    intro ε hε
    let mμ : ℝ := (μ Set.univ).toReal
    let mν : ℝ := (ν Set.univ).toReal
    have hmμ : 0 ≤ mμ := ENNReal.toReal_nonneg
    have hmν : 0 ≤ mν := ENNReal.toReal_nonneg
    let δ : ℝ := ε / (2 * (mμ + 1) * (mν + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨g, hfg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep f δ hδ
    have hgA : (g : C(X × Y, ℝ)) ∈ A := g.2
    have hfg_pt : ∀ x y, |f (x, y) - (g : C(X × Y, ℝ)) (x, y)| < δ := fun x y ↦ by
      have h1 : ‖(g : C(X × Y, ℝ)) (x, y) - f (x, y)‖ ≤ ‖(g : C(X × Y, ℝ)) - f‖ :=
        ContinuousMap.norm_coe_le_norm ((g : C(X × Y, ℝ)) - f) (x, y)
      have h2 : |f (x, y) - (g : C(X × Y, ℝ)) (x, y)| = ‖(g : C(X × Y, ℝ)) (x, y) - f (x, y)‖ := by
        rw [Real.norm_eq_abs, abs_sub_comm]
      linarith
    have h1 : |∫ x, (∫ y, f (x, y) ∂ν) ∂μ - ∫ x, (∫ y, (g : C(X × Y, ℝ)) (x, y) ∂ν) ∂μ| ≤
        mμ * (mν * δ) := by
      rw [← integral_sub
        ((hcont_innerY f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hcont_innerY g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hinner : ∀ x : X,
          ‖(∫ y, f (x, y) ∂ν) - (∫ y, (g : C(X × Y, ℝ)) (x, y) ∂ν)‖ ≤ mν * δ := fun x ↦ by
        have hf_int : Integrable (fun y ↦ f (x, y)) ν :=
          (f.continuous.comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hg_int : Integrable (fun y ↦ (g : C(X × Y, ℝ)) (x, y)) ν :=
          ((g : C(X × Y, ℝ)).continuous.comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hf_int hg_int]
        calc ‖∫ y, (f (x, y) - (g : C(X × Y, ℝ)) (x, y)) ∂ν‖
            ≤ ∫ y, ‖f (x, y) - (g : C(X × Y, ℝ)) (x, y)‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Y, δ ∂ν := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const δ) (Eventually.of_forall fun y ↦ (hfg_pt x y).le)
          _ = mν * δ := by simp [mν, Measure.real]
      calc ∫ x, ‖(∫ y, f (x, y) ∂ν) - (∫ y, (g : C(X × Y, ℝ)) (x, y) ∂ν)‖ ∂μ
          ≤ ∫ _ : X, (mν * δ) ∂μ := integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
              (Eventually.of_forall hinner)
        _ = mμ * (mν * δ) := by simp [mμ, Measure.real]
    have h2 : |∫ y, (∫ x, (g : C(X × Y, ℝ)) (x, y) ∂μ) ∂ν - ∫ y, (∫ x, f (x, y) ∂μ) ∂ν| ≤
        mν * (mμ * δ) := by
      rw [← integral_sub
        ((hcont_innerX g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hcont_innerX f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hinner : ∀ y : Y,
          ‖(∫ x, (g : C(X × Y, ℝ)) (x, y) ∂μ) - (∫ x, f (x, y) ∂μ)‖ ≤ mμ * δ := fun y ↦ by
        have hg_int : Integrable (fun x ↦ (g : C(X × Y, ℝ)) (x, y)) μ :=
          ((g : C(X × Y, ℝ)).continuous.comp
            (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hf_int : Integrable (fun x ↦ f (x, y)) μ :=
          (f.continuous.comp
            (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hg_int hf_int]
        calc ‖∫ x, ((g : C(X × Y, ℝ)) (x, y) - f (x, y)) ∂μ‖
            ≤ ∫ x, ‖(g : C(X × Y, ℝ)) (x, y) - f (x, y)‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, δ ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const δ) (Eventually.of_forall fun x ↦ by
                  dsimp only; rw [Real.norm_eq_abs, abs_sub_comm]; exact (hfg_pt x y).le)
          _ = mμ * δ := by simp [mμ, Measure.real]
      calc ∫ y, ‖(∫ x, (g : C(X × Y, ℝ)) (x, y) ∂μ) - (∫ x, f (x, y) ∂μ)‖ ∂ν
          ≤ ∫ _ : Y, (mμ * δ) ∂ν := integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
              (Eventually.of_forall hinner)
        _ = mν * (mμ * δ) := by simp [mν, Measure.real]
    have htri : |∫ x, (∫ y, f (x, y) ∂ν) ∂μ - ∫ y, (∫ x, f (x, y) ∂μ) ∂ν| ≤
        |∫ x, (∫ y, f (x, y) ∂ν) ∂μ - ∫ x, (∫ y, (g : C(X × Y, ℝ)) (x, y) ∂ν) ∂μ| +
        |∫ y, (∫ x, (g : C(X × Y, ℝ)) (x, y) ∂μ) ∂ν - ∫ y, (∫ x, f (x, y) ∂μ) ∂ν| := by
      calc |∫ x, (∫ y, f (x, y) ∂ν) ∂μ - ∫ y, (∫ x, f (x, y) ∂μ) ∂ν|
          = |(∫ x, (∫ y, f (x, y) ∂ν) ∂μ - ∫ x, (∫ y, (g : C(X × Y, ℝ)) (x, y) ∂ν) ∂μ) +
              (∫ y, (∫ x, (g : C(X × Y, ℝ)) (x, y) ∂μ) ∂ν - ∫ y, (∫ x, f (x, y) ∂μ) ∂ν)| := by
                rw [hswap_A g hgA]; ring_nf
        _ ≤ _ := abs_add_le _ _
    have hbound : mμ * (mν * δ) + mν * (mμ * δ) < ε := by
      have hle : 2 * mμ * mν < 2 * (mμ + 1) * (mν + 1) := by nlinarith
      calc mμ * (mν * δ) + mν * (mμ * δ)
          = (2 * mμ * mν) * δ := by ring
        _ < (2 * (mμ + 1) * (mν + 1)) * δ := mul_lt_mul_of_pos_right hle hδ
        _ = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  by_contra hne
  have hpos : 0 < |∫ x, (∫ y, f (x, y) ∂ν) ∂μ - ∫ y, (∫ x, f (x, y) ∂μ) ∂ν| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  exact (hdiff _ hpos).false

/-- **Compactly supported continuous Fubini theorem (`ℝ`-valued)**: on arbitrary Hausdorff Borel
spaces with measures finite on compact sets (no second countability or `SigmaFinite` needed),
iterated integrals of any continuous function vanishing outside a product of compact sets agree. -/
theorem integral_integral_swap_of_compact_support_real
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    {K₁ : Set X} (hK₁ : IsCompact K₁) {K₂ : Set Y} (hK₂ : IsCompact K₂)
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f))
    (hsupp : ∀ x y, x ∉ K₁ ∨ y ∉ K₂ → f x y = 0) :
    ∫ x, (∫ y, f x y ∂ν) ∂μ = ∫ y, (∫ x, f x y ∂μ) ∂ν := by
  have _ : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
  have _ : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  let μ₁ : Measure K₁ := μ.comap Subtype.val
  let ν₂ : Measure K₂ := ν.comap Subtype.val
  have _ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hK₁.isClosed.measurableSet.subtype_image hs) _ MeasurableSet.univ]
    simpa [Subtype.range_coe] using hK₁.measure_lt_top (μ := μ)
  have _ : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hK₂.isClosed.measurableSet.subtype_image hs) _ MeasurableSet.univ]
    simpa [Subtype.range_coe] using hK₂.measure_lt_top (μ := ν)
  let fK : C(K₁ × K₂, ℝ) :=
    ⟨fun p ↦ f p.1.1 p.2.1,
      hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hL : ∫ x, (∫ y, f x y ∂ν) ∂μ = ∫ x : K₁, (∫ y : K₂, fK (x, y) ∂ν₂) ∂μ₁ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₁) fun x hx ↦ by
          simp [show (fun y ↦ f x y) = 0 from funext fun y ↦ hsupp x y (Or.inl hx)],
      ← integral_subtype_comap hK₁.isClosed.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₂) fun y hy ↦
          hsupp x.1 y (Or.inr hy),
      ← integral_subtype_comap hK₂.isClosed.measurableSet]
    rfl
  have hR : ∫ y, (∫ x, f x y ∂μ) ∂ν = ∫ y : K₂, (∫ x : K₁, fK (x, y) ∂μ₁) ∂ν₂ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₂) fun y hy ↦ by
          simp [show (fun x ↦ f x y) = 0 from funext fun x ↦ hsupp x y (Or.inr hy)],
      ← integral_subtype_comap hK₂.isClosed.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₁) fun x hx ↦
          hsupp x y.1 (Or.inl hx),
      ← integral_subtype_comap hK₁.isClosed.measurableSet]
    rfl
  rw [hL, hR]
  exact integral_integral_swap_compact_real μ₁ ν₂ fK

/-- **Compactly supported continuous Fubini theorem (`ℂ`-valued)**: on arbitrary Hausdorff Borel
spaces with measures finite on compact sets (no second countability or `SigmaFinite` needed),
iterated integrals of any continuous function vanishing outside a product of compact sets agree. -/
theorem integral_integral_swap_of_compact_support
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    {K₁ : Set X} (hK₁ : IsCompact K₁) {K₂ : Set Y} (hK₂ : IsCompact K₂)
    {f : X → Y → ℂ} (hf : Continuous (Function.uncurry f))
    (hsupp : ∀ x y, x ∉ K₁ ∨ y ∉ K₂ → f x y = 0) :
    ∫ x, (∫ y, f x y ∂ν) ∂μ = ∫ y, (∫ x, f x y ∂μ) ∂ν := by
  have hintY : ∀ x, Integrable (fun y ↦ f x y) ν := fun x ↦
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₂ fun y hy ↦ by
        by_contra h; exact hy (hsupp x y (Or.inr h)))
  have hintX : ∀ y, Integrable (fun x ↦ f x y) μ := fun y ↦
    (hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₁ fun x hx ↦ by
        by_contra h; exact hx (hsupp x y (Or.inl h)))
  have hcont_Y : Continuous (fun x ↦ ∫ y, f x y ∂ν) :=
    continuous_integral_of_compact_support ν hK₂ hf (fun x y hy ↦ hsupp x y (Or.inr hy))
  have hcont_X : Continuous (fun y ↦ ∫ x, f x y ∂μ) :=
    continuous_integral_of_compact_support μ hK₁ (hf.comp continuous_swap)
      (fun y x hx ↦ hsupp x y (Or.inl hx))
  have hint_outerX : Integrable (fun x ↦ ∫ y, f x y ∂ν) μ :=
    hcont_Y.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₁ fun x hx ↦ by
        by_contra h
        exact hx (by simp [show (fun y ↦ f x y) = 0 from funext fun y ↦ hsupp x y (Or.inl h)]))
  have hint_outerY : Integrable (fun y ↦ ∫ x, f x y ∂μ) ν :=
    hcont_X.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₂ fun y hy ↦ by
        by_contra h
        exact hy (by simp [show (fun x ↦ f x y) = 0 from funext fun x ↦ hsupp x y (Or.inr h)]))
  apply Complex.ext
  · change Complex.reCLM (∫ x, (∫ y, f x y ∂ν) ∂μ) = Complex.reCLM (∫ y, (∫ x, f x y ∂μ) ∂ν)
    rw [← Complex.reCLM.integral_comp_comm hint_outerX,
      ← Complex.reCLM.integral_comp_comm hint_outerY]
    simp_rw [← Complex.reCLM.integral_comp_comm (hintY _),
      ← Complex.reCLM.integral_comp_comm (hintX _)]
    exact integral_integral_swap_of_compact_support_real μ ν hK₁ hK₂
      (Complex.continuous_re.comp hf) (fun x y h ↦ by simp [hsupp x y h])
  · change Complex.imCLM (∫ x, (∫ y, f x y ∂ν) ∂μ) = Complex.imCLM (∫ y, (∫ x, f x y ∂μ) ∂ν)
    rw [← Complex.imCLM.integral_comp_comm hint_outerX,
      ← Complex.imCLM.integral_comp_comm hint_outerY]
    simp_rw [← Complex.imCLM.integral_comp_comm (hintY _),
      ← Complex.imCLM.integral_comp_comm (hintX _)]
    exact integral_integral_swap_of_compact_support_real μ ν hK₁ hK₂
      (Complex.continuous_im.comp hf) (fun x y h ↦ by simp [hsupp x y h])

end CompactFubini

/-! ### Series representation and `C_c` density for `FourierAlgebra` -/

namespace FourierAlgebra

section SeriesAndDensity

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- Every `u : FourierAlgebra G μ` and every bound `c > ‖u‖` admit sequences `ξ, η : ℕ → Lp ℂ 2 μ`
such that `∑' n, coeff μ (ξ n) (η n) = u` in `FourierAlgebra G μ` with
`∑' n, ‖ξ n‖ * ‖η n‖ < c`. -/
theorem exists_hasSum_coeff_of_norm_lt (u : FourierAlgebra G μ) {c : ℝ} (hu : ‖u‖ < c) :
    ∃ (ξ η : ℕ → Lp ℂ 2 μ),
      HasSum (fun n ↦ coeff μ (ξ n) (η n)) u ∧
      Summable (fun n ↦ ‖ξ n‖ * ‖η n‖) ∧
      ∑' n, ‖ξ n‖ * ‖η n‖ < c := by
  have hq : ‖quotientIsometryEquiv u‖ < c := by rwa [quotientIsometryEquiv.norm_map]
  obtain ⟨z, hz_mk, hz_lt⟩ : ∃ z : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)), mkQuotient z = u ∧ ‖z‖ < c := by
    obtain ⟨z, hz_eq, hz_lt⟩ :=
      Submodule.Quotient.norm_mk_lt (quotientIsometryEquiv u) (sub_pos.mpr hq)
    refine ⟨z, ?_, by linarith⟩
    apply quotientIsometryEquiv.injective
    rw [quotientIsometryEquiv_mkQuotient, hz_eq]
  obtain ⟨ξ, η', hsum, hsumm, hlt⟩ :=
    TauCeti.CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt z hz_lt
  let d := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)
  refine ⟨ξ, fun n ↦ d.symm (η' n), ?_, ?_, ?_⟩
  · have hmap := hsum.map mkQuotient mkQuotient.continuous
    rw [hz_mk] at hmap
    refine hmap.congr_fun fun n ↦ ?_
    apply FourierAlgebra.ext
    ext g
    let t : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) :=
      (⟨ξ n ⊗ₜ η' n⟩ : TauCeti.ProjectiveTensor ℂ _ _)
    change coeff μ (ξ n) (d.symm (η' n)) g = (mkQuotient t).toC0 g
    rw [coeff_apply, toC0_mkQuotient]
    have htmul : t = TauCeti.CompletedProjectiveTensor.tmulL (ξ n) (d (d.symm (η' n))) := by
      dsimp only [t]
      rw [d.apply_symm_apply, TauCeti.CompletedProjectiveTensor.tmulL_apply]
    rw [htmul, fourierCoeffMap_tmul]
  · simpa [d] using hsumm
  · simpa [d] using hlt

/-- Canonical embedding of a compactly supported continuous function into `Lp ℂ 2 μ`. -/
noncomputable def ccToLp (μ : Measure G) [μ.IsHaarMeasure]
    (f : CompactlySupportedContinuousMap G ℂ) : Lp ℂ 2 μ :=
  (f.continuous.memLp_of_hasCompactSupport (μ := μ) f.hasCompactSupport).toLp f

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- A.e. evaluation of `ccToLp μ f`. -/
theorem ccToLp_coeFn (μ : Measure G) [μ.IsHaarMeasure]
    (f : CompactlySupportedContinuousMap G ℂ) :
    (ccToLp μ f : G → ℂ) =ᵐ[μ] f :=
  (f.continuous.memLp_of_hasCompactSupport (μ := μ) f.hasCompactSupport).coeFn_toLp

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- Subtraction compatibility of `ccToLp`. -/
theorem ccToLp_sub (μ : Measure G) [μ.IsHaarMeasure]
    (a b : CompactlySupportedContinuousMap G ℂ) :
    ccToLp μ a - ccToLp μ b = ccToLp μ (a - b) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (ccToLp μ a) (ccToLp μ b), ccToLp_coeFn μ a,
    ccToLp_coeFn μ b, ccToLp_coeFn μ (a - b)] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]; rfl

/-- Every `ξ : Lp ℂ 2 μ` can be approximated arbitrarily closely in `L²` norm by a compactly
supported continuous function `f : CompactlySupportedContinuousMap G ℂ`. -/
theorem exists_cc_norm_sub_lt (ξ : Lp ℂ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : CompactlySupportedContinuousMap G ℂ, ‖ξ - ccToLp μ f‖ < ε := by
  have hmem : MemLp (ξ : G → ℂ) 2 μ := Lp.memLp ξ
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨g, hsupp, hle, hcont, _⟩ :=
    hmem.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε2
  let f : CompactlySupportedContinuousMap G ℂ := ⟨⟨g, hcont⟩, hsupp⟩
  refine ⟨f, ?_⟩
  have hsub : eLpNorm ((ξ : G → ℂ) - g) 2 μ =
      eLpNorm ((ξ - ccToLp μ f : Lp ℂ 2 μ) : G → ℂ) 2 μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ξ (ccToLp μ f), ccToLp_coeFn μ f] with x hx1 hx2
    rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]; rfl
  rw [Lp.norm_def, ← hsub]
  have hlt : (eLpNorm ((ξ : G → ℂ) - g) 2 μ).toReal ≤ ε / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at h1
  linarith

end SeriesAndDensity

/-! ### Pointwise product via Fell absorption on `C_c(G)` -/

section PointwiseMul

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- Pointwise evaluation `u ↦ u g` as a contractive continuous linear functional on
`FourierAlgebra G μ`. -/
noncomputable def evalCLM (g : G) : FourierAlgebra G μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by rw [one_mul]; exact norm_apply_le u g

/-- Pointwise evaluation formula for `evalCLM`. -/
theorem evalCLM_apply (g : G) (u : FourierAlgebra G μ) : evalCLM μ g u = u g := by rfl

/-- Integral formula for `coeff μ (ccToLp μ f) (ccToLp μ h) g`. -/
theorem cc_leftRegularCoeff_eq_integral (f h : CompactlySupportedContinuousMap G ℂ) (g : G) :
    coeff μ (ccToLp μ f) (ccToLp μ h) g =
      ∫ x, starRingEnd ℂ (h x) * f (g⁻¹ * x) ∂μ := by
  rw [coeff_apply, L2.inner_def]
  have hshift :=
    (MeasureTheory.measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (ccToLp_coeFn μ f)
  refine integral_congr_ae ?_
  filter_upwards [ccToLp_coeFn μ h,
    MeasureTheory.Measure.coeFn_leftRegular μ (𝕜 := ℂ) (E := ℂ) (p := 2) g (ccToLp μ f),
    hshift] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3
  rw [hx1, hx2.trans hx3, RCLike.inner_apply, mul_comm]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.Regular] in
/-- Squared `L²` norm formula for `ccToLp μ f`. -/
theorem cc_lp_norm_sq_eq_integral (f : CompactlySupportedContinuousMap G ℂ) :
    ‖ccToLp μ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hinner : ⟪ccToLp μ f, ccToLp μ f⟫_ℂ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ccToLp_coeFn μ f] with x hx
    rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [inner_self_eq_norm_sq_to_K, h2] at hinner
  exact Complex.ofReal_injective (by simpa [RCLike.ofReal_eq_complex_ofReal] using hinner)

omit [LocallyCompactSpace G] [μ.Regular] in
private lemma continuous_toLp_cc_mul_right_shift [T2Space G]
    (f₁ f₂ : CompactlySupportedContinuousMap G ℂ) :
    Continuous (fun z : G ↦
      ccToLp μ ⟨⟨fun x ↦ f₁ x * f₂ (x * z),
        f₁.continuous.mul (f₂.continuous.comp (continuous_id.mul continuous_const))⟩,
        f₁.hasCompactSupport.mul_right⟩) := by
  let K : Set G := tsupport (f₁ : G → ℂ)
  have hK : IsCompact K := f₁.hasCompactSupport
  have hK_fin : μ K < ⊤ := hK.measure_lt_top
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let mK : ℝ := (μ K).toReal
  have hmK : 0 ≤ mK := ENNReal.toReal_nonneg
  let M₁ : ℝ := ‖f₁.toBoundedContinuousFunction‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  let δ : ℝ := ε / (M₁ * (Real.sqrt mK + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcover : ∀ x : K, ∃ U ∈ 𝓝 z₀, ∃ V ∈ 𝓝 x,
      ∀ z ∈ U, ∀ x' : K, x' ∈ V → ‖f₂ (x'.1 * z) - f₂ (x'.1 * z₀)‖ < δ := fun x ↦ by
    have hcont : Continuous (fun p : G × K ↦ f₂ (p.2.1 * p.1)) :=
      f₂.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
    have h1 : ∀ᶠ p : G × K in 𝓝 (z₀, x), dist (f₂ (p.2.1 * p.1)) (f₂ (x.1 * z₀)) < δ / 2 :=
      (hcont.continuousAt (x := (z₀, x))).tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
    obtain ⟨U, hU, V, hV, hUV⟩ := h1
    refine ⟨{z | U z}, hU, {x' | V x'}, hV, fun z hz x' hx' ↦ ?_⟩
    have hxz : ‖f₂ (x'.1 * z) - f₂ (x.1 * z₀)‖ < δ / 2 := by
      simpa [dist_eq_norm] using hUV hz hx'
    have hxz0 : ‖f₂ (x'.1 * z₀) - f₂ (x.1 * z₀)‖ < δ / 2 := by
      simpa [dist_eq_norm] using hUV (mem_of_mem_nhds hU) hx'
    calc ‖f₂ (x'.1 * z) - f₂ (x'.1 * z₀)‖
        = ‖(f₂ (x'.1 * z) - f₂ (x.1 * z₀)) - (f₂ (x'.1 * z₀) - f₂ (x.1 * z₀))‖ := by ring_nf
      _ ≤ ‖f₂ (x'.1 * z) - f₂ (x.1 * z₀)‖ + ‖f₂ (x'.1 * z₀) - f₂ (x.1 * z₀)‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hxz hxz0
      _ = δ := add_halves δ
  choose U hU V hV hUV using hcover
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ ↦ hV x)
  have hU_mem : (⋂ x ∈ s, U x) ∈ 𝓝 z₀ := (Filter.biInter_finset_mem s).mpr fun x _ ↦ hU x
  refine Filter.mem_of_superset hU_mem fun z hz ↦ ?_
  let F : G → CompactlySupportedContinuousMap G ℂ := fun w ↦
    ⟨⟨fun x ↦ f₁ x * f₂ (x * w),
      f₁.continuous.mul (f₂.continuous.comp (continuous_id.mul continuous_const))⟩,
      f₁.hasCompactSupport.mul_right⟩
  change dist (ccToLp μ (F z)) (ccToLp μ (F z₀)) < ε
  rw [dist_eq_norm, ccToLp_sub]
  have hsq := cc_lp_norm_sq_eq_integral μ (F z - F z₀)
  have hbound : ∫ x, ‖(F z - F z₀) x‖ ^ 2 ∂μ ≤ mK * (M₁ * δ) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
      have hf10 : f₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [F, hf10]]
    have hpt : ∀ x ∈ K, ‖(F z - F z₀) x‖ ^ 2 ≤ (M₁ * δ) ^ 2 := fun x hx ↦ by
      have hxu : (⟨x, hx⟩ : K) ∈ ⋃ x₀ ∈ s, V x₀ := hs.2 (Set.mem_univ _)
      rw [Set.mem_iUnion₂] at hxu
      obtain ⟨x₀, hx₀s, hxV⟩ := hxu
      have h2 := (hUV x₀ z (Set.mem_iInter₂.mp hz x₀ hx₀s) ⟨x, hx⟩ hxV).le
      have h1 : ‖f₁ x‖ ≤ M₁ :=
        (f₁.toBoundedContinuousFunction.norm_coe_le_norm x).trans (by linarith)
      have hnorm : ‖(F z - F z₀) x‖ ≤ M₁ * δ := by
        change ‖f₁ x * f₂ (x * z) - f₁ x * f₂ (x * z₀)‖ ≤ M₁ * δ
        rw [← mul_sub, norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _) hM₁.le
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hint_sq : Integrable (fun x ↦ ‖(F z - F z₀) x‖ ^ 2) μ :=
      ((F z - F z₀).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (F z - F z₀).hasCompactSupport fun x hx ↦
          subset_tsupport _ (fun h0 ↦ hx (by change ‖(F z - F z₀) x‖ ^ 2 = 0; rw [h0]; simp)))
    calc ∫ x in K, ‖(F z - F z₀) x‖ ^ 2 ∂μ
        ≤ ∫ _ in K, (M₁ * δ) ^ 2 ∂μ :=
          setIntegral_mono_on hint_sq.integrableOn (integrableOn_const hK_fin.ne)
            hK.isClosed.measurableSet hpt
      _ = mK * (M₁ * δ) ^ 2 := by simp [mK, Measure.real]
  have hnorm_le : ‖ccToLp μ (F z - F z₀)‖ ≤ Real.sqrt mK * (M₁ * δ) := by
    have hrhs_nn : 0 ≤ Real.sqrt mK * (M₁ * δ) := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    refine (Real.sqrt_le_sqrt hbound).trans_eq ?_
    rw [Real.sqrt_mul hmK, Real.sqrt_sq (by positivity)]
  have hlt : Real.sqrt mK * (M₁ * δ) < ε := by
    have h1 : Real.sqrt mK < Real.sqrt mK + 1 := by linarith
    calc Real.sqrt mK * (M₁ * δ)
        < (Real.sqrt mK + 1) * (M₁ * δ) := by nlinarith
      _ = M₁ * (Real.sqrt mK + 1) * δ := by ring
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact lt_of_le_of_lt hnorm_le hlt

/-- Elementary Cauchy–Schwarz inequality for real functions in `L²(ν)` with no
sigma-finiteness assumptions. -/
theorem real_integral_mul_le_sqrt_mul_sqrt
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {a b : X → ℝ}
    (ha2 : Integrable (fun x ↦ a x ^ 2) ν) (hb2 : Integrable (fun x ↦ b x ^ 2) ν)
    (hab : Integrable (fun x ↦ a x * b x) ν) :
    ∫ x, a x * b x ∂ν ≤ Real.sqrt (∫ x, a x ^ 2 ∂ν) * Real.sqrt (∫ x, b x ^ 2 ∂ν) := by
  let A : ℝ := ∫ x, a x ^ 2 ∂ν
  let B : ℝ := ∫ x, b x ^ 2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (a x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (b x)
  have hquad : ∀ t : ℝ, 0 < t → ∫ x, a x * b x ∂ν ≤ (t * A + t⁻¹ * B) / 2 := fun t ht ↦ by
    have hpt : ∀ x, a x * b x ≤ (t * a x ^ 2 + t⁻¹ * b x ^ 2) / 2 := fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt t * a x - (Real.sqrt t)⁻¹ * b x) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have h1 : (Real.sqrt t * a x - (Real.sqrt t)⁻¹ * b x) ^ 2 =
          t * a x ^ 2 + t⁻¹ * b x ^ 2 - 2 * (a x * b x) := by
        have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hsqinv : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsqt]
        have hcross : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hst
        calc (Real.sqrt t * a x - (Real.sqrt t)⁻¹ * b x) ^ 2
            = Real.sqrt t ^ 2 * a x ^ 2 + ((Real.sqrt t)⁻¹) ^ 2 * b x ^ 2 -
                2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (a x * b x) := by ring
          _ = t * a x ^ 2 + t⁻¹ * b x ^ 2 - 2 * (a x * b x) := by rw [hsqt, hsqinv, hcross]; ring
      linarith
    calc ∫ x, a x * b x ∂ν
        ≤ ∫ x, (t * a x ^ 2 + t⁻¹ * b x ^ 2) / 2 ∂ν :=
          integral_mono hab (((ha2.const_mul t).add (hb2.const_mul t⁻¹)).div_const 2) hpt
      _ = (t * A + t⁻¹ * B) / 2 := by
          rw [integral_div, integral_add (ha2.const_mul t) (hb2.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
  change ∫ x, a x * b x ∂ν ≤ Real.sqrt A * Real.sqrt B
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hpos
    push Not at hpos
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have := hquad 1 zero_lt_one; rw [hA0, ← hB0] at this; linarith
    · let t : ℝ := B / (∫ x, a x * b x ∂ν)
      have ht : 0 < t := div_pos hBpos hpos
      have h := hquad t ht
      rw [hA0, mul_zero, zero_add] at h
      have htinv : t⁻¹ * B = ∫ x, a x * b x ∂ν := by
        dsimp [t]; field_simp [hBpos.ne', hpos.ne']
      rw [htinv] at h
      linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push Not at hpos
      have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      let t : ℝ := (∫ x, a x * b x ∂ν) / A
      have ht : 0 < t := div_pos hpos hApos
      have h := hquad t ht
      rw [hB0, mul_zero, add_zero] at h
      have hmul : t * A = ∫ x, a x * b x ∂ν := by
        dsimp [t]; field_simp [hApos.ne']
      rw [hmul] at h
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let t : ℝ := Real.sqrt B / Real.sqrt A
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      have h := hquad t ht
      have hcalc : (t * A + t⁻¹ * B) / 2 = Real.sqrt A * Real.sqrt B := by
        have hAsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        have hAne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
        have hBne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        dsimp [t]
        field_simp [hAne, hBne]
        nlinarith [hAsq, hBsq]
      linarith

/-- Joint continuity of the coefficient map `(ξ, η) ↦ coeff μ ξ η` into `FourierAlgebra G μ`. -/
theorem continuous_coeff : Continuous (fun p : Lp ℂ 2 μ × Lp ℂ 2 μ ↦ coeff μ p.1 p.2) := by
  let d := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)
  let B := (ContinuousLinearMap.compL ℂ _ _ _ (mkQuotient (μ := μ))).comp
    TauCeti.CompletedProjectiveTensor.tmulL
  have h1 : Continuous (fun p : Lp ℂ 2 μ × Lp ℂ 2 μ ↦ B p.1 (d p.2)) :=
    B.continuous₂.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))
  have heq : (fun p : Lp ℂ 2 μ × Lp ℂ 2 μ ↦ B p.1 (d p.2)) =
      (fun p : Lp ℂ 2 μ × Lp ℂ 2 μ ↦ coeff μ p.1 p.2) := funext fun p ↦ by
    apply FourierAlgebra.ext
    ext g
    change (mkQuotient (TauCeti.CompletedProjectiveTensor.tmulL p.1 (d p.2))).toC0 g =
      coeff μ p.1 p.2 g
    rw [toC0_mkQuotient, fourierCoeffMap_tmul, coeff_apply]
  exact heq ▸ h1

variable [T2Space G]

private theorem exists_mul_coeff_cc (f₁ h₁ f₂ h₂ : CompactlySupportedContinuousMap G ℂ) :
    ∃ w : FourierAlgebra G μ,
      (∀ g : G, w g = coeff μ (ccToLp μ f₁) (ccToLp μ h₁) g *
        coeff μ (ccToLp μ f₂) (ccToLp μ h₂) g) ∧
      ‖w‖ ≤ ‖ccToLp μ f₁‖ * ‖ccToLp μ h₁‖ * ‖ccToLp μ f₂‖ * ‖ccToLp μ h₂‖ := by
  let ξ₁ : Lp ℂ 2 μ := ccToLp μ f₁
  let η₁ : Lp ℂ 2 μ := ccToLp μ h₁
  let ξ₂ : Lp ℂ 2 μ := ccToLp μ f₂
  let η₂ : Lp ℂ 2 μ := ccToLp μ h₂
  let ξz : G → CompactlySupportedContinuousMap G ℂ := fun z ↦
    ⟨⟨fun x ↦ f₁ x * f₂ (x * z),
      f₁.continuous.mul (f₂.continuous.comp (continuous_id.mul continuous_const))⟩,
      f₁.hasCompactSupport.mul_right⟩
  let ηz : G → CompactlySupportedContinuousMap G ℂ := fun z ↦
    ⟨⟨fun x ↦ h₁ x * h₂ (x * z),
      h₁.continuous.mul (h₂.continuous.comp (continuous_id.mul continuous_const))⟩,
      h₁.hasCompactSupport.mul_right⟩
  let ξLp : G → Lp ℂ 2 μ := fun z ↦ ccToLp μ (ξz z)
  let ηLp : G → Lp ℂ 2 μ := fun z ↦ ccToLp μ (ηz z)
  have hcont_ξ : Continuous ξLp := continuous_toLp_cc_mul_right_shift μ f₁ f₂
  have hcont_η : Continuous ηLp := continuous_toLp_cc_mul_right_shift μ h₁ h₂
  let Kz : Set G := (tsupport (f₁ : G → ℂ))⁻¹ * tsupport (f₂ : G → ℂ)
  have hKz : IsCompact Kz := f₁.hasCompactSupport.inv.mul f₂.hasCompactSupport
  have hξ_zero : ∀ z ∉ Kz, ξLp z = 0 := fun z hz ↦ by
    have hfun : (ξz z : G → ℂ) = 0 := funext fun x ↦ by
      change f₁ x * f₂ (x * z) = 0
      by_cases hfx : f₁ x = 0
      · simp [hfx]
      · have hx1 : x ∈ tsupport (f₁ : G → ℂ) := subset_tsupport _ hfx
        have hfx2 : f₂ (x * z) = 0 := by
          by_contra hne
          have hx2 : x * z ∈ tsupport (f₂ : G → ℂ) := subset_tsupport _ hne
          exact hz ⟨x⁻¹, Set.mem_inv.mpr (by simpa using hx1), x * z, hx2, by simp⟩
        simp [hfx2]
    refine Lp.ext ?_
    filter_upwards [ccToLp_coeFn μ (ξz z), Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
    dsimp only [ξLp]
    rw [hx1, hx2, hfun]
  let Φ : G → FourierAlgebra G μ := fun z ↦ coeff μ (ξLp z) (ηLp z)
  have hcont_Φ : Continuous Φ := (continuous_coeff μ).comp (hcont_ξ.prodMk hcont_η)
  have hsupp_Φ : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact hKz fun z hz ↦ by
      by_contra hnot
      have h0 : Φ z = 0 := by
        dsimp [Φ]; rw [hξ_zero z hnot]
        apply FourierAlgebra.ext; ext g; simp
      exact hz h0
  have hint_Φ : Integrable Φ μ := hcont_Φ.integrable_of_hasCompactSupport hsupp_Φ
  let w : FourierAlgebra G μ := ∫ z, Φ z ∂μ
  refine ⟨w, ?_, ?_⟩
  · intro g
    let ev : FourierAlgebra G μ →L[ℂ] ℂ := evalCLM μ g
    have hev : w g = ∫ z, Φ z g ∂μ := by
      change ev (∫ z, Φ z ∂μ) = ∫ z, ev (Φ z) ∂μ
      exact (ev.integral_comp_comm hint_Φ).symm
    rw [hev]
    have hinner : ∀ z : G, Φ z g =
        ∫ x, (starRingEnd ℂ (h₁ x) * f₁ (g⁻¹ * x)) *
          (starRingEnd ℂ (h₂ (x * z)) * f₂ (g⁻¹ * (x * z))) ∂μ := fun z ↦ by
      change coeff μ (ccToLp μ (ξz z)) (ccToLp μ (ηz z)) g = _
      rw [cc_leftRegularCoeff_eq_integral μ (ξz z) (ηz z) g]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [ξz, ηz, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, map_mul,
        mul_assoc]
      ring
    simp_rw [hinner]
    let Kx : Set G := tsupport (h₁ : G → ℂ)
    have hKx : IsCompact Kx := h₁.hasCompactSupport
    let Kz' : Set G := (tsupport (h₁ : G → ℂ))⁻¹ * tsupport (h₂ : G → ℂ)
    have hKz' : IsCompact Kz' := h₁.hasCompactSupport.inv.mul h₂.hasCompactSupport
    let F : G → G → ℂ := fun z x ↦
      (starRingEnd ℂ (h₁ x) * f₁ (g⁻¹ * x)) *
        (starRingEnd ℂ (h₂ (x * z)) * f₂ (g⁻¹ * (x * z)))
    have hcont_F : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      have hc1 : Continuous (fun p : G × G ↦ starRingEnd ℂ (h₁ p.2) * f₁ (g⁻¹ * p.2)) :=
        (Complex.continuous_conj.comp (h₁.continuous.comp continuous_snd)).mul
          (f₁.continuous.comp (continuous_const.mul continuous_snd))
      have hc2 : Continuous (fun p : G × G ↦
          starRingEnd ℂ (h₂ (p.2 * p.1)) * f₂ (g⁻¹ * (p.2 * p.1))) :=
        (Complex.continuous_conj.comp (h₂.continuous.comp (continuous_snd.mul continuous_fst))).mul
          (f₂.continuous.comp (continuous_const.mul (continuous_snd.mul continuous_fst)))
      exact hc1.mul hc2
    have hsupp_F : ∀ z x, z ∉ Kz' ∨ x ∉ Kx → F z x = 0 := fun z x h ↦ by
      rcases h with hz | hx
      · by_cases hx1 : h₁ x = 0
        · simp [F, hx1]
        · have hxK : x ∈ tsupport (h₁ : G → ℂ) := subset_tsupport _ hx1
          have hx2 : h₂ (x * z) = 0 := by
            by_contra hne
            exact hz ⟨x⁻¹, Set.mem_inv.mpr (by simpa using hxK), x * z, subset_tsupport _ hne,
              by simp⟩
          simp [F, hx2]
      · simp [F, image_eq_zero_of_notMem_tsupport hx]
    rw [integral_integral_swap_of_compact_support μ μ hKz' hKx hcont_F hsupp_F]
    have hsub_z : ∀ x : G, ∫ z, F z x ∂μ =
        (starRingEnd ℂ (h₁ x) * f₁ (g⁻¹ * x)) * coeff μ (ccToLp μ f₂) (ccToLp μ h₂) g :=
      fun x ↦ by
        dsimp only [F]
        rw [integral_const_mul]
        exact congrArg ((starRingEnd ℂ (h₁ x) * f₁ (g⁻¹ * x)) * ·)
          ((MeasureTheory.integral_mul_left_eq_self
            (fun y ↦ starRingEnd ℂ (h₂ y) * f₂ (g⁻¹ * y)) x).trans
            (cc_leftRegularCoeff_eq_integral μ f₂ h₂ g).symm)
    simp_rw [hsub_z]
    rw [integral_mul_const]
    exact congrArg (· * coeff μ (ccToLp μ f₂) (ccToLp μ h₂) g)
      (cc_leftRegularCoeff_eq_integral μ f₁ h₁ g).symm
  · have hnorm_le : ‖w‖ ≤ ∫ z, ‖ξLp z‖ * ‖ηLp z‖ ∂μ := by
      calc ‖w‖
          ≤ ∫ z, ‖Φ z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, ‖ξLp z‖ * ‖ηLp z‖ ∂μ := by
            refine integral_mono hint_Φ.norm ?_ fun z ↦ norm_coeff_le (ξLp z) (ηLp z)
            exact (hcont_ξ.norm.mul hcont_η.norm).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hKz fun z hz ↦ by
                by_contra hnot; exact hz (by simp [hξ_zero z hnot]))
    have hξ2_int : ∫ z, ‖ξLp z‖ ^ 2 ∂μ = ‖ξ₁‖ ^ 2 * ‖ξ₂‖ ^ 2 := by
      simp_rw [show ∀ z, ‖ξLp z‖ ^ 2 = ∫ x, ‖(ξz z) x‖ ^ 2 ∂μ from
        fun z ↦ cc_lp_norm_sq_eq_integral μ (ξz z)]
      have hrewrite : ∀ z x : G, ‖(ξz z) x‖ ^ 2 = ‖f₁ x‖ ^ 2 * ‖f₂ (x * z)‖ ^ 2 := fun z x ↦ by
        change ‖f₁ x * f₂ (x * z)‖ ^ 2 = _
        rw [norm_mul, mul_pow]
      simp_rw [hrewrite]
      let F : G → G → ℝ := fun z x ↦ ‖f₁ x‖ ^ 2 * ‖f₂ (x * z)‖ ^ 2
      have hcont_F : Continuous (Function.uncurry F) :=
        ((f₁.continuous.comp continuous_snd).norm.pow 2).mul
          ((f₂.continuous.comp (continuous_snd.mul continuous_fst)).norm.pow 2)
      have hsupp_F : ∀ z x, z ∉ Kz ∨ x ∉ tsupport (f₁ : G → ℂ) → F z x = 0 := fun z x h ↦ by
        rcases h with hz | hx
        · by_cases hf1 : f₁ x = 0
          · simp [F, hf1]
          · have hx2 : f₂ (x * z) = 0 := by
              by_contra hne
              exact hz ⟨x⁻¹, Set.mem_inv.mpr (by simpa using subset_tsupport _ hf1),
                x * z, subset_tsupport _ hne, by simp⟩
            simp [F, hx2]
        · simp [F, image_eq_zero_of_notMem_tsupport hx]
      rw [integral_integral_swap_of_compact_support_real μ μ hKz f₁.hasCompactSupport hcont_F
        hsupp_F]
      dsimp only [F]
      have hsub : ∀ x : G, ∫ z, ‖f₁ x‖ ^ 2 * ‖f₂ (x * z)‖ ^ 2 ∂μ = ‖f₁ x‖ ^ 2 * ‖ξ₂‖ ^ 2 :=
        fun x ↦ by
          rw [integral_const_mul]
          exact congrArg (‖f₁ x‖ ^ 2 * ·)
            ((MeasureTheory.integral_mul_left_eq_self (fun y ↦ ‖f₂ y‖ ^ 2) x).trans
              (cc_lp_norm_sq_eq_integral μ f₂).symm)
      simp_rw [hsub]
      rw [integral_mul_const]
      exact congrArg (· * ‖ξ₂‖ ^ 2) (cc_lp_norm_sq_eq_integral μ f₁).symm
    have hη2_int : ∫ z, ‖ηLp z‖ ^ 2 ∂μ = ‖η₁‖ ^ 2 * ‖η₂‖ ^ 2 := by
      let Kz_h : Set G := (tsupport (h₁ : G → ℂ))⁻¹ * tsupport (h₂ : G → ℂ)
      have hKz_h : IsCompact Kz_h := h₁.hasCompactSupport.inv.mul h₂.hasCompactSupport
      simp_rw [show ∀ z, ‖ηLp z‖ ^ 2 = ∫ x, ‖(ηz z) x‖ ^ 2 ∂μ from
        fun z ↦ cc_lp_norm_sq_eq_integral μ (ηz z)]
      have hrewrite : ∀ z x : G, ‖(ηz z) x‖ ^ 2 = ‖h₁ x‖ ^ 2 * ‖h₂ (x * z)‖ ^ 2 := fun z x ↦ by
        change ‖h₁ x * h₂ (x * z)‖ ^ 2 = _
        rw [norm_mul, mul_pow]
      simp_rw [hrewrite]
      let F : G → G → ℝ := fun z x ↦ ‖h₁ x‖ ^ 2 * ‖h₂ (x * z)‖ ^ 2
      have hcont_F : Continuous (Function.uncurry F) :=
        ((h₁.continuous.comp continuous_snd).norm.pow 2).mul
          ((h₂.continuous.comp (continuous_snd.mul continuous_fst)).norm.pow 2)
      have hsupp_F : ∀ z x, z ∉ Kz_h ∨ x ∉ tsupport (h₁ : G → ℂ) → F z x = 0 := fun z x h ↦ by
        rcases h with hz | hx
        · by_cases hh1 : h₁ x = 0
          · simp [F, hh1]
          · have hx2 : h₂ (x * z) = 0 := by
              by_contra hne
              exact hz ⟨x⁻¹, Set.mem_inv.mpr (by simpa using subset_tsupport _ hh1),
                x * z, subset_tsupport _ hne, by simp⟩
            simp [F, hx2]
        · simp [F, image_eq_zero_of_notMem_tsupport hx]
      rw [integral_integral_swap_of_compact_support_real μ μ hKz_h h₁.hasCompactSupport
        hcont_F hsupp_F]
      dsimp only [F]
      have hsub : ∀ x : G, ∫ z, ‖h₁ x‖ ^ 2 * ‖h₂ (x * z)‖ ^ 2 ∂μ = ‖h₁ x‖ ^ 2 * ‖η₂‖ ^ 2 :=
        fun x ↦ by
          rw [integral_const_mul]
          exact congrArg (‖h₁ x‖ ^ 2 * ·)
            ((MeasureTheory.integral_mul_left_eq_self (fun y ↦ ‖h₂ y‖ ^ 2) x).trans
              (cc_lp_norm_sq_eq_integral μ h₂).symm)
      simp_rw [hsub]
      rw [integral_mul_const]
      exact congrArg (· * ‖η₂‖ ^ 2) (cc_lp_norm_sq_eq_integral μ h₁).symm
    have hη_zero : ∀ z ∉ (tsupport (h₁ : G → ℂ))⁻¹ * tsupport (h₂ : G → ℂ), ηLp z = 0 := by
      intro z hz
      have hfun : (ηz z : G → ℂ) = 0 := funext fun x ↦ by
        change h₁ x * h₂ (x * z) = 0
        by_cases hh1 : h₁ x = 0
        · simp [hh1]
        · have hx2 : h₂ (x * z) = 0 := by
            by_contra hne
            exact hz ⟨x⁻¹, Set.mem_inv.mpr (by simpa using subset_tsupport _ hh1),
              x * z, subset_tsupport _ hne, by simp⟩
          simp [hx2]
      refine Lp.ext ?_
      filter_upwards [ccToLp_coeFn μ (ηz z), Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
      dsimp only [ηLp]
      rw [hx1, hx2, hfun]
    have hcs := real_integral_mul_le_sqrt_mul_sqrt μ
      ((hcont_ξ.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hKz fun z hz ↦ by
          by_contra hnot; exact hz (by simp [hξ_zero z hnot])))
      ((hcont_η.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (h₁.hasCompactSupport.inv.mul h₂.hasCompactSupport) fun z hz ↦ by
            by_contra hnot; exact hz (by simp [hη_zero z hnot])))
      ((hcont_ξ.norm.mul hcont_η.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hKz fun z hz ↦ by
          by_contra hnot; exact hz (by simp [hξ_zero z hnot])))
    rw [hξ2_int, hη2_int, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
    linarith

private theorem exists_mul_coeff (ξ₁ η₁ ξ₂ η₂ : Lp ℂ 2 μ) :
    ∃ w : FourierAlgebra G μ,
      (∀ g : G, w g = coeff μ ξ₁ η₁ g * coeff μ ξ₂ η₂ g) ∧
      ‖w‖ ≤ ‖ξ₁‖ * ‖η₁‖ * ‖ξ₂‖ * ‖η₂‖ := by
  have happrox : ∀ (ξ : Lp ℂ 2 μ) (n : ℕ), ∃ f : CompactlySupportedContinuousMap G ℂ,
      ‖ξ - ccToLp μ f‖ < (1 : ℝ) / (n + 1) := fun ξ n ↦
    exists_cc_norm_sub_lt ξ (by positivity)
  choose f₁ hf₁ using happrox ξ₁
  choose h₁ hh₁ using happrox η₁
  choose f₂ hf₂ using happrox ξ₂
  choose h₂ hh₂ using happrox η₂
  let ξ₁n : ℕ → Lp ℂ 2 μ := fun n ↦ ccToLp μ (f₁ n)
  let η₁n : ℕ → Lp ℂ 2 μ := fun n ↦ ccToLp μ (h₁ n)
  let ξ₂n : ℕ → Lp ℂ 2 μ := fun n ↦ ccToLp μ (f₂ n)
  let η₂n : ℕ → Lp ℂ 2 μ := fun n ↦ ccToLp μ (h₂ n)
  have htend : ∀ (ξ : Lp ℂ 2 μ) (f : ℕ → CompactlySupportedContinuousMap G ℂ),
      (∀ n, ‖ξ - ccToLp μ (f n)‖ < (1 : ℝ) / (n + 1)) →
      Tendsto (fun n ↦ ccToLp μ (f n)) atTop (𝓝 ξ) := fun ξ f hf ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (hf n).trans_le ?_
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  have htξ₁ : Tendsto ξ₁n atTop (𝓝 ξ₁) := htend ξ₁ f₁ hf₁
  have htη₁ : Tendsto η₁n atTop (𝓝 η₁) := htend η₁ h₁ hh₁
  have htξ₂ : Tendsto ξ₂n atTop (𝓝 ξ₂) := htend ξ₂ f₂ hf₂
  have htη₂ : Tendsto η₂n atTop (𝓝 η₂) := htend η₂ h₂ hh₂
  have hwn_ex : ∀ n : ℕ, ∃ w : FourierAlgebra G μ,
      (∀ g : G, w g = coeff μ (ξ₁n n) (η₁n n) g * coeff μ (ξ₂n n) (η₂n n) g) ∧
      ‖w‖ ≤ ‖ξ₁n n‖ * ‖η₁n n‖ * ‖ξ₂n n‖ * ‖η₂n n‖ := fun n ↦
    exists_mul_coeff_cc μ (f₁ n) (h₁ n) (f₂ n) (h₂ n)
  choose wn hwn_eq hwn_norm using hwn_ex
  have hdiff_bound : ∀ m n : ℕ,
      ‖wn m - wn n‖ ≤
        ‖ξ₁n m - ξ₁n n‖ * ‖η₁n m‖ * ‖ξ₂n m‖ * ‖η₂n m‖ +
        ‖ξ₁n n‖ * ‖η₁n m - η₁n n‖ * ‖ξ₂n m‖ * ‖η₂n m‖ +
        ‖ξ₁n n‖ * ‖η₁n n‖ * ‖ξ₂n m - ξ₂n n‖ * ‖η₂n m‖ +
        ‖ξ₁n n‖ * ‖η₁n n‖ * ‖ξ₂n n‖ * ‖η₂n m - η₂n n‖ := fun m n ↦ by
    obtain ⟨w1, hw1_eq, hw1_n⟩ := exists_mul_coeff_cc μ (f₁ m - f₁ n) (h₁ m) (f₂ m) (h₂ m)
    obtain ⟨w2, hw2_eq, hw2_n⟩ := exists_mul_coeff_cc μ (f₁ n) (h₁ m - h₁ n) (f₂ m) (h₂ m)
    obtain ⟨w3, hw3_eq, hw3_n⟩ := exists_mul_coeff_cc μ (f₁ n) (h₁ n) (f₂ m - f₂ n) (h₂ m)
    obtain ⟨w4, hw4_eq, hw4_n⟩ := exists_mul_coeff_cc μ (f₁ n) (h₁ n) (f₂ n) (h₂ m - h₂ n)
    rw [← ccToLp_sub μ (f₁ m) (f₁ n)] at hw1_eq hw1_n
    rw [← ccToLp_sub μ (h₁ m) (h₁ n)] at hw2_eq hw2_n
    rw [← ccToLp_sub μ (f₂ m) (f₂ n)] at hw3_eq hw3_n
    rw [← ccToLp_sub μ (h₂ m) (h₂ n)] at hw4_eq hw4_n
    have heq : wn m - wn n = w1 + w2 + w3 + w4 := by
      apply FourierAlgebra.ext; ext g
      change (wn m - wn n) g = (w1 + w2 + w3 + w4) g
      have hsub_val : (wn m - wn n) g = wn m g - wn n g := rfl
      have hadd_val : (w1 + w2 + w3 + w4) g = w1 g + w2 g + w3 g + w4 g := rfl
      rw [hsub_val, hadd_val, hwn_eq m g, hwn_eq n g, hw1_eq g, hw2_eq g, hw3_eq g, hw4_eq g]
      simp only [coeff_apply, map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [heq]
    calc ‖w1 + w2 + w3 + w4‖
        ≤ ‖w1 + w2 + w3‖ + ‖w4‖ := norm_add_le _ _
      _ ≤ ‖w1 + w2‖ + ‖w3‖ + ‖w4‖ := by linarith [norm_add_le (w1 + w2) w3]
      _ ≤ ‖w1‖ + ‖w2‖ + ‖w3‖ + ‖w4‖ := by linarith [norm_add_le w1 w2]
      _ ≤ _ := by linarith
  have hcauchy : CauchySeq wn := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := ‖ξ₁‖ + ‖η₁‖ + ‖ξ₂‖ + ‖η₂‖ + 2
    have hM : 1 ≤ M := by
      have := norm_nonneg ξ₁; have := norm_nonneg η₁
      have := norm_nonneg ξ₂; have := norm_nonneg η₂; linarith
    have hbd_all : ∀ n, ‖ξ₁n n‖ ≤ M ∧ ‖η₁n n‖ ≤ M ∧ ‖ξ₂n n‖ ≤ M ∧ ‖η₂n n‖ ≤ M := fun n ↦ by
      have h1 : (1 : ℝ) / (n + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hb : ∀ (a b : Lp ℂ 2 μ), ‖a - b‖ < 1 / (n + 1) → ‖b‖ ≤ ‖a‖ + 1 := fun a b hab ↦ by
        have := norm_sub_norm_le b a
        rw [norm_sub_rev] at this; linarith
      have b1 := hb ξ₁ (ξ₁n n) (hf₁ n)
      have b2 := hb η₁ (η₁n n) (hh₁ n)
      have b3 := hb ξ₂ (ξ₂n n) (hf₂ n)
      have b4 := hb η₂ (η₂n n) (hh₂ n)
      have := norm_nonneg ξ₁; have := norm_nonneg η₁
      have := norm_nonneg ξ₂; have := norm_nonneg η₂
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    let δ : ℝ := ε / (8 * M ^ 3)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1m : (1 : ℝ) / (m + 1) < δ :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hN
    have h1n : (1 : ℝ) / (n + 1) < δ :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    have htri : ∀ (a b c : Lp ℂ 2 μ), ‖a - b‖ < δ → ‖a - c‖ < δ → ‖b - c‖ < 2 * δ :=
      fun a b c hab hac ↦ by
        calc ‖b - c‖ = ‖(a - c) - (a - b)‖ := by abel_nf
          _ ≤ ‖a - c‖ + ‖a - b‖ := norm_sub_le _ _
          _ < 2 * δ := by linarith
    have d1 : ‖ξ₁n m - ξ₁n n‖ < 2 * δ := htri _ _ _ ((hf₁ m).trans h1m) ((hf₁ n).trans h1n)
    have d2 : ‖η₁n m - η₁n n‖ < 2 * δ := htri _ _ _ ((hh₁ m).trans h1m) ((hh₁ n).trans h1n)
    have d3 : ‖ξ₂n m - ξ₂n n‖ < 2 * δ := htri _ _ _ ((hf₂ m).trans h1m) ((hf₂ n).trans h1n)
    have d4 : ‖η₂n m - η₂n n‖ < 2 * δ := htri _ _ _ ((hh₂ m).trans h1m) ((hh₂ n).trans h1n)
    obtain ⟨m1, m2, m3, m4⟩ := hbd_all m
    obtain ⟨n1, n2, n3, n4⟩ := hbd_all n
    have hterm : ∀ a b c d : ℝ, 0 ≤ a → a < 2 * δ → 0 ≤ b → b ≤ M → 0 ≤ c → c ≤ M → 0 ≤ d →
        d ≤ M → a * b * c * d < 2 * δ * M ^ 3 := fun a b c d ha ha' hb hb' hc hc' hd hd' ↦ by
      have hbc : b * c ≤ M * M := mul_le_mul hb' hc' hc (by linarith)
      have hbcd : b * c * d ≤ M ^ 3 := by
        calc b * c * d ≤ (M * M) * M := mul_le_mul hbc hd' hd (by positivity)
          _ = M ^ 3 := by ring
      have habcd : a * (b * c * d) < (2 * δ) * M ^ 3 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbcd ha)
          (mul_lt_mul_of_pos_right ha' (by positivity))
      linarith
    have t1 := hterm _ _ _ _ (norm_nonneg _) d1 (norm_nonneg _) m2 (norm_nonneg _) m3
      (norm_nonneg _) m4
    have t2 : ‖ξ₁n n‖ * ‖η₁n m - η₁n n‖ * ‖ξ₂n m‖ * ‖η₂n m‖ < 2 * δ * M ^ 3 := by
      have := hterm _ _ _ _ (norm_nonneg _) d2 (norm_nonneg _) n1 (norm_nonneg _) m3
        (norm_nonneg _) m4
      linarith
    have t3 : ‖ξ₁n n‖ * ‖η₁n n‖ * ‖ξ₂n m - ξ₂n n‖ * ‖η₂n m‖ < 2 * δ * M ^ 3 := by
      have := hterm _ _ _ _ (norm_nonneg _) d3 (norm_nonneg _) n1 (norm_nonneg _) n2
        (norm_nonneg _) m4
      linarith
    have t4 : ‖ξ₁n n‖ * ‖η₁n n‖ * ‖ξ₂n n‖ * ‖η₂n m - η₂n n‖ < 2 * δ * M ^ 3 := by
      have := hterm _ _ _ _ (norm_nonneg _) d4 (norm_nonneg _) n1 (norm_nonneg _) n2
        (norm_nonneg _) n3
      linarith
    have hsum_lt : 4 * (2 * δ * M ^ 3) = ε := by
      dsimp [δ]; field_simp [(by positivity : (8 * M ^ 3 : ℝ) ≠ 0)]; ring
    linarith [hdiff_bound m n]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, ?_, ?_⟩
  · intro g
    let ev : FourierAlgebra G μ →L[ℂ] ℂ := evalCLM μ g
    have hL : Tendsto (fun n ↦ wn n g) atTop (𝓝 (w g)) :=
      ev.continuous.continuousAt.tendsto.comp hw
    have hcoeff_tend : ∀ (a b : ℕ → Lp ℂ 2 μ) (a₀ b₀ : Lp ℂ 2 μ),
        Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) →
        Tendsto (fun n ↦ coeff μ (a n) (b n) g) atTop (𝓝 (coeff μ a₀ b₀ g)) :=
      fun a b a₀ b₀ ha hb ↦ by
        simp_rw [coeff_apply]
        have hrep : Continuous (fun v : Lp ℂ 2 μ ↦ μ.leftRegular ℂ ℂ 2 g v) :=
          (μ.leftRegular ℂ ℂ 2 g).continuous
        exact Filter.Tendsto.inner hb (hrep.continuousAt.tendsto.comp ha)
    have hR : Tendsto (fun n ↦ coeff μ (ξ₁n n) (η₁n n) g * coeff μ (ξ₂n n) (η₂n n) g)
        atTop (𝓝 (coeff μ ξ₁ η₁ g * coeff μ ξ₂ η₂ g)) :=
      (hcoeff_tend ξ₁n η₁n ξ₁ η₁ htξ₁ htη₁).mul (hcoeff_tend ξ₂n η₂n ξ₂ η₂ htξ₂ htη₂)
    exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hwn_eq n g).symm)
  · have hL : Tendsto (fun n ↦ ‖wn n‖) atTop (𝓝 ‖w‖) := hw.norm
    have hR : Tendsto (fun n ↦ ‖ξ₁n n‖ * ‖η₁n n‖ * ‖ξ₂n n‖ * ‖η₂n n‖) atTop
        (𝓝 (‖ξ₁‖ * ‖η₁‖ * ‖ξ₂‖ * ‖η₂‖)) :=
      ((htξ₁.norm.mul htη₁.norm).mul htξ₂.norm).mul htη₂.norm
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hwn_norm)

/-- **Eymard–Fell pointwise multiplication closure of `A(G)` under standard Lean axioms**:
for any locally compact Hausdorff group `G` with regular left Haar measure `μ` and any
`u, v : FourierAlgebra G μ`, there exists `w : FourierAlgebra G μ` satisfying
`∀ g, w g = u g * v g` and `‖w‖ ≤ ‖u‖ * ‖v‖`. -/
theorem exists_mul_norm_le (u v : FourierAlgebra G μ) :
    ∃ w : FourierAlgebra G μ, (∀ g : G, w g = u g * v g) ∧ ‖w‖ ≤ ‖u‖ * ‖v‖ := by
  have hex_eps : ∀ ε : ℝ, 0 < ε → ∃ w : FourierAlgebra G μ,
      (∀ g : G, w g = u g * v g) ∧ ‖w‖ ≤ (‖u‖ + ε) * (‖v‖ + ε) := fun ε hε ↦ by
    obtain ⟨ξ₁, η₁, hsum₁, hsumm₁, hlt₁⟩ :=
      exists_hasSum_coeff_of_norm_lt u (lt_add_of_pos_right ‖u‖ hε)
    obtain ⟨ξ₂, η₂, hsum₂, hsumm₂, hlt₂⟩ :=
      exists_hasSum_coeff_of_norm_lt v (lt_add_of_pos_right ‖v‖ hε)
    have hpair : ∀ p : ℕ × ℕ, ∃ w : FourierAlgebra G μ,
        (∀ g : G, w g = coeff μ (ξ₁ p.1) (η₁ p.1) g * coeff μ (ξ₂ p.2) (η₂ p.2) g) ∧
        ‖w‖ ≤ (‖ξ₁ p.1‖ * ‖η₁ p.1‖) * (‖ξ₂ p.2‖ * ‖η₂ p.2‖) := fun p ↦ by
      obtain ⟨w, hw1, hw2⟩ := exists_mul_coeff μ (ξ₁ p.1) (η₁ p.1) (ξ₂ p.2) (η₂ p.2)
      exact ⟨w, hw1, hw2.trans_eq (by ring)⟩
    choose wp hwp_eq hwp_norm using hpair
    have hsumm_prod : Summable (fun p : ℕ × ℕ ↦ (‖ξ₁ p.1‖ * ‖η₁ p.1‖) * (‖ξ₂ p.2‖ * ‖η₂ p.2‖)) :=
      hsumm₁.mul_of_nonneg hsumm₂ (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hsumm_wp : Summable wp := Summable.of_norm_bounded hsumm_prod hwp_norm
    have hsumm_wp_norm : Summable (fun p ↦ ‖wp p‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hwp_norm hsumm_prod
    let w : FourierAlgebra G μ := ∑' p : ℕ × ℕ, wp p
    refine ⟨w, ?_, ?_⟩
    · intro g
      let ev : FourierAlgebra G μ →L[ℂ] ℂ := evalCLM μ g
      have h1 : HasSum (fun m ↦ coeff μ (ξ₁ m) (η₁ m) g) (u g) :=
        hsum₁.map ev.toAddMonoidHom ev.continuous
      have h2 : HasSum (fun n ↦ coeff μ (ξ₂ n) (η₂ n) g) (v g) :=
        hsum₂.map ev.toAddMonoidHom ev.continuous
      have h1_abs : Summable (fun m ↦ ‖coeff μ (ξ₁ m) (η₁ m) g‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun m ↦ (norm_apply_le _ g).trans (norm_coeff_le _ _)) hsumm₁
      have h2_abs : Summable (fun n ↦ ‖coeff μ (ξ₂ n) (η₂ n) g‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ (norm_apply_le _ g).trans (norm_coeff_le _ _)) hsumm₂
      have hprod_sum : HasSum (fun p : ℕ × ℕ ↦ wp p g) (u g * v g) := by
        have h := h1.mul h2 (h1_abs.mul_of_nonneg h2_abs (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _) |>.of_norm_bounded fun p ↦ by rw [norm_mul])
        exact h.congr_fun fun p ↦ hwp_eq p g
      have hw_sum : HasSum (fun p : ℕ × ℕ ↦ wp p g) (w g) :=
        hsumm_wp.hasSum.map ev.toAddMonoidHom ev.continuous
      exact hw_sum.unique hprod_sum
    · have hsumm₁_norm : Summable (fun m ↦ ‖‖ξ₁ m‖ * ‖η₁ m‖‖) :=
        hsumm₁.congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm
      have hsumm₂_norm : Summable (fun n ↦ ‖‖ξ₂ n‖ * ‖η₂ n‖‖) :=
        hsumm₂.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
      calc ‖w‖
          ≤ ∑' p : ℕ × ℕ, ‖wp p‖ := norm_tsum_le_tsum_norm hsumm_wp_norm
        _ ≤ ∑' p : ℕ × ℕ, (‖ξ₁ p.1‖ * ‖η₁ p.1‖) * (‖ξ₂ p.2‖ * ‖η₂ p.2‖) :=
            hsumm_wp_norm.tsum_le_tsum hwp_norm hsumm_prod
        _ = (∑' m, ‖ξ₁ m‖ * ‖η₁ m‖) * (∑' n, ‖ξ₂ n‖ * ‖η₂ n‖) :=
            (tsum_mul_tsum_of_summable_norm hsumm₁_norm hsumm₂_norm).symm
        _ ≤ (‖u‖ + ε) * (‖v‖ + ε) :=
            mul_le_mul hlt₁.le hlt₂.le (tsum_nonneg fun _ ↦ by positivity) (by positivity)
  obtain ⟨w, hw_eq, _⟩ := hex_eps 1 zero_lt_one
  refine ⟨w, hw_eq, ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min 1 (δ / (‖u‖ + ‖v‖ + 2))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  obtain ⟨w', hw'_eq, hw'_norm⟩ := hex_eps ε hε
  have hww' : w = w' := FourierAlgebra.ext (_root_.ZeroAtInftyContinuousMap.ext fun g ↦
    (hw_eq g).trans (hw'_eq g).symm)
  rw [hww']
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ / (‖u‖ + ‖v‖ + 2) := min_le_right _ _
  have hden : 0 < ‖u‖ + ‖v‖ + 2 := by positivity
  have hmul : ε * (‖u‖ + ‖v‖ + 2) ≤ δ := (le_div_iff₀ hden).mp hε2
  calc ‖w'‖ ≤ (‖u‖ + ε) * (‖v‖ + ε) := hw'_norm
    _ = ‖u‖ * ‖v‖ + ε * (‖u‖ + ‖v‖ + ε) := by ring
    _ ≤ ‖u‖ * ‖v‖ + ε * (‖u‖ + ‖v‖ + 2) := by nlinarith
    _ ≤ ‖u‖ * ‖v‖ + δ := by linarith

end PointwiseMul

end FourierAlgebra

end TopologicalGroup

end PaperLib
