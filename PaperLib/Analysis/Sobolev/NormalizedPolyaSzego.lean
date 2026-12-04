/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.QuantitativePolyaSzego

/-!
# Scale-Invariant Flat-Gradient Ratio and Quantitative Pólya–Szegő Stability

This module defines the scale-invariant $L^p$ flat-gradient ratio for Schwarz symmetrization on
bounded open domains `Ω ⊆ ℝⁿ` (`1 < p < ∞`), establishes its measure-theoretic bounds, amplitude
scale invariance, and quadratic comparison bridges with
`PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio`, and records the positive-dimension
scale-invariant quantitative Pólya–Szegő statement at `p = 2`:

1. **Scale-invariant $L^p$ flat-gradient ratio (`normalizedFlatGradientRatioLp`)**: for a bounded
   open set `Ω ⊆ ℝⁿ`, `1 < p < ∞`, `u ∈ W^{1,p}_0(Ω)`, and dimensionless threshold `δ ∈ ℝ`,
   measures the fraction of the support `{x ∈ Ω | u(x) ≠ 0}` on which `0 < u*(x)`,
   `ENNReal.ofReal (u*(x)) < essSup |u|` (evaluated in `ℝ≥0∞` so essentially unbounded functions
   with `essSup |u| = ∞` are handled without `.toReal` truncation), and
   `‖∇u*(x)‖ ≤ δ * (∫_{Ω*} ‖∇u*‖^p / |{u ≠ 0}|)^(1/p)`. It satisfies `[0, 1]` bounds,
   monotonicity in `δ`, vanishing at `u = 0`, evenness `u ↦ -u`, positive amplitude scale
   invariance `u ↦ c • u` (`c > 0`), and vanishing for `δ < 0` when the symmetrized `p`-Dirichlet
   energy is positive.
2. **Quadratic specialization (`normalizedFlatGradientRatio`) and comparison bridges**: the `p = 2`
   specialization together with two-sided comparison inequalities linking
   `normalizedFlatGradientRatio` and `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio`.
3. **Canonical statement (`NormalizedQuantitativePolyaSzegoStatement`)**: the positive-dimension
   (`0 < n`) scale-invariant Cianchi–Esposito–Fusco–Trombetti (2008, Theorem 1.1) quantitative
   Pólya–Szegő statement at `p = 2`, proved in `PaperLib.Analysis.Sobolev.LevelSetAlignment` for
   all `n ≥ 2`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio`
* `PaperLib.Analysis.Sobolev.NormalizedQuantitativePolyaSzegoStatement`

## Main results

* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_def`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_eq_of_essSup_ne_top`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_nonneg`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_zero`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_neg_fun`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_smul`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_neg`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_mono`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatioLp_le_one`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_def`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_eq_of_essSup_ne_top`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_nonneg`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_zero`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_neg_fun`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_smul`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_neg`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_mono`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_le_one`
* `PaperLib.Analysis.Sobolev.flatGradientRatio_le_normalizedFlatGradientRatio`
* `PaperLib.Analysis.Sobolev.normalizedFlatGradientRatio_le_flatGradientRatio_of_lt`
* `PaperLib.Analysis.Sobolev.normalizedQuantitativePolyaSzegoStatement_def`
* `PaperLib.Analysis.Sobolev.not_normalizedQuantitativePolyaSzegoStatement_zero`

## References

* A. Cianchi, L. Esposito, N. Fusco, and C. Trombetti, *A quantitative Pólya–Szegő principle*,
  J. Reine Angew. Math. **614** (2008), 153–189. DOI: `10.1515/crelle.2008.005`.
* A. Cianchi, N. Fusco, F. Maggi, and A. Pratelli, *The sharp Sobolev inequality in quantitative
  form*, J. Eur. Math. Soc. **11** (2009), no. 5, 1105–1139. DOI: `10.4171/jems/176`.
* J. E. Brothers and W. P. Ziemer, *Minimal rearrangements of Sobolev functions*,
  J. Reine Angew. Math. **384** (1988), 153–179. DOI: `10.1515/crll.1988.384.153`.
* A. Baernstein II, *Symmetrization in Analysis*, Cambridge University Press, 2019.
  DOI: `10.1017/9781139020244`.
* B. Kawohl, *Rearrangements and Convexity of Level Sets in PDE*, Lecture Notes in Math. **1150**,
  Springer, 1985. DOI: `10.1007/bfb0075060`.
-/

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter _root_.MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization
  Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### 1. Scale-Invariant `L^p` Flat-Gradient Ratio -/

section NormalizedFlatGradientLp

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- The **scale-invariant `L^p` flat-gradient ratio** of `u ∈ W^{1,p}_0(Ω)` (`1 < p < ∞`) at
dimensionless threshold `δ ∈ ℝ`:
`|{x ∈ Ω* : ‖∇u*(x)‖ ≤ δ * (∫_{Ω*} ‖∇u*‖^p / |{u ≠ 0}|)^(1/p), 0 < u*(x),
  ofReal (u*(x)) < essSup |u|}| / |{u ≠ 0}|`,
comparing `ENNReal.ofReal (u*(x))` against `essSup |u|` in `ℝ≥0∞` so essentially unbounded
functions (`essSup |u| = ∞`) are handled faithfully without `.toReal` truncation. It is invariant
under positive amplitude rescalings `u ↦ c • u` (`c > 0`), and its value at `δ = 0` equals the
relative measure of the flat plateau `{∇u* = 0}` inside `{0 < u* < essSup |u|}`. -/
public def normalizedFlatGradientRatioLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) (δ : ℝ) : ℝ :=
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let supp := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω p) x ≠ 0}
  let gradScale :=
    ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
      volume.real supp) ^ p.toReal⁻¹
  volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤ δ * gradScale ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} /
    volume.real supp

/-- Definitional formula for `normalizedFlatGradientRatioLp`. -/
public theorem normalizedFlatGradientRatioLp_def {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) (δ : ℝ) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ =
      (let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
      let supp := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω p) x ≠ 0}
      let gradScale :=
        ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
          volume.real supp) ^ p.toReal⁻¹
      volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤ δ * gradScale ∧
          0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
          ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x) <
            essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} /
        volume.real supp) := by rfl

/-- Whenever `u` is essentially bounded on `Ω` (`essSup |u| ≠ ∞`), `normalizedFlatGradientRatioLp`
reduces to comparing `u*(x)` against `(essSup |u|).toReal`. -/
public theorem normalizedFlatGradientRatioLp_eq_of_essSup_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) (δ : ℝ)
    (hM : essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ∞) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ =
      (let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
      let supp := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω p) x ≠ 0}
      let gradScale :=
        ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
          volume.real supp) ^ p.toReal⁻¹
      volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤ δ * gradScale ∧
          0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
          W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x <
            (essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal} /
        volume.real supp) := by
  rw [normalizedFlatGradientRatioLp_def]
  dsimp only
  congr 2
  ext x
  simp only [mem_sep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hpos ↦ ?_
  constructor
  · intro hlt
    by_contra hge
    rw [not_lt] at hge
    exact hlt.not_ge ((ENNReal.ofReal_toReal hM).symm.trans_le (ENNReal.ofReal_le_ofReal hge))
  · intro hlt
    rw [← ENNReal.ofReal_toReal hM]
    exact (ENNReal.ofReal_lt_ofReal_iff (hpos.trans hlt)).2 hlt

/-- The scale-invariant `L^p` flat-gradient ratio is unconditionally nonnegative. -/
public theorem normalizedFlatGradientRatioLp_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) (δ : ℝ) :
    0 ≤ normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ := by
  rw [normalizedFlatGradientRatioLp_def]
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- `normalizedFlatGradientRatioLp` vanishes identically at `u = 0`. -/
@[simp]
public theorem normalizedFlatGradientRatioLp_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (δ : ℝ) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top (0 : W1p0 volume Ω p) δ = 0 := by
  rw [normalizedFlatGradientRatioLp_def]
  have hsymm := W1p0.schwarzSymmetrization_zero (μ := volume) hΩ hp1 hp_top
  rw [hsymm]
  dsimp only
  let Ωs := symmetrizedBallOpens volume Ω
  have hval0 : W1p.value ((0 : W1p0 volume Ωs p) : W1p volume Ωs p)
      =ᵐ[volume.restrict (Ωs : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    rw [Submodule.coe_zero, W1p.value_zero]
    exact Lp.coeFn_zero ℝ p (volume.restrict (Ωs : Set (EuclideanSpace ℝ (Fin n))))
  have hnull : volume {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient ((0 : W1p0 volume Ωs p) : W1p volume Ωs p) x‖ ≤
        δ * ((∫ y in (Ωs : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient ((0 : W1p0 volume Ωs p) : W1p volume Ωs p) y‖ ^ p.toReal) /
          volume.real {y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            W1p.value ((0 : W1p0 volume Ω p) : W1p volume Ω p) y ≠ 0}) ^ p.toReal⁻¹ ∧
      0 < W1p.value ((0 : W1p0 volume Ωs p) : W1p volume Ωs p) x ∧
      ENNReal.ofReal (W1p.value ((0 : W1p0 volume Ωs p) : W1p volume Ωs p) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value ((0 : W1p0 volume Ω p) : W1p volume Ω p) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' Ωs.isOpen.measurableSet).1 hval0] with x hx
    rintro ⟨hxΩ, _, hpos, _⟩
    rw [hx hxΩ, Pi.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  rw [measureReal_def, hnull, ENNReal.toReal_zero, zero_div]

private def normalizedFlatGradientRatioLpCore {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p) (u : W1p0 volume Ω p) (δ : ℝ) : ℝ :=
  let supp := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω p) x ≠ 0}
  let gradScale :=
    ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
      volume.real supp) ^ p.toReal⁻¹
  volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤ δ * gradScale ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} /
    volume.real supp

private lemma normalizedFlatGradientRatioLp_eq_core {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) (δ : ℝ) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ =
      normalizedFlatGradientRatioLpCore (W1p0.schwarzSymmetrization hΩ hp1 hp_top u) u δ := by
  rw [normalizedFlatGradientRatioLp_def]
  rfl

private lemma value_neg_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 volume Ω p) :
    W1p.value ((-u : W1p0 volume Ω p) : W1p volume Ω p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ -W1p.value (u : W1p volume Ω p) x := by
  have h : W1p.value ((-u : W1p0 volume Ω p) : W1p volume Ω p) =
      -W1p.value (u : W1p volume Ω p) := W1p.value_neg (u : W1p volume Ω p)
  rw [h]
  exact Lp.coeFn_neg (W1p.value (u : W1p volume Ω p))

private lemma value_smul_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ) (u : W1p0 volume Ω p) :
    W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ c * W1p.value (u : W1p volume Ω p) x := by
  have h : W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p) =
      c • W1p.value (u : W1p volume Ω p) := W1p.value_smul c (u : W1p volume Ω p)
  rw [h]
  exact Lp.coeFn_smul c (W1p.value (u : W1p volume Ω p))

private lemma gradient_smul_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ) (u : W1p0 volume Ω p) :
    W1p.gradient ((c • u : W1p0 volume Ω p) : W1p volume Ω p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ c • W1p.gradient (u : W1p volume Ω p) x := by
  have h : W1p.gradient ((c • u : W1p0 volume Ω p) : W1p volume Ω p) =
      c • W1p.gradient (u : W1p volume Ω p) := W1p.gradient_smul c (u : W1p volume Ω p)
  rw [h]
  exact Lp.coeFn_smul c (W1p.gradient (u : W1p volume Ω p))

private lemma support_measureReal_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 volume Ω p) :
    volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value ((-u : W1p0 volume Ω p) : W1p volume Ω p) x ≠ 0} =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0} := by
  refine measureReal_congr (ae_eq_set.2 ⟨?_, ?_⟩) <;>
    rw [measure_eq_zero_iff_ae_notMem] <;>
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (value_neg_ae u)] with x hx
  · rintro ⟨⟨hxΩ, hne⟩, hnot⟩
    exact hnot ⟨hxΩ, by rwa [hx hxΩ, neg_ne_zero] at hne⟩
  · rintro ⟨⟨hxΩ, hne⟩, hnot⟩
    exact hnot ⟨hxΩ, by rw [hx hxΩ, neg_ne_zero]; exact hne⟩

private lemma essSup_value_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 volume Ω p) :
    essSup (fun x ↦ ENNReal.ofReal |W1p.value ((-u : W1p0 volume Ω p) : W1p volume Ω p) x|)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
      essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  essSup_congr_ae ((value_neg_ae u).mono fun _ hx ↦ by dsimp only; rw [hx, abs_neg])

private lemma normalizedFlatGradientRatioLpCore_neg_fun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p) (u : W1p0 volume Ω p) (δ : ℝ) :
    normalizedFlatGradientRatioLpCore uStar (-u) δ =
      normalizedFlatGradientRatioLpCore uStar u δ := by
  unfold normalizedFlatGradientRatioLpCore
  dsimp only
  rw [support_measureReal_neg u, essSup_value_neg u]

/-- `normalizedFlatGradientRatioLp` is invariant under negation `u ↦ -u`. -/
@[simp]
public theorem normalizedFlatGradientRatioLp_neg_fun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) (δ : ℝ) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top (-u) δ =
      normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ := by
  rw [normalizedFlatGradientRatioLp_eq_core, normalizedFlatGradientRatioLp_eq_core]
  exact (congrArg (fun w ↦ normalizedFlatGradientRatioLpCore w (-u) δ)
    (W1p0.schwarzSymmetrization_neg hΩ hp1 hp_top u)).trans
    (normalizedFlatGradientRatioLpCore_neg_fun _ u δ)

private lemma symmDecreasingRearr_const_mul {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] (μ : Measure E) (Ω : Set E) {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha_top : a ≠ ∞)
    (f : E → ℝ≥0∞) (x : E) :
    symmDecreasingRearr μ Ω (fun y ↦ a * f y) x = a * symmDecreasingRearr μ Ω f x := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_symmDecreasingRearr_iff]
  have hdiv : ∀ y : E, t < a * f y ↔ t / a < f y := fun y ↦ by
    rw [ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha_top), mul_comm]
  have hdiv' : t < a * symmDecreasingRearr μ Ω f x ↔ t / a < symmDecreasingRearr μ Ω f x := by
    rw [ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha_top), mul_comm]
  rw [hdiv', lt_symmDecreasingRearr_iff]
  simp only [hdiv]

private lemma essSup_const_mul_ennreal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha_top : a ≠ ∞) (f : α → ℝ≥0∞) :
    essSup (fun x ↦ a * f x) μ = a * essSup f μ := by
  refine le_antisymm ?_ ?_
  · exact essSup_le_of_ae_le _ ((ae_le_essSup (f := f)).mono fun _ hx ↦
      mul_le_mul_right hx a)
  · have hle : essSup f μ ≤ a⁻¹ * essSup (fun x ↦ a * f x) μ := by
      refine essSup_le_of_ae_le _ ((ae_le_essSup (f := fun x ↦ a * f x)).mono fun x hx ↦ ?_)
      have hmul := mul_le_mul_right hx a⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel ha0 ha_top, one_mul] at hmul
    calc a * essSup f μ
        ≤ a * (a⁻¹ * essSup (fun x ↦ a * f x) μ) := mul_le_mul_right hle a
      _ = essSup (fun x ↦ a * f x) μ := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 ha_top, one_mul]

private lemma symmDecreasingRearr_value_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℝ} (hc : 0 < c) (u : W1p0 volume Ω p) :
    symmDecreasingRearr volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ ENNReal.ofReal |W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p) y|) =
      fun x ↦ ENNReal.ofReal c * symmDecreasingRearr volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) y|) x := by
  have hcongr := symmDecreasingRearr_congr_ae_restrict (μ := (volume :
      Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun y ↦ ENNReal.ofReal |W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p) y|)
    (g := fun y ↦ ENNReal.ofReal c * ENNReal.ofReal |W1p.value (u : W1p volume Ω p) y|)
    Ω.isOpen.measurableSet.nullMeasurableSet
    ((value_smul_ae c u).mono fun y hy ↦ by
      dsimp only
      rw [hy, abs_mul, abs_of_pos hc, ENNReal.ofReal_mul hc.le])
  rw [hcongr]
  ext x
  exact symmDecreasingRearr_const_mul volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top _ x

private lemma schwarzSymmetrization_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {c : ℝ} (hc : 0 < c) (u : W1p0 volume Ω p) :
    W1p0.schwarzSymmetrization hΩ hp1 hp_top (c • u) =
      c • W1p0.schwarzSymmetrization hΩ hp1 hp_top u := by
  refine W1p0.schwarzSymmetrization_eq_of_value_ae hΩ hp1 hp_top (c • u) ?_
  have hval_cuStar : W1p.value ((c • W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p0 volume (symmetrizedBallOpens volume Ω) p) :
        W1p volume (symmetrizedBallOpens volume Ω) p)
      =ᵐ[volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      fun x ↦ c * W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x := by
    rw [← coe_symmetrizedBallOpens]
    exact value_smul_ae c (W1p0.schwarzSymmetrization hΩ hp1 hp_top u)
  have hrearr := symmDecreasingRearr_value_smul hc u
  filter_upwards [hval_cuStar, W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u] with x hx1 hx2
  rw [hx1, hx2, hrearr, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]

private lemma support_measureReal_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℝ} (hc : 0 < c) (u : W1p0 volume Ω p) :
    volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p) x ≠ 0} =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0} := by
  refine measureReal_congr (ae_eq_set.2 ⟨?_, ?_⟩) <;>
    rw [measure_eq_zero_iff_ae_notMem] <;>
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (value_smul_ae c u)] with x hx
  · rintro ⟨⟨hxΩ, hne⟩, hnot⟩
    exact hnot ⟨hxΩ, fun hz ↦ hne (by rw [hx hxΩ, hz, mul_zero])⟩
  · rintro ⟨⟨hxΩ, hne⟩, hnot⟩
    exact hnot ⟨hxΩ, by rw [hx hxΩ]; exact mul_ne_zero hc.ne' hne⟩

private lemma essSup_value_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℝ} (hc : 0 < c) (u : W1p0 volume Ω p) :
    essSup (fun x ↦ ENNReal.ofReal |W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p) x|)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
      ENNReal.ofReal c * essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hcongr : essSup (fun x ↦ ENNReal.ofReal
        |W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p) x|)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
      essSup (fun x ↦ ENNReal.ofReal c * ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    essSup_congr_ae ((value_smul_ae c u).mono fun _ hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos hc, ENNReal.ofReal_mul hc.le])
  rw [hcongr]
  exact essSup_const_mul_ennreal _ (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top _

private lemma integral_grad_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℝ} (hc : 0 < c) (w : W1p0 volume Ω p) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient ((c • w : W1p0 volume Ω p) : W1p volume Ω p) x‖ ^ p.toReal) =
      c ^ p.toReal * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (w : W1p volume Ω p) x‖ ^ p.toReal := by
  rw [← integral_const_mul]
  refine integral_congr_ae ((gradient_smul_ae c w).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _)]

private lemma rpow_scale_eq {c E D q : ℝ} (hc : 0 < c) (hq : 0 < q) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    ((c ^ q * E) / D) ^ q⁻¹ = c * (E / D) ^ q⁻¹ := by
  rw [mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hc.le _) (div_nonneg hE hD),
    ← Real.rpow_mul hc.le, mul_inv_cancel₀ hq.ne', Real.rpow_one]

private lemma gradScale_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_pos : 0 < p.toReal) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p)
    {c : ℝ} (hc : 0 < c) (u : W1p0 volume Ω p) :
    ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient ((c • uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p) :
            W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
        volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value ((c • u : W1p0 volume Ω p) : W1p volume Ω p) x ≠ 0}) ^ p.toReal⁻¹ =
      c * ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
        volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω p) x ≠ 0}) ^ p.toReal⁻¹ := by
  have h1 := integral_grad_smul hc uStar
  have h2 := support_measureReal_smul hc u
  have h3 := congrArg₂ (fun a b ↦ (a / b) ^ p.toReal⁻¹) h1 h2
  exact h3.trans (rpow_scale_eq hc hp_pos
    (setIntegral_nonneg (symmetrizedBallOpens volume Ω).isOpen.measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) measureReal_nonneg)

private lemma flatSet_measureReal_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : W1p0 volume Ω p) {c : ℝ} (hc : 0 < c) (δ sc : ℝ) (M : ℝ≥0∞) :
    volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        ‖W1p.gradient ((c • w : W1p0 volume Ω p) : W1p volume Ω p) x‖ ≤ δ * (c * sc) ∧
        0 < W1p.value ((c • w : W1p0 volume Ω p) : W1p volume Ω p) x ∧
        ENNReal.ofReal (W1p.value ((c • w : W1p0 volume Ω p) : W1p volume Ω p) x) <
          ENNReal.ofReal c * M} =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        ‖W1p.gradient (w : W1p volume Ω p) x‖ ≤ δ * sc ∧
        0 < W1p.value (w : W1p volume Ω p) x ∧
        ENNReal.ofReal (W1p.value (w : W1p volume Ω p) x) < M} := by
  refine measureReal_congr (ae_eq_set.2 ⟨?_, ?_⟩) <;>
    rw [measure_eq_zero_iff_ae_notMem] <;>
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (value_smul_ae c w),
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 (gradient_smul_ae c w)] with x hxv hxg
  · rintro ⟨⟨hxΩ, h1, h2, h3⟩, hnot⟩
    rw [hxg hxΩ, norm_smul, Real.norm_of_nonneg hc.le] at h1
    rw [hxv hxΩ] at h2 h3
    have h1' : ‖W1p.gradient (w : W1p volume Ω p) x‖ ≤ δ * sc :=
      (mul_le_mul_iff_right₀ hc).1 (by linarith)
    have h2' : 0 < W1p.value (w : W1p volume Ω p) x := (mul_pos_iff_of_pos_left hc).1 h2
    have h3' : ENNReal.ofReal (W1p.value (w : W1p volume Ω p) x) < M := by
      rw [ENNReal.ofReal_mul hc.le, mul_comm (ENNReal.ofReal c), mul_comm (ENNReal.ofReal c)] at h3
      exact (ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h3
    exact hnot ⟨hxΩ, h1', h2', h3'⟩
  · rintro ⟨⟨hxΩ, h1, h2, h3⟩, hnot⟩
    have h1' : ‖W1p.gradient ((c • w : W1p0 volume Ω p) : W1p volume Ω p) x‖ ≤ δ * (c * sc) := by
      rw [hxg hxΩ, norm_smul, Real.norm_of_nonneg hc.le]
      have hmul := (mul_le_mul_iff_right₀ hc).2 h1
      linarith
    have h2' : 0 < W1p.value ((c • w : W1p0 volume Ω p) : W1p volume Ω p) x := by
      rw [hxv hxΩ]; exact mul_pos hc h2
    have h3' : ENNReal.ofReal (W1p.value ((c • w : W1p0 volume Ω p) : W1p volume Ω p) x) <
        ENNReal.ofReal c * M := by
      rw [hxv hxΩ, ENNReal.ofReal_mul hc.le, mul_comm (ENNReal.ofReal c),
        mul_comm (ENNReal.ofReal c)]
      exact (ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).2 h3
    exact hnot ⟨hxΩ, h1', h2', h3'⟩

private lemma normalizedFlatGradientRatioLpCore_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_pos : 0 < p.toReal) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p)
    {c : ℝ} (hc : 0 < c) (u : W1p0 volume Ω p) (δ : ℝ) :
    normalizedFlatGradientRatioLpCore (c • uStar) (c • u) δ =
      normalizedFlatGradientRatioLpCore uStar u δ := by
  unfold normalizedFlatGradientRatioLpCore
  dsimp only
  refine congrArg₂ (· / ·) ?_ (support_measureReal_smul hc u)
  have h1 := gradScale_smul hp_pos uStar hc u
  have h2 := essSup_value_smul hc u
  have h3 := congrArg₂ (fun sc M ↦ volume.real
    {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient ((c • uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p) :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤ δ * sc ∧
      0 < W1p.value ((c • uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p) :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value ((c • uStar : W1p0 volume (symmetrizedBallOpens volume Ω) p) :
        W1p volume (symmetrizedBallOpens volume Ω) p) x) < M}) h1 h2
  exact h3.trans (flatSet_measureReal_smul uStar hc δ _ _)

/-- **Positive amplitude scale invariance**: for every `1 < p < ∞` and `c > 0`,
`normalizedFlatGradientRatioLp` is invariant under rescaling `u ↦ c • u`. -/
public theorem normalizedFlatGradientRatioLp_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {c : ℝ} (hc : 0 < c) (u : W1p0 volume Ω p) (δ : ℝ) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top (c • u) δ =
      normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ := by
  rw [normalizedFlatGradientRatioLp_eq_core, normalizedFlatGradientRatioLp_eq_core]
  exact (congrArg (fun w ↦ normalizedFlatGradientRatioLpCore w (c • u) δ)
    (schwarzSymmetrization_smul hΩ hp1 hp_top hc u)).trans
    (normalizedFlatGradientRatioLpCore_smul (ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top)
      _ hc u δ)

private lemma measureReal_support_pos_of_integral_grad_pos {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p)
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω p) x ≠ 0} := by
  set supp := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω p) x ≠ 0}
  refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun hD0 ↦ ?_)
  have hD_fin : volume supp ≠ ∞ := ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
  have hD_zero : volume supp = 0 := (ENNReal.toReal_eq_zero_iff _).1 hD0 |>.resolve_right hD_fin
  have hu_ae0 : W1p.value (u : W1p volume Ω p)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value ((0 : W1p0 volume Ω p) : W1p volume Ω p) := by
    have h0 : W1p.value ((0 : W1p0 volume Ω p) : W1p volume Ω p)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
      rw [Submodule.coe_zero, W1p.value_zero]
      exact Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    have hu0 : W1p.value (u : W1p volume Ω p)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
      change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (u : W1p volume Ω p) x = 0
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD_zero] with x hx hxΩ
      by_contra hne
      exact hx ⟨hxΩ, hne⟩
    exact hu0.trans h0.symm
  have huStar0 : W1p0.schwarzSymmetrization hΩ hp1 hp_top u = 0 := by
    refine W1p0.schwarzSymmetrization_eq_of_value_ae hΩ hp1 hp_top u ?_
    have hcongr := symmDecreasingRearr_congr_ae_restrict (μ := (volume :
        Measure (EuclideanSpace ℝ (Fin n))))
      (f := fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) y|)
      (g := fun y ↦ ENNReal.ofReal |W1p.value ((0 : W1p0 volume Ω p) : W1p volume Ω p) y|)
      Ω.isOpen.measurableSet.nullMeasurableSet (hu_ae0.mono fun _ hy ↦ by dsimp only; rw [hy])
    rw [hcongr]
    simpa only [W1p0.schwarzSymmetrization_zero] using
      W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top (0 : W1p0 volume Ω p)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hE0 : (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) = 0 := by
    rw [huStar0, Submodule.coe_zero, W1p.gradient_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) p
      (volume.restrict (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))]
      with x hx
    rw [hx, Pi.zero_apply, norm_zero, Real.zero_rpow hp_pos.ne', Pi.zero_apply]
  exact hE.ne' hE0

/-- For strictly negative thresholds `δ < 0`, `normalizedFlatGradientRatioLp` vanishes whenever
the symmetrized `p`-Dirichlet energy is positive. -/
public theorem normalizedFlatGradientRatioLp_neg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) {δ : ℝ} (hδ : δ < 0)
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ = 0 := by
  rw [normalizedFlatGradientRatioLp_def]
  dsimp only
  have hD_pos := measureReal_support_pos_of_integral_grad_pos hΩ hp1 hp_top u hE
  have hsc_pos : 0 < ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0}) ^ p.toReal⁻¹ :=
    Real.rpow_pos_of_pos (div_pos hE hD_pos) _
  have hempty : {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤
          δ * ((∫ y in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
              W1p volume (symmetrizedBallOpens volume Ω) p) y‖ ^ p.toReal) /
            volume.real {y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
              W1p.value (u : W1p volume Ω p) y ≠ 0}) ^ p.toReal⁻¹ ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = ∅ := by
    ext x
    simp only [mem_sep_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, hle, _, _⟩
    exact not_lt.2 (hle.trans' (norm_nonneg _)) (mul_neg_of_neg_of_pos hδ hsc_pos)
  rw [hempty, measureReal_empty, zero_div]

/-- `normalizedFlatGradientRatioLp` is monotone in the threshold `δ`. -/
@[gcongr]
public theorem normalizedFlatGradientRatioLp_mono {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ₁ ≤
      normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ₂ := by
  rw [normalizedFlatGradientRatioLp_def, normalizedFlatGradientRatioLp_def]
  dsimp only
  have hsc_nn : 0 ≤ ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) /
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0}) ^ p.toReal⁻¹ :=
    Real.rpow_nonneg (div_nonneg
      (setIntegral_nonneg (symmetrizedBallOpens volume Ω).isOpen.measurableSet
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) measureReal_nonneg) _
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  refine measureReal_mono (fun _ hx ↦
    ⟨hx.1, hx.2.1.trans (mul_le_mul_of_nonneg_right hδ hsc_nn), hx.2.2⟩) ?_
  exact ((measure_mono (sep_subset _ _)).trans_lt
    (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top).ne

/-- The scale-invariant `L^p` flat-gradient ratio is unconditionally at most `1`. -/
public theorem normalizedFlatGradientRatioLp_le_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume Ω p) (δ : ℝ) :
    normalizedFlatGradientRatioLp hΩ hp1 hp_top u δ ≤ 1 := by
  rw [normalizedFlatGradientRatioLp_def]
  dsimp only
  set uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  set D := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω p) x ≠ 0}
  have hD_fin : volume D ≠ ∞ := ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
  have hequi := W1p0.equimeasurable_schwarzSymmetrization hΩ hp1 hp_top u
  rw [equimeasurable_iff] at hequi
  have hzero := hequi 0
  have hS_le : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤
        δ * ((∫ y in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) y‖ ^ p.toReal) /
          volume.real D) ^ p.toReal⁻¹ ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} ≤
      volume D := by
    have hsub : {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ≤
          δ * ((∫ y in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) y‖ ^ p.toReal) /
            volume.real D) ^ p.toReal⁻¹ ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
        ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x) <
          essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) y|)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} ⊆
        {x | 0 < ‖W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ₑ} ∩
          symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
      ⟨by rw [mem_ofPred_eq, eNorm_pos]; exact hx.2.2.1.ne',
        coe_symmetrizedBallOpens volume Ω ▸ hx.1⟩
    have hvol2 : volume ({x | 0 < ‖W1p.value (uStar :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ₑ} ∩
          symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
        volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))
          {x | 0 < ‖W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ₑ} := by
      rw [Measure.restrict_apply' (measurableSet_symmetrizedBall volume _)]
    have hvol3 : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
          {y | 0 < ‖W1p.value (u : W1p volume Ω p) y‖ₑ} = volume D := by
      rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
      congr 1; ext y; simp [D, eNorm_pos, and_comm]
    exact (measure_mono hsub).trans (hvol2.trans (hzero.trans hvol3)).le
  exact div_le_one_of_le₀ (ENNReal.toReal_mono hD_fin hS_le) measureReal_nonneg

end NormalizedFlatGradientLp

/-! ### 2. Quadratic (`p = 2`) Specialization and Comparison Bridges -/

section NormalizedFlatGradient

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private abbrev schwarzSymmTwo
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) :
    W1p0 volume (symmetrizedBallOpens volume Ω) 2 :=
  @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
    volume _ Ω 2 ⟨by norm_num⟩ hΩ ENNReal.one_lt_two ENNReal.ofNat_ne_top u

private lemma schwarzSymmTwo_congr
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₁ : (1 : ℝ≥0∞) < 2} {q₁ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) :
    @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f hΩ p₁ q₁ u = schwarzSymmTwo hΩ u := rfl

/-- The **quadratic (`p = 2`) scale-invariant flat-gradient ratio** of `u ∈ W^{1,2}_0(Ω)` at
dimensionless threshold `δ ∈ ℝ`, defined as the `p = 2` specialization of
`normalizedFlatGradientRatioLp`:
`|{x ∈ Ω* : ‖∇u*(x)‖ ≤ δ * √(∫_{Ω*} ‖∇u*‖² / |{u ≠ 0}|), 0 < u*(x), ofReal (u*(x)) < essSup |u|}|
  / |{u ≠ 0}|`. -/
public def normalizedFlatGradientRatio
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) : ℝ :=
  @normalizedFlatGradientRatioLp n Ω 2 ⟨by norm_num⟩ hΩ ENNReal.one_lt_two ENNReal.ofNat_ne_top u δ

/-- Definitional formula for `normalizedFlatGradientRatio` in quadratic (`Real.sqrt` / `^ 2`)
form. -/
public theorem normalizedFlatGradientRatio_def
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) :
    normalizedFlatGradientRatio hΩ u δ =
      (let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
      let supp := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
      let gradScale := Real.sqrt
        ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) /
          volume.real supp)
      volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ≤ δ * gradScale ∧
          0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
          ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
            essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} /
        volume.real supp) := by
  unfold normalizedFlatGradientRatio
  rw [normalizedFlatGradientRatioLp_def]
  dsimp only
  simp_rw [schwarzSymmTwo_congr hΩ u, ENNReal.toReal_ofNat, Real.rpow_two,
    inv_eq_one_div, ← Real.sqrt_eq_rpow]

/-- Whenever `u` is essentially bounded on `Ω` (`essSup |u| ≠ ∞`), `normalizedFlatGradientRatio`
reduces to comparing `u*(x)` against `(essSup |u|).toReal`. -/
public theorem normalizedFlatGradientRatio_eq_of_essSup_ne_top
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ)
    (hM : essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ∞) :
    normalizedFlatGradientRatio hΩ u δ =
      (let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
      let supp := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
      let gradScale := Real.sqrt
        ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) /
          volume.real supp)
      volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ≤ δ * gradScale ∧
          0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
          W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x <
            (essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal} /
        volume.real supp) := by
  unfold normalizedFlatGradientRatio
  rw [normalizedFlatGradientRatioLp_eq_of_essSup_ne_top hΩ _ _ u δ hM]
  dsimp only
  simp_rw [schwarzSymmTwo_congr hΩ u, ENNReal.toReal_ofNat, Real.rpow_two,
    inv_eq_one_div, ← Real.sqrt_eq_rpow]

/-- The quadratic scale-invariant flat-gradient ratio is unconditionally nonnegative. -/
public theorem normalizedFlatGradientRatio_nonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) :
    0 ≤ normalizedFlatGradientRatio hΩ u δ :=
  @normalizedFlatGradientRatioLp_nonneg n Ω 2 ⟨by norm_num⟩ hΩ _ _ u δ

/-- `normalizedFlatGradientRatio` vanishes identically at `u = 0`. -/
@[simp]
public theorem normalizedFlatGradientRatio_zero
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (δ : ℝ) :
    normalizedFlatGradientRatio hΩ (0 : W1p0 volume Ω 2) δ = 0 :=
  @normalizedFlatGradientRatioLp_zero n Ω 2 ⟨by norm_num⟩ hΩ _ _ δ

/-- `normalizedFlatGradientRatio` is invariant under negation `u ↦ -u`. -/
@[simp]
public theorem normalizedFlatGradientRatio_neg_fun
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) :
    normalizedFlatGradientRatio hΩ (-u) δ = normalizedFlatGradientRatio hΩ u δ :=
  @normalizedFlatGradientRatioLp_neg_fun n Ω 2 ⟨by norm_num⟩ hΩ _ _ u δ

/-- `normalizedFlatGradientRatio` is invariant under positive amplitude rescaling `u ↦ c • u`. -/
public theorem normalizedFlatGradientRatio_smul
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {c : ℝ} (hc : 0 < c)
    (u : W1p0 volume Ω 2) (δ : ℝ) :
    normalizedFlatGradientRatio hΩ (c • u) δ = normalizedFlatGradientRatio hΩ u δ :=
  @normalizedFlatGradientRatioLp_smul n Ω 2 ⟨by norm_num⟩ hΩ _ _ c hc u δ

/-- For strictly negative thresholds `δ < 0`, `normalizedFlatGradientRatio` vanishes whenever
the symmetrized Dirichlet energy is positive. -/
public theorem normalizedFlatGradientRatio_neg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) {δ : ℝ}
    (hδ : δ < 0)
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) :
    normalizedFlatGradientRatio hΩ u δ = 0 := by
  have hE' : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (schwarzSymmTwo hΩ u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ (2 : ℝ≥0∞).toReal := by
    simpa only [schwarzSymmTwo_congr hΩ u, ENNReal.toReal_ofNat, Real.rpow_two] using hE
  exact @normalizedFlatGradientRatioLp_neg n Ω 2 ⟨by norm_num⟩ hΩ _ _ u δ hδ hE'

/-- `normalizedFlatGradientRatio` is monotone in the threshold `δ`. -/
@[gcongr]
public theorem normalizedFlatGradientRatio_mono
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    normalizedFlatGradientRatio hΩ u δ₁ ≤ normalizedFlatGradientRatio hΩ u δ₂ :=
  @normalizedFlatGradientRatioLp_mono n Ω 2 ⟨by norm_num⟩ hΩ _ _ u δ₁ δ₂ hδ

/-- The quadratic scale-invariant flat-gradient ratio is unconditionally at most `1`. -/
public theorem normalizedFlatGradientRatio_le_one
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) :
    normalizedFlatGradientRatio hΩ u δ ≤ 1 :=
  @normalizedFlatGradientRatioLp_le_one n Ω 2 ⟨by norm_num⟩ hΩ _ _ u δ

/-- Comparison from `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio` to
`normalizedFlatGradientRatio`. -/
public theorem flatGradientRatio_le_normalizedFlatGradientRatio
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) :
    flatGradientRatio hΩ u
        (δ * Real.sqrt
          ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
              volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) /
            volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
              W1p.value (u : W1p volume Ω 2) x ≠ 0})) ≤
      normalizedFlatGradientRatio hΩ u δ := by
  dsimp only [flatGradientRatio]
  rw [normalizedFlatGradientRatio_def]
  dsimp only
  simp_rw [schwarzSymmTwo_congr hΩ u]
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  refine measureReal_mono (fun x hx ↦ ⟨hx.1, hx.2.1.le, hx.2.2⟩) ?_
  exact ((measure_mono (sep_subset _ _)).trans_lt
    (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top).ne

/-- Comparison from `normalizedFlatGradientRatio` to
`PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio` whenever `essSup |u| ≠ ∞` and
`δ * scale < η`. -/
public theorem normalizedFlatGradientRatio_le_flatGradientRatio_of_lt
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) {δ η : ℝ}
    (hM : essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ∞)
    (hlt : δ * Real.sqrt
      ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
          volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) /
        volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0}) < η) :
    normalizedFlatGradientRatio hΩ u δ ≤ flatGradientRatio hΩ u η := by
  rw [normalizedFlatGradientRatio_eq_of_essSup_ne_top hΩ u δ hM,
    flatGradientRatio_eq_of_essSup_ne_top hΩ u η hM]
  dsimp only
  simp_rw [schwarzSymmTwo_congr hΩ u] at hlt ⊢
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  refine measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.1.trans_lt hlt, hx.2.2⟩) ?_
  exact ((measure_mono (sep_subset _ _)).trans_lt
    (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top).ne

end NormalizedFlatGradient

/-! ### 3. Canonical Scale-Invariant Quantitative Pólya–Szegő Statement -/

section CanonicalStatement

/-- Scale-invariant Cianchi–Esposito–Fusco–Trombetti (2008) quantitative Pólya–Szegő inequality
in positive dimension `n > 0` for `p = 2`: `0 < n` and there exist `r, s, C > 0` depending only
on `n` such that for every bounded open `Ω ⊆ ℝⁿ` and `u ∈ W^{1,2}_0(Ω)` with positive support
measure and positive symmetrized Dirichlet energy,
`schwarzL1Distance hΩ u / (|{u ≠ 0}|^(1/n + 1/2) * ‖∇u*‖₂) ≤
  C * (normalizedFlatGradientRatio hΩ u (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +
    polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s`.
The leading condition `0 < n` excludes the degenerate `n = 0` case where `(n : ℝ)⁻¹` is undefined.
This statement is proved for all `n ≥ 2` in `PaperLib.Analysis.Sobolev.LevelSetAlignment`. -/
public def NormalizedQuantitativePolyaSzegoStatement (n : ℕ) : Prop :=
  0 < n ∧
  ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
    ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (u : W1p0 volume Ω 2),
      0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} →
      0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
          volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 →
      schwarzL1Distance hΩ u /
        (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            W1p.value (u : W1p volume Ω 2) x ≠ 0} ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
              volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)) ≤
        C * (normalizedFlatGradientRatio hΩ u
            (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +
          polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s

/-- Definitional equality for `NormalizedQuantitativePolyaSzegoStatement`. -/
public theorem normalizedQuantitativePolyaSzegoStatement_def (n : ℕ) :
    NormalizedQuantitativePolyaSzegoStatement n =
      (0 < n ∧
      ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
        ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
          (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2),
          0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            W1p.value (u : W1p volume Ω 2) x ≠ 0} →
          0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
              volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 →
          schwarzL1Distance hΩ u /
            (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
                W1p.value (u : W1p volume Ω 2) x ≠ 0} ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
              Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
                ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
                  volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
                  W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)) ≤
            C * (normalizedFlatGradientRatio hΩ u
                (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +
              polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s) := by rfl

/-- The degenerate `n = 0` case is excluded from `NormalizedQuantitativePolyaSzegoStatement`. -/
@[simp]
public theorem not_normalizedQuantitativePolyaSzegoStatement_zero :
    ¬ NormalizedQuantitativePolyaSzegoStatement 0 := by
  rw [normalizedQuantitativePolyaSzegoStatement_def]
  exact fun h ↦ lt_irrefl 0 h.1

end CanonicalStatement

/-! ### 4. Planar Radial Examples -/

section PlanarExamples

-- Unit-disk torsion stress example on `B(0, 1) ⊆ ℝ²`: nonzero, nonnegative a.e., zero deficit,
-- zero `L¹` symmetrization distance, and quadratic bound on `normalizedFlatGradientRatio`.
example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 1
    let u : W1p0 volume Ω 2 := PDE.torsionStressFunction hΩ
    u ≠ 0 ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        W1p.value (u : W1p volume Ω 2)) ∧
      polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
      schwarzL1DistanceNonneg hΩ u = 0 ∧
      ∀ δ : ℝ, 0 ≤ δ →
        normalizedFlatGradientRatio hΩ u δ ≤
          4 * ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
            ‖W1p.gradient (schwarzSymmTwo hΩ u :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) /
            volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
              W1p.value (u : W1p volume Ω 2) x ≠ 0}) * δ ^ 2 := by
  obtain ⟨hne, hnn, -, hdef, hdist, hflat⟩ := torsionStress_unitDisk_polyaSzego
  refine ⟨hne, hnn, hdef, hdist, fun δ hδ ↦ ?_⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 1
  let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 1
  let u : W1p0 volume Ω 2 := PDE.torsionStressFunction hΩ
  let ratio := (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖W1p.gradient (schwarzSymmTwo hΩ u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) /
    volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0}
  have hratio_nn : 0 ≤ ratio := div_nonneg
    (setIntegral_nonneg (symmetrizedBallOpens volume Ω).isOpen.measurableSet
      fun _ _ ↦ sq_nonneg _) measureReal_nonneg
  have hM : essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≠ ∞ := by
    rw [congrArg (essSup _) (congrArg volume.restrict (PDE.coe_ballOpen 0 1))]
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le (ENNReal.ofReal (1 / 4)) ?_)
    filter_upwards [PDE.value_torsionStressFunction_ball_ae (d := 2)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one, ae_restrict_mem measurableSet_ball] with x hx hxb
    refine ENNReal.ofReal_le_ofReal ?_
    have hle1 : ‖x‖ ^ 2 ≤ 1 := by
      have := mem_ball_zero_iff.1 hxb; nlinarith [norm_nonneg x]
    rw [hx, sub_zero, one_pow, show (2 : ℝ) * (2 : ℕ) = 4 by norm_num, abs_of_nonneg (by linarith)]
    linarith [sq_nonneg ‖x‖]
  have hle_eps : ∀ ε > 0, normalizedFlatGradientRatio hΩ u δ ≤ 4 * (δ * Real.sqrt ratio + ε) ^ 2 :=
    fun ε hε ↦ (normalizedFlatGradientRatio_le_flatGradientRatio_of_lt hΩ u hM
      (by
        have hlt := lt_add_of_pos_right (δ * Real.sqrt ratio) hε
        simpa only [schwarzSymmTwo_congr hΩ u] using hlt)).trans (hflat _ (by positivity))
  have htend : Tendsto (fun ε : ℝ ↦ 4 * (δ * Real.sqrt ratio + ε) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * (δ * Real.sqrt ratio + 0) ^ 2)) :=
    (((continuous_const.add continuous_id).pow 2).const_mul 4).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim := ge_of_tendsto htend
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hle_eps ε hε)
  calc normalizedFlatGradientRatio hΩ u δ
      ≤ 4 * (δ * Real.sqrt ratio + 0) ^ 2 := hlim
    _ = 4 * ratio * δ ^ 2 := by rw [add_zero, mul_pow, Real.sq_sqrt hratio_nn]; ring

-- Positive-plateau example on `B(0, 2) ⊆ ℝ²`: radial plateau function with `polyaSzegoDeficit = 0`,
-- positive support measure, and strictly positive `normalizedFlatGradientRatio` for all `δ > 0`.
example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 2
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 2
    ∃ u : W1p0 volume Ω 2,
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        W1p.value (u : W1p volume Ω 2)) ∧
      0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} ∧
      polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
      ∀ δ : ℝ, 0 < δ →
        0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ‖W1p.gradient (schwarzSymmTwo hΩ u :
            W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 →
        0 < normalizedFlatGradientRatio hΩ u δ := by
  obtain ⟨u, hnn, hsupp, hdef, hpos⟩ := exists_radialPlateau_positive_flatGradientRatio
  refine ⟨u, hnn, hsupp, hdef, fun δ hδ hE ↦ ?_⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 2
  let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 2
  have hsc_pos : 0 < Real.sqrt
      ((∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖W1p.gradient (schwarzSymmTwo hΩ u :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) /
        volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0}) :=
    Real.sqrt_pos.2 (div_pos hE hsupp)
  have hcmp := flatGradientRatio_le_normalizedFlatGradientRatio hΩ u δ
  simp_rw [schwarzSymmTwo_congr hΩ u] at hcmp
  exact (hpos _ (mul_pos hδ hsc_pos)).trans_le hcmp

end PlanarExamples

end PaperLib.Analysis.Sobolev

end
