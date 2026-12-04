module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# One-Dimensional Finite-Interval Structure of Sets of Finite Perimeter

Finite-interval calculus and structure theory for Lebesgue null-measurable subsets `E ⊆ ℝ` with
`volume E < ⊤` and `perimeter volume ⊤ E < ⊤`:

1. **Finite disjoint unions of open intervals**: for `U = ⋃ i : Fin m, Set.Ioo (a i) (b i)` with
   `a i < b i` and `b i < a j` (`i < j`), establishes exact formulas for `volume`
   (`MeasureTheory.volume_iUnion_Ioo_eq`), distributional `variationMeasure`
   (`MeasureTheory.variationMeasure_iUnion_Ioo`), global `perimeter`
   (`MeasureTheory.perimeter_iUnion_Ioo`), `reducedBoundary`
   (`MeasureTheory.reducedBoundary_iUnion_Ioo`), `outerNormal` (`-1` at `a i`, `1` at `b i`),
   and jump Fundamental Theorem of Calculus identities
   (`MeasureTheory.integral_iUnion_Ioo_deriv_of_contDiff`,
   `MeasureTheory.integral_iUnion_Ioo_deriv`,
   `MeasureTheory.integral_iUnion_Ioo_deriv_eq_integral_outerNormal`).
2. **Converse interval representation and equivalence**: proves that every null-measurable `E ⊆ ℝ`
   with `volume E < ⊤` and `perimeter volume ⊤ E < ⊤` agrees almost everywhere with such a finite
   disjoint union (`MeasureTheory.exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top`), yielding the
   characterization `MeasureTheory.perimeter_lt_top_iff_exists_ae_eq_iUnion_Ioo`, finiteness and
   even cardinality of `reducedBoundary`
   (`MeasureTheory.finite_reducedBoundary_of_perimeter_lt_top`,
   `MeasureTheory.even_ncard_reducedBoundary_of_perimeter_lt_top`,
   `MeasureTheory.perimeter_eq_ncard_reducedBoundary_of_perimeter_lt_top`), and half-cardinality of
   the `±1` normal strata (`MeasureTheory.ncard_reducedBoundary_outerNormal_eq_neg_one`,
   `MeasureTheory.ncard_reducedBoundary_outerNormal_eq_one`).

## Main declarations

- `MeasureTheory.disjoint_range_iUnion_Ioo`, `MeasureTheory.volume_iUnion_Ioo_eq`,
  `MeasureTheory.integral_iUnion_Ioo_deriv_of_contDiff`, `MeasureTheory.integral_iUnion_Ioo_deriv`,
  `MeasureTheory.integral_divergenceCLM_mul_indicator_iUnion_Ioo`,
  `MeasureTheory.exists_testFunction_eq_on_finset`: endpoint disjointness, Lebesgue measure, jump
  FTC identities, and smooth test-function interpolation on finite sets.
- `MeasureTheory.variationMeasure_iUnion_Ioo`, `MeasureTheory.perimeter_iUnion_Ioo`,
  `MeasureTheory.tendsto_setAverage_isolated_atom`, `MeasureTheory.reducedBoundary_iUnion_Ioo`,
  `MeasureTheory.finite_reducedBoundary_iUnion_Ioo`,
  `MeasureTheory.ncard_reducedBoundary_iUnion_Ioo`,
  `MeasureTheory.count_reducedBoundary_iUnion_Ioo`, `MeasureTheory.outerNormal_iUnion_Ioo_left`,
  `MeasureTheory.outerNormal_iUnion_Ioo_right`,
  `MeasureTheory.integral_iUnion_Ioo_deriv_eq_integral_outerNormal`: exact variation measure,
  perimeter `2 * m`, reduced boundary, unit outer normals `±1`, and boundary jump FTC for finite
  interval unions.
- `MeasureTheory.reducedBoundary_eq_of_ae_eq_iUnion_Ioo`,
  `MeasureTheory.outerNormal_left_of_ae_eq_iUnion_Ioo`,
  `MeasureTheory.outerNormal_right_of_ae_eq_iUnion_Ioo`,
  `MeasureTheory.filter_outerNormal_of_ae_eq_iUnion_Ioo`,
  `MeasureTheory.ncard_reducedBoundary_outerNormal_eq_neg_one_of_ae_eq`,
  `MeasureTheory.ncard_reducedBoundary_outerNormal_eq_one_of_ae_eq`: transfer of reduced boundary
  and normal strata across almost-everywhere interval representations.
- `MeasureTheory.exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top`,
  `MeasureTheory.finite_reducedBoundary_of_perimeter_lt_top`,
  `MeasureTheory.even_ncard_reducedBoundary_of_perimeter_lt_top`,
  `MeasureTheory.perimeter_eq_ncard_reducedBoundary_of_perimeter_lt_top`,
  `MeasureTheory.ncard_reducedBoundary_outerNormal_eq_neg_one`,
  `MeasureTheory.ncard_reducedBoundary_outerNormal_eq_one`,
  `MeasureTheory.perimeter_lt_top_iff_exists_ae_eq_iUnion_Ioo`: converse finite-interval
  representation, even reduced-boundary cardinality, normal-stratum counts, and equivalence with
  finite perimeter.
-/

@[expose] public section

open Filter MeasureTheory TauCeti Metric Module Set TopologicalSpace TestFunction
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Part 1: Finite Disjoint Unions of Bounded Open Intervals -/

section FiniteIntervalUnion

private lemma strictMono_left_of_lt {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) : StrictMono a :=
  fun i j hij => (hab i).trans (hba i j hij)

private lemma strictMono_right_of_lt {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) : StrictMono b :=
  fun i j hij => (hba i j hij).trans (hab j)

/-- The sets of left and right endpoints of strictly ordered disjoint intervals are disjoint. -/
theorem disjoint_range_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    Disjoint (Set.range a) (Set.range b) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((hab i).trans ((hba i j hij).trans (hab j))).ne hj.symm
  · exact (hab i).ne hj.symm
  · exact (hba j i hji).ne hj

private lemma pairwiseDisjoint_Ioo_of_lt {m : ℕ} {a b : Fin m → ℝ}
    (hba : ∀ i j, i < j → b i < a j) :
    Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := fun i j hij => by
  rcases lt_or_gt_of_ne hij with hlt | hgt <;> rw [Set.disjoint_left] <;> intro x hxi hxj
  · linarith [hxi.2, hxj.1, hba i j hlt]
  · linarith [hxi.1, hxj.2, hba j i hgt]

/-- The Lebesgue measure of `⋃ i : Fin m, Set.Ioo (a i) (b i)` equals
`∑ i, ENNReal.ofReal (b i - a i)`. -/
theorem volume_iUnion_Ioo_eq {m : ℕ} {a b : Fin m → ℝ} (hba : ∀ i j, i < j → b i < a j) :
    volume (⋃ i : Fin m, Ioo (a i) (b i)) = ∑ i : Fin m, ENNReal.ofReal (b i - a i) := by
  rw [measure_iUnion (pairwiseDisjoint_Ioo_of_lt hba) fun _ => measurableSet_Ioo]
  simp only [tsum_fintype, Real.volume_Ioo]

private lemma volume_iUnion_Ioo_lt_top {m : ℕ} {a b : Fin m → ℝ} (hba : ∀ i j, i < j → b i < a j) :
    volume (⋃ i : Fin m, Ioo (a i) (b i)) < ⊤ := by
  rw [volume_iUnion_Ioo_eq hba]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

/-- **Jump FTC identity for `C¹_c` functions.** Integrating `deriv φ` over a finite disjoint union
`⋃ i : Fin m, Set.Ioo (a i) (b i)` yields `∑ i, (φ (b i) - φ (a i))`. -/
theorem integral_iUnion_Ioo_deriv_of_contDiff {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    ∫ t in ⋃ i : Fin m, Ioo (a i) (b i), deriv φ t = ∑ i : Fin m, (φ (b i) - φ (a i)) := by
  have hd : Integrable (deriv φ) volume :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcφ.deriv
  rw [integral_iUnion (fun _ => measurableSet_Ioo) (pairwiseDisjoint_Ioo_of_lt hba) hd.integrableOn,
    tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab i).le]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.differentiable one_ne_zero x)
    ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)

/-- **Jump FTC identity for test functions.** For `φ : 𝓓((⊤ : Opens ℝ), ℝ)` and
`U = ⋃ i : Fin m, Set.Ioo (a i) (b i)`, `∫ t in U, deriv φ t = ∑ i, (φ (b i) - φ (a i))`. -/
theorem integral_iUnion_Ioo_deriv {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ t in ⋃ i : Fin m, Ioo (a i) (b i), deriv (φ : ℝ → ℝ) t =
      ∑ i : Fin m, (φ (b i) - φ (a i)) :=
  integral_iUnion_Ioo_deriv_of_contDiff hab hba (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

/-- Distributional divergence pairing against the indicator of
`⋃ i : Fin m, Set.Ioo (a i) (b i)`. -/
theorem integral_divergenceCLM_mul_indicator_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ t, divergenceCLM φ t * (⋃ i : Fin m, Ioo (a i) (b i)).indicator 1 t =
      ∑ i : Fin m, (φ (b i) - φ (a i)) := by
  simp_rw [divergenceCLM_apply_eq_deriv, ← indicator_mul_right, Pi.one_apply, mul_one]
  rw [integral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioo)]
  exact integral_iUnion_Ioo_deriv hab hba φ

private lemma exists_dist_sep_finset (pts : Finset ℝ) (x : ℝ) :
    ∃ δ > 0, ∀ q ∈ pts, q ≠ x → δ < dist x q := by
  let others := pts.erase x; by_cases hoth : others = ∅
  · exact ⟨1, one_pos, fun q hq hqx => absurd
      (by have hm : q ∈ others := Finset.mem_erase.mpr ⟨hqx, hq⟩; rwa [hoth] at hm)
      (Finset.notMem_empty _)⟩
  · have hne : others.Nonempty := Finset.nonempty_iff_ne_empty.mpr hoth
    have hd : 0 < others.inf' hne (fun q => dist x q) :=
      (Finset.lt_inf'_iff hne).mpr fun q hq => dist_pos.mpr (Finset.ne_of_mem_erase hq).symm
    exact ⟨others.inf' hne (fun q => dist x q) / 2, half_pos hd, fun q hq hqx =>
      (half_lt_self hd).trans_le
        (Finset.inf'_le (fun q => dist x q) (Finset.mem_erase.mpr ⟨hqx, hq⟩))⟩

/-- Given a finite set `S ⊆ (V : Set ℝ)` and values `w : ℝ → ℝ` with `|w p| ≤ 1` on `S`,
there exists a smooth compactly supported test function `φ : 𝓓(V, ℝ)` with `‖φ x‖ ≤ 1`
everywhere and `φ p = w p` for all `p ∈ S`. -/
theorem exists_testFunction_eq_on_finset {V : Opens ℝ} (S : Finset ℝ)
    (hSV : ∀ p ∈ S, p ∈ (V : Set ℝ)) (w : ℝ → ℝ) (hw : ∀ p ∈ S, |w p| ≤ 1) :
    ∃ φ : 𝓓(V, ℝ), (∀ x, ‖φ x‖ ≤ 1) ∧ (∀ p ∈ S, φ p = w p) := by
  classical
  have hsep : ∀ p ∈ S, ∃ δ > 0, closedBall p δ ⊆ (V : Set ℝ) ∧
      ∀ q ∈ S, q ≠ p → δ ≤ dist p q / 2 := fun p hp => by
    obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.isOpen_iff.mp V.isOpen p (hSV p hp)
    obtain ⟨δ₁, hδ₁, hmiss⟩ := exists_dist_sep_finset S p
    exact ⟨min (r₀ / 2) (δ₁ / 2), lt_min (half_pos hr₀) (half_pos hδ₁),
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀))).trans hr₀V,
      fun q hq hqp => (min_le_right _ _).trans (by linarith [hmiss q hq hqp])⟩
  choose! δ hδ_pos hδ_V hδ_dist using hsep
  let θ (p : ℝ) (hp : p ∈ S) : ContDiffBump p :=
    ⟨δ p / 2, δ p, half_pos (hδ_pos p hp), half_lt_self (hδ_pos p hp)⟩
  let term (p x : ℝ) : ℝ := if hp : p ∈ S then w p * (θ p hp) x else 0
  let fn : ℝ → ℝ := fun x => ∑ p ∈ S, term p x
  have hfn_supp : Function.support fn ⊆ ⋃ p ∈ S, closedBall p (δ p) := fun x hx => by
    by_contra hnot; refine hx (Finset.sum_eq_zero fun p hp => ?_)
    dsimp [term]; rw [dite_eq_left hp, mul_eq_zero]; right; by_contra hne
    exact hnot (mem_iUnion₂.mpr ⟨p, hp, ball_subset_closedBall
      ((θ p hp).support_eq ▸ (hne : x ∈ Function.support (θ p hp)))⟩)
  have hK : IsCompact (⋃ p ∈ S, closedBall p (δ p)) :=
    S.isCompact_biUnion fun p _ => isCompact_closedBall p (δ p)
  let φ : 𝓓(V, ℝ) := ⟨fn, ContDiff.sum fun p _ => by
      by_cases hp : p ∈ S
      · simp only [term, dite_eq_left hp]; exact contDiff_const.mul (θ p hp).contDiff
      · simp only [term, dite_eq_right hp]; exact contDiff_const,
    hK.of_isClosed_subset isClosed_closure (closure_minimal hfn_supp hK.isClosed),
    (closure_minimal hfn_supp hK.isClosed).trans (iUnion₂_subset hδ_V)⟩
  have hterm_out {p q x : ℝ} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
      (hxq : x ∈ ball q (δ q)) : term p x = 0 := by
    dsimp [term]; rw [dite_eq_left hp, mul_eq_zero]; right; by_contra hne
    have hm : x ∈ ball p (δ p) := (θ p hp).support_eq ▸ (hne : x ∈ Function.support (θ p hp))
    linarith [dist_triangle p x q, mem_ball.mp hm, mem_ball.mp hxq,
      hδ_dist p hp q hq hpq.symm, dist_comm q p ▸ hδ_dist q hq p hp hpq, dist_comm p x]
  refine ⟨φ, fun x => ?_, fun p hp => ?_⟩
  · change |fn x| ≤ 1; by_cases hbx : ∃ p ∈ S, x ∈ ball p (δ p)
    · obtain ⟨p₀, hp₀, hxp₀⟩ := hbx
      rw [show fn x = w p₀ * (θ p₀ hp₀) x by
        dsimp [fn]; rw [Finset.sum_eq_single p₀ (fun p hp hpp₀ => hterm_out hp hp₀ hpp₀ hxp₀)
          (fun h => absurd hp₀ h)]; simp [term, hp₀], abs_mul, abs_of_nonneg (θ p₀ hp₀).nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) (θ p₀ hp₀).le_one).trans (hw p₀ hp₀)
    · push Not at hbx; rw [show fn x = 0 from Finset.sum_eq_zero fun p hp => by
        have hns : x ∉ Function.support (θ p hp) := by rw [(θ p hp).support_eq]; exact hbx p hp
        simp [term, hp, Function.notMem_support.mp hns]]; simp
  · change fn p = w p; rw [show fn p = term p p from Finset.sum_eq_single p
      (fun q hq hqp => hterm_out hq hp hqp (mem_ball_self (hδ_pos p hp))) (fun h => absurd hp h)]
    simp [term, hp,
      (θ p hp).one_of_mem_closedBall (mem_closedBall_self (half_pos (hδ_pos p hp)).le)]

private lemma totalVariationOn_opens_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) (V : Opens ℝ) :
    totalVariationOn volume V ((⋃ i : Fin m, Ioo (a i) (b i)).indicator 1) =
      (∑ i : Fin m, (Measure.dirac (⟨a i, trivial⟩ : (⊤ : Opens ℝ)) +
        Measure.dirac (⟨b i, trivial⟩ : (⊤ : Opens ℝ)))) ((↑) ⁻¹' (V : Set ℝ)) := by
  classical
  set U : Set ℝ := ⋃ i : Fin m, Ioo (a i) (b i)
  have hμU : (∑ i : Fin m, (Measure.dirac (⟨a i, trivial⟩ : (⊤ : Opens ℝ)) +
      Measure.dirac (⟨b i, trivial⟩ : (⊤ : Opens ℝ)))) ((↑) ⁻¹' (V : Set ℝ)) =
      ∑ i : Fin m, ((if a i ∈ (V : Set ℝ) then (1 : ℝ≥0∞) else 0) +
        (if b i ∈ (V : Set ℝ) then (1 : ℝ≥0∞) else 0)) := by
    simp [Measure.dirac_apply, Set.indicator]
  rw [hμU]; refine le_antisymm ?_ ?_
  · rw [totalVariationOn_le_iff]; intro φ hφ; let φtop : 𝓓((⊤ : Opens ℝ), ℝ) := monoCLM ℝ φ
    have hdiv (t : ℝ) : divergenceCLM φ t = divergenceCLM φtop t := by simp [φtop]
    simp_rw [hdiv]; rw [integral_divergenceCLM_mul_indicator_iUnion_Ioo hab hba φtop]
    have hbd (p : ℝ) : |φtop p| ≤ if p ∈ (V : Set ℝ) then 1 else 0 := by
      by_cases hmem : p ∈ (V : Set ℝ)
      · simpa [hmem, φtop, Real.norm_eq_abs] using hφ p
      · simp [hmem, show φtop p = 0 by
          simpa [φtop] using image_eq_zero_of_notMem_tsupport (fun h => hmem (φ.tsupport_subset h))]
    calc ENNReal.ofReal (∑ i : Fin m, (φtop (b i) - φtop (a i)))
        ≤ ENNReal.ofReal (∑ i : Fin m, ((if a i ∈ (V : Set ℝ) then (1 : ℝ) else 0) +
            (if b i ∈ (V : Set ℝ) then (1 : ℝ) else 0))) := ENNReal.ofReal_le_ofReal
          (Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hbd (a i))).1,
            (abs_le.mp (hbd (a i))).2, (abs_le.mp (hbd (b i))).1, (abs_le.mp (hbd (b i))).2])
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]; split_ifs <;> simp
  · let pts : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
    let w : ℝ → ℝ := fun p => if p ∈ Set.range b then 1 else -1
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_testFunction_eq_on_finset (pts.filter (· ∈ (V : Set ℝ)))
      (fun p hp => (Finset.mem_filter.mp hp).2) w (fun p _ => by dsimp [w]; split_ifs <;> simp)
    have hdisj := disjoint_range_iUnion_Ioo hab hba
    let φtop : 𝓓((⊤ : Opens ℝ), ℝ) := monoCLM ℝ φ
    have hdiv (t : ℝ) : divergenceCLM φ t = divergenceCLM φtop t := by simp [φtop]
    have hφ_pt {p : ℝ} (hp : p ∈ pts) : φtop p = if p ∈ (V : Set ℝ) then w p else 0 := by
      rw [show φtop p = φ p by simp [φtop]]; by_cases hpV : p ∈ (V : Set ℝ)
      · rw [ite_eq_left hpV]; exact hφ_eq p (Finset.mem_filter.mpr ⟨hp, hpV⟩)
      · rw [ite_eq_right hpV]
        exact image_eq_zero_of_notMem_tsupport (fun h => hpV (φ.tsupport_subset h))
    have hpair : ∫ t, divergenceCLM φ t * U.indicator 1 t = ∑ i : Fin m,
        ((if a i ∈ (V : Set ℝ) then (1 : ℝ) else 0) +
          (if b i ∈ (V : Set ℝ) then (1 : ℝ) else 0)) := by
      simp_rw [hdiv]; rw [integral_divergenceCLM_mul_indicator_iUnion_Ioo hab hba φtop]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hφ_pt (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        hφ_pt (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        show w (b i) = 1 from ite_eq_left (mem_range_self i),
        show w (a i) = -1 from ite_eq_right (Set.disjoint_left.mp hdisj (mem_range_self i))]
      split_ifs <;> norm_num
    have hle := ofReal_integral_le_totalVariationOn (μ := volume) (u := U.indicator 1) φ hφ_norm
    rw [hpair, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at hle
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hle
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]; split_ifs <;> simp

/-- Exact variation measure of the indicator of `⋃ i : Fin m, Set.Ioo (a i) (b i)` on `ℝ`. -/
theorem variationMeasure_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    variationMeasure volume (⊤ : Opens ℝ) ((⋃ i : Fin m, Ioo (a i) (b i)).indicator 1) =
      ∑ i : Fin m, (Measure.dirac (⟨a i, trivial⟩ : (⊤ : Opens ℝ)) +
        Measure.dirac (⟨b i, trivial⟩ : (⊤ : Opens ℝ))) := by
  set U : Set ℝ := ⋃ i : Fin m, Ioo (a i) (b i)
  have hu : LocallyIntegrableOn (U.indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    ((locallyIntegrable_const 1).indicator
      (MeasurableSet.iUnion fun _ => measurableSet_Ioo)).locallyIntegrableOn _
  have htv : totalVariationOn volume (⊤ : Opens ℝ) (U.indicator 1) ≠ ∞ := by
    rw [totalVariationOn_opens_iUnion_Ioo hab hba ⊤]; exact ne_top_of_lt (measure_lt_top _ _)
  exact (eq_variationMeasure hu (fun K _ hK => ⟨⊤, hK, htv⟩)
    fun V _ => (totalVariationOn_opens_iUnion_Ioo hab hba V).symm).symm

/-- The global perimeter of `⋃ i : Fin m, Set.Ioo (a i) (b i)` is `2 * m`. -/
theorem perimeter_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    perimeter volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i)) = 2 * m := by
  rw [perimeter_def, totalVariationOn_opens_iUnion_Ioo hab hba ⊤]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, Measure.dirac_apply, preimage_univ,
    Opens.coe_top, indicator_univ, Pi.one_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

/-- At an isolated atom `x` of `variationMeasure volume ⊤ (s.indicator 1)` where a representative
`σ =ᵐ[...] polarDensity volume ⊤ (s.indicator 1)` is constant on small closed balls around `x`,
the closed-ball averages of `polarDensity` converge to `σ ⟨x, trivial⟩` as `r → 0⁺`. -/
theorem tendsto_setAverage_isolated_atom {s : Set ℝ} {x : ℝ} {σ : (⊤ : Opens ℝ) → ℝ}
    (hσ : σ =ᵐ[variationMeasure volume (⊤ : Opens ℝ) (s.indicator 1)]
      polarDensity volume (⊤ : Opens ℝ) (s.indicator 1))
    (hiso : ∀ᶠ r in 𝓝[>] 0, variationMeasure volume (⊤ : Opens ℝ) (s.indicator 1)
        (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x r) = 1 ∧
      ∫ y in ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x r, σ y
        ∂variationMeasure volume (⊤ : Opens ℝ) (s.indicator 1) = σ ⟨x, trivial⟩) :
    Tendsto (fun r => ⨍ y in ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x r,
      polarDensity volume (⊤ : Opens ℝ) (s.indicator 1) y
        ∂variationMeasure volume (⊤ : Opens ℝ) (s.indicator 1))
      (𝓝[>] 0) (𝓝 (σ ⟨x, trivial⟩)) := by
  refine tendsto_const_nhds.congr' (hiso.mono fun r ⟨h1, hint⟩ => ?_); dsimp only
  rw [average_congr (ae_restrict_of_ae hσ.symm), setAverage_eq, measureReal_def, h1,
    ENNReal.toReal_one, inv_one, one_smul, hint]

private lemma integral_sum_dirac_pair {m : ℕ} (a b : Fin m → ℝ) (f : (⊤ : Opens ℝ) → ℝ) :
    ∫ y : (⊤ : Opens ℝ), f y ∂(∑ i : Fin m, (Measure.dirac (⟨a i, trivial⟩ : (⊤ : Opens ℝ)) +
      Measure.dirac (⟨b i, trivial⟩ : (⊤ : Opens ℝ)))) =
      ∑ i : Fin m, (f ⟨a i, trivial⟩ + f ⟨b i, trivial⟩) := by
  rw [integral_finsetSum_measure (fun _ _ => by rw [integrable_add_measure]; exact
    ⟨integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top⟩)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]

private lemma sum_ite_eq_of_injective {m : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Fin m → ℝ} (hf : Function.Injective f) (x : ℝ) (c : α) :
    (∑ j : Fin m, if f j = x then c else 0) = if x ∈ Set.range f then c else 0 := by
  classical
  rcases em (x ∈ Set.range f) with ⟨i, rfl⟩ | hx
  · rw [ite_eq_left (mem_range_self i),
      Finset.sum_eq_single i (fun j _ hj => ite_eq_right (hf.ne hj)) (by simp), ite_eq_left rfl]
  · rw [ite_eq_right hx, Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hx ⟨j, h⟩]

private lemma sum_dirac_pair_closedBall {m : ℕ} {a b : Fin m → ℝ}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : Disjoint (Set.range a) (Set.range b)) (pts : Finset ℝ)
    (ha_pts : ∀ j, a j ∈ pts) (hb_pts : ∀ j, b j ∈ pts) (σ : (⊤ : Opens ℝ) → ℝ)
    {x r : ℝ} (hr : 0 < r) (hmiss : ∀ q ∈ pts, q ≠ x → r < dist x q) :
    let lam := ∑ i : Fin m, (Measure.dirac (⟨a i, trivial⟩ : (⊤ : Opens ℝ)) +
      Measure.dirac (⟨b i, trivial⟩ : (⊤ : Opens ℝ)))
    let S : Set (⊤ : Opens ℝ) := ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x r
    lam S = (if x ∈ Set.range a ∪ Set.range b then 1 else 0) ∧
      (x ∈ Set.range a ∪ Set.range b → ∫ y in S, σ y ∂lam = σ ⟨x, trivial⟩) := by
  intro lam S
  have hS_m : MeasurableSet S := (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  have hmem {p : ℝ} (hp : p ∈ pts) : (⟨p, trivial⟩ : (⊤ : Opens ℝ)) ∈ S ↔ p = x :=
    ⟨fun hm => by_contra fun hpx => (hmiss p hp hpx).not_ge (dist_comm x p ▸ mem_closedBall.mp hm),
     fun hpx => hpx ▸ mem_closedBall_self hr.le⟩
  have hsum_d (f : Fin m → ℝ) (hf : Function.Injective f) (hfp : ∀ j, f j ∈ pts) :
      (∑ j : Fin m, Measure.dirac (⟨f j, trivial⟩ : (⊤ : Opens ℝ)) S) =
        if x ∈ Set.range f then 1 else 0 := by
    rw [← sum_ite_eq_of_injective hf x (1 : ℝ≥0∞)]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [Measure.dirac_apply' _ hS_m]
    by_cases hfx : f j = x
    · rw [ite_eq_left hfx, indicator_of_mem ((hmem (hfp j)).mpr hfx)]; rfl
    · rw [ite_eq_right hfx, indicator_of_notMem (mt (hmem (hfp j)).mp hfx)]
  refine ⟨?_, fun hx => ?_⟩
  · dsimp [lam]; simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, Finset.sum_add_distrib]
    rw [hsum_d a ha_inj ha_pts, hsum_d b hb_inj hb_pts]
    rcases em (x ∈ Set.range a) with ha | hna
    · simp [ha, Set.disjoint_left.mp hdisj ha]
    · by_cases hb : x ∈ Set.range b <;> simp [hna, hb]
  · rw [← integral_indicator hS_m]; dsimp [lam]; rw [integral_sum_dirac_pair]
    have hind (f : Fin m → ℝ) (hfp : ∀ j, f j ∈ pts) (j : Fin m) :
        S.indicator σ ⟨f j, trivial⟩ = if f j = x then σ ⟨x, trivial⟩ else 0 := by
      by_cases hfx : f j = x
      · rw [ite_eq_left hfx, indicator_of_mem ((hmem (hfp j)).mpr hfx), hfx]
      · rw [ite_eq_right hfx, indicator_of_notMem (mt (hmem (hfp j)).mp hfx)]
    simp_rw [hind a ha_pts, hind b hb_pts, Finset.sum_add_distrib,
      sum_ite_eq_of_injective ha_inj x (σ ⟨x, trivial⟩),
      sum_ite_eq_of_injective hb_inj x (σ ⟨x, trivial⟩)]
    rcases hx with ha | hb
    · rw [ite_eq_left ha, ite_eq_right (Set.disjoint_left.mp hdisj ha), add_zero]
    · rw [ite_eq_right (Set.disjoint_right.mp hdisj hb), ite_eq_left hb, zero_add]

private lemma reducedBoundary_and_outerNormal_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    reducedBoundary volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i)) =
        Set.range a ∪ Set.range b ∧
      (∀ i : Fin m, outerNormal volume (⊤ : Opens ℝ) (⋃ j : Fin m, Ioo (a j) (b j)) (a i) = -1) ∧
      (∀ i : Fin m, outerNormal volume (⊤ : Opens ℝ) (⋃ j : Fin m, Ioo (a j) (b j)) (b i) = 1) := by
  classical
  set U : Set ℝ := ⋃ i : Fin m, Ioo (a i) (b i); have hlam := variationMeasure_iUnion_Ioo hab hba
  set σ : (⊤ : Opens ℝ) → ℝ := fun x =>
    if (x : ℝ) ∈ Set.range a then 1 else if (x : ℝ) ∈ Set.range b then -1 else 0
  have ha_inj := (strictMono_left_of_lt hab hba).injective
  have hb_inj := (strictMono_right_of_lt hab hba).injective
  have hdisj := disjoint_range_iUnion_Ioo hab hba
  have hσ : σ =ᵐ[variationMeasure volume (⊤ : Opens ℝ) (U.indicator 1)]
      polarDensity volume (⊤ : Opens ℝ) (U.indicator 1) := by
    have hu : LocallyIntegrableOn (U.indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
      ((locallyIntegrable_const 1).indicator
        (MeasurableSet.iUnion fun _ => measurableSet_Ioo)).locallyIntegrableOn _
    have htv : totalVariationOn volume (⊤ : Opens ℝ) (U.indicator 1) ≠ ∞ := by
      rw [← perimeter_def, perimeter_iUnion_Ioo hab hba]; finiteness
    have hσm : Measurable σ := Measurable.ite (((Set.finite_range a).measurableSet).preimage
      measurable_subtype_coe) measurable_const (Measurable.ite (((Set.finite_range b).measurableSet
        ).preimage measurable_subtype_coe) measurable_const measurable_const)
    have hfin : variationMeasure volume (⊤ : Opens ℝ) (U.indicator 1) univ ≠ ∞ := by
      rw [hlam]; simp
    refine ae_eq_polarDensity hu (fun K _ hK => ⟨⊤, hK, htv⟩) (integrableOn_univ.mp
      (Measure.integrableOn_of_bounded hfin hσm.aestronglyMeasurable (M := 1) (Eventually.of_forall
        fun x => by dsimp [σ]; split_ifs <;> simp))).locallyIntegrable fun φ => ?_
    rw [hlam, integral_divergenceCLM_mul_indicator_iUnion_Ioo hab hba φ, integral_sum_dirac_pair]
    have hterm (i : Fin m) : ⟪φ (a i), σ ⟨a i, trivial⟩⟫ + ⟪φ (b i), σ ⟨b i, trivial⟩⟫ =
        φ (a i) - φ (b i) := by
      have h1 : σ ⟨a i, trivial⟩ = 1 := ite_eq_left (mem_range_self i)
      have h2 : σ ⟨b i, trivial⟩ = -1 := by
        dsimp [σ]; rw [ite_eq_right (Set.disjoint_right.mp hdisj (mem_range_self i)),
          ite_eq_left (mem_range_self i)]
      rw [h1, h2]; simp [inner]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, neg_sub]
  let pts : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
  have ha_pts (j : Fin m) : a j ∈ pts :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hb_pts (j : Fin m) : b j ∈ pts :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hmem_of_range {x : ℝ} (hx : x ∈ Set.range a ∪ Set.range b) :
      x ∈ reducedBoundary volume (⊤ : Opens ℝ) U ∧
        outerNormal volume (⊤ : Opens ℝ) U x = -σ ⟨x, trivial⟩ := by
    obtain ⟨δ, hδ, hmiss⟩ := exists_dist_sep_finset pts x
    have ht := tendsto_setAverage_isolated_atom hσ (x := x) <| by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      have hs := sum_dirac_pair_closedBall ha_inj hb_inj hdisj pts ha_pts hb_pts σ hr.1
        fun q hq hqx => hr.2.trans_le (hmiss q hq hqx).le
      rw [← hlam] at hs; exact ⟨by simpa [hx] using hs.1, hs.2 hx⟩
    have hnorm : ‖σ ⟨x, trivial⟩‖ = 1 := by
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp [σ]
      · dsimp [σ]; rw [ite_eq_right (Set.disjoint_right.mp hdisj (mem_range_self i)),
          ite_eq_left (mem_range_self i)]; simp
    exact ⟨mem_reducedBoundary.mpr ⟨trivial, σ ⟨x, trivial⟩, hnorm, ht⟩,
      outerNormal_eq_of_tendsto ht⟩
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · ext x; refine ⟨fun hx => by_contra fun hnot => ?_, fun hx => (hmem_of_range hx).1⟩
    obtain ⟨δ, hδ, hmiss⟩ := exists_dist_sep_finset pts x
    have h0 := (sum_dirac_pair_closedBall ha_inj hb_inj hdisj pts ha_pts hb_pts σ (half_pos hδ)
      fun q hq hqx => (half_lt_self hδ).trans (hmiss q hq hqx)).1
    rw [← hlam, ite_eq_right hnot] at h0
    exact variationMeasure_preimage_closedBall_ne_zero hx (half_pos hδ) h0
  · simpa [σ] using (hmem_of_range (Or.inl (mem_range_self i))).2
  · have hσb : σ ⟨b i, trivial⟩ = -1 := by
      dsimp [σ]; rw [ite_eq_right (Set.disjoint_right.mp hdisj (mem_range_self i)),
        ite_eq_left (mem_range_self i)]
    simpa [hσb] using (hmem_of_range (Or.inr (mem_range_self i))).2

/-- The reduced boundary of `⋃ i : Fin m, Set.Ioo (a i) (b i)` is `Set.range a ∪ Set.range b`. -/
theorem reducedBoundary_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    reducedBoundary volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i)) =
      Set.range a ∪ Set.range b := (reducedBoundary_and_outerNormal_iUnion_Ioo hab hba).1

/-- The reduced boundary of `⋃ i : Fin m, Set.Ioo (a i) (b i)` is finite. -/
theorem finite_reducedBoundary_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    (reducedBoundary volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i))).Finite := by
  rw [reducedBoundary_iUnion_Ioo hab hba]; exact (Set.finite_range a).union (Set.finite_range b)

/-- The reduced boundary of `⋃ i : Fin m, Set.Ioo (a i) (b i)` has cardinality `2 * m`. -/
theorem ncard_reducedBoundary_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    (reducedBoundary volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i))).ncard = 2 * m := by
  rw [reducedBoundary_iUnion_Ioo hab hba, Set.ncard_union_eq
      (disjoint_range_iUnion_Ioo hab hba) (Set.finite_range a) (Set.finite_range b),
    Set.ncard_range_of_injective (strictMono_left_of_lt hab hba).injective,
    Set.ncard_range_of_injective (strictMono_right_of_lt hab hba).injective, Nat.card_fin, two_mul]

/-- The counting measure of `reducedBoundary volume ⊤ (⋃ i, Set.Ioo (a i) (b i))` is `2 * m`. -/
theorem count_reducedBoundary_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    Measure.count (reducedBoundary volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i))) =
      2 * m := by
  rw [Measure.count_apply_finite _ (finite_reducedBoundary_iUnion_Ioo hab hba),
    ← Set.ncard_eq_toFinset_card _ (finite_reducedBoundary_iUnion_Ioo hab hba),
    ncard_reducedBoundary_iUnion_Ioo hab hba, Nat.cast_mul, Nat.cast_ofNat]

/-- At each left endpoint `a i`, the measure-theoretic outer unit normal is `-1`. -/
theorem outerNormal_iUnion_Ioo_left {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) (i : Fin m) :
    outerNormal volume (⊤ : Opens ℝ) (⋃ j : Fin m, Ioo (a j) (b j)) (a i) = -1 :=
  (reducedBoundary_and_outerNormal_iUnion_Ioo hab hba).2.1 i

/-- At each right endpoint `b i`, the measure-theoretic outer unit normal is `1`. -/
theorem outerNormal_iUnion_Ioo_right {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) (i : Fin m) :
    outerNormal volume (⊤ : Opens ℝ) (⋃ j : Fin m, Ioo (a j) (b j)) (b i) = 1 :=
  (reducedBoundary_and_outerNormal_iUnion_Ioo hab hba).2.2 i

private lemma integrableOn_finset_count (s : Finset ℝ) (f : ℝ → ℝ) :
    IntegrableOn f (s : Set ℝ) Measure.count := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [Finset.coe_insert, insert_eq, integrableOn_union]
    exact ⟨integrableOn_singleton (hx := by simp), ih⟩

/-- **Boundary integral form of the jump FTC identity.** For `U = ⋃ i : Fin m, Set.Ioo (a i) (b i)`
and `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, `∫ t in U, deriv φ t` equals the counting-measure integral of
`φ * outerNormal volume ⊤ U` over `reducedBoundary volume ⊤ U`. -/
theorem integral_iUnion_Ioo_deriv_eq_integral_outerNormal {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ t in ⋃ i : Fin m, Ioo (a i) (b i), deriv (φ : ℝ → ℝ) t =
      ∫ y in reducedBoundary volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i)),
        φ y * outerNormal volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i)) y
          ∂Measure.count := by
  classical
  have hR_fin := finite_reducedBoundary_iUnion_Ioo hab hba
  have htoFinset : hR_fin.toFinset = Finset.univ.image a ∪ Finset.univ.image b := by
    ext y; simp [reducedBoundary_iUnion_Ioo hab hba]
  have hdisjF : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    rw [Finset.disjoint_left]; intro y hya hyb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hya hyb
    exact Set.disjoint_left.mp (disjoint_range_iUnion_Ioo hab hba) hya hyb
  rw [integral_iUnion_Ioo_deriv hab hba φ, ← hR_fin.coe_toFinset,
    setIntegral_finset hR_fin.toFinset (integrableOn_finset_count _ _), htoFinset,
    Finset.sum_union hdisjF,
    Finset.sum_image (fun _ _ _ _ h => (strictMono_left_of_lt hab hba).injective h),
    Finset.sum_image (fun _ _ _ _ h => (strictMono_right_of_lt hab hba).injective h)]
  simp only [outerNormal_iUnion_Ioo_left hab hba, outerNormal_iUnion_Ioo_right hab hba,
    Measure.real, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, mul_neg, mul_one,
    one_mul, Finset.sum_neg_distrib]
  rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]

end FiniteIntervalUnion

/-! ### Part 2: Converse Representation, Equivalence, and Uniqueness -/

section StructureAndUniqueness

/-- If `E =ᵐ[volume] ⋃ i : Fin m, Set.Ioo (a i) (b i)`, then `reducedBoundary volume ⊤ E` equals
`Set.range a ∪ Set.range b`. -/
theorem reducedBoundary_eq_of_ae_eq_iUnion_Ioo {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) :
    reducedBoundary volume (⊤ : Opens ℝ) E = Set.range a ∪ Set.range b := by
  rw [reducedBoundary_congr_ae (ae_restrict_of_ae hE), reducedBoundary_iUnion_Ioo hab hba]

private lemma perimeter_eq_of_ae_eq_iUnion_Ioo {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) :
    perimeter volume (⊤ : Opens ℝ) E = 2 * m := by
  rw [perimeter_congr_ae (ae_restrict_of_ae hE), perimeter_iUnion_Ioo hab hba]

private lemma volume_eq_of_ae_eq_iUnion_Ioo {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hba : ∀ i j, i < j → b i < a j) (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) :
    volume E = ∑ i : Fin m, ENNReal.ofReal (b i - a i) := by
  rw [measure_congr hE, volume_iUnion_Ioo_eq hba]

/-- If `E =ᵐ[volume] ⋃ i : Fin m, Set.Ioo (a i) (b i)`, then `outerNormal volume ⊤ E (a i) = -1`. -/
theorem outerNormal_left_of_ae_eq_iUnion_Ioo {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) (i : Fin m) :
    outerNormal volume (⊤ : Opens ℝ) E (a i) = -1 := by
  rw [outerNormal_congr_ae (ae_restrict_of_ae hE), outerNormal_iUnion_Ioo_left hab hba i]

/-- If `E =ᵐ[volume] ⋃ i : Fin m, Set.Ioo (a i) (b i)`, then `outerNormal volume ⊤ E (b i) = 1`. -/
theorem outerNormal_right_of_ae_eq_iUnion_Ioo {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) (i : Fin m) :
    outerNormal volume (⊤ : Opens ℝ) E (b i) = 1 := by
  rw [outerNormal_congr_ae (ae_restrict_of_ae hE), outerNormal_iUnion_Ioo_right hab hba i]

private lemma integral_deriv_eq_of_ae_eq_iUnion_Ioo {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ t in E, deriv (φ : ℝ → ℝ) t = ∑ i : Fin m, (φ (b i) - φ (a i)) := by
  rw [setIntegral_congr_set hE]; exact integral_iUnion_Ioo_deriv hab hba φ

/-- In any interval representation `E =ᵐ[volume] ⋃ i : Fin m, Set.Ioo (a i) (b i)`, the sets
of reduced-boundary points with outer unit normal `-1` and `1` equal `Set.range a` and
`Set.range b`, respectively. -/
theorem filter_outerNormal_of_ae_eq_iUnion_Ioo {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) :
    {y ∈ reducedBoundary volume (⊤ : Opens ℝ) E | outerNormal volume (⊤ : Opens ℝ) E y = -1} =
      Set.range a ∧
    {y ∈ reducedBoundary volume (⊤ : Opens ℝ) E | outerNormal volume (⊤ : Opens ℝ) E y = 1} =
      Set.range b := by
  constructor <;> ext y <;>
    simp only [mem_ofPred_eq, reducedBoundary_eq_of_ae_eq_iUnion_Ioo hab hba hE, mem_union]
  · refine ⟨?_, fun ⟨i, hy⟩ =>
      ⟨Or.inl ⟨i, hy⟩, hy ▸ outerNormal_left_of_ae_eq_iUnion_Ioo hab hba hE i⟩⟩
    rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hy⟩
    · exact mem_range_self i
    · rw [outerNormal_right_of_ae_eq_iUnion_Ioo hab hba hE i] at hy; norm_num at hy
  · refine ⟨?_, fun ⟨i, hy⟩ =>
      ⟨Or.inr ⟨i, hy⟩, hy ▸ outerNormal_right_of_ae_eq_iUnion_Ioo hab hba hE i⟩⟩
    rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hy⟩
    · rw [outerNormal_left_of_ae_eq_iUnion_Ioo hab hba hE i] at hy; norm_num at hy
    · exact mem_range_self i

/-- In any interval representation `E =ᵐ[volume] ⋃ i : Fin m, Set.Ioo (a i) (b i)`, the left
reduced-boundary points (`outerNormal = -1`) have cardinality `m`. -/
theorem ncard_reducedBoundary_outerNormal_eq_neg_one_of_ae_eq {E : Set ℝ} {m : ℕ}
    {a b : Fin m → ℝ} (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) :
    {y ∈ reducedBoundary volume (⊤ : Opens ℝ) E |
      outerNormal volume (⊤ : Opens ℝ) E y = -1}.ncard = m := by
  rw [(filter_outerNormal_of_ae_eq_iUnion_Ioo hab hba hE).1,
    Set.ncard_range_of_injective (strictMono_left_of_lt hab hba).injective, Nat.card_fin]

/-- In any interval representation `E =ᵐ[volume] ⋃ i : Fin m, Set.Ioo (a i) (b i)`, the right
reduced-boundary points (`outerNormal = 1`) have cardinality `m`. -/
theorem ncard_reducedBoundary_outerNormal_eq_one_of_ae_eq {E : Set ℝ} {m : ℕ}
    {a b : Fin m → ℝ} (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j)
    (hE : E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i)) :
    {y ∈ reducedBoundary volume (⊤ : Opens ℝ) E |
      outerNormal volume (⊤ : Opens ℝ) E y = 1}.ncard = m := by
  rw [(filter_outerNormal_of_ae_eq_iUnion_Ioo hab hba hE).2,
    Set.ncard_range_of_injective (strictMono_right_of_lt hab hba).injective, Nat.card_fin]

private lemma finite_reducedBoundary_of_perimeter_lt_top_aux {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    (reducedBoundary volume (⊤ : Opens ℝ) E).Finite ∧
      perimeter volume (⊤ : Opens ℝ) E =
        Measure.count (reducedBoundary volume (⊤ : Opens ℝ) E) := by
  have hloc : LocallyIntegrableOn (E.indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    locallyIntegrableOn_indicator_const (hEm.mono Measure.restrict_le_self) 1
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U (E.indicator 1) ≠ ∞ :=
    fun K _ hK => ⟨⊤, hK, by rwa [← perimeter_def, ← lt_top_iff_ne_top]⟩
  have heval := congrArg (fun ν : Measure ℝ => ν Set.univ)
    (map_variationMeasure_eq_restrict_of_finrank_eq_one (Module.finrank_self ℝ) (⊤ : Opens ℝ) E)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    variationMeasure_univ hloc hfin, ← perimeter_def,
    show Module.finrank ℝ ℝ - 1 = 0 by simp, Measure.euclideanHausdorffMeasure_zero,
    hausdorffMeasure_zero_eq_count, Measure.restrict_apply_univ] at heval
  exact ⟨Measure.count_apply_lt_top.mp (heval ▸ hEper), heval⟩

private lemma ae_empty_or_univ_of_disjoint_reducedBoundary {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤)
    {V : Opens ℝ} (hV_conn : (V : Set ℝ).OrdConnected)
    (hV_disj : Disjoint (V : Set ℝ) (reducedBoundary volume (⊤ : Opens ℝ) E)) :
    volume (E ∩ V) = 0 ∨ volume (Eᶜ ∩ V) = 0 := by
  have hloc : LocallyIntegrableOn (E.indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    locallyIntegrableOn_indicator_const (hEm.mono Measure.restrict_le_self) 1
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U (E.indicator 1) ≠ ∞ :=
    fun K _ hK => ⟨⊤, hK, by rwa [← perimeter_def, ← lt_top_iff_ne_top]⟩
  have hV_tv : totalVariationOn volume V (E.indicator 1) = 0 := by
    rw [← variationMeasure_preimage_coe hloc hfin (le_top : V ≤ ⊤)]
    have heval := congrArg (fun ν : Measure ℝ => ν (V : Set ℝ))
      (map_variationMeasure_eq_restrict_of_finrank_eq_one (Module.finrank_self ℝ) (⊤ : Opens ℝ) E)
    rw [Measure.map_apply measurable_subtype_coe V.isOpen.measurableSet,
      show Module.finrank ℝ ℝ - 1 = 0 by simp, Measure.euclideanHausdorffMeasure_zero,
      hausdorffMeasure_zero_eq_count, Measure.restrict_apply V.isOpen.measurableSet,
      hV_disj.inter_eq, measure_empty] at heval; exact heval
  let s : Set ℝ := toMeasurable volume E
  have hs_meas : MeasurableSet s := measurableSet_toMeasurable volume E
  have hEs : E =ᵐ[volume] s := hEm.toMeasurable_ae_eq.symm
  have hs_tv : totalVariationOn volume V (s.indicator 1) = 0 := by
    rwa [totalVariationOn_congr_ae (indicator_ae_eq_of_ae_eq_set (ae_restrict_of_ae hEs.symm))]
  by_contra hboth; push Not at hboth
  have hs1 : volume (s ∩ V) ≠ 0 := by
    rw [← measure_congr (EventuallyEqSet.inter hEs (by rfl))]; exact hboth.1
  have hs2 : volume (sᶜ ∩ V) ≠ 0 := by
    rw [← measure_congr (EventuallyEqSet.inter hEs.compl (by rfl))]; exact hboth.2
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    (f := s.indicator (1 : ℝ → ℝ)) ((locallyIntegrable_const 1).indicator hs_meas)
  obtain ⟨y₁, ⟨hy₁s, hy₁V⟩, hy₁L⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hs1 (ae_restrict_of_ae hleb)
  obtain ⟨y₂, ⟨hy₂sc, hy₂V⟩, hy₂L⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hs2 (ae_restrict_of_ae hleb)
  have hp_mono : Monotone ![min y₁ y₂, max y₁ y₂] :=
    Fin.monotone_iff_le_succ.mpr fun i => by fin_cases i; exact min_le_max
  have hp_leb (i : Fin 2) : Tendsto (fun ρ => ⨍ z in closedBall (![min y₁ y₂, max y₁ y₂] i) ρ,
      ‖s.indicator (1 : ℝ → ℝ) z - s.indicator 1 (![min y₁ y₂, max y₁ y₂] i)‖) (𝓝[>] 0) (𝓝 0) := by
    fin_cases i
    · rcases min_choice y₁ y₂ with h | h <;> simpa [h]
    · rcases max_choice y₁ y₂ with h | h <;> simpa [h]
  have hle := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn
    (((locallyIntegrable_const 1).indicator hs_meas).locallyIntegrableOn _) hp_mono
    (hV_conn.out (min_rec' (· ∈ (V : Set ℝ)) hy₁V hy₂V) (max_rec' (· ∈ (V : Set ℝ)) hy₁V hy₂V))
    hp_leb
  rw [Fin.sum_univ_one] at hle
  have hdiff : |s.indicator (1 : ℝ → ℝ) (![min y₁ y₂, max y₁ y₂] 1) -
      s.indicator 1 (![min y₁ y₂, max y₁ y₂] 0)| = 1 := by
    rcases le_total y₁ y₂ with h12 | h21
    · simp [min_eq_left h12, max_eq_right h12, hy₁s, show y₂ ∉ s from hy₂sc]
    · simp [min_eq_right h21, max_eq_left h21, hy₁s, show y₂ ∉ s from hy₂sc]
  rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, hdiff, ENNReal.ofReal_one] at hle
  change (1 : ℝ≥0∞) ≤ totalVariationOn volume V (s.indicator 1) at hle
  rw [hs_tv] at hle; exact one_ne_zero (le_bot_iff.mp hle)

private lemma not_measure_compl_inter_ray_zero {E A : Set ℝ}
    (hEvol : volume E < ⊤) (hA : volume A = ⊤) : volume (Eᶜ ∩ A) ≠ 0 := fun h0 => by
  have htop : volume A < ⊤ :=
    (measure_mono fun x hx => (em (x ∈ E)).imp id (fun hc => ⟨hc, hx⟩)).trans_lt
      ((measure_union_le E (Eᶜ ∩ A)).trans_lt (by simpa [h0] using hEvol))
  exact lt_irrefl ⊤ (hA ▸ htop)

private def orderedGapOpens {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (k : Fin (N + 1)) : Opens ℝ :=
  if hk0 : (k : ℕ) = 0 then ⟨Iio (t ⟨0, hN⟩), isOpen_Iio⟩
  else if hkN : (k : ℕ) < N then ⟨Ioo (t ⟨(k : ℕ) - 1, by omega⟩) (t ⟨(k : ℕ), hkN⟩), isOpen_Ioo⟩
  else ⟨Ioi (t ⟨N - 1, by omega⟩), isOpen_Ioi⟩

private lemma orderedGapOpens_zero {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) {k : Fin (N + 1)}
    (hk0 : (k : ℕ) = 0) : (orderedGapOpens hN t k : Set ℝ) = Iio (t ⟨0, hN⟩) := by
  dsimp [orderedGapOpens]; split_ifs; rfl

private lemma orderedGapOpens_mid {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) {k : Fin (N + 1)}
    (hk0 : (k : ℕ) ≠ 0) (hkN : (k : ℕ) < N) :
    (orderedGapOpens hN t k : Set ℝ) = Ioo (t ⟨(k : ℕ) - 1, by omega⟩) (t ⟨(k : ℕ), hkN⟩) := by
  dsimp [orderedGapOpens]; split_ifs <;> [contradiction; rfl]

private lemma orderedGapOpens_last {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) {k : Fin (N + 1)}
    (hk : (k : ℕ) = N) : (orderedGapOpens hN t k : Set ℝ) = Ioi (t ⟨N - 1, by omega⟩) := by
  dsimp [orderedGapOpens]; split_ifs <;> [omega; omega; rfl]

private lemma orderedGapOpens_props {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ} (ht : StrictMono t)
    (k : Fin (N + 1)) :
    ((orderedGapOpens hN t k : Opens ℝ) : Set ℝ).OrdConnected ∧
      Disjoint ((orderedGapOpens hN t k : Opens ℝ) : Set ℝ) (Set.range t) ∧
      0 < volume ((orderedGapOpens hN t k : Opens ℝ) : Set ℝ) := by
  have hk_le : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
  by_cases hk0 : (k : ℕ) = 0
  · rw [orderedGapOpens_zero hN t hk0, Set.disjoint_left]
    refine ⟨ordConnected_Iio, fun _ hx ⟨j, hj⟩ => (mem_Iio.mp hx).not_ge
      (hj ▸ ht.monotone (show (0 : ℕ) ≤ (j : ℕ) from Nat.zero_le _)), by rw [Real.volume_Iio]; simp⟩
  · by_cases hkN : (k : ℕ) < N
    · rw [orderedGapOpens_mid hN t hk0 hkN, Set.disjoint_left]
      refine ⟨ordConnected_Ioo, fun _ hx ⟨j, hj⟩ => ?_, by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]; exact ht (Fin.mk_lt_mk.mpr (by omega))⟩
      rcases le_or_gt (j : ℕ) ((k : ℕ) - 1) with hle | hgt
      · exact (mem_Ioo.mp hx).1.not_ge (hj ▸ ht.monotone hle)
      · exact (mem_Ioo.mp hx).2.not_ge (hj ▸ ht.monotone (show (k : ℕ) ≤ (j : ℕ) by omega))
    · rw [orderedGapOpens_last hN t (by omega), Set.disjoint_left]
      refine ⟨ordConnected_Ioi, fun _ hx ⟨j, hj⟩ => (mem_Ioi.mp hx).not_ge
        (hj ▸ ht.monotone (show (j : ℕ) ≤ N - 1 by have := j.isLt; omega)),
        by rw [Real.volume_Ioi]; simp⟩

private lemma orderedGapOpens_cover {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) :
    (Set.range t)ᶜ ⊆ ⋃ k : Fin (N + 1), (orderedGapOpens hN t k : Set ℝ) := by
  intro x hx; rcases lt_or_gt_of_ne (fun h => hx ⟨⟨0, hN⟩, h.symm⟩) with hx0 | hx0
  · exact mem_iUnion.mpr ⟨⟨0, Nat.succ_pos N⟩, by rw [orderedGapOpens_zero hN t rfl]; exact hx0⟩
  · let S_lt : Finset (Fin N) := Finset.univ.filter (fun j => t j < x)
    have hS_ne : S_lt.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    let j₀ := S_lt.max' hS_ne
    have hj₀_lt : t j₀ < x := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
    by_cases hjN : (j₀ : ℕ) + 1 < N
    · have hj₁_not : ¬ t ⟨(j₀ : ℕ) + 1, hjN⟩ < x := fun h => absurd
        (Finset.le_max' S_lt ⟨(j₀ : ℕ) + 1, hjN⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (by change ¬ (j₀ : ℕ) + 1 ≤ (j₀ : ℕ); omega)
      refine mem_iUnion.mpr ⟨⟨(j₀ : ℕ) + 1, by omega⟩, ?_⟩
      rw [orderedGapOpens_mid hN t (by simp) hjN]
      exact ⟨hj₀_lt, lt_of_le_of_ne (not_lt.mp hj₁_not) fun h =>
        hx ⟨⟨(j₀ : ℕ) + 1, hjN⟩, h.symm⟩⟩
    · refine mem_iUnion.mpr ⟨Fin.last N, ?_⟩
      have hj₀_eq : j₀ = ⟨N - 1, by omega⟩ := Fin.ext (by simp; have := j₀.isLt; omega)
      rw [orderedGapOpens_last hN t (by simp), ← hj₀_eq]; exact hj₀_lt

private lemma orderedGapOpens_ball_sub {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ} (ht : StrictMono t)
    (j : Fin N) : ∃ r > 0, ball (t j) r ⊆
      (orderedGapOpens hN t j.castSucc : Set ℝ) ∪ {t j} ∪
        (orderedGapOpens hN t j.succ : Set ℝ) := by
  have hj_lt_N := j.isLt
  have hleft : ∃ r₁ > 0, Ioo (t j - r₁) (t j) ⊆ (orderedGapOpens hN t j.castSucc : Set ℝ) := by
    by_cases hj0 : (j : ℕ) = 0
    · refine ⟨1, one_pos, fun x hx => ?_⟩; have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj0
      rw [orderedGapOpens_zero hN t (by simp [hj0]), ← hj_eq]; exact hx.2
    · have hj1 : (j : ℕ) - 1 < N := by omega
      refine ⟨t j - t ⟨(j : ℕ) - 1, hj1⟩, sub_pos.mpr (ht (Fin.lt_def.mpr (by simp; omega))),
        fun x hx => ?_⟩
      rw [orderedGapOpens_mid hN t (by simp [hj0]) hj_lt_N]; simp only [Fin.val_castSucc]
      exact ⟨by linarith [hx.1], hx.2⟩
  have hright : ∃ r₂ > 0, Ioo (t j) (t j + r₂) ⊆ (orderedGapOpens hN t j.succ : Set ℝ) := by
    by_cases hjN : (j : ℕ) + 1 = N
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [orderedGapOpens_last hN t (by simp [hjN]), ← hj_eq]; exact hx.1
    · have hj_lt : (j : ℕ) + 1 < N := by omega
      refine ⟨t ⟨(j : ℕ) + 1, hj_lt⟩ - t j, sub_pos.mpr (ht (Fin.lt_def.mpr (by simp))),
        fun x hx => ?_⟩
      rw [orderedGapOpens_mid hN t (by simp [Fin.val_succ])
        (by simp only [Fin.val_succ]; exact hj_lt)]
      simp only [Fin.val_succ, add_tsub_cancel_right]; exact ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨r₁, hr₁, hsub₁⟩ := hleft; obtain ⟨r₂, hr₂, hsub₂⟩ := hright
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_⟩
  rw [Real.ball_eq_Ioo] at hx; rcases lt_trichotomy x (t j) with hlt | rfl | hgt
  · exact Or.inl (Or.inl (hsub₁ ⟨by linarith [hx.1, min_le_left r₁ r₂], hlt⟩))
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (hsub₂ ⟨hgt, by linarith [hx.2, min_le_right r₁ r₂]⟩)

/-- **Converse 1D structure theorem.** Every Lebesgue null-measurable set `E ⊆ ℝ` with
`volume E < ⊤` and `perimeter volume ⊤ E < ⊤` agrees almost everywhere with a finite disjoint
union `⋃ i : Fin m, Set.Ioo (a i) (b i)` (`a i < b i` and `b i < a j` for `i < j`), together
with exact reduced boundary, perimeter, volume, and unit outer normals. -/
theorem exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    ∃ (m : ℕ) (a b : Fin m → ℝ),
      (∀ i, a i < b i) ∧ (∀ i j, i < j → b i < a j) ∧
      E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i) ∧
      reducedBoundary volume (⊤ : Opens ℝ) E = Set.range a ∪ Set.range b ∧
      perimeter volume (⊤ : Opens ℝ) E = 2 * m ∧
      volume E = ∑ i : Fin m, ENNReal.ofReal (b i - a i) ∧
      (∀ i, outerNormal volume (⊤ : Opens ℝ) E (a i) = -1) ∧
      (∀ i, outerNormal volume (⊤ : Opens ℝ) E (b i) = 1) := by
  classical
  obtain ⟨hRfin, _⟩ := finite_reducedBoundary_of_perimeter_lt_top_aux hEm hEper
  set R : Set ℝ := reducedBoundary volume (⊤ : Opens ℝ) E
  let N : ℕ := hRfin.toFinset.card; let t : Fin N ↪o ℝ := hRfin.toFinset.orderEmbOfFin rfl
  have ht_range : Set.range t = R := by ext x; simp [t]
  by_cases hN : N = 0
  · have hR_empty : R = ∅ := by rw [← ht_range]; ext x; simp [hN]
    rcases ae_empty_or_univ_of_disjoint_reducedBoundary hEm hEper (V := ⊤)
        (by simpa using ordConnected_univ) (by simp [R, hR_empty]) with h0 | hcompl0
    · have hE0 : E =ᵐ[volume] ∅ := ae_eq_empty.mpr (by simpa using h0)
      have hae : E =ᵐ[volume] ⋃ i : Fin 0, Ioo (Fin.elim0 i) (Fin.elim0 i) := by simpa using hE0
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, hae,
        by simpa [R] using hR_empty,
        perimeter_eq_of_ae_eq_iUnion_Ioo (fun i => i.elim0) (fun i => i.elim0) hae,
        by simpa using measure_congr hae, fun i => i.elim0, fun i => i.elim0⟩
    · exact absurd (by simpa using hcompl0)
        (not_measure_compl_inter_ray_zero hEvol Real.volume_univ)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  let gapOpens := orderedGapOpens hN_pos t
  let isFull (k : Fin (N + 1)) : Prop := volume (Eᶜ ∩ (gapOpens k : Set ℝ)) = 0
  have hfull_false_iff (k : Fin (N + 1)) :
      ¬ isFull k ↔ volume (E ∩ (gapOpens k : Set ℝ)) = 0 := by
    obtain ⟨hconn, hdisj, hpos⟩ := orderedGapOpens_props hN_pos t.strictMono k
    have hdisj' : Disjoint (gapOpens k : Set ℝ) (reducedBoundary volume (⊤ : Opens ℝ) E) := by
      change Disjoint _ R; rw [← ht_range]; exact hdisj
    refine ⟨fun h => (ae_empty_or_univ_of_disjoint_reducedBoundary hEm hEper
      hconn hdisj').resolve_right h, fun h1 h2 => hpos.ne' ?_⟩
    have h2' : volume (Eᶜ ∩ (gapOpens k : Set ℝ)) = 0 := h2
    exact le_antisymm ((measure_mono fun x hx => (em (x ∈ E)).imp (fun h => ⟨h, hx⟩)
      (fun h => ⟨h, hx⟩)).trans ((measure_union_le (E ∩ (gapOpens k : Set ℝ))
        (Eᶜ ∩ (gapOpens k : Set ℝ))).trans (by rw [h1, h2', add_zero]))) zero_le
  have h0_notFull : ¬ isFull ⟨0, Nat.succ_pos N⟩ := by
    dsimp [isFull]; rw [orderedGapOpens_zero hN_pos t rfl]
    exact not_measure_compl_inter_ray_zero hEvol Real.volume_Iio
  have hlast_notFull : ¬ isFull (Fin.last N) := by
    dsimp [isFull]; rw [orderedGapOpens_last hN_pos t (by simp)]
    exact not_measure_compl_inter_ray_zero hEvol Real.volume_Ioi
  have hflip (j : Fin N) : isFull j.succ ↔ ¬ isFull j.castSucc := by
    have hjR : t j ∈ R := ht_range ▸ mem_range_self j
    have hjRc : t j ∈ reducedBoundary volume (⊤ : Opens ℝ) Eᶜ := by rwa [reducedBoundary_compl]
    obtain ⟨r, hr, hball_sub⟩ := orderedGapOpens_ball_sub hN_pos t.strictMono j
    have kill_side {A : Set ℝ} (htj : t j ∈ reducedBoundary volume (⊤ : Opens ℝ) A)
        (h1 : volume (A ∩ (gapOpens j.castSucc : Set ℝ)) = 0)
        (h2 : volume (A ∩ (gapOpens j.succ : Set ℝ)) = 0) : False := by
      refine (measure_inter_ball_pos htj hr).ne' (measure_mono_null (s := A ∩ ball (t j) r)
        (fun x hx => ?_)
        (measure_union_null (measure_union_null h1 (measure_singleton (t j))) h2))
      rcases hball_sub hx.2 with (hL | rfl) | hR
      · exact Or.inl (Or.inl ⟨hx.1, hL⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hx.1, hR⟩
    refine ⟨fun hsuc hcast => kill_side hjRc hcast hsuc, fun hcast => ?_⟩
    by_contra hsuc; rw [hfull_false_iff] at hcast hsuc; exact kill_side hjR hcast hsuc
  have hfull_odd : ∀ k : ℕ, (hk : k ≤ N) → (isFull ⟨k, Nat.lt_succ_of_le hk⟩ ↔ Odd k) := by
    intro k hk; induction k with
    | zero => simpa using h0_notFull
    | succ k ih => simpa [Nat.odd_add_one] using (hflip ⟨k, hk⟩).trans (ih (Nat.le_of_lt hk)).not
  obtain ⟨m, hm_eq⟩ :=
    Nat.not_odd_iff_even.mp fun hodd => hlast_notFull ((hfull_odd N le_rfl).mpr hodd)
  have hm2 : N = 2 * m := by omega
  let a : Fin m → ℝ := fun i => t ⟨2 * i.1, by omega⟩
  let b : Fin m → ℝ := fun i => t ⟨2 * i.1 + 1, by omega⟩
  have hab : ∀ i : Fin m, a i < b i := fun i => t.strictMono (Fin.lt_def.mpr (by simp))
  have hba : ∀ i j : Fin m, i < j → b i < a j :=
    fun i j hij => t.strictMono (Fin.lt_def.mpr (by simp; omega))
  let U : Set ℝ := ⋃ i : Fin m, Ioo (a i) (b i)
  have hEU_1 : volume (E \ U) = 0 := by
    have hsub : E \ U ⊆ R ∪ ⋃ k : {k : Fin (N + 1) // Even (k : ℕ)},
        (E ∩ (gapOpens k.1 : Set ℝ)) := fun x ⟨hxE, hxU⟩ => by
      by_cases hxR : x ∈ R
      · exact Or.inl hxR
      · obtain ⟨k, hkx⟩ := mem_iUnion.mp (orderedGapOpens_cover hN_pos t (ht_range ▸ hxR))
        by_cases hev : Even (k : ℕ)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hev⟩, hxE, hkx⟩)
        · exfalso; have hodd := Nat.not_even_iff_odd.mp hev
          have hk0 : (k : ℕ) ≠ 0 := fun h0 => by rw [h0] at hodd; simp at hodd
          have hkN : (k : ℕ) < N := by
            rcases lt_or_ge (k : ℕ) N with hlt | hge
            · exact hlt
            · rw [Nat.le_antisymm (Nat.lt_succ_iff.mp k.2) hge] at hodd
              exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨m, by omega⟩)
          have hkx' := hkx; change x ∈ (orderedGapOpens hN_pos t k : Set ℝ) at hkx'
          rw [orderedGapOpens_mid hN_pos t hk0 hkN] at hkx'
          obtain ⟨i, hi_eq⟩ := hodd; have hi_lt : i < m := by omega
          refine hxU (mem_iUnion.mpr ⟨⟨i, hi_lt⟩, ?_⟩)
          rw [show a ⟨i, hi_lt⟩ = t ⟨(k : ℕ) - 1, by omega⟩ from
              congrArg t (Fin.ext (by simp; omega)),
            show b ⟨i, hi_lt⟩ = t ⟨(k : ℕ), hkN⟩ from congrArg t (Fin.ext (by simp; omega))]
          exact hkx'
    refine measure_mono_null hsub (measure_union_null (hRfin.measure_zero volume)
      (measure_iUnion_null fun ⟨k, hk_even⟩ => ?_))
    rw [← hfull_false_iff k, hfull_odd k.1 (Nat.lt_succ_iff.mp k.2)]
    exact Nat.not_odd_iff_even.mpr hk_even
  have hEU_2 : volume (U \ E) = 0 := by
    have hsub : U \ E ⊆ ⋃ i : Fin m,
        (Eᶜ ∩ (gapOpens ⟨2 * i.1 + 1, by omega⟩ : Set ℝ)) := fun x ⟨hxU, hxE⟩ => by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU; refine mem_iUnion.mpr ⟨i, hxE, ?_⟩
      change x ∈ (orderedGapOpens hN_pos t ⟨2 * i.1 + 1, by omega⟩ : Set ℝ)
      rw [orderedGapOpens_mid hN_pos t (by simp) (by simp; omega)]; simpa [a, b] using hxi
    exact measure_mono_null hsub (measure_iUnion_null fun i =>
      (hfull_odd (2 * i.1 + 1) (by omega)).mpr ⟨i.1, rfl⟩)
  have hae : E =ᵐ[volume] U := ae_eq_set.mpr ⟨hEU_1, hEU_2⟩
  exact ⟨m, a, b, hab, hba, hae, reducedBoundary_eq_of_ae_eq_iUnion_Ioo hab hba hae,
    perimeter_eq_of_ae_eq_iUnion_Ioo hab hba hae, volume_eq_of_ae_eq_iUnion_Ioo hba hae,
    outerNormal_left_of_ae_eq_iUnion_Ioo hab hba hae,
    outerNormal_right_of_ae_eq_iUnion_Ioo hab hba hae⟩

/-- If `E ⊆ ℝ` is null-measurable with `perimeter volume ⊤ E < ⊤`, then its reduced boundary is
finite. -/
theorem finite_reducedBoundary_of_perimeter_lt_top {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    (reducedBoundary volume (⊤ : Opens ℝ) E).Finite :=
  (finite_reducedBoundary_of_perimeter_lt_top_aux hEm hEper).1

/-- If `E ⊆ ℝ` is null-measurable with `volume E < ⊤` and `perimeter volume ⊤ E < ⊤`, then its
reduced boundary has even cardinality. -/
theorem even_ncard_reducedBoundary_of_perimeter_lt_top {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    Even (reducedBoundary volume (⊤ : Opens ℝ) E).ncard := by
  obtain ⟨m, a, b, hab, hba, hae, _⟩ := exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top hEm hEvol hEper
  rw [reducedBoundary_congr_ae (ae_restrict_of_ae hae), ncard_reducedBoundary_iUnion_Ioo hab hba]
  exact ⟨m, by omega⟩

/-- If `E ⊆ ℝ` is null-measurable with `perimeter volume ⊤ E < ⊤`, then
`perimeter volume ⊤ E = (reducedBoundary volume ⊤ E).ncard`. -/
theorem perimeter_eq_ncard_reducedBoundary_of_perimeter_lt_top {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    perimeter volume (⊤ : Opens ℝ) E = (reducedBoundary volume (⊤ : Opens ℝ) E).ncard := by
  obtain ⟨hfin, hcnt⟩ := finite_reducedBoundary_of_perimeter_lt_top_aux hEm hEper
  rw [hcnt, Measure.count_apply_finite _ hfin, ← Set.ncard_eq_toFinset_card _ hfin]

/-- For a finite-volume finite-perimeter set `E ⊆ ℝ`, the left reduced-boundary points
(`outerNormal = -1`) make up half of the reduced boundary. -/
theorem ncard_reducedBoundary_outerNormal_eq_neg_one {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    {y ∈ reducedBoundary volume (⊤ : Opens ℝ) E |
      outerNormal volume (⊤ : Opens ℝ) E y = -1}.ncard =
      (reducedBoundary volume (⊤ : Opens ℝ) E).ncard / 2 := by
  obtain ⟨m, a, b, hab, hba, hae, _⟩ := exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top hEm hEvol hEper
  rw [ncard_reducedBoundary_outerNormal_eq_neg_one_of_ae_eq hab hba hae,
    reducedBoundary_congr_ae (ae_restrict_of_ae hae),
    ncard_reducedBoundary_iUnion_Ioo hab hba]; omega

/-- For a finite-volume finite-perimeter set `E ⊆ ℝ`, the right reduced-boundary points
(`outerNormal = 1`) make up half of the reduced boundary. -/
theorem ncard_reducedBoundary_outerNormal_eq_one {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤)
    (hEper : perimeter volume (⊤ : Opens ℝ) E < ⊤) :
    {y ∈ reducedBoundary volume (⊤ : Opens ℝ) E |
      outerNormal volume (⊤ : Opens ℝ) E y = 1}.ncard =
      (reducedBoundary volume (⊤ : Opens ℝ) E).ncard / 2 := by
  obtain ⟨m, a, b, hab, hba, hae, _⟩ := exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top hEm hEvol hEper
  rw [ncard_reducedBoundary_outerNormal_eq_one_of_ae_eq hab hba hae,
    reducedBoundary_congr_ae (ae_restrict_of_ae hae),
    ncard_reducedBoundary_iUnion_Ioo hab hba]; omega

/-- **Finite-interval equivalence.** A Lebesgue null-measurable set `E ⊆ ℝ` with `volume E < ⊤`
has finite perimeter `perimeter volume ⊤ E < ⊤` iff it agrees a.e. with a finite union
`⋃ i : Fin m, Set.Ioo (a i) (b i)` satisfying `a i < b i` and `b i < a j` for `i < j`. -/
theorem perimeter_lt_top_iff_exists_ae_eq_iUnion_Ioo {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEvol : volume E < ⊤) :
    perimeter volume (⊤ : Opens ℝ) E < ⊤ ↔
      ∃ (m : ℕ) (a b : Fin m → ℝ),
        (∀ i, a i < b i) ∧ (∀ i j, i < j → b i < a j) ∧
          E =ᵐ[volume] ⋃ i : Fin m, Ioo (a i) (b i) := by
  refine ⟨fun hP => ?_, fun ⟨m, a, b, hab, hba, hae⟩ => ?_⟩
  · obtain ⟨m, a, b, hab, hba, hae, _⟩ := exists_ae_eq_iUnion_Ioo_of_perimeter_lt_top hEm hEvol hP
    exact ⟨m, a, b, hab, hba, hae⟩
  · rw [perimeter_eq_of_ae_eq_iUnion_Ioo hab hba hae]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top m)

end StructureAndUniqueness

end MeasureTheory

