module

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Analysis.Noncompactness.Kuratowski
public import PaperLib.Analysis.Noncompactness.Operator
public import PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Hilbert-Space Noncompactness, Basis Projections, and Bochner Integrals

This module develops Hilbert-space noncompactness comparisons, finite-rank orthogonal projections
from a Hilbert basis, and Bochner interval-integral measure-of-noncompactness inequalities:

* **Kuratowski–Hausdorff comparison and Hilbert Jung theorem**:
  `Metric.kuratowskiMeasure_le_two_mul_hausdorff`
  (from `PaperLib.Analysis.Noncompactness.Kuratowski`) gives `α(A) ≤ 2 χ(A)` in any
  pseudometric space, `Metric.exists_mem_closedBall_diam_div_sqrt_two` proves Jung's theorem in
  real Hilbert spaces (`∃ c ∈ closure (convexHull ℝ S), ∀ x ∈ S, ‖x - c‖ ≤ diam S / √2`), and
  `Metric.sqrt_two_mul_hausdorffNoncompactness_le_kuratowskiMeasure` deduces the sharp Hilbert-space
  inequality `√2 χ(A) ≤ α(A)`.
* **Finite-rank orthogonal projections**:
  `HilbertBasis.hilbertProj b s` is the orthogonal projection onto the finite span of
  `{b i | i ∈ s}`, with contraction, orthogonality, idempotency, self-adjointness, commutation,
  and compactness properties. For any monotone exhausting sequence `s : ℕ → Finset ι`, we prove
  strong convergence, weak-diagonal convergence
  (`HilbertBasis.tendsto_toWeakSpace_hilbertProj_comp`), uniform convergence on totally bounded
  sets, the Goldenštein–Gohberg–Markus equality
  `HilbertBasis.hausdorffNoncompactness_eq_iInf_projRemainderSup`, and the diagonal projection MNC
  inequalities `HilbertBasis.hausdorffNoncompactness_image_hilbertProj_le` (constant `1`) and
  `HilbertBasis.kuratowskiMeasure_image_hilbertProj_le` (constant `√2`).
* **Bochner interval-integral interchange**:
  For sequences `v : ℕ → ℝ → H` of `AEStronglyMeasurable` functions on `[a, b]` dominated by an
  `L¹([a, b])` function `ψ` into a separable real Hilbert space `H`, we prove measurability and
  integrability of `t ↦ χ({v n t : n ∈ ℕ})`, the Hausdorff integral interchange inequality
  `Metric.hausdorffNoncompactness_intervalIntegral_le` (constant `1`), the unconditional extended
  Kuratowski lower-Lebesgue bound `Metric.eKuratowskiMeasure_intervalIntegral_le_lintegral`, and the
  Bochner Kuratowski integral interchange inequality `Metric.kuratowskiMeasure_intervalIntegral_le`
  (constant `√2`, plus an equicontinuous version requiring no measurability hypothesis on `α`).
* **Separation and sharpness witnesses**:
  Exact evaluation on the orthonormal basis `E₀ = Set.range (fun n ↦ lp.single 2 n (1 : ℝ))` in
  `ℓ²(ℕ, ℝ)` (`χ(E₀) = 1`, `α(E₀) = √2`), showing sharpness of `√2 χ(A) ≤ α(A)`, alongside
  sharpness witnesses for the constant `1` in the diagonal projection and Bochner integral
  inequalities.

## Main declarations

* `Metric.eKuratowskiMeasure_le_ofReal_two_mul_hausdorffNoncompactness`,
  `Metric.hausdorffNoncompactness_eq_zero_iff_kuratowskiMeasure_eq_zero`,
  `Metric.exists_mem_closedBall_diam_div_sqrt_two`,
  `Metric.hausdorffNoncompactness_le_diam_div_sqrt_two`,
  `Metric.sqrt_two_mul_hausdorffNoncompactness_le_kuratowskiMeasure`.
* `HilbertBasis.hilbertProj`, `HilbertBasis.tendsto_hilbertProj`,
  `HilbertBasis.tendsto_toWeakSpace_hilbertProj_comp`,
  `HilbertBasis.tendsto_projRemainderSup_hilbertProj_eq_zero_of_totallyBounded`,
  `HilbertBasis.hausdorffNoncompactness_eq_iInf_projRemainderSup`,
  `HilbertBasis.hausdorffNoncompactness_image_hilbertProj_le`,
  `HilbertBasis.kuratowskiMeasure_image_hilbertProj_le`.
* `Metric.aestronglyMeasurable_hausdorffNoncompactness_range`,
  `Metric.intervalIntegrable_hausdorffNoncompactness_range`,
  `Metric.hausdorffNoncompactness_intervalIntegral_le`,
  `Metric.eKuratowskiMeasure_intervalIntegral_le_lintegral`,
  `Metric.kuratowskiMeasure_intervalIntegral_le`,
  `Metric.kuratowskiMeasure_intervalIntegral_le_of_equicontinuous`.
* `Metric.hausdorffNoncompactness_range_lp_two_single`,
  `Metric.kuratowskiMeasure_range_lp_two_single`,
  `HilbertBasis.hausdorffNoncompactness_image_hilbertProj_sharp_witness`,
  `Metric.hausdorffNoncompactness_intervalIntegral_sharp_witness`.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Kuratowski–Hausdorff Comparison and Jung's Theorem in Hilbert Spaces -/

namespace Metric

section KuratowskiHausdorffComparison

/-- Extended-real version of the Kuratowski–Hausdorff upper bound on bounded sets. -/
theorem eKuratowskiMeasure_le_ofReal_two_mul_hausdorffNoncompactness {X : Type*}
    [PseudoMetricSpace X] {A : Set X} (hA : IsBounded A) :
    eKuratowskiMeasure A ≤ ENNReal.ofReal (2 * hausdorffNoncompactness A) := by
  rw [← ofReal_kuratowskiMeasure hA]
  exact ENNReal.ofReal_le_ofReal (kuratowskiMeasure_le_two_mul_hausdorff hA)

/-- Two boundedness-guarded measures of noncompactness vanish simultaneously on bounded sets. -/
theorem hausdorffNoncompactness_eq_zero_iff_kuratowskiMeasure_eq_zero {X : Type*}
    [PseudoMetricSpace X] {A : Set X} (hA : IsBounded A) :
    hausdorffNoncompactness A = 0 ↔ kuratowskiMeasure A = 0 := by
  rw [hausdorffNoncompactness_eq_zero_iff hA, kuratowskiMeasure_eq_zero_iff_of_isBounded hA]

end KuratowskiHausdorffComparison

section HilbertJung

variable {H : Type*} [NormedAddCommGroup H]

private noncomputable def chebyshevRadiusSq (S : Set H) (c : H) : ℝ :=
  ⨆ x : S, ‖(x : H) - c‖ ^ 2

private lemma bddAbove_chebyshevRadiusSq {S : Set H} (hS : IsBounded S) (c : H) :
    BddAbove (range fun x : S ↦ ‖(x : H) - c‖ ^ 2) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall c
  refine ⟨max R 0 ^ 2, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((mem_closedBall_iff_norm.mp (hR x.2)).trans (le_max_left R 0)) 2

private lemma chebyshevRadiusSq_nonneg {S : Set H} (hSne : S.Nonempty) (hS : IsBounded S) (c : H) :
    0 ≤ chebyshevRadiusSq S c :=
  (sq_nonneg _).trans (le_ciSup (bddAbove_chebyshevRadiusSq hS c) ⟨hSne.some, hSne.some_mem⟩)

private lemma norm_sub_sq_le_chebyshevRadiusSq {S : Set H} (hS : IsBounded S) (c : H)
    {x : H} (hx : x ∈ S) : ‖x - c‖ ^ 2 ≤ chebyshevRadiusSq S c :=
  le_ciSup (bddAbove_chebyshevRadiusSq hS c) ⟨x, hx⟩

variable [InnerProductSpace ℝ H]

private lemma chebyshevRadiusSq_midpoint_add_le {S : Set H} (hSne : S.Nonempty) (hS : IsBounded S)
    (c₁ c₂ : H) :
    chebyshevRadiusSq S ((1 / 2 : ℝ) • (c₁ + c₂)) + (1 / 4 : ℝ) * ‖c₁ - c₂‖ ^ 2 ≤
      (1 / 2 : ℝ) * (chebyshevRadiusSq S c₁ + chebyshevRadiusSq S c₂) := by
  have : Nonempty S := hSne.to_subtype
  have hsup : chebyshevRadiusSq S ((1 / 2 : ℝ) • (c₁ + c₂)) ≤
      (1 / 2 : ℝ) * (chebyshevRadiusSq S c₁ + chebyshevRadiusSq S c₂) -
        (1 / 4 : ℝ) * ‖c₁ - c₂‖ ^ 2 := by
    refine ciSup_le fun x ↦ ?_
    have hpar := parallelogram_law_with_norm ℝ ((x : H) - c₁) ((x : H) - c₂)
    have hadd : ((x : H) - c₁) + ((x : H) - c₂) =
        (2 : ℝ) • ((x : H) - (1 / 2 : ℝ) • (c₁ + c₂)) := by module
    have hsub : ((x : H) - c₁) - ((x : H) - c₂) = -(c₁ - c₂) := by abel
    rw [hadd, hsub, norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at hpar
    linarith [norm_sub_sq_le_chebyshevRadiusSq hS c₁ x.2,
      norm_sub_sq_le_chebyshevRadiusSq hS c₂ x.2]
  linarith

variable [CompleteSpace H]

private lemma exists_chebyshevCenter {S : Set H} (hSne : S.Nonempty) (hS : IsBounded S) :
    ∃ cStar : H, ∀ y : H, chebyshevRadiusSq S cStar ≤ chebyshevRadiusSq S y := by
  let R2 := ⨅ y : H, chebyshevRadiusSq S y
  have hR2_bdd : BddBelow (range fun y : H ↦ chebyshevRadiusSq S y) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact chebyshevRadiusSq_nonneg hSne hS y⟩
  have hR2_le : ∀ y : H, R2 ≤ chebyshevRadiusSq S y := fun y ↦ ciInf_le hR2_bdd y
  choose c hc using fun n : ℕ ↦
    exists_lt_of_ciInf_lt (lt_add_of_le_of_pos (le_refl R2) Nat.one_div_pos_of_nat)
  have hcauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (mul_pos hε hε) (by norm_num : (0 : ℝ) < 4))
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hsq : ‖c p - c q‖ ^ 2 < ε ^ 2 := by
      let a : ℝ := 1 / ((N : ℝ) + 1)
      have hp' : chebyshevRadiusSq S (c p) < R2 + a :=
        (hc p).trans_le (add_le_add_right (Nat.one_div_le_one_div hp) R2)
      have hq' : chebyshevRadiusSq S (c q) < R2 + a :=
        (hc q).trans_le (add_le_add_right (Nat.one_div_le_one_div hq) R2)
      have hmid := chebyshevRadiusSq_midpoint_add_le hSne hS (c p) (c q)
      have hRmid := hR2_le ((1 / 2 : ℝ) • (c p + c q))
      have h1 : (1 / 4 : ℝ) * ‖c p - c q‖ ^ 2 < a := by linarith [hmid, hRmid, hp', hq']
      have h4 : 4 * a < ε ^ 2 := by
        have := mul_lt_mul_of_pos_left hN (by norm_num : (0 : ℝ) < 4)
        linarith
      linarith [h1, h4]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨cStar, hcStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨cStar, fun y ↦ le_trans ?_ (hR2_le y)⟩
  have : Nonempty S := hSne.to_subtype
  refine ciSup_le fun x ↦ le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := (x : H))).sub hcStar_lim).norm.pow 2)
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := R2)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    (Eventually.of_forall fun n ↦ (norm_sub_sq_le_chebyshevRadiusSq hS (c n) x.2).trans (hc n).le)

private lemma chebyshevCenter_mem_closure_convexHull_tail {S : Set H} (hSne : S.Nonempty)
    (hS : IsBounded S) {cStar : H}
    (hmin : ∀ y : H, chebyshevRadiusSq S cStar ≤ chebyshevRadiusSq S y)
    {ε : ℝ} (hε : 0 < ε) :
    cStar ∈ closure (convexHull ℝ {x ∈ S | chebyshevRadiusSq S cStar - ε ≤ ‖x - cStar‖ ^ 2}) := by
  let R2 := chebyshevRadiusSq S cStar
  let E := {x ∈ S | R2 - ε ≤ ‖x - cStar‖ ^ 2}
  let K := closure (convexHull ℝ E)
  by_contra hcK
  have hE_ne : E.Nonempty := by
    have : Nonempty S := hSne.to_subtype
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show R2 - ε < chebyshevRadiusSq S cStar by linarith)
    exact ⟨x.1, x.2, hx.le⟩
  obtain ⟨f, u, hfc, hfu⟩ := geometric_hahn_banach_point_closed
    ((convex_convexHull ℝ E).closure) isClosed_closure hcK
  let v : H := (InnerProductSpace.toDual ℝ H).symm f
  have hv_apply : ∀ y : H, f y = ⟪v, y⟫_ℝ := fun y ↦
    (InnerProductSpace.toDual_symm_apply (x := y) (y := f)).symm
  let δ := u - f cStar
  have hδ : 0 < δ := sub_pos.mpr hfc
  have hv_mem : ∀ x ∈ E, δ < ⟪v, x - cStar⟫_ℝ := fun x hx ↦ by
    have hux := hfu x (subset_closure (subset_convexHull ℝ E hx))
    rw [inner_sub_right, ← hv_apply x, ← hv_apply cStar]; linarith
  obtain ⟨M, hM⟩ := hS.subset_closedBall cStar
  set M₀ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM_bound : ∀ x ∈ S, ‖x - cStar‖ ≤ M₀ := fun x hx ↦
    (mem_closedBall_iff_norm.mp (hM hx)).trans (le_max_left M 0)
  let K₀ := ‖v‖ ^ 2 + 2 * M₀ * ‖v‖ + δ + 1
  have hK₀_pos : 0 < K₀ := by positivity
  let t : ℝ := min 1 (min (δ / (‖v‖ ^ 2 + 1)) ((ε / 2) / K₀))
  have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (div_pos hδ (by positivity))
    (div_pos (half_pos hε) hK₀_pos))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_v : t * ‖v‖ ^ 2 ≤ δ := by
    have ht1 : t ≤ δ / (‖v‖ ^ 2 + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc t * ‖v‖ ^ 2 ≤ (δ / (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ht1 (sq_nonneg _)
      _ ≤ (δ / (‖v‖ ^ 2 + 1)) * (‖v‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (div_nonneg hδ.le (by positivity))
      _ = δ := div_mul_cancel₀ δ (by positivity)
  have ht_K₀ : t * K₀ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hK₀_pos.le).trans_eq
      (div_mul_cancel₀ (ε / 2) hK₀_pos.ne')
  have hpt : ∀ x ∈ S, ‖x - (cStar + t • v)‖ ^ 2 ≤ R2 - min (t * δ) (ε / 2) := fun x hx ↦ by
    have hexp : ‖x - (cStar + t • v)‖ ^ 2 =
        ‖x - cStar‖ ^ 2 - 2 * t * ⟪v, x - cStar⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [show x - (cStar + t • v) = (x - cStar) - t • v by abel, norm_sub_sq_real,
        inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_comm]
      ring
    rw [hexp]
    by_cases hxE : x ∈ E
    · have h1 : ‖x - cStar‖ ^ 2 ≤ R2 := norm_sub_sq_le_chebyshevRadiusSq hS cStar hx
      have h2 := mul_lt_mul_of_pos_left (hv_mem x hxE) (mul_pos zero_lt_two ht_pos)
      have h3 : t ^ 2 * ‖v‖ ^ 2 ≤ t * δ := by nlinarith
      exact (show _ ≤ R2 - t * δ by linarith).trans (sub_le_sub_left (min_le_left _ _) R2)
    · have hlt : ‖x - cStar‖ ^ 2 < R2 - ε := by by_contra! hge; exact hxE ⟨hx, hge⟩
      have hcs : -(M₀ * ‖v‖) ≤ ⟪v, x - cStar⟫_ℝ := by
        have h := neg_le_of_abs_le (abs_real_inner_le_norm v (x - cStar))
        have hmul : ‖v‖ * ‖x - cStar‖ ≤ M₀ * ‖v‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hM_bound x hx) (norm_nonneg v)
        linarith
      have ht_sq : t ^ 2 ≤ t := by nlinarith
      have h1 : -(2 * t * ⟪v, x - cStar⟫_ℝ) ≤ 2 * t * (M₀ * ‖v‖) := by nlinarith
      have h2 : t ^ 2 * ‖v‖ ^ 2 ≤ t * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right ht_sq (sq_nonneg _)
      have h3 : 2 * t * (M₀ * ‖v‖) + t * ‖v‖ ^ 2 ≤ t * K₀ := by dsimp [K₀]; nlinarith
      exact (show _ ≤ R2 - ε / 2 by linarith).trans (sub_le_sub_left (min_le_right _ _) R2)
  have : Nonempty S := hSne.to_subtype
  have hsup : chebyshevRadiusSq S (cStar + t • v) ≤ R2 - min (t * δ) (ε / 2) :=
    ciSup_le fun x ↦ hpt x.1 x.2
  linarith [hmin (cStar + t • v), lt_min (mul_pos ht_pos hδ) (half_pos hε)]

/-- **Jung's theorem in real Hilbert spaces**: every nonempty bounded subset `S` of a real Hilbert
space `H` is contained in a closed ball of radius `Metric.diam S / √2` centered at a point in the
closed convex hull of `S`. -/
theorem exists_mem_closedBall_diam_div_sqrt_two {S : Set H} (hSne : S.Nonempty) (hS : IsBounded S) :
    ∃ c ∈ closure (convexHull ℝ S), ∀ x ∈ S, ‖x - c‖ ≤ Metric.diam S / Real.sqrt 2 := by
  obtain ⟨cStar, hmin⟩ := exists_chebyshevCenter hSne hS
  set R2 := chebyshevRadiusSq S cStar
  have hmem : cStar ∈ closure (convexHull ℝ S) :=
    closure_mono (convexHull_mono fun _ ↦ And.left)
      (chebyshevCenter_mem_closure_convexHull_tail hSne hS hmin zero_lt_one)
  have h2R2 : 2 * R2 ≤ Metric.diam S ^ 2 := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := min (1 / 2) (η / 4)
    have hε : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_eta : 4 * ε ≤ η := by linarith [min_le_right (1 / 2 : ℝ) (η / 4)]
    obtain ⟨w, hw_hull, hw_dist⟩ := Metric.mem_closure_iff.mp
      (chebyshevCenter_mem_closure_convexHull_tail hSne hS hmin hε) ε hε
    rw [mem_convexHull_iff_exists_fintype] at hw_hull
    obtain ⟨ι, _, l, p, hl₀, hl₁, hp_mem, hlp⟩ := hw_hull
    have hident : ∑ i : ι, ∑ j : ι, l i * l j * ‖p i - p j‖ ^ 2 =
        2 * (∑ i : ι, l i * ‖p i - cStar‖ ^ 2) - 2 * ‖w - cStar‖ ^ 2 := by
      have hexp : ∀ i j : ι, ‖p i - p j‖ ^ 2 =
          ‖p i - cStar‖ ^ 2 + ‖p j - cStar‖ ^ 2 - 2 * ⟪p i - cStar, p j - cStar⟫_ℝ := fun i j ↦ by
        rw [show p i - p j = (p i - cStar) - (p j - cStar) by abel, norm_sub_sq_real]; ring
      simp_rw [hexp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ i : ι, ∑ j : ι, l i * l j * ‖p i - cStar‖ ^ 2 =
          ∑ i : ι, l i * ‖p i - cStar‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ j : ι, l i * l j * ‖p i - cStar‖ ^ 2
            = (l i * ‖p i - cStar‖ ^ 2) * ∑ j : ι, l j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = l i * ‖p i - cStar‖ ^ 2 := by rw [hl₁, mul_one]
      have hs2 : ∑ i : ι, ∑ j : ι, l i * l j * ‖p j - cStar‖ ^ 2 =
          ∑ j : ι, l j * ‖p j - cStar‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc ∑ i : ι, l i * l j * ‖p j - cStar‖ ^ 2
            = (∑ i : ι, l i) * (l j * ‖p j - cStar‖ ^ 2) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = l j * ‖p j - cStar‖ ^ 2 := by rw [hl₁, one_mul]
      have hs3 : ∑ i : ι, ∑ j : ι, l i * l j * (2 * ⟪p i - cStar, p j - cStar⟫_ℝ) =
          2 * ‖w - cStar‖ ^ 2 := by
        have hvec : ∑ i : ι, l i • (p i - cStar) = w - cStar := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, hlp, ← Finset.sum_smul, hl₁, one_smul]
        rw [← hvec, ← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum, real_inner_smul_left, inner_smul_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hs1, hs2, hs3]; ring
    have hlhs : ∑ i : ι, ∑ j : ι, l i * l j * ‖p i - p j‖ ^ 2 ≤ Metric.diam S ^ 2 := by
      calc ∑ i : ι, ∑ j : ι, l i * l j * ‖p i - p j‖ ^ 2
          ≤ ∑ i : ι, ∑ j : ι, l i * l j * Metric.diam S ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                ((dist_eq_norm (p i) (p j)).symm.trans_le
                  (dist_le_diam_of_mem hS (hp_mem i).1 (hp_mem j).1)) 2)
                (mul_nonneg (hl₀ i) (hl₀ j))
        _ = ∑ i : ι, (l i * Metric.diam S ^ 2) * ∑ j : ι, l j :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = Metric.diam S ^ 2 := by rw [hl₁]; simp_rw [mul_one, ← Finset.sum_mul, hl₁, one_mul]
    have hsum_lb : R2 - ε ≤ ∑ i : ι, l i * ‖p i - cStar‖ ^ 2 := by
      calc R2 - ε = ∑ i : ι, l i * (R2 - ε) := by rw [← Finset.sum_mul, hl₁, one_mul]
        _ ≤ ∑ i : ι, l i * ‖p i - cStar‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp_mem i).2 (hl₀ i)
    have hw_sq : ‖w - cStar‖ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_eq_norm, norm_sub_rev] using hw_dist.le) 2
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    linarith
  refine ⟨cStar, hmem, fun x hx ↦ ?_⟩
  have hsq : ‖x - cStar‖ ^ 2 ≤ (Metric.diam S / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    linarith [norm_sub_sq_le_chebyshevRadiusSq hS cStar hx]
  exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg diam_nonneg (Real.sqrt_nonneg 2)) hsq

/-- Jung's theorem in real Hilbert spaces without explicit convex-hull witness. -/
theorem exists_norm_sub_le_diam_div_sqrt_two {S : Set H} (hSne : S.Nonempty) (hS : IsBounded S) :
    ∃ c : H, ∀ x ∈ S, ‖x - c‖ ≤ Metric.diam S / Real.sqrt 2 :=
  let ⟨c, _, hc⟩ := exists_mem_closedBall_diam_div_sqrt_two hSne hS
  ⟨c, hc⟩

/-- In a real Hilbert space, the Hausdorff measure of noncompactness of any bounded set `S` is at
most `Metric.diam S / √2`. -/
theorem hausdorffNoncompactness_le_diam_div_sqrt_two {S : Set H} (hS : IsBounded S) :
    hausdorffNoncompactness S ≤ Metric.diam S / Real.sqrt 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · obtain ⟨c, hc⟩ := exists_norm_sub_le_diam_div_sqrt_two hSne hS
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hpos : 0 < Metric.diam S / Real.sqrt 2 + δ :=
      add_pos_of_nonneg_of_pos (div_nonneg diam_nonneg (Real.sqrt_nonneg 2)) hδ
    exact hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos ⟨{c}, finite_singleton c, fun x hx ↦
      ⟨c, rfl, (dist_eq_norm x c).symm ▸ (hc x hx).trans_lt (lt_add_of_pos_right _ hδ)⟩⟩

/-- **Hilbert-space Kuratowski–Hausdorff lower bound**: in any real Hilbert space `H`, every
bounded set `A ⊆ H` satisfies `√2 * hausdorffNoncompactness A ≤ kuratowskiMeasure A`. -/
theorem sqrt_two_mul_hausdorffNoncompactness_le_kuratowskiMeasure {A : Set H} (hA : IsBounded A) :
    Real.sqrt 2 * hausdorffNoncompactness A ≤ kuratowskiMeasure A := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [mul_comm, ← le_div_iff₀ hsqrt]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  have hlt : eKuratowskiMeasure A <
      ((NNReal.mk (kuratowskiMeasure A) (kuratowskiMeasure_nonneg A) + NNReal.mk η hη.le : ℝ≥0) :
        ℝ≥0∞) := by
    rw [← ofReal_kuratowskiMeasure hA, ENNReal.coe_add,
      ← ENNReal.ofReal_eq_coe_nnreal (kuratowskiMeasure_nonneg A),
      ← ENNReal.ofReal_eq_coe_nnreal hη.le, ← ENNReal.ofReal_add (kuratowskiMeasure_nonneg A) hη.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [kuratowskiMeasure_nonneg A])).mpr
      (lt_add_of_pos_right _ hη)
  obtain ⟨r, hr⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨n, hn⟩, hrl⟩ := iInf_lt_iff.mp hr
  have hr_le : (r : ℝ) ≤ kuratowskiMeasure A + η := by
    have h1 : (r : ℝ≥0∞) < ENNReal.ofReal (kuratowskiMeasure A + η) := by
      simpa [ENNReal.coe_add, ENNReal.ofReal_add (kuratowskiMeasure_nonneg A) hη.le,
        ENNReal.ofReal_eq_coe_nnreal (kuratowskiMeasure_nonneg A),
        ENNReal.ofReal_eq_coe_nnreal hη.le] using hrl
    rw [← ENNReal.ofReal_coe_nnreal] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith [kuratowskiMeasure_nonneg A])).mp h1).le
  rcases hasDiamCover_iff.mp hn with ⟨U, hU_cov, hU_diam⟩
  have hex : ∀ i : Fin n, ∃ c : H, ∀ x ∈ U i,
      dist x c < (kuratowskiMeasure A + η) / Real.sqrt 2 + η := fun i ↦ by
    rcases (U i).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun x hx ↦ (hemp ▸ hx).elim⟩
    · obtain ⟨c, hc⟩ := exists_norm_sub_le_diam_div_sqrt_two hne (hU_diam i).1
      refine ⟨c, fun x hx ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖x - c‖ ≤ Metric.diam (U i) / Real.sqrt 2 := hc x hx
        _ ≤ (r : ℝ) / Real.sqrt 2 := div_le_div_of_nonneg_right (hU_diam i).2 hsqrt.le
        _ ≤ (kuratowskiMeasure A + η) / Real.sqrt 2 :=
            div_le_div_of_nonneg_right hr_le hsqrt.le
        _ < (kuratowskiMeasure A + η) / Real.sqrt 2 + η := lt_add_of_pos_right _ hη
  choose c hc using hex
  have hpos : 0 < (kuratowskiMeasure A + η) / Real.sqrt 2 + η :=
    add_pos_of_nonneg_of_pos (div_nonneg (add_nonneg (kuratowskiMeasure_nonneg A) hη.le)
      hsqrt.le) hη
  have hnet : hausdorffNoncompactness A ≤ (kuratowskiMeasure A + η) / Real.sqrt 2 + η :=
    hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos
      ⟨range c, finite_range c, fun x hx ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hU_cov hx)
        exact ⟨c i, mem_range_self i, hc i x hi⟩⟩
  have h1sqrt : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  calc hausdorffNoncompactness A
      ≤ (kuratowskiMeasure A + η) / Real.sqrt 2 + η := hnet
    _ = kuratowskiMeasure A / Real.sqrt 2 + (η / Real.sqrt 2 + η) := by ring
    _ ≤ kuratowskiMeasure A / Real.sqrt 2 + (η + η) := by gcongr; exact div_le_self hη.le h1sqrt
    _ = kuratowskiMeasure A / Real.sqrt 2 + δ := by dsimp [η]; ring

/-- Unconditional extended-real version of `√2 * χ(A) ≤ α(A)` in real Hilbert spaces. -/
theorem ofReal_sqrt_two_mul_hausdorffNoncompactness_le_eKuratowskiMeasure (A : Set H) :
    ENNReal.ofReal (Real.sqrt 2 * hausdorffNoncompactness A) ≤ eKuratowskiMeasure A := by
  by_cases hA : IsBounded A
  · rw [← ofReal_kuratowskiMeasure hA]
    exact ENNReal.ofReal_le_ofReal (sqrt_two_mul_hausdorffNoncompactness_le_kuratowskiMeasure hA)
  · have hzero : hausdorffNoncompactness A = 0 := by
      have hempty : {ε : ℝ | 0 < ε ∧ HasFiniteEpsNet ε A} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ by
          rw [Set.mem_ofPred_eq] at h; exact hA h.2.isBounded
      rw [hausdorffNoncompactness_def, hempty, Real.sInf_empty]
    simp [hzero]

/-- Divided form of the Hilbert-space Kuratowski–Hausdorff inequality for bounded sets. -/
theorem hausdorffNoncompactness_le_kuratowskiMeasure_div_sqrt_two {A : Set H} (hA : IsBounded A) :
    hausdorffNoncompactness A ≤ kuratowskiMeasure A / Real.sqrt 2 :=
  (le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr
    (by rw [mul_comm]; exact sqrt_two_mul_hausdorffNoncompactness_le_kuratowskiMeasure hA)

end HilbertJung

end Metric

/-! ### 2. Finite-Rank Orthogonal Projections in a Hilbert Basis -/

namespace HilbertBasis

section Basic

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The orthogonal projection onto the finite subspace spanned by `{b i | i ∈ s}` for a Hilbert
basis `b : HilbertBasis ι 𝕜 H` and finite subset `s : Finset ι`. -/
noncomputable def hilbertProj (b : HilbertBasis ι 𝕜 H) (s : Finset ι) : H →L[𝕜] H :=
  ∑ i ∈ s, (innerSL 𝕜 (b i)).smulRight (b i)

lemma hilbertProj_def (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    b.hilbertProj s = ∑ i ∈ s, (innerSL 𝕜 (b i)).smulRight (b i) :=
  rfl

@[simp]
lemma hilbertProj_empty (b : HilbertBasis ι 𝕜 H) : b.hilbertProj ∅ = 0 := by
  simp [hilbertProj_def]

theorem hilbertProj_apply (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x : H) :
    b.hilbertProj s x = ∑ i ∈ s, ⟪b i, x⟫_𝕜 • b i := by
  simp [hilbertProj_def, _root_.sum_apply]

theorem hilbertProj_eq_toUnconditionalSchauderBasis_proj (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    b.hilbertProj s = b.toUnconditionalSchauderBasis.proj s :=
  rfl

@[simp]
theorem inner_basis_hilbertProj [DecidableEq ι] (b : HilbertBasis ι 𝕜 H) (s : Finset ι)
    (i : ι) (x : H) :
    ⟪b i, b.hilbertProj s x⟫_𝕜 = if i ∈ s then ⟪b i, x⟫_𝕜 else 0 := by
  rw [hilbertProj_apply, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp only [mul_ite, mul_one, mul_zero]
  simp

@[simp]
theorem hilbertProj_apply_basis [DecidableEq ι] (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (i : ι) :
    b.hilbertProj s (b i) = if i ∈ s then b i else 0 := by
  rw [hilbertProj_apply]
  simp_rw [orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
  simp

theorem inner_basis_sub_hilbertProj (b : HilbertBasis ι 𝕜 H) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (x : H) :
    ⟪b i, x - b.hilbertProj s x⟫_𝕜 = 0 := by
  classical
  rw [inner_sub_right, inner_basis_hilbertProj, ite_eq_left hi, sub_self]

/-- Orthogonality of `b.hilbertProj s x` and `x - b.hilbertProj s x`. -/
theorem inner_hilbertProj_sub_self (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x : H) :
    ⟪b.hilbertProj s x, x - b.hilbertProj s x⟫_𝕜 = 0 := by
  set r := x - b.hilbertProj s x
  rw [hilbertProj_apply, sum_inner]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [inner_smul_left, inner_basis_sub_hilbertProj b hi x, mul_zero]

theorem inner_sub_hilbertProj_right (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x : H) :
    ⟪x - b.hilbertProj s x, b.hilbertProj s x⟫_𝕜 = 0 :=
  inner_eq_zero_symm.mp (b.inner_hilbertProj_sub_self s x)

/-- Pythagorean decomposition `‖P_s x‖² + ‖x - P_s x‖² = ‖x‖²`. -/
theorem norm_hilbertProj_sq_add_norm_sub_sq (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x : H) :
    ‖b.hilbertProj s x‖ ^ 2 + ‖x - b.hilbertProj s x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (b.hilbertProj s x) (x - b.hilbertProj s x) (b.inner_hilbertProj_sub_self s x)
  rw [add_sub_cancel] at h
  simpa only [sq] using h.symm

/-- Every finite-subset Hilbert basis projection satisfies `‖P_s x‖ ≤ ‖x‖`. -/
theorem norm_hilbertProj_apply_le (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x : H) :
    ‖b.hilbertProj s x‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  linarith [b.norm_hilbertProj_sq_add_norm_sub_sq s x, sq_nonneg ‖x - b.hilbertProj s x‖]

/-- Every complementary finite-subset Hilbert basis projection satisfies `‖x - P_s x‖ ≤ ‖x‖`. -/
theorem norm_sub_hilbertProj_apply_le (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x : H) :
    ‖x - b.hilbertProj s x‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  linarith [b.norm_hilbertProj_sq_add_norm_sub_sq s x, sq_nonneg ‖b.hilbertProj s x‖]

/-- Every finite-subset Hilbert basis projection is a contraction (`‖P_s‖ ≤ 1`). -/
theorem norm_hilbertProj_le_one (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    ‖b.hilbertProj s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using b.norm_hilbertProj_apply_le s x

/-- Every complementary finite-subset Hilbert basis projection is a contraction
(`‖I - P_s‖ ≤ 1`). -/
theorem norm_id_sub_hilbertProj_le_one (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    ‖ContinuousLinearMap.id 𝕜 H - b.hilbertProj s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul, sub_apply, ContinuousLinearMap.id_apply] using
      b.norm_sub_hilbertProj_apply_le s x

/-- Commutation of finite-subset Hilbert basis projections: `P_s (P_t x) = P_{s ∩ t} x`. -/
@[simp]
theorem hilbertProj_hilbertProj [DecidableEq ι] (b : HilbertBasis ι 𝕜 H) (s t : Finset ι) (x : H) :
    b.hilbertProj s (b.hilbertProj t x) = b.hilbertProj (s ∩ t) x := by
  simp only [hilbertProj_eq_toUnconditionalSchauderBasis_proj]
  convert b.toUnconditionalSchauderBasis.proj_comp s t x

/-- Operator composition law `P_s ∘ P_t = P_{s ∩ t}`. -/
@[simp]
theorem hilbertProj_comp_hilbertProj [DecidableEq ι] (b : HilbertBasis ι 𝕜 H) (s t : Finset ι) :
    (b.hilbertProj s).comp (b.hilbertProj t) = b.hilbertProj (s ∩ t) :=
  ContinuousLinearMap.ext fun x ↦ b.hilbertProj_hilbertProj s t x

/-- Pointwise idempotency of `b.hilbertProj s`. -/
@[simp]
theorem hilbertProj_idempotent_apply (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x : H) :
    b.hilbertProj s (b.hilbertProj s x) = b.hilbertProj s x := by
  classical
  simpa only [Finset.inter_self] using b.hilbertProj_hilbertProj s s x

/-- Operator idempotency `P_s ∘ P_s = P_s`. -/
@[simp]
theorem hilbertProj_comp_self (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    (b.hilbertProj s).comp (b.hilbertProj s) = b.hilbertProj s :=
  ContinuousLinearMap.ext fun x ↦ b.hilbertProj_idempotent_apply s x

/-- Symmetry of `b.hilbertProj s` with respect to the inner product. -/
theorem inner_hilbertProj_left (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (x y : H) :
    ⟪b.hilbertProj s x, y⟫_𝕜 = ⟪x, b.hilbertProj s y⟫_𝕜 := by
  simp only [hilbertProj_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Self-adjointness of `b.hilbertProj s` in a Hilbert space. -/
@[simp]
theorem adjoint_hilbertProj [CompleteSpace H] (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    (b.hilbertProj s).adjoint = b.hilbertProj s := by
  ext x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, b.inner_hilbertProj_left]

/-- Every finite-subset Hilbert basis projection has finite-dimensional range. -/
theorem hasFiniteRange_hilbertProj (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    ((b.hilbertProj s : H →ₗ[𝕜] H)).HasFiniteRange := by
  change (b.hilbertProj s).toLinearMap.range.FG
  rw [hilbertProj_eq_toUnconditionalSchauderBasis_proj,
    b.toUnconditionalSchauderBasis.range_proj_eq_span s]
  classical
  exact ⟨s.image b, by simp⟩

/-- Every finite-subset Hilbert basis projection is a compact operator. -/
theorem isCompactOperator_hilbertProj (b : HilbertBasis ι 𝕜 H) (s : Finset ι) :
    IsCompactOperator (b.hilbertProj s) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_real 𝕜
  exact (b.hasFiniteRange_hilbertProj s).isCompactOperator

/-- Monotonicity of remainder norms under inclusion of index subsets: `s₁ ⊆ s₂` implies
`‖x - P_{s₂} x‖ ≤ ‖x - P_{s₁} x‖`. -/
theorem norm_sub_hilbertProj_le_of_subset (b : HilbertBasis ι 𝕜 H) {s₁ s₂ : Finset ι}
    (hs : s₁ ⊆ s₂) (x : H) :
    ‖x - b.hilbertProj s₂ x‖ ≤ ‖x - b.hilbertProj s₁ x‖ := by
  classical
  have hdiff : b.hilbertProj s₂ x - b.hilbertProj s₁ x =
      ∑ i ∈ s₂ \ s₁, ⟪b i, x⟫_𝕜 • b i := by
    simp only [hilbertProj_apply]; rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  have horth : ⟪b.hilbertProj s₂ x - b.hilbertProj s₁ x, x - b.hilbertProj s₂ x⟫_𝕜 = 0 := by
    rw [hdiff, sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_left, b.inner_basis_sub_hilbertProj (Finset.mem_sdiff.mp hi).1 x, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (b.hilbertProj s₂ x - b.hilbertProj s₁ x) (x - b.hilbertProj s₂ x) horth
  rw [show (b.hilbertProj s₂ x - b.hilbertProj s₁ x) + (x - b.hilbertProj s₂ x) =
      x - b.hilbertProj s₁ x by abel] at hpyth
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  simp only [sq]
  linarith [mul_self_nonneg ‖b.hilbertProj s₂ x - b.hilbertProj s₁ x‖]

end Basic

section Exhaustion

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Any monotone sequence of `Finset ι` exhausting `ι` tends to `atTop : Filter (Finset ι)`. -/
theorem tendsto_finset_atTop_of_monotone_iUnion_eq_univ {s : ℕ → Finset ι} (hs_mono : Monotone s)
    (hs_union : ⋃ n, (s n : Set ι) = Set.univ) :
    Tendsto s atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro t
  have hex : ∀ i : ι, ∃ n : ℕ, i ∈ s n := fun i ↦ by
    have hi : i ∈ ⋃ n, (s n : Set ι) := hs_union.symm ▸ mem_univ i
    simpa only [mem_iUnion, Finset.mem_coe] using hi
  choose idx hidx using hex
  exact ⟨t.sup idx, fun n hn i hi ↦ hs_mono ((Finset.le_sup hi).trans hn) (hidx i)⟩

/-- Pointwise strong convergence `P_{s n} x → x` along any monotone exhausting sequence `s`. -/
theorem tendsto_hilbertProj (b : HilbertBasis ι 𝕜 H) {s : ℕ → Finset ι} (hs_mono : Monotone s)
    (hs_union : ⋃ n, (s n : Set ι) = Set.univ) (x : H) :
    Tendsto (fun n ↦ b.hilbertProj (s n) x) atTop (𝓝 x) := by
  have hexp := b.hasSum_repr x
  rw [HasSum, SummationFilter.unconditional_filter] at hexp
  have hexp' : Tendsto (fun t : Finset ι ↦ b.hilbertProj t x) atTop (𝓝 x) := by
    simpa only [hilbertProj_apply, ← b.repr_apply_apply] using hexp
  exact hexp'.comp (tendsto_finset_atTop_of_monotone_iUnion_eq_univ hs_mono hs_union)

/-- Remainder norms `n ↦ ‖x - P_{s n} x‖` decrease monotonically along a monotone `s`. -/
theorem antitone_norm_sub_hilbertProj (b : HilbertBasis ι 𝕜 H) {s : ℕ → Finset ι}
    (hs_mono : Monotone s) (x : H) :
    Antitone (fun n ↦ ‖x - b.hilbertProj (s n) x‖) := fun _ _ hmn ↦
  b.norm_sub_hilbertProj_le_of_subset (hs_mono hmn) x

/-- Weak-diagonal convergence: if `φ n → ∞` and `x n ⇀ x₀` in `WeakSpace 𝕜 H`, then
`P_{s (φ n)} (x n) ⇀ x₀` in `WeakSpace 𝕜 H`. -/
theorem tendsto_toWeakSpace_hilbertProj_comp [CompleteSpace H] (b : HilbertBasis ι 𝕜 H)
    {s : ℕ → Finset ι} (hs_mono : Monotone s) (hs_union : ⋃ n, (s n : Set ι) = Set.univ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {x : ℕ → H} {x₀ : H}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 H (x n)) atTop (𝓝 (toWeakSpace 𝕜 H x₀))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 H (b.hilbertProj (s (φ n)) (x n))) atTop
      (𝓝 (toWeakSpace 𝕜 H x₀)) := by
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖x n‖ ≤ C := by
    let g : ℕ → StrongDual 𝕜 H →L[𝕜] 𝕜 := fun n ↦
      NormedSpace.inclusionInDoubleDualLi 𝕜 (E := H) (x n)
    have hpt : ∀ f : StrongDual 𝕜 H, ∃ C : ℝ, ∀ n : ℕ, ‖g n f‖ ≤ C := fun f ↦ by
      have hf : Tendsto (fun n ↦ ‖f (x n)‖) atTop (𝓝 ‖f x₀‖) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx f).norm
      obtain ⟨C, hC⟩ := (hf.cauchySeq.isBounded_range).subset_closedBall 0
      refine ⟨C, fun n ↦ ?_⟩
      change ‖f (x n)‖ ≤ C
      simpa only [mem_closedBall_zero_iff, norm_norm] using hC (mem_range_self n)
    obtain ⟨C, hC⟩ := banach_steinhaus hpt
    exact ⟨C, fun n ↦ by simpa only [g, LinearIsometry.norm_map] using hC n⟩
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let y : H := (InnerProductSpace.toDual 𝕜 H).symm f
  have hy_eq : ∀ z : H, f z = ⟪y, z⟫_𝕜 := fun z ↦
    (InnerProductSpace.toDual_symm_apply (x := z) (y := f)).symm
  have hfx := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx f
  have hsub : Tendsto (fun n ↦ f (b.hilbertProj (s (φ n)) (x n)) - f (x n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hproj_y : Tendsto (fun n ↦ ‖b.hilbertProj (s (φ n)) y - y‖ * C) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_mul] using
        (((b.tendsto_hilbertProj hs_mono hs_union y).comp hφ).sub
          (tendsto_const_nhds (x := y))).norm.mul_const C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hproj_y
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [hy_eq, hy_eq, ← b.inner_hilbertProj_left, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hsub.add hfx

/-- For any bounded `A ⊆ H`, `n ↦ NormedSpace.projRemainderSup (b.hilbertProj (s n)) A` is
antitone along any monotone sequence `s`. -/
theorem antitone_projRemainderSup_hilbertProj (b : HilbertBasis ι 𝕜 H) {s : ℕ → Finset ι}
    (hs_mono : Monotone s) {A : Set H} (hA : IsBounded A) :
    Antitone (fun n ↦ NormedSpace.projRemainderSup (b.hilbertProj (s n)) A) := fun _ _ hmn ↦
  NormedSpace.projRemainderSup_le _ (NormedSpace.projRemainderSup_nonneg _ _) fun x hx ↦
    ((b.antitone_norm_sub_hilbertProj hs_mono x) hmn).trans
      (NormedSpace.le_projRemainderSup _ hA hx)

/-- **Goldenštein–Gohberg–Markus equality for Hilbert projections**: for any bounded `A ⊆ H` and
monotone exhausting `s : ℕ → Finset ι`,
`hausdorffNoncompactness A = ⨅ n, projRemainderSup (b.hilbertProj (s n)) A`. -/
theorem hausdorffNoncompactness_eq_iInf_projRemainderSup (b : HilbertBasis ι 𝕜 H)
    {s : ℕ → Finset ι} (hs_mono : Monotone s) (hs_union : ⋃ n, (s n : Set ι) = Set.univ)
    {A : Set H} (hA : IsBounded A) :
    Metric.hausdorffNoncompactness A =
      ⨅ n, NormedSpace.projRemainderSup (b.hilbertProj (s n)) A := by
  have hb_bdd : BddBelow (range fun n ↦ NormedSpace.projRemainderSup (b.hilbertProj (s n)) A) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact NormedSpace.projRemainderSup_nonneg _ _⟩
  refine le_antisymm (le_ciInf fun n ↦ ?_) ?_
  · have hsub : A ⊆ b.hilbertProj (s n) '' A +
        (ContinuousLinearMap.id 𝕜 H - b.hilbertProj (s n)) '' A := fun x hx ↦
      ⟨b.hilbertProj (s n) x, ⟨x, hx, rfl⟩, x - b.hilbertProj (s n) x, ⟨x, hx, rfl⟩,
        add_sub_cancel _ _⟩
    have hb1 := (b.hilbertProj (s n)).lipschitzWith.isBounded_image hA
    have hb2 := (ContinuousLinearMap.id 𝕜 H - b.hilbertProj (s n)).lipschitzWith.isBounded_image hA
    have hchi1 : Metric.hausdorffNoncompactness (b.hilbertProj (s n) '' A) = 0 := by
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
      exact Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded
        (((b.isCompactOperator_hilbertProj (s n)).totallyBounded_image_closedBall
          (f := (b.hilbertProj (s n) : H →ₗ[𝕜] H)) R).subset
            (image_mono fun x hx ↦ mem_closedBall_zero_iff.mpr (hR x hx)))
    have hball : (ContinuousLinearMap.id 𝕜 H - b.hilbertProj (s n)) '' A ⊆
        Metric.closedBall (0 : H) (NormedSpace.projRemainderSup (b.hilbertProj (s n)) A) := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.mpr (NormedSpace.le_projRemainderSup _ hA hx)
    have hchi2 := (Metric.hausdorffNoncompactness_mono hball Metric.isBounded_closedBall).trans
      (Metric.hausdorffNoncompactness_closedBall_le 0 (NormedSpace.projRemainderSup_nonneg _ _))
    have hmono := (Metric.hausdorffNoncompactness_mono hsub (hb1.add hb2)).trans
      (Metric.hausdorffNoncompactness_add_le hb1 hb2)
    linarith
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hA
      (show Metric.hausdorffNoncompactness A < Metric.hausdorffNoncompactness A + δ / 2 by
        linarith)
    have hnet_ev : ∀ᶠ n in atTop, ∀ y ∈ S, ‖y - b.hilbertProj (s n) y‖ < δ / 2 := by
      refine (Filter.eventually_all_finite hS_fin).mpr fun y _ ↦ ?_
      have hlim : Tendsto (fun n ↦ ‖y - b.hilbertProj (s n) y‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using
          ((tendsto_const_nhds (x := y)).sub (b.tendsto_hilbertProj hs_mono hs_union y)).norm
      exact (Metric.tendsto_nhds.mp hlim (δ / 2) (half_pos hδ)).mono fun n hn ↦ by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hn
    obtain ⟨N, hN⟩ := hnet_ev.exists
    refine (ciInf_le hb_bdd N).trans (NormedSpace.projRemainderSup_le _
      (add_nonneg (Metric.hausdorffNoncompactness_nonneg A) hδ.le) fun x hx ↦ ?_)
    obtain ⟨y, hy, hxy⟩ := hS_net x hx
    rw [dist_eq_norm] at hxy
    have hdecomp : x - b.hilbertProj (s N) x =
        (ContinuousLinearMap.id 𝕜 H - b.hilbertProj (s N)) (x - y) +
          (y - b.hilbertProj (s N) y) := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]; abel
    have h1 : ‖(ContinuousLinearMap.id 𝕜 H - b.hilbertProj (s N)) (x - y)‖ ≤
        Metric.hausdorffNoncompactness A + δ / 2 :=
      ((ContinuousLinearMap.id 𝕜 H - b.hilbertProj (s N)).le_opNorm (x - y)).trans
        ((mul_le_of_le_one_left (norm_nonneg _)
          (b.norm_id_sub_hilbertProj_le_one (s N))).trans hxy.le)
    exact (hdecomp ▸ norm_add_le _ _).trans (by linarith [hN y hy])

/-- Monotone convergence of projection remainder suprema to `hausdorffNoncompactness A` for
Hilbert basis projections. -/
theorem tendsto_projRemainderSup_hilbertProj (b : HilbertBasis ι 𝕜 H) {s : ℕ → Finset ι}
    (hs_mono : Monotone s) (hs_union : ⋃ n, (s n : Set ι) = Set.univ)
    {A : Set H} (hA : IsBounded A) :
    Tendsto (fun n ↦ NormedSpace.projRemainderSup (b.hilbertProj (s n)) A)
      atTop (𝓝 (Metric.hausdorffNoncompactness A)) := by
  have hb_bdd : BddBelow (range fun n ↦ NormedSpace.projRemainderSup (b.hilbertProj (s n)) A) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact NormedSpace.projRemainderSup_nonneg _ _⟩
  rw [b.hausdorffNoncompactness_eq_iInf_projRemainderSup hs_mono hs_union hA]
  exact tendsto_atTop_ciInf (b.antitone_projRemainderSup_hilbertProj hs_mono hA) hb_bdd

/-- Uniform convergence of finite-subset Hilbert basis projections on any totally bounded
set `B`. -/
theorem tendsto_projRemainderSup_hilbertProj_eq_zero_of_totallyBounded (b : HilbertBasis ι 𝕜 H)
    {s : ℕ → Finset ι} (hs_mono : Monotone s) (hs_union : ⋃ n, (s n : Set ι) = Set.univ)
    {B : Set H} (hB : TotallyBounded B) :
    Tendsto (fun n ↦ NormedSpace.projRemainderSup (b.hilbertProj (s n)) B) atTop (𝓝 0) := by
  simpa only [Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded hB] using
    b.tendsto_projRemainderSup_hilbertProj hs_mono hs_union hB.isBounded

/-- Uniform supremum form on a totally bounded set `B`: `⨆ x : B, ‖x - P_{s n} x‖ → 0`. -/
theorem tendsto_iSup_norm_sub_hilbertProj_eq_zero_of_totallyBounded (b : HilbertBasis ι 𝕜 H)
    {s : ℕ → Finset ι} (hs_mono : Monotone s) (hs_union : ⋃ n, (s n : Set ι) = Set.univ)
    {B : Set H} (hB : TotallyBounded B) :
    Tendsto (fun n ↦ ⨆ x : B, ‖(x : H) - b.hilbertProj (s n) x‖) atTop (𝓝 0) := by
  have heq : (fun n ↦ ⨆ x : B, ‖(x : H) - b.hilbertProj (s n) x‖) =
      fun n ↦ NormedSpace.projRemainderSup (b.hilbertProj (s n)) B := by
    funext n
    rw [NormedSpace.projRemainderSup_def]
    change sSup _ = sSup _
    congr 1; ext r
    simp only [mem_image, mem_range, Subtype.exists, exists_prop]
  rw [heq]
  exact b.tendsto_projRemainderSup_hilbertProj_eq_zero_of_totallyBounded hs_mono hs_union hB

private lemma isBounded_diag_hilbertProj (b : HilbertBasis ι 𝕜 H) (s : ℕ → Finset ι) {x : ℕ → H}
    (hx : IsBounded (range x)) :
    IsBounded {y | ∃ n, y = b.hilbertProj (s n) (x n)} := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx
  exact isBounded_iff_forall_norm_le.mpr ⟨R, by
    rintro _ ⟨n, rfl⟩
    exact (b.norm_hilbertProj_apply_le (s n) (x n)).trans (hR (x n) (mem_range_self n))⟩

/-- **Diagonal projection MNC inequality (Hausdorff, constant `1`)**: for any bounded sequence
`x : ℕ → H` and monotone exhausting `s : ℕ → Finset ι`,
`χ {y | ∃ n, y = b.hilbertProj (s n) (x n)} ≤ χ (range x)`. -/
theorem hausdorffNoncompactness_image_hilbertProj_le (b : HilbertBasis ι 𝕜 H)
    {s : ℕ → Finset ι} (hs_mono : Monotone s) (hs_union : ⋃ n, (s n : Set ι) = Set.univ)
    {x : ℕ → H} (hx : IsBounded (range x)) :
    Metric.hausdorffNoncompactness {y | ∃ n, y = b.hilbertProj (s n) (x n)} ≤
      Metric.hausdorffNoncompactness (range x) := by
  classical
  let D : Set H := {y | ∃ n, y = b.hilbertProj (s n) (x n)}
  have hD_bdd := b.isBounded_diag_hilbertProj s hx
  rw [b.hausdorffNoncompactness_eq_iInf_projRemainderSup hs_mono hs_union hD_bdd,
    b.hausdorffNoncompactness_eq_iInf_projRemainderSup hs_mono hs_union hx]
  refine ciInf_mono ⟨0, by rintro _ ⟨m, rfl⟩; exact NormedSpace.projRemainderSup_nonneg _ _⟩
    fun m ↦ NormedSpace.projRemainderSup_le _ (NormedSpace.projRemainderSup_nonneg _ _) ?_
  rintro _ ⟨n, rfl⟩
  have hpt : ‖b.hilbertProj (s n) (x n) - b.hilbertProj (s m) (b.hilbertProj (s n) (x n))‖ ≤
      ‖x n - b.hilbertProj (s m) (x n)‖ := by
    rcases le_or_gt n m with hnm | hmn
    · rw [b.hilbertProj_hilbertProj, Finset.inter_eq_right.mpr (hs_mono hnm), sub_self, norm_zero]
      exact norm_nonneg _
    · have hcomm : b.hilbertProj (s m) (x n) = b.hilbertProj (s n) (b.hilbertProj (s m) (x n)) := by
        rw [b.hilbertProj_hilbertProj, Finset.inter_eq_right.mpr (hs_mono hmn.le)]
      rw [b.hilbertProj_hilbertProj, Finset.inter_eq_left.mpr (hs_mono hmn.le)]
      conv_lhs => rw [hcomm, ← map_sub]
      exact b.norm_hilbertProj_apply_le (s n) (x n - b.hilbertProj (s m) (x n))
  exact hpt.trans (NormedSpace.le_projRemainderSup _ hx (mem_range_self n))

/-- **Diagonal projection MNC inequality (Kuratowski, constant `√2`)**: for any bounded sequence
`x : ℕ → H` in a Hilbert space `H` and monotone exhausting `s : ℕ → Finset ι`,
`kuratowskiMeasure {y | ∃ n, y = b.hilbertProj (s n) (x n)} ≤ √2 * kuratowskiMeasure (range x)`. -/
theorem kuratowskiMeasure_image_hilbertProj_le [CompleteSpace H] (b : HilbertBasis ι 𝕜 H)
    {s : ℕ → Finset ι} (hs_mono : Monotone s) (hs_union : ⋃ n, (s n : Set ι) = Set.univ)
    {x : ℕ → H} (hx : IsBounded (range x)) :
    Metric.kuratowskiMeasure {y | ∃ n, y = b.hilbertProj (s n) (x n)} ≤
      Real.sqrt 2 * Metric.kuratowskiMeasure (range x) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  let D : Set H := {y | ∃ n, y = b.hilbertProj (s n) (x n)}
  have h1 := Metric.kuratowskiMeasure_le_two_mul_hausdorff
    (b.isBounded_diag_hilbertProj s hx)
  have h2 := b.hausdorffNoncompactness_image_hilbertProj_le hs_mono hs_union hx
  have h3 := Metric.sqrt_two_mul_hausdorffNoncompactness_le_kuratowskiMeasure hx
  have hmul : (2 : ℝ) * Metric.hausdorffNoncompactness (range x) =
      Real.sqrt 2 * (Real.sqrt 2 * Metric.hausdorffNoncompactness (range x)) := by
    rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
  calc Metric.kuratowskiMeasure D
      ≤ 2 * Metric.hausdorffNoncompactness D := h1
    _ ≤ 2 * Metric.hausdorffNoncompactness (range x) := by gcongr
    _ = Real.sqrt 2 * (Real.sqrt 2 * Metric.hausdorffNoncompactness (range x)) := hmul
    _ ≤ Real.sqrt 2 * Metric.kuratowskiMeasure (range x) := by gcongr

end Exhaustion

end HilbertBasis

/-! ### 3. Bochner Interval-Integral Measures of Noncompactness -/

namespace Metric

section BochnerIntegral

private lemma countable_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] {w : Set H}
    (hw : Orthonormal ℝ (Subtype.val : w → H)) : Countable w := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hball : ∀ x : w, ∃ d ∈ D, d ∈ ball (x : H) (1 / 2) := fun x ↦ by
    obtain ⟨d, hdx, hdD⟩ := hD_dense.inter_open_nonempty (ball (x : H) (1 / 2)) isOpen_ball
      ⟨(x : H), mem_ball_self (by norm_num)⟩
    exact ⟨d, hdD, hdx⟩
  choose f hfD hfball using hball
  let g : w → D := fun x ↦ ⟨f x, hfD x⟩
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    by_contra hne
    have hfg : f x = f y := congrArg Subtype.val hxy
    have hx : dist (x : H) (f x) < 1 / 2 := by rw [dist_comm]; exact mem_ball.mp (hfball x)
    have hy : dist (f y) (y : H) < 1 / 2 := mem_ball.mp (hfball y)
    have htri : dist (x : H) (y : H) < 1 := by
      have : dist (x : H) (y : H) ≤ dist (x : H) (f x) + dist (f y) (y : H) :=
        hfg ▸ dist_triangle (x : H) (f x) (y : H)
      linarith
    have hsq : dist (x : H) (y : H) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hw.norm_eq_one x, hw.norm_eq_one y, hw.inner_eq_zero hne]
      norm_num
    have hlt2 : (2 : ℝ) < 1 := hsq ▸ pow_lt_one₀ dist_nonneg htri two_ne_zero
    norm_num at hlt2
  have : Countable D := hD_cnt.to_subtype
  exact hg_inj.countable

private lemma exists_finset_exhaustion_of_countable {ι : Type*} [Countable ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧ ⋃ n, (s n : Set ι) = Set.univ := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  refine ⟨fun n ↦ (Finset.range n).preimage e he.injOn, ?_, ?_⟩
  · intro m n hmn i hi
    rw [Finset.mem_preimage, Finset.mem_range] at hi ⊢
    exact hi.trans_le hmn
  · refine eq_univ_iff_forall.mpr fun i ↦ mem_iUnion.mpr ⟨e i + 1, ?_⟩
    rw [Finset.mem_coe, Finset.mem_preimage, Finset.mem_range]
    exact Nat.lt_succ_self (e i)

private lemma tendsto_finset_range_sup'_ciSup {a : ℕ → ℝ} (hbdd : BddAbove (range a)) :
    Tendsto (fun N ↦ (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ a) atTop (𝓝 (⨆ n, a n)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_lt_of_lt_ciSup (show (⨆ n, a n) - ε < ⨆ n, a n by linarith)
  refine ⟨n₀, fun N hN ↦ ?_⟩
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  have hle_sup : a n₀ ≤ (Finset.range (N + 1)).sup' hne a :=
    Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
  have hsup_le : (Finset.range (N + 1)).sup' hne a ≤ ⨆ n, a n :=
    Finset.sup'_le hne a fun n _ ↦ le_ciSup hbdd n
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma intervalIntegrable_of_ae_norm_le {H : Type*} [NormedAddCommGroup H] {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → H} {ψ : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hf_bound : ∀ᵐ t ∂volume.restrict (Icc a b), ‖f t‖ ≤ ψ t) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hψ_int.mono_set Ioc_subset_Icc_self).mono' (hf_meas.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf_bound)

private lemma isBounded_intervalIntegral_range {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {a b : ℝ} (hab : a ≤ b) {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t) :
    IsBounded {y | ∃ n, y = ∫ t in a..b, v n t} := by
  have hψ_ii : IntervalIntegrable ψ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hψ_int.mono_set Ioc_subset_Icc_self)
  refine isBounded_iff_forall_norm_le.mpr ⟨∫ t in a..b, ψ t, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hψ_ii
  rw [← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hv_bound n)

private lemma projRemainderSup_hilbertProj_range_eq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (s₀ : Finset ι) (v : ℕ → H) :
    NormedSpace.projRemainderSup (b.hilbertProj s₀) {y | ∃ n, y = v n} =
      ⨆ n : ℕ, ‖v n - b.hilbertProj s₀ (v n)‖ := by
  rw [NormedSpace.projRemainderSup_def]
  change sSup _ = sSup _
  congr 1; ext r
  simp only [mem_image, mem_range, mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨v n, ⟨n, rfl⟩, h⟩⟩

private lemma aestronglyMeasurable_projRemainderSup_hilbertProj {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (s₀ : Finset ι)
    {a b_end : ℝ} {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b_end)))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b_end), ‖v n t‖ ≤ ψ t) :
    AEStronglyMeasurable (fun t ↦ ⨆ n : ℕ, ‖v n t - b.hilbertProj s₀ (v n t)‖)
      (volume.restrict (Icc a b_end)) := by
  let μ := volume.restrict (Icc a b_end)
  let g : ℕ → ℝ → ℝ := fun n t ↦ ‖v n t - b.hilbertProj s₀ (v n t)‖
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) μ := fun n ↦
    ((continuous_id.sub (b.hilbertProj s₀).continuous).norm).comp_aestronglyMeasurable (hv_meas n)
  let F : ℕ → ℝ → ℝ := fun N t ↦
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun n ↦ g n t)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := by
    intro N
    induction N with
    | zero =>
      have h0 : F 0 = g 0 := by funext t; simp [F]
      rw [h0]; exact hg_meas 0
    | succ N ih =>
      have hsucc : F (N + 1) = fun t ↦ max (F N t) (g (N + 1) t) := by
        funext t; dsimp [F]
        refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (max_le (Finset.sup'_le _ _ fun k hk ↦
          Finset.le_sup' (fun n ↦ g n t)
            (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self _))))
          (Finset.le_sup' (fun n ↦ g n t) (Finset.mem_range.mpr (Nat.lt_succ_self _))))
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
        · exact le_max_of_le_left (Finset.le_sup' (fun n ↦ g n t) (Finset.mem_range.mpr hlt))
        · exact le_max_right _ _
      rw [hsucc]
      exact (continuous_max.comp₂ continuous_fst continuous_snd).comp_aestronglyMeasurable
        (ih.prodMk (hg_meas (N + 1)))
  refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas ?_
  filter_upwards [ae_all_iff.mpr hv_bound] with t ht
  exact tendsto_finset_range_sup'_ciSup
    ⟨ψ t, by rintro _ ⟨n, rfl⟩; exact (b.norm_sub_hilbertProj_apply_le s₀ (v n t)).trans (ht n)⟩

section MeasurabilityAndInterchange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- In a separable real Hilbert space, for any sequence `v : ℕ → ℝ → H` of `AEStronglyMeasurable`
functions on `[a, b]` dominated a.e. by `ψ`, the pointwise Hausdorff measure of noncompactness
`t ↦ hausdorffNoncompactness {y | ∃ n, y = v n t}` is `AEStronglyMeasurable` on `[a, b]`. -/
theorem aestronglyMeasurable_hausdorffNoncompactness_range {a b : ℝ} {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t) :
    AEStronglyMeasurable (fun t ↦ hausdorffNoncompactness {y | ∃ n, y = v n t})
      (volume.restrict (Icc a b)) := by
  obtain ⟨w, bH, hb⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal (by simpa only [hb] using bH.orthonormal)
  obtain ⟨s, hs_mono, hs_union⟩ := exists_finset_exhaustion_of_countable (ι := w)
  let μ := volume.restrict (Icc a b)
  let f : ℕ → ℝ → ℝ := fun m t ↦ ⨆ n : ℕ, ‖v n t - bH.hilbertProj (s m) (v n t)‖
  have hf_meas : ∀ m, AEStronglyMeasurable (f m) μ := fun m ↦
    aestronglyMeasurable_projRemainderSup_hilbertProj bH (s m) hv_meas hv_bound
  refine aestronglyMeasurable_of_tendsto_ae atTop hf_meas ?_
  filter_upwards [ae_all_iff.mpr hv_bound] with t ht
  have hBt_bdd : IsBounded {y | ∃ n, y = v n t} :=
    isBounded_iff_forall_norm_le.mpr ⟨ψ t, by rintro _ ⟨n, rfl⟩; exact ht n⟩
  dsimp only [f]
  simpa only [← projRemainderSup_hilbertProj_range_eq bH _ (fun n ↦ v n t)] using
    bH.tendsto_projRemainderSup_hilbertProj hs_mono hs_union hBt_bdd

/-- In a separable real Hilbert space, for any sequence `v : ℕ → ℝ → H` of `AEStronglyMeasurable`
functions on `[a, b]` dominated a.e. by `ψ ∈ L¹([a, b])`, the pointwise Hausdorff measure of
noncompactness `t ↦ hausdorffNoncompactness {y | ∃ n, y = v n t}` is integrable on `[a, b]`. -/
theorem integrableOn_hausdorffNoncompactness_range {a b : ℝ} {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)))
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t) :
    IntegrableOn (fun t ↦ hausdorffNoncompactness {y | ∃ n, y = v n t}) (Icc a b) := by
  refine hψ_int.mono' (aestronglyMeasurable_hausdorffNoncompactness_range hv_meas hv_bound) ?_
  filter_upwards [ae_all_iff.mpr hv_bound] with t ht
  have hsub : {y | ∃ n, y = v n t} ⊆ closedBall (0 : H) (ψ t) := by
    rintro _ ⟨n, rfl⟩; exact mem_closedBall_zero_iff.mpr (ht n)
  have hle : hausdorffNoncompactness {y | ∃ n, y = v n t} ≤ ψ t :=
    (hausdorffNoncompactness_mono hsub isBounded_closedBall).trans
      (hausdorffNoncompactness_closedBall_le 0 ((norm_nonneg (v 0 t)).trans (ht 0)))
  simpa only [Real.norm_of_nonneg (hausdorffNoncompactness_nonneg _)] using hle

/-- Interval-integrability version of `Metric.integrableOn_hausdorffNoncompactness_range`. -/
theorem intervalIntegrable_hausdorffNoncompactness_range {a b : ℝ} (hab : a ≤ b)
    {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)))
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t) :
    IntervalIntegrable (fun t ↦ hausdorffNoncompactness {y | ∃ n, y = v n t}) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_hausdorffNoncompactness_range hv_meas hψ_int hv_bound).mono_set
      Ioc_subset_Icc_self)

/-- **Bochner integral MNC interchange (Hausdorff, constant `1`)**: in a separable real Hilbert
space `H`, for any sequence `v : ℕ → ℝ → H` of `AEStronglyMeasurable` functions on `[a, b]`
(`a ≤ b`) dominated a.e. by `ψ ∈ L¹([a, b])`,
`χ {y | ∃ n, y = ∫ t in a..b, v n t} ≤ ∫ t in a..b, χ {y | ∃ n, y = v n t}`. -/
theorem hausdorffNoncompactness_intervalIntegral_le {a b : ℝ} (hab : a ≤ b)
    {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)))
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t) :
    hausdorffNoncompactness {y | ∃ n, y = ∫ t in a..b, v n t} ≤
      ∫ t in a..b, hausdorffNoncompactness {y | ∃ n, y = v n t} := by
  obtain ⟨w, bH, hb⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal (by simpa only [hb] using bH.orthonormal)
  obtain ⟨s, hs_mono, hs_union⟩ := exists_finset_exhaustion_of_countable (ι := w)
  have hv_int : ∀ n, IntervalIntegrable (v n) volume a b := fun n ↦
    intervalIntegrable_of_ae_norm_le hab (hv_meas n) hψ_int (hv_bound n)
  have hψ_ii : IntervalIntegrable ψ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hψ_int.mono_set Ioc_subset_Icc_self)
  let I : Set H := {y | ∃ n, y = ∫ t in a..b, v n t}
  have hI_bdd := isBounded_intervalIntegral_range hab hψ_int hv_bound
  let f : ℕ → ℝ → ℝ := fun m t ↦ ⨆ n : ℕ, ‖v n t - bH.hilbertProj (s m) (v n t)‖
  have hf_meas : ∀ m, AEStronglyMeasurable (f m) (volume.restrict (Icc a b)) := fun m ↦
    aestronglyMeasurable_projRemainderSup_hilbertProj bH (s m) hv_meas hv_bound
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ n : ℕ, ‖v n t‖ ≤ ψ t := ae_all_iff.mpr hv_bound
  have hbdd_f : ∀ m t, (∀ n, ‖v n t‖ ≤ ψ t) → BddAbove (range fun n ↦
      ‖v n t - bH.hilbertProj (s m) (v n t)‖) := fun m t ht ↦
    ⟨ψ t, by rintro _ ⟨k, rfl⟩; exact (bH.norm_sub_hilbertProj_apply_le (s m) (v k t)).trans (ht k)⟩
  have hf_ae_bound : ∀ m, ∀ᵐ t ∂volume.restrict (Icc a b), ‖f m t‖ ≤ ψ t := fun m ↦ by
    filter_upwards [hae] with t ht
    have h0 : 0 ≤ f m t := le_ciSup_of_le (hbdd_f m t ht) 0 (norm_nonneg _)
    have hle : f m t ≤ ψ t := ciSup_le fun n ↦
      (bH.norm_sub_hilbertProj_apply_le (s m) (v n t)).trans (ht n)
    rwa [Real.norm_of_nonneg h0]
  have hf_ii : ∀ m, IntervalIntegrable (f m) volume a b := fun m ↦
    intervalIntegrable_of_ae_norm_le hab (hf_meas m) hψ_int (hf_ae_bound m)
  have hstep : ∀ m : ℕ,
      NormedSpace.projRemainderSup (bH.hilbertProj (s m)) I ≤ ∫ t in a..b, f m t := fun m ↦ by
    refine NormedSpace.projRemainderSup_le _ ?_ ?_
    · refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
      filter_upwards [hae] with t ht
      exact le_ciSup_of_le (hbdd_f m t ht) 0 (norm_nonneg _)
    · rintro _ ⟨n, rfl⟩
      let Tm := ContinuousLinearMap.id ℝ H - bH.hilbertProj (s m)
      have hcomm : (∫ t in a..b, v n t) - bH.hilbertProj (s m) (∫ t in a..b, v n t) =
          ∫ t in a..b, Tm (v n t) := (Tm.intervalIntegral_comp_comm (hv_int n)).symm
      rw [hcomm]
      have hTm_ii : IntervalIntegrable (fun t ↦ ‖Tm (v n t)‖) volume a b :=
        (intervalIntegrable_of_ae_norm_le hab
          (Tm.continuous.comp_aestronglyMeasurable (hv_meas n)) hψ_int
          (by filter_upwards [hv_bound n] with t ht
              exact (bH.norm_sub_hilbertProj_apply_le (s m) (v n t)).trans ht)).norm
      calc ‖∫ t in a..b, Tm (v n t)‖
          ≤ ∫ t in a..b, ‖Tm (v n t)‖ := intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ t in a..b, f m t := by
            refine intervalIntegral.integral_mono_ae_restrict hab hTm_ii (hf_ii m) ?_
            filter_upwards [hae] with t ht; exact le_ciSup (hbdd_f m t ht) n
  have hlim_lhs := bH.tendsto_projRemainderSup_hilbertProj hs_mono hs_union hI_bdd
  have hlim_rhs : Tendsto (fun m ↦ ∫ t in a..b, f m t) atTop
      (𝓝 (∫ t in a..b, hausdorffNoncompactness {y | ∃ n, y = v n t})) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence ψ
      (Eventually.of_forall fun m ↦
        (hf_meas m).mono_set (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self))
      (Eventually.of_forall fun m ↦ ?_) hψ_ii ?_
    · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
      exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hf_ae_bound m)
    · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae] with t ht
      have hBt_bdd : IsBounded {y | ∃ n, y = v n t} :=
        isBounded_iff_forall_norm_le.mpr ⟨ψ t, by rintro _ ⟨n, rfl⟩; exact ht n⟩
      dsimp only [f]
      simpa only [← projRemainderSup_hilbertProj_range_eq bH _ (fun n ↦ v n t)] using
        bH.tendsto_projRemainderSup_hilbertProj hs_mono hs_union hBt_bdd
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)

/-- Unconditional extended-real Kuratowski integral inequality using the lower Lebesgue integral
(requiring no measurability assumption on `t ↦ eKuratowskiMeasure {y | ∃ n, y = v n t}`). -/
theorem eKuratowskiMeasure_intervalIntegral_le_lintegral {a b : ℝ} (hab : a ≤ b)
    {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)))
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t) :
    eKuratowskiMeasure {y | ∃ n, y = ∫ t in a..b, v n t} ≤
      ENNReal.ofReal (Real.sqrt 2) *
        ∫⁻ t in Ioc a b, eKuratowskiMeasure {y | ∃ n, y = v n t} := by
  let I : Set H := {y | ∃ n, y = ∫ t in a..b, v n t}
  have h1 := eKuratowskiMeasure_le_ofReal_two_mul_hausdorffNoncompactness
    (isBounded_intervalIntegral_range hab hψ_int hv_bound)
  have h2 : 2 * hausdorffNoncompactness I ≤
      Real.sqrt 2 * ∫ t in a..b, Real.sqrt 2 * hausdorffNoncompactness {y | ∃ n, y = v n t} := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (hausdorffNoncompactness_intervalIntegral_le hab hv_meas hψ_int hv_bound) zero_le_two
  have hβ_int : IntegrableOn (fun t ↦ Real.sqrt 2 * hausdorffNoncompactness {y | ∃ n, y = v n t})
      (Ioc a b) :=
    ((integrableOn_hausdorffNoncompactness_range hv_meas hψ_int hv_bound).mono_set
      Ioc_subset_Icc_self).const_mul (Real.sqrt 2)
  have hβ_nn : 0 ≤ᵐ[volume.restrict (Ioc a b)]
      fun t ↦ Real.sqrt 2 * hausdorffNoncompactness {y | ∃ n, y = v n t} :=
    Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg 2) (hausdorffNoncompactness_nonneg _)
  have hlint_eq : ENNReal.ofReal (∫ t in a..b,
        Real.sqrt 2 * hausdorffNoncompactness {y | ∃ n, y = v n t}) =
      ∫⁻ t in Ioc a b,
        ENNReal.ofReal (Real.sqrt 2 * hausdorffNoncompactness {y | ∃ n, y = v n t}) := by
    rw [intervalIntegral.integral_of_le hab, ← ofReal_integral_eq_lintegral_ofReal hβ_int hβ_nn]
  calc eKuratowskiMeasure I
      ≤ ENNReal.ofReal (2 * hausdorffNoncompactness I) := h1
    _ ≤ ENNReal.ofReal (Real.sqrt 2 *
          ∫ t in a..b, Real.sqrt 2 * hausdorffNoncompactness {y | ∃ n, y = v n t}) :=
        ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (Real.sqrt 2) * ∫⁻ t in Ioc a b,
          ENNReal.ofReal (Real.sqrt 2 * hausdorffNoncompactness {y | ∃ n, y = v n t}) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2), hlint_eq]
    _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          ∫⁻ t in Ioc a b, eKuratowskiMeasure {y | ∃ n, y = v n t} := by
        gcongr; exact ofReal_sqrt_two_mul_hausdorffNoncompactness_le_eKuratowskiMeasure _

/-- **Bochner integral MNC interchange (Kuratowski, constant `√2`)**: in a separable real
Hilbert space `H`, for any sequence `v : ℕ → ℝ → H` of `AEStronglyMeasurable` functions on `[a, b]`
(`a ≤ b`) dominated a.e. by `ψ ∈ L¹([a, b])` such that `t ↦ α {y | ∃ n, y = v n t}`
is `AEStronglyMeasurable` on `[a, b]`,
`α {y | ∃ n, y = ∫ t in a..b, v n t} ≤ √2 * ∫ t in a..b, α {y | ∃ n, y = v n t}`. -/
theorem kuratowskiMeasure_intervalIntegral_le {a b : ℝ} (hab : a ≤ b)
    {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)))
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t)
    (hα_meas : AEStronglyMeasurable (fun t ↦ kuratowskiMeasure {y | ∃ n, y = v n t})
      (volume.restrict (Icc a b))) :
    kuratowskiMeasure {y | ∃ n, y = ∫ t in a..b, v n t} ≤
      Real.sqrt 2 * ∫ t in a..b, kuratowskiMeasure {y | ∃ n, y = v n t} := by
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ n : ℕ, ‖v n t‖ ≤ ψ t := ae_all_iff.mpr hv_bound
  have hα_int : IntegrableOn (fun t ↦ kuratowskiMeasure {y | ∃ n, y = v n t}) (Icc a b) := by
    refine (hψ_int.const_mul 2).mono' hα_meas ?_
    filter_upwards [hae] with t ht
    have hsub : {y | ∃ n, y = v n t} ⊆ closedBall (0 : H) (ψ t) := by
      rintro _ ⟨n, rfl⟩; exact mem_closedBall_zero_iff.mpr (ht n)
    have hle : kuratowskiMeasure {y | ∃ n, y = v n t} ≤ 2 * ψ t :=
      (kuratowskiMeasure_mono hsub isBounded_closedBall).trans
        (kuratowskiMeasure_closedBall_le ((norm_nonneg (v 0 t)).trans (ht 0)))
    simpa only [Real.norm_of_nonneg (kuratowskiMeasure_nonneg _)] using hle
  have hα_ii : IntervalIntegrable (fun t ↦ kuratowskiMeasure {y | ∃ n, y = v n t}) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hα_int.mono_set Ioc_subset_Icc_self)
  have hle_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      hausdorffNoncompactness {y | ∃ n, y = v n t} ≤
        (1 / Real.sqrt 2) * kuratowskiMeasure {y | ∃ n, y = v n t} := by
    filter_upwards [hae] with t ht
    rw [one_div, inv_mul_eq_div]
    exact hausdorffNoncompactness_le_kuratowskiMeasure_div_sqrt_two
      (isBounded_iff_forall_norm_le.mpr ⟨ψ t, by rintro _ ⟨n, rfl⟩; exact ht n⟩)
  have hβ_ii := intervalIntegrable_hausdorffNoncompactness_range hab hv_meas hψ_int hv_bound
  have h_int_mono : ∫ t in a..b, hausdorffNoncompactness {y | ∃ n, y = v n t} ≤
      (1 / Real.sqrt 2) * ∫ t in a..b, kuratowskiMeasure {y | ∃ n, y = v n t} := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_ae_restrict hab hβ_ii (hα_ii.const_mul _) hle_ae
  have hsq_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h2 : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    calc (2 : ℝ) * (1 / Real.sqrt 2)
        = (Real.sqrt 2 * Real.sqrt 2) * (1 / Real.sqrt 2) := by rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.sqrt 2 := by field_simp [hsq_ne]
  calc kuratowskiMeasure {y | ∃ n, y = ∫ t in a..b, v n t}
      ≤ 2 * hausdorffNoncompactness {y | ∃ n, y = ∫ t in a..b, v n t} :=
        kuratowskiMeasure_le_two_mul_hausdorff
          (isBounded_intervalIntegral_range hab hψ_int hv_bound)
    _ ≤ 2 * ∫ t in a..b, hausdorffNoncompactness {y | ∃ n, y = v n t} :=
        mul_le_mul_of_nonneg_left
          (hausdorffNoncompactness_intervalIntegral_le hab hv_meas hψ_int hv_bound) zero_le_two
    _ ≤ 2 * ((1 / Real.sqrt 2) * ∫ t in a..b, kuratowskiMeasure {y | ∃ n, y = v n t}) :=
        mul_le_mul_of_nonneg_left h_int_mono zero_le_two
    _ = Real.sqrt 2 * ∫ t in a..b, kuratowskiMeasure {y | ∃ n, y = v n t} := by rw [← mul_assoc, h2]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- For an equicontinuous family `v : ℕ → ℝ → H` on `[a, b]` bounded pointwise at each `t`,
the map `t ↦ kuratowskiMeasure {y | ∃ n, y = v n t}` is continuous on `[a, b]`. -/
theorem continuousOn_kuratowskiMeasure_range_of_equicontinuous {a b : ℝ} {v : ℕ → ℝ → H}
    (heq : Equicontinuous (fun n (t : Icc a b) ↦ v n t))
    (hbdd : ∀ t ∈ Icc a b, IsBounded {y | ∃ n, y = v n t}) :
    ContinuousOn (fun t ↦ kuratowskiMeasure {y | ∃ n, y = v n t}) (Icc a b) := by
  have hunif : UniformEquicontinuous (fun n (t : Icc a b) ↦ v n t) :=
    CompactSpace.uniformEquicontinuous_of_equicontinuous heq
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  intro t ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformEquicontinuous_iff.mp hunif (ε / 3) hε3
  refine ⟨δ, hδ, fun s hst ↦ ?_⟩
  have hpair : ∀ s₁ s₂ : Icc a b, dist s₁ s₂ < δ →
      kuratowskiMeasure {y | ∃ n, y = v n s₁.1} ≤
        kuratowskiMeasure {y | ∃ n, y = v n s₂.1} + 2 * (ε / 3) := fun s₁ s₂ hs₁₂ ↦ by
    have hsub : {y | ∃ n, y = v n s₁.1} ⊆
        {y | ∃ n, y = v n s₂.1} + closedBall (0 : H) (ε / 3) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨v n s₂.1, ⟨n, rfl⟩, v n s₁.1 - v n s₂.1, ?_, add_sub_cancel _ _⟩
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (hdist s₁ s₂ hs₁₂ n).le
    calc kuratowskiMeasure {y | ∃ n, y = v n s₁.1}
        ≤ kuratowskiMeasure ({y | ∃ n, y = v n s₂.1} + closedBall (0 : H) (ε / 3)) :=
          kuratowskiMeasure_mono hsub ((hbdd s₂.1 s₂.2).add isBounded_closedBall)
      _ ≤ kuratowskiMeasure {y | ∃ n, y = v n s₂.1} +
            kuratowskiMeasure (closedBall (0 : H) (ε / 3)) :=
          kuratowskiMeasure_add_le (hbdd s₂.1 s₂.2) isBounded_closedBall
      _ ≤ kuratowskiMeasure {y | ∃ n, y = v n s₂.1} + 2 * (ε / 3) := by
          gcongr; exact kuratowskiMeasure_closedBall_le hε3.le
  have h1 := hpair s t hst
  have h2 := hpair t s (dist_comm s t ▸ hst)
  rw [Real.dist_eq, abs_lt]
  dsimp [Set.domRestrict]
  constructor <;> linarith

/-- Equicontinuous Bochner integral MNC interchange (Kuratowski, constant `√2`): when `v` is
equicontinuous on `[a, b]`, measurability of `t ↦ kuratowskiMeasure {y | ∃ n, y = v n t}` is
automatic. -/
theorem kuratowskiMeasure_intervalIntegral_le_of_equicontinuous {a b : ℝ} (hab : a ≤ b)
    {v : ℕ → ℝ → H} {ψ : ℝ → ℝ}
    (heq : Equicontinuous (fun n (t : Icc a b) ↦ v n t))
    (hψ_int : IntegrableOn ψ (Icc a b))
    (hv_bound : ∀ n, ∀ t ∈ Icc a b, ‖v n t‖ ≤ ψ t) :
    kuratowskiMeasure {y | ∃ n, y = ∫ t in a..b, v n t} ≤
      Real.sqrt 2 * ∫ t in a..b, kuratowskiMeasure {y | ∃ n, y = v n t} := by
  have hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)) := fun n ↦
    (continuousOn_iff_continuous_domRestrict.mpr (heq.continuous n)).aestronglyMeasurable
      measurableSet_Icc
  have hv_ae : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ ψ t := fun n ↦
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (hv_bound n))
  have hbdd : ∀ t ∈ Icc a b, IsBounded {y | ∃ n, y = v n t} := fun t ht ↦
    isBounded_iff_forall_norm_le.mpr ⟨ψ t, by rintro _ ⟨n, rfl⟩; exact hv_bound n t ht⟩
  have hα_meas : AEStronglyMeasurable (fun t ↦ kuratowskiMeasure {y | ∃ n, y = v n t})
      (volume.restrict (Icc a b)) :=
    (continuousOn_kuratowskiMeasure_range_of_equicontinuous heq hbdd).aestronglyMeasurable
      measurableSet_Icc
  exact kuratowskiMeasure_intervalIntegral_le hab hv_meas hψ_int hv_ae hα_meas

end MeasurabilityAndInterchange

end BochnerIntegral

/-! ### 4. Separation and Sharpness Witnesses in `ℓ²(ℕ, ℝ)` -/

section Witnesses

private lemma hilbertBasis_default_apply (n : ℕ) :
    (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) n =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
  let b₀ : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hb₀ : b₀.repr = LinearIsometryEquiv.refl ℝ _ := rfl
  rw [← b₀.repr_symm_single n, hb₀]
  exact ((LinearIsometryEquiv.eq_symm_apply (LinearIsometryEquiv.refl ℝ _)).mpr rfl).symm

private lemma norm_lp_two_single_sub_single {m n : ℕ} (hmn : m ≠ n) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) - lp.single 2 n (1 : ℝ)‖ = Real.sqrt 2 := by
  have hsq : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) - lp.single 2 n (1 : ℝ)‖ ^ 2 = 2 := by
    have hsum : lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) - lp.single 2 n (1 : ℝ) =
        ∑ k ∈ ({m, n} : Finset ℕ),
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (if k = m then (1 : ℝ) else (-1 : ℝ)) := by
      rw [Finset.sum_pair hmn]; simp [hmn.symm, sub_eq_add_neg, lp.single_neg]
    rw [hsum, lp.norm_sum_single_sq, Finset.sum_pair hmn]; norm_num [hmn.symm]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- On the canonical orthonormal basis `E₀` of `ℓ²(ℕ, ℝ)`, the Hausdorff measure of noncompactness
equals `1`. -/
theorem hausdorffNoncompactness_range_lp_two_single :
    hausdorffNoncompactness
        (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))) = 1 := by
  let E₀ : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
  have hE₀_sub : E₀ ⊆ closedBall 0 1 := by rintro _ ⟨n, rfl⟩; simp [lp.norm_single]
  have hE₀_bdd : IsBounded E₀ := isBounded_closedBall.subset hE₀_sub
  have hle : hausdorffNoncompactness E₀ ≤ 1 :=
    (hausdorffNoncompactness_mono hE₀_sub isBounded_closedBall).trans
      (hausdorffNoncompactness_closedBall_le 0 zero_le_one)
  let b₀ : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hge : 1 ≤ hausdorffNoncompactness E₀ := by
    rw [b₀.hausdorffNoncompactness_eq_iInf_projRemainderSup Finset.range_mono
      (eq_univ_iff_forall.mpr fun k ↦ mem_iUnion.mpr ⟨k + 1, by simp⟩) hE₀_bdd]
    refine le_ciInf fun n ↦ ?_
    have hproj : b₀.hilbertProj (Finset.range n) (b₀ n) = 0 := by
      rw [b₀.hilbertProj_apply_basis, ite_eq_right Finset.notMem_range_self]
    have hnorm : ‖b₀ n - b₀.hilbertProj (Finset.range n) (b₀ n)‖ = 1 := by
      rw [hproj, sub_zero, hilbertBasis_default_apply n, lp.norm_single] <;> norm_num
    exact hnorm.symm.trans_le
      (NormedSpace.le_projRemainderSup _ hE₀_bdd ⟨n, (hilbertBasis_default_apply n).symm⟩)
  exact le_antisymm hle hge

/-- On the canonical orthonormal basis `E₀` of `ℓ²(ℕ, ℝ)`, the Kuratowski measure of noncompactness
equals `√2`. -/
theorem kuratowskiMeasure_range_lp_two_single :
    kuratowskiMeasure
        (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))) = Real.sqrt 2 := by
  let E₀ : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
  have hE₀_bdd : IsBounded E₀ :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; simp [lp.norm_single]⟩
  have hdiam : Metric.diam E₀ ≤ Real.sqrt 2 := by
    refine diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) ?_
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases eq_or_ne m n with rfl | hmn
    · simpa only [dist_self] using Real.sqrt_nonneg 2
    · rw [dist_eq_norm, norm_lp_two_single_sub_single hmn]
  have hge : Real.sqrt 2 ≤ kuratowskiMeasure E₀ := by
    have h := sqrt_two_mul_hausdorffNoncompactness_le_kuratowskiMeasure hE₀_bdd
    rwa [hausdorffNoncompactness_range_lp_two_single, mul_one] at h
  exact le_antisymm ((kuratowskiMeasure_le_diam E₀).trans hdiam) hge

/-- Sharpness witness for the Hilbert-space inequality `√2 * χ(A) ≤ α(A)`: equality holds on the
canonical orthonormal basis `E₀` of `ℓ²(ℕ, ℝ)`. -/
theorem sqrt_two_mul_hausdorffNoncompactness_eq_kuratowskiMeasure_lp_two_single :
    Real.sqrt 2 * hausdorffNoncompactness
        (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))) =
      kuratowskiMeasure
        (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))) := by
  rw [hausdorffNoncompactness_range_lp_two_single, kuratowskiMeasure_range_lp_two_single, mul_one]

/-- Sharpness witness for the constant `1` in `hausdorffNoncompactness_intervalIntegral_le` on
`ℓ²(ℕ, ℝ)`: the constant sequence `v n _ = e_n` on `[0, 1]` achieves equality `1 = 1`. -/
theorem hausdorffNoncompactness_intervalIntegral_sharp_witness :
    let v : ℕ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun n _ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)
    hausdorffNoncompactness {y | ∃ n, y = ∫ t in (0 : ℝ)..1, v n t} = 1 ∧
      ∫ t in (0 : ℝ)..1, hausdorffNoncompactness {y | ∃ n, y = v n t} = 1 := by
  intro v
  have hset1 : {y | ∃ n, y = ∫ t in (0 : ℝ)..1, v n t} =
      Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    ext y; simp [v, eq_comm]
  have hset2 : ∀ t : ℝ, {y | ∃ n, y = v n t} =
      Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := fun t ↦ by
    ext y; simp [v, eq_comm]
  simp only [hset1, hset2, hausdorffNoncompactness_range_lp_two_single,
    intervalIntegral.integral_const, sub_zero, one_smul, and_self]

end Witnesses

end Metric

namespace HilbertBasis

/-- Sharpness witness for the constant `1` in
`HilbertBasis.hausdorffNoncompactness_image_hilbertProj_le` on `ℓ²(ℕ, ℝ)`: taking `x n = e_{n / 2}`
gives equality `1 = 1`. -/
theorem hausdorffNoncompactness_image_hilbertProj_sharp_witness :
    let b₀ : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
    let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n / 2) (1 : ℝ)
    Metric.hausdorffNoncompactness {y | ∃ n, y = b₀.hilbertProj (Finset.range n) (x n)} = 1 ∧
      Metric.hausdorffNoncompactness (Set.range x) = 1 := by
  intro b₀ x
  have hrange : Set.range x =
      Set.range (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) := by
    ext y; exact ⟨fun ⟨n, h⟩ ↦ ⟨n / 2, h⟩, fun ⟨k, h⟩ ↦ ⟨2 * k, by simpa [x] using h⟩⟩
  have hrx : Metric.hausdorffNoncompactness (Set.range x) = 1 := by
    rw [hrange]; exact Metric.hausdorffNoncompactness_range_lp_two_single
  have hrx_bdd : IsBounded (Set.range x) := by
    rw [hrange]
    exact isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; simp [lp.norm_single]⟩
  have hle : Metric.hausdorffNoncompactness
      {y | ∃ n, y = b₀.hilbertProj (Finset.range n) (x n)} ≤ 1 :=
    (b₀.hausdorffNoncompactness_image_hilbertProj_le Finset.range_mono
      (eq_univ_iff_forall.mpr fun k ↦ mem_iUnion.mpr ⟨k + 1, by simp⟩) hrx_bdd).trans_eq hrx
  have hge : 1 ≤ Metric.hausdorffNoncompactness
      {y | ∃ n, y = b₀.hilbertProj (Finset.range n) (x n)} := by
    let D := {y | ∃ n, y = b₀.hilbertProj (Finset.range n) (x n)}
    let E₀ : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
      Set.range (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ))
    have hD_bdd : IsBounded D := isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (b₀.norm_hilbertProj_apply_le _ _).trans (by simp [x, lp.norm_single])⟩
    have hsub : E₀ ⊆ insert (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) D := by
      rintro _ ⟨k, rfl⟩
      rcases eq_or_ne k 0 with rfl | hk
      · exact Or.inl rfl
      · refine Or.inr ⟨2 * k, ?_⟩
        have hklt : k ∈ Finset.range (2 * k) := Finset.mem_range.mpr (by omega)
        have hbk : b₀ k = lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) :=
          Metric.hilbertBasis_default_apply k
        have hx2k : x (2 * k) = b₀ k := by rw [hbk]; simp [x]
        rw [hx2k, b₀.hilbertProj_apply_basis, ite_eq_left hklt, hbk]
    have h1 : Metric.hausdorffNoncompactness E₀ ≤
        Metric.hausdorffNoncompactness (insert (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) D) :=
      Metric.hausdorffNoncompactness_mono hsub (hD_bdd.insert _)
    rw [← Set.singleton_union, Metric.hausdorffNoncompactness_union Bornology.isBounded_singleton
      hD_bdd, Metric.hausdorffNoncompactness_singleton, max_eq_right
      (Metric.hausdorffNoncompactness_nonneg D)] at h1
    exact Metric.hausdorffNoncompactness_range_lp_two_single.symm.trans_le h1
  exact ⟨le_antisymm hle hge, hrx⟩

end HilbertBasis

