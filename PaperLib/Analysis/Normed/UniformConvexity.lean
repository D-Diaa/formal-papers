module

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.MeasureTheory.Function.Lp.StrictConvex

/-!
# Finite-Dimensional Uniform Convexity and Ball-Union Shrinkage

This module develops finite-dimensional uniform convexity equivalence, sharp uniformly convex
ball-union diameter shrinkage, and positive/negative concrete witnesses:

1. **Finite-dimensional equivalence**: every finite-dimensional strictly convex real normed space
   is uniformly convex (`StrictConvexSpace.toUniformConvexSpace`, declared as a `theorem` rather
   than a global `instance` to avoid a typeclass cycle with
   `UniformConvexSpace.toStrictConvexSpace`), yielding
   `strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional`.
2. **Uniformly convex ball-union shrinkage**: for two balls `Metric.ball z r` and
   `Metric.ball x (η * r)` with `0 < r`, `0 ≤ η`, and `‖x - z‖ = (1 + η) * r`, the union is
   bounded (`Metric.isBounded_ball_union`) with exact diameter `(2 + 2 * η) * r`
   (`Metric.diam_ball_union_eq`), and for `η ∈ (0, 1 / 2)` excising a small ball
   `Metric.ball y (ε * r)` centered at the antipodal point `y = z - (r / ‖x - z‖) • (x - z)`
   bounds the remaining diameter by `max (2 * r) ((2 + 2 * η - δ) * r)` and shrinks the diameter
   by at least `min (2 * η) δ * r` (`UniformConvexSpace.exists_forall_ball_union_sdiff_diam_le`,
   `UniformConvexSpace.exists_forall_ball_union_sdiff_diam_sub`, and
   `UniformConvexSpace.exists_forall_ball_union_sdiff_diam_sub_lt`).
3. **Witnesses**: non-Hilbert finite-dimensional uniform convexity on
   `MeasureTheory.Lp ℝ 4 (Measure.count : Measure (Fin 3))` (`uniformConvexSpace_lp_four_fin_three`)
   and Hilbert witness on `EuclideanSpace ℝ (Fin 2)` (`uniformConvexSpace_euclideanSpace_fin_two`),
   contrasted with the failure of uniform convexity and ball-union shrinkage on `Fin 2 → ℝ`
   equipped with the supremum norm (`not_uniformConvexSpace_pi_fin_two`,
   `UniformConvexSpace.not_ball_union_sdiff_diam_shrink_pi_fin_two`).

## Main declarations

* `StrictConvexSpace.toUniformConvexSpace`: finite-dimensional strictly convex real normed spaces
  are uniformly convex.
* `strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional`: equivalence between strict
  convexity and uniform convexity for finite-dimensional real normed spaces.
* `Metric.isBounded_ball_union`: boundedness of a union of two metric balls.
* `Metric.diam_ball_union_eq`: exact diameter `(2 + 2 * η) * r` of `ball z r ∪ ball x (η * r)`
  when `‖x - z‖ = (1 + η) * r`.
* `UniformConvexSpace.exists_forall_ball_union_sdiff_diam_le`: diameter upper bound after
  excising `ball y (ε * r)`.
* `UniformConvexSpace.exists_forall_ball_union_sdiff_diam_sub`,
  `UniformConvexSpace.exists_forall_ball_union_sdiff_diam_sub_lt`: non-strict and strict diameter
  shrinkage bounds.
* `uniformConvexSpace_lp_four_fin_three`, `uniformConvexSpace_euclideanSpace_fin_two`: positive
  uniform convexity witnesses.
* `not_uniformConvexSpace_pi_fin_two`,
  `UniformConvexSpace.not_ball_union_sdiff_diam_shrink_pi_fin_two`: negative sharpness witnesses on
  `(Fin 2 → ℝ, ‖·‖_∞)`.
-/

public section

open Bornology MeasureTheory Metric Set
open scoped ENNReal

/-! ### 1. Finite-Dimensional Equivalence -/

namespace StrictConvexSpace

/-- Every finite-dimensional strictly convex real normed space is uniformly convex.
Declared as a `theorem` rather than a global `instance` to avoid a typeclass cycle with
`UniformConvexSpace.toStrictConvexSpace`. -/
theorem toUniformConvexSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E] : UniformConvexSpace E where
  uniform_convex ε hε := by
    let S : Set (E × E) :=
      {p : E × E | p.1 ∈ sphere (0 : E) 1 ∧ p.2 ∈ sphere (0 : E) 1 ∧ ε ≤ ‖p.1 - p.2‖}
    have hS_eq : S = (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1) ∩
        {p : E × E | ε ≤ ‖p.1 - p.2‖} := by
      ext p
      exact and_assoc.symm
    have hS_compact : IsCompact S := by
      rw [hS_eq]
      exact ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).inter_right
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1, one_pos, fun x hx y hy hxy ↦ ?_⟩
      have hmem : (x, y) ∈ S :=
        ⟨mem_sphere_zero_iff_norm.2 hx, mem_sphere_zero_iff_norm.2 hy, hxy⟩
      rw [hS] at hmem
      exact hmem.elim
    · obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
        hS_compact.exists_isMaxOn hS (continuous_fst.add continuous_snd).norm.continuousOn
      have hp1 : ‖p₀.1‖ = 1 := mem_sphere_zero_iff_norm.1 hp₀_mem.1
      have hp2 : ‖p₀.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp₀_mem.2.1
      have hne : p₀.1 ≠ p₀.2 := by
        intro heq
        have hsep := hp₀_mem.2.2
        rw [heq, sub_self, norm_zero] at hsep
        exact hε.not_ge hsep
      have hnot : ¬ SameRay ℝ p₀.1 p₀.2 :=
        (not_sameRay_iff_of_norm_eq (hp1.trans hp2.symm)).2 hne
      have hlt : ‖p₀.1 + p₀.2‖ < 2 := by
        simpa only [hp1, hp2, one_add_one_eq_two] using norm_add_lt_of_not_sameRay hnot
      refine ⟨2 - ‖p₀.1 + p₀.2‖, sub_pos.2 hlt, fun x hx y hy hxy ↦ ?_⟩
      have hmem : (x, y) ∈ S :=
        ⟨mem_sphere_zero_iff_norm.2 hx, mem_sphere_zero_iff_norm.2 hy, hxy⟩
      have hle : ‖x + y‖ ≤ ‖p₀.1 + p₀.2‖ := hp₀_max hmem
      linarith

end StrictConvexSpace

/-- On a finite-dimensional real normed space, strict convexity and uniform convexity are
equivalent. -/
theorem strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    StrictConvexSpace ℝ E ↔ UniformConvexSpace E :=
  ⟨fun _ ↦ StrictConvexSpace.toUniformConvexSpace,
    fun _ ↦ UniformConvexSpace.toStrictConvexSpace⟩

/-! ### 2. Ball-Union Diameter and Uniformly Convex Shrinkage -/

namespace Metric

/-- The union of any two metric balls in a pseudometric space is bounded. -/
theorem isBounded_ball_union {E : Type*} [PseudoMetricSpace E] (z x : E) (r₁ r₂ : ℝ) :
    Bornology.IsBounded (Metric.ball z r₁ ∪ Metric.ball x r₂) :=
  Metric.isBounded_ball.union Metric.isBounded_ball

/-- Exact diameter of the union `ball z r ∪ ball x (η * r)` when `0 < r`, `0 ≤ η`, and
`‖x - z‖ = (1 + η) * r`. -/
theorem diam_ball_union_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z x : E) {r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hxz : ‖x - z‖ = (1 + η) * r) :
    Metric.diam (Metric.ball z r ∪ Metric.ball x (η * r)) = (2 + 2 * η) * r := by
  have hnonneg : 0 ≤ (2 + 2 * η) * r := by positivity
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hnonneg fun a ha b hb ↦ ?_
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have ha' : dist a z < r := Metric.mem_ball.1 ha
      have hb' : dist b z < r := Metric.mem_ball.1 hb
      have htri : dist a b ≤ dist a z + dist z b := dist_triangle a z b
      rw [dist_comm z b] at htri
      nlinarith
    · have ha' : dist a z < r := Metric.mem_ball.1 ha
      have hb' : dist b x < η * r := Metric.mem_ball.1 hb
      have hzx : dist z x = (1 + η) * r := by rw [dist_comm, dist_eq_norm, hxz]
      have htri : dist a b ≤ dist a z + dist z x + dist x b := dist_triangle4 a z x b
      rw [dist_comm x b] at htri
      linarith
    · have ha' : dist a x < η * r := Metric.mem_ball.1 ha
      have hb' : dist b z < r := Metric.mem_ball.1 hb
      have hxz' : dist x z = (1 + η) * r := by rw [dist_eq_norm, hxz]
      have htri : dist a b ≤ dist a x + dist x z + dist z b := dist_triangle4 a x z b
      rw [dist_comm z b] at htri
      linarith
    · have ha' : dist a x < η * r := Metric.mem_ball.1 ha
      have hb' : dist b x < η * r := Metric.mem_ball.1 hb
      have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
      rw [dist_comm x b] at htri
      nlinarith
  · rcases hη.eq_or_lt with rfl | hηpos
    · have hne : x ≠ z := by
        intro heq
        rw [heq, sub_self, norm_zero, add_zero, one_mul] at hxz
        exact hr.ne hxz
      have : Nontrivial E := ⟨⟨x, z, hne⟩⟩
      simpa only [zero_mul, Metric.ball_zero, Set.union_empty, mul_zero, add_zero] using
        (Metric.diam_ball_eq z hr.le).ge
    · refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
      have hxz_pos : 0 < ‖x - z‖ := by rw [hxz]; positivity
      let e : E := ‖x - z‖⁻¹ • (x - z)
      have he : ‖e‖ = 1 := by
        rw [norm_smul_of_nonneg (inv_nonneg.2 hxz_pos.le), inv_mul_cancel₀ hxz_pos.ne']
      have hxe : ((1 + η) * r) • e = x - z := by
        dsimp only [e]
        rw [smul_smul, ← hxz, mul_inv_cancel₀ hxz_pos.ne', one_smul]
      let s : ℝ := min (1 / 2) (τ / (2 * (1 + η) * r))
      have hs_pos : 0 < s := lt_min one_half_pos (div_pos hτ (by positivity))
      have hs_half : s ≤ 1 / 2 := min_le_left _ _
      have hs_tau : s ≤ τ / (2 * (1 + η) * r) := min_le_right _ _
      let t : ℝ := 1 - s
      have ht_pos : 0 < t := by linarith
      have ht_lt : t < 1 := by linarith
      let a : E := z - (t * r) • e
      let b : E := x + (t * η * r) • e
      have ha_mem : a ∈ Metric.ball z r ∪ Metric.ball x (η * r) := by
        refine Or.inl (Metric.mem_ball.2 ?_)
        have hsub : a - z = -(t * r) • e := by dsimp only [a]; rw [sub_sub_cancel_left, neg_smul]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg ht_pos.le hr.le), he, mul_one]
        nlinarith
      have hb_mem : b ∈ Metric.ball z r ∪ Metric.ball x (η * r) := by
        refine Or.inr (Metric.mem_ball.2 ?_)
        have hsub : b - x = (t * η * r) • e := by dsimp only [b]; rw [add_sub_cancel_left]
        rw [dist_eq_norm, hsub, norm_smul_of_nonneg (by positivity), he, mul_one, mul_assoc]
        exact mul_lt_of_lt_one_left (mul_pos hηpos hr) ht_lt
      have hba : b - a = ((1 + t) * (1 + η) * r) • e := by
        have heq : b - a = (x - z) + (t * η * r) • e + (t * r) • e := by
          dsimp only [a, b]; abel
        rw [heq, ← hxe, ← add_smul, ← add_smul]
        congr 1
        ring
      have hdist : dist a b = (1 + t) * (1 + η) * r := by
        rw [dist_comm, dist_eq_norm, hba, norm_smul_of_nonneg (by positivity), he, mul_one]
      have hdiam_ge :
          (1 + t) * (1 + η) * r ≤ Metric.diam (Metric.ball z r ∪ Metric.ball x (η * r)) :=
        hdist ▸ Metric.dist_le_diam_of_mem (Metric.isBounded_ball_union z x r (η * r)) ha_mem hb_mem
      have hs_bound : s * (1 + η) * r ≤ τ := by
        have h1 : s * (2 * (1 + η) * r) ≤ τ := (le_div_iff₀ (by positivity)).1 hs_tau
        nlinarith
      have hid : (2 + 2 * η) * r - s * (1 + η) * r = (1 + t) * (1 + η) * r := by
        dsimp only [t]; ring
      linarith

end Metric

namespace UniformConvexSpace

/-- Cross-ball distance bound after excising `ball y (ε * r)` around the antipode
`y = z - (r / ‖x - z‖) • (x - z)`. -/
private lemma dist_le_of_mem_ball_sdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε δ r η : ℝ} (hr : 0 < r) (hη : 0 < η) {z x p q : E} (hxz : ‖x - z‖ = (1 + η) * r)
    (hp : p ∈ Metric.ball z r) (hp_not : p ∉ Metric.ball (z - (r / ‖x - z‖) • (x - z)) (ε * r))
    (hq : q ∈ Metric.ball x (η * r))
    (huc : ∀ ⦃u : E⦄, ‖u‖ ≤ 1 → ∀ ⦃v : E⦄, ‖v‖ ≤ 1 → ε ≤ ‖u - v‖ → ‖u + v‖ ≤ 2 - δ) :
    dist p q ≤ (2 + 2 * η - δ) * r := by
  have hxz_pos : 0 < ‖x - z‖ := by rw [hxz]; positivity
  let e : E := ‖x - z‖⁻¹ • (x - z)
  have he : ‖e‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.2 hxz_pos.le), inv_mul_cancel₀ hxz_pos.ne']
  have hxe : ((1 + η) * r) • e = x - z := by
    dsimp only [e]
    rw [smul_smul, ← hxz, mul_inv_cancel₀ hxz_pos.ne', one_smul]
  let y : E := z - (r / ‖x - z‖) • (x - z)
  have hzy : z - y = r • e := by
    dsimp only [y, e]
    rw [sub_sub_cancel, div_eq_mul_inv, mul_smul]
  let u : E := e
  let v : E := -(r⁻¹ • (p - z))
  have hu : ‖u‖ ≤ 1 := he.le
  have hv : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_neg, norm_smul_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm]
    exact ((inv_mul_le_iff₀ hr).2 (by simpa only [mul_one] using (Metric.mem_ball.1 hp).le))
  have huv_sub : r • (u - v) = p - y := by
    dsimp only [u, v]
    rw [sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', ← hzy]
    abel
  have huv_sep : ε ≤ ‖u - v‖ := by
    have hp_ge : ε * r ≤ ‖p - y‖ := by
      rw [← dist_eq_norm]
      exact not_lt.1 (mt Metric.mem_ball.2 hp_not)
    rw [← huv_sub, norm_smul_of_nonneg hr.le] at hp_ge
    exact (mul_le_mul_iff_left₀ hr).1 (by linarith)
  have huv_sum : ‖u + v‖ ≤ 2 - δ := huc hu hv huv_sep
  have hqp : q - p = (q - x) + (η * r) • e + r • (u + v) := by
    have hruv : r • (u + v) = r • e - (p - z) := by
      dsimp only [u, v]
      rw [← sub_eq_add_neg, smul_sub, smul_inv_smul₀ hr.ne']
    have hsplit : ((1 + η) * r) • e = (η * r) • e + r • e := by
      rw [← add_smul]
      congr 1
      ring
    rw [hruv]
    calc
      q - p = (q - x) + (x - z) - (p - z) := by abel
      _ = (q - x) + ((1 + η) * r) • e - (p - z) := by rw [hxe]
      _ = (q - x) + (η * r) • e + (r • e - (p - z)) := by rw [hsplit]; abel
  have hqx : ‖q - x‖ ≤ η * r := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hq).le
  have hηe : ‖(η * r) • e‖ = η * r := by
    rw [norm_smul_of_nonneg (mul_nonneg hη.le hr.le), he, mul_one]
  have hruv_norm : ‖r • (u + v)‖ ≤ (2 - δ) * r := by
    rw [norm_smul_of_nonneg hr.le, mul_comm]
    exact mul_le_mul_of_nonneg_right huv_sum hr.le
  rw [dist_comm, dist_eq_norm, hqp]
  calc
    ‖(q - x) + (η * r) • e + r • (u + v)‖
        ≤ ‖(q - x) + (η * r) • e‖ + ‖r • (u + v)‖ := norm_add_le _ _
    _ ≤ ‖q - x‖ + ‖(η * r) • e‖ + ‖r • (u + v)‖ :=
        add_le_add (norm_add_le (q - x) ((η * r) • e)) le_rfl
    _ ≤ η * r + η * r + (2 - δ) * r := by linarith
    _ = (2 + 2 * η - δ) * r := by ring

/-- **Uniformly convex ball-union shrinkage (upper bound)**: in any uniformly convex real normed
space `E`, for every `ε > 0` there exists `δ ∈ (0, 1)` such that excising an `(ε * r)`-ball around
the antipodal point `y = z - (r / ‖x - z‖) • (x - z)` shrinks the diameter of
`ball z r ∪ ball x (η * r)` to at most `max (2 * r) ((2 + 2 * η - δ) * r)` whenever `r > 0`,
`η ∈ (0, 1 / 2)`, and `‖x - z‖ = (1 + η) * r`. -/
theorem exists_forall_ball_union_sdiff_diam_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (z x : E) {r η : ℝ}, 0 < r → η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ‖x - z‖ = (1 + η) * r →
        let y := z - (r / ‖x - z‖) • (x - z)
        Metric.diam ((Metric.ball z r ∪ Metric.ball x (η * r)) \ Metric.ball y (ε * r)) ≤
          max (2 * r) ((2 + 2 * η - δ) * r) := by
  obtain ⟨δ₀, hδ₀, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ one_half_pos
  have hδ_lt : δ < 1 := (min_le_right δ₀ (1 / 2)).trans_lt (by norm_num)
  have hUC' : ∀ ⦃u : E⦄, ‖u‖ ≤ 1 → ∀ ⦃v : E⦄, ‖v‖ ≤ 1 → ε ≤ ‖u - v‖ → ‖u + v‖ ≤ 2 - δ :=
    fun u hu v hv huv ↦ (hUC hu hv huv).trans (by linarith [min_le_left δ₀ (1 / 2)])
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun z x r η hr hη hxz ↦ ?_⟩
  dsimp only
  refine Metric.diam_le_of_forall_dist_le (le_max_of_le_left (by positivity)) fun p hp q hq ↦ ?_
  rcases hp with ⟨hp_union, hp_not⟩
  rcases hq with ⟨hq_union, hq_not⟩
  rcases hp_union with hpz | hpx <;> rcases hq_union with hqz | hqx
  · have hpz' : dist p z < r := Metric.mem_ball.1 hpz
    have hqz' : dist q z < r := Metric.mem_ball.1 hqz
    have htri : dist p q ≤ dist p z + dist z q := dist_triangle p z q
    rw [dist_comm z q] at htri
    exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right
      (dist_le_of_mem_ball_sdiff hr hη.1 hxz hpz hp_not hqx hUC')
  · rw [dist_comm]
    exact le_max_of_le_right
      (dist_le_of_mem_ball_sdiff hr hη.1 hxz hqz hq_not hpx hUC')
  · have hpx' : dist p x < η * r := Metric.mem_ball.1 hpx
    have hqx' : dist q x < η * r := Metric.mem_ball.1 hqx
    have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
    rw [dist_comm x q] at htri
    have h2η : 2 * η < 1 := by linarith [hη.2]
    exact le_max_of_le_left (by nlinarith)

/-- **Uniformly convex ball-union shrinkage (diameter gap)**: under the hypotheses of
`exists_forall_ball_union_sdiff_diam_le`, excising `ball y (ε * r)` reduces the diameter of
`ball z r ∪ ball x (η * r)` by at least `min (2 * η) δ * r`. -/
theorem exists_forall_ball_union_sdiff_diam_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (z x : E) {r η : ℝ}, 0 < r → η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ‖x - z‖ = (1 + η) * r →
        let y := z - (r / ‖x - z‖) • (x - z)
        min (2 * η) δ * r ≤
          Metric.diam (Metric.ball z r ∪ Metric.ball x (η * r)) -
            Metric.diam ((Metric.ball z r ∪ Metric.ball x (η * r)) \ Metric.ball y (ε * r)) := by
  obtain ⟨δ, hδ, hle⟩ := exists_forall_ball_union_sdiff_diam_le (E := E) hε
  refine ⟨δ, hδ, fun z x r η hr hη hxz ↦ ?_⟩
  have hfull : Metric.diam (Metric.ball z r ∪ Metric.ball x (η * r)) = (2 + 2 * η) * r :=
    Metric.diam_ball_union_eq z x hr hη.1.le hxz
  have hpart := hle z x hr hη hxz
  rw [hfull]
  rcases le_or_gt (2 * η) δ with hmin | hmin
  · rw [min_eq_left hmin]
    have hmax : max (2 * r) ((2 + 2 * η - δ) * r) = 2 * r :=
      max_eq_left (by nlinarith)
    rw [hmax] at hpart
    linarith
  · rw [min_eq_right hmin.le]
    have hmax : max (2 * r) ((2 + 2 * η - δ) * r) = (2 + 2 * η - δ) * r :=
      max_eq_right (by nlinarith)
    rw [hmax] at hpart
    linarith

/-- Strict positive shrinkage version of `exists_forall_ball_union_sdiff_diam_sub`: the diameter
reduction strictly exceeds `min η (δ / 2) * r`. -/
theorem exists_forall_ball_union_sdiff_diam_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (z x : E) {r η : ℝ}, 0 < r → η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ‖x - z‖ = (1 + η) * r →
        let y := z - (r / ‖x - z‖) • (x - z)
        min η (δ / 2) * r <
          Metric.diam (Metric.ball z r ∪ Metric.ball x (η * r)) -
            Metric.diam ((Metric.ball z r ∪ Metric.ball x (η * r)) \ Metric.ball y (ε * r)) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_forall_ball_union_sdiff_diam_sub (E := E) hε
  refine ⟨δ, hδ, fun z x r η hr hη hxz ↦ ?_⟩
  have hlt : min η (δ / 2) < min (2 * η) δ := lt_min
    ((min_le_left η (δ / 2)).trans_lt (by linarith [hη.1]))
    ((min_le_right η (δ / 2)).trans_lt (by linarith [hδ.1]))
  exact (mul_lt_mul_of_pos_right hlt hr).trans_le (hsub z x hr hη hxz)

end UniformConvexSpace

/-! ### 3. Positive and Negative Witnesses -/

section Witnesses

local instance instFactOneLeFourENNReal : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Positive non-Hilbert finite-dimensional witness: `L⁴(Fin 3, count)` is uniformly convex,
obtained from `MeasureTheory.Lp.strictConvexSpace` via `StrictConvexSpace.toUniformConvexSpace`. -/
theorem uniformConvexSpace_lp_four_fin_three :
    UniformConvexSpace (MeasureTheory.Lp ℝ 4 (Measure.count : Measure (Fin 3))) := by
  let μ : Measure (Fin 3) := Measure.count
  have hmem : ∀ f : Fin 3 → ℝ, MemLp f 4 μ := fun _ ↦ MemLp.of_discrete
  let toL4 : (Fin 3 → ℝ) →ₗ[ℝ] MeasureTheory.Lp ℝ 4 μ :=
    { toFun := fun f ↦ (hmem f).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp f) ((hmem g).toLp g),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2]
        simp only [Pi.add_apply]
        rw [h3, h4]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp f),
          (hmem f).coeFn_toLp] with x h1 h2 h3
        rw [h1]
        dsimp only [RingHom.id_apply]
        rw [h2]
        simp only [Pi.smul_apply]
        rw [h3] }
  have hsurj : Function.Surjective toL4 := fun u ↦
    ⟨fun x ↦ u x, Lp.ext (hmem (fun x ↦ u x)).coeFn_toLp⟩
  have hfin : FiniteDimensional ℝ (MeasureTheory.Lp ℝ 4 μ) :=
    Module.Finite.of_surjective toL4 hsurj
  have hsc : StrictConvexSpace ℝ (MeasureTheory.Lp ℝ 4 μ) :=
    MeasureTheory.Lp.strictConvexSpace (by norm_num) (by norm_num)
  exact StrictConvexSpace.toUniformConvexSpace

end Witnesses

/-- Positive Hilbert-space witness: `EuclideanSpace ℝ (Fin 2)` is uniformly convex. -/
theorem uniformConvexSpace_euclideanSpace_fin_two :
    UniformConvexSpace (EuclideanSpace ℝ (Fin 2)) :=
  inferInstance

/-- Negative sharpness witness: `(Fin 2 → ℝ)` with the supremum norm is not uniformly convex. -/
theorem not_uniformConvexSpace_pi_fin_two : ¬ UniformConvexSpace (Fin 2 → ℝ) := by
  intro hUC
  obtain ⟨δ, hδ, h⟩ := exists_forall_sphere_dist_add_le_two_sub (Fin 2 → ℝ) two_pos
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ = 1 := le_antisymm
    (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [x])
    (by simpa [x] using norm_le_pi_norm x 0)
  have hy : ‖y‖ = 1 := le_antisymm
    (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [y])
    (by simpa [y] using norm_le_pi_norm y 0)
  have hsub : (2 : ℝ) ≤ ‖x - y‖ :=
    (by norm_num [x, y] : (2 : ℝ) = ‖(x - y) 1‖).trans_le (norm_le_pi_norm _ 1)
  have hadd : (2 : ℝ) ≤ ‖x + y‖ :=
    (by norm_num [x, y] : (2 : ℝ) = ‖(x + y) 0‖).trans_le (norm_le_pi_norm _ 0)
  linarith [h hx hy hsub]

namespace UniformConvexSpace

/-- Negative sharpness witness for ball-union shrinkage: on `(Fin 2 → ℝ, ‖·‖_∞)`, excising the
antipodal `(1 / 2)`-ball fails to shrink the diameter of `ball 0 1 ∪ ball ![5 / 4, 0] (1 / 4)`. -/
theorem not_ball_union_sdiff_diam_shrink_pi_fin_two :
    ¬ ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (z x : Fin 2 → ℝ) {r η : ℝ}, 0 < r → η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ‖x - z‖ = (1 + η) * r →
        let y := z - (r / ‖x - z‖) • (x - z)
        min (2 * η) δ * r ≤
          Metric.diam (Metric.ball z r ∪ Metric.ball x (η * r)) -
            Metric.diam ((Metric.ball z r ∪ Metric.ball x (η * r)) \
              Metric.ball y ((1 / 2 : ℝ) * r)) := by
  rintro ⟨δ, hδ, hshrink⟩
  let z : Fin 2 → ℝ := 0
  let x : Fin 2 → ℝ := ![5 / 4, 0]
  have hxz : ‖x - z‖ = (1 + (1 / 4 : ℝ)) * 1 := by
    rw [sub_zero]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> simp [x] <;> norm_num
    · have h0 : (1 + (1 / 4 : ℝ)) * 1 ≤ ‖x 0‖ := by simp [x]; norm_num
      exact h0.trans (norm_le_pi_norm x 0)
  have hy_eq : z - ((1 : ℝ) / ‖x - z‖) • (x - z) = ![-1, 0] := by
    ext i
    rw [hxz]
    fin_cases i
    · simp [z, x]; norm_num
    · simp [z, x]
  have hbound := hshrink z x one_pos ⟨by norm_num, by norm_num⟩ hxz
  dsimp only at hbound
  rw [hy_eq, Metric.diam_ball_union_eq z x one_pos (by norm_num) hxz] at hbound
  let S : Set (Fin 2 → ℝ) :=
    (Metric.ball 0 1 ∪ Metric.ball x (1 / 4)) \ Metric.ball ![-1, 0] (1 / 2)
  have hS_bdd : Bornology.IsBounded S :=
    (Metric.isBounded_ball_union 0 x 1 (1 / 4)).subset Set.sdiff_subset
  have hS_ge : (5 / 2 : ℝ) ≤ Metric.diam S := by
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    let s : ℝ := min (1 / 8 : ℝ) (τ / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hτ)
    have hs_le : s ≤ 1 / 8 := min_le_left _ _
    have hs_tau : 2 * s ≤ τ := by linarith [min_le_right (1 / 8 : ℝ) (τ / 2)]
    let p : Fin 2 → ℝ := ![-1 + s, 3 / 4]
    let q : Fin 2 → ℝ := ![3 / 2 - s, 0]
    have hp_ball : p ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
      intro i
      fin_cases i
      · change |-1 + s| < 1; rw [abs_lt]; constructor <;> linarith
      · change |(3 / 4 : ℝ)| < 1; norm_num
    have hp_not : p ∉ Metric.ball ![-1, 0] (1 / 2) := by
      rw [Metric.mem_ball, not_lt, dist_eq_norm]
      have h1 : (1 / 2 : ℝ) ≤ ‖(p - (![-1, 0] : Fin 2 → ℝ)) 1‖ := by simp [p]; norm_num
      exact h1.trans (norm_le_pi_norm _ 1)
    have hq_ball : q ∈ Metric.ball x (1 / 4) := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num)]
      intro i
      fin_cases i
      · change |(3 / 2 - s) - 5 / 4| < 1 / 4; rw [abs_lt]; constructor <;> linarith
      · change |(0 : ℝ) - 0| < 1 / 4; norm_num
    have hq_not : q ∉ Metric.ball ![-1, 0] (1 / 2) := by
      rw [Metric.mem_ball, not_lt, dist_eq_norm]
      have h0 : (1 / 2 : ℝ) ≤ ‖(q - (![-1, 0] : Fin 2 → ℝ)) 0‖ := by
        simp only [q, Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact h0.trans (norm_le_pi_norm _ 0)
    have hp_mem : p ∈ S := ⟨Or.inl hp_ball, hp_not⟩
    have hq_mem : q ∈ S := ⟨Or.inr hq_ball, hq_not⟩
    have hpq : (5 / 2 : ℝ) - 2 * s ≤ dist p q := by
      rw [dist_eq_norm]
      have h0 : (5 / 2 : ℝ) - 2 * s ≤ ‖(p - q) 0‖ := by
        simp only [p, q, Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs]
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact h0.trans (norm_le_pi_norm (p - q) 0)
    linarith [Metric.dist_le_diam_of_mem hS_bdd hp_mem hq_mem]
  dsimp only [S] at hS_ge
  norm_num at hbound
  rcases hbound with h | h <;> linarith [hδ.1]

end UniformConvexSpace
