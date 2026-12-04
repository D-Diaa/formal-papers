module

public import PaperLib.Geometry.SpherePacking.ContactNumber
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volumetric Bounds for Euclidean Sphere Packings

Volumetric upper and lower bounds for equal-radius sphere packings inside closed metric balls in
finite-dimensional real normed spaces equipped with an additive Haar measure (in particular,
`EuclideanSpace ℝ (Fin n)`), phrased in terms of `EuclideanGeometry.IsSpherePacking`.

## Main declarations

- `IsSpherePacking.card_mul_rpow_le`, `IsSpherePacking.finite_of_subset_closedBall`,
  `IsSpherePacking.ncard_mul_rpow_le`: volumetric upper bound
  `|S| * r ^ finrank ℝ E ≤ (R + r) ^ finrank ℝ E` for packings inside a closed ball of
  radius `R`.
- `IsSpherePacking.card_le_two_mul_div`, `IsSpherePacking.ncard_le_two_mul_div`: ratio upper
  bound `|S| ≤ (2 * R / r) ^ finrank ℝ E` when `r ≤ R`.
- `card_mul_rpow_le_of_pairwise_dist`, `card_le_two_mul_div_of_pairwise_dist`: indexed
  `Fin N → E` corollaries.
- `exists_spherePacking_closedBall_lower_bound`,
  `exists_spherePacking_fin_closedBall_lower_bound`: Gilbert–Varshamov-type volumetric lower bound
  via maximal packings inside a closed ball, yielding `1 ≤ |S|` and
  `(R_in / (2 * r)) ^ finrank ℝ E ≤ |S|`.
- `exists_spherePacking_closedBall_real_sharp`, `exists_spherePacking_closedBall_fin_two`:
  explicit non-degenerate witnesses in `ℝ` (sharpness of the `(R + r) ^ d` bound) and
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal

namespace EuclideanGeometry

/-! ### Volumetric upper bounds -/

section VolumetricUpperBounds

/-- Volumetric upper bound for a finite sphere packing inside a closed ball: if `S : Finset E`
is a radius-`r` sphere packing contained in `Metric.closedBall c R` (`0 ≤ R`) in a
finite-dimensional real normed space with an additive Haar measure, then
`S.card * r ^ Module.finrank ℝ E ≤ (R + r) ^ Module.finrank ℝ E`. -/
theorem IsSpherePacking.card_mul_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {r R : ℝ} {c : E} {S : Finset E}
    (hpack : IsSpherePacking r (S : Set E)) (hR : 0 ≤ R)
    (hsub : ∀ x ∈ S, dist x c ≤ R) :
    (S.card : ℝ) * r ^ Module.finrank ℝ E ≤ (R + r) ^ Module.finrank ℝ E := by
  have hr : 0 < r := hpack.pos
  rcases Nat.eq_zero_or_pos S.card with hcard0 | _
  · rw [hcard0, Nat.cast_zero, zero_mul]
    exact pow_nonneg (add_nonneg hR hr.le) _
  have hdisj : (S : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x r) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball, dist_comm] at hzx
    rw [Metric.mem_ball] at hzy
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    have hsep := hpack.dist_le (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
    linarith
  have hball_sub : (⋃ x ∈ S, Metric.ball x r) ⊆ Metric.ball c (R + r) := by
    intro z hz
    simp only [mem_iUnion, Metric.mem_ball, exists_prop] at hz ⊢
    rcases hz with ⟨x, hx, hzx⟩
    have hxc : dist x c ≤ R := hsub x hx
    linarith [dist_triangle z x c]
  have hvol_le : ∑ x ∈ S, volume (Metric.ball x r) ≤ volume (Metric.ball c (R + r)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hball_sub
  have hball_x : ∀ x : E,
      volume (Metric.ball x r) =
        ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume (Metric.ball (0 : E) 1) :=
    fun x ↦ volume.addHaar_ball_of_pos x hr
  have hball_big : volume (Metric.ball c (R + r)) =
      ENNReal.ofReal ((R + r) ^ Module.finrank ℝ E) * volume (Metric.ball (0 : E) 1) :=
    volume.addHaar_ball_of_pos c (add_pos_of_nonneg_of_pos hR hr)
  simp_rw [hball_x] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hball_big] at hvol_le
  have hunit_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hunit_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hmul_le :
      (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
        ENNReal.ofReal ((R + r) ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left hunit_pos.ne' hunit_top).mp hvol_le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (pow_nonneg (add_nonneg hR hr.le) _)] at hreal
  exact hreal

/-- Every sphere packing contained in a closed ball of a proper metric space is finite. -/
theorem IsSpherePacking.finite_of_subset_closedBall {E : Type*} [PseudoMetricSpace E]
    [ProperSpace E] {r R : ℝ} {c : E} {S : Set E}
    (hpack : IsSpherePacking r S) (hsub : S ⊆ Metric.closedBall c R) :
    S.Finite := by
  have htb : TotallyBounded (Metric.closedBall c R) :=
    (isCompact_closedBall c R).totallyBounded
  rcases Metric.totallyBounded_iff.mp htb r hpack.pos with ⟨t, ht_fin, ht_cov⟩
  have hsub_union : S ⊆ ⋃ y ∈ t, (S ∩ Metric.ball y r) := by
    intro x hx
    have hxc : x ∈ Metric.closedBall c R := hsub hx
    have hx_cov := ht_cov hxc
    simp only [mem_iUnion, Metric.mem_ball, exists_prop] at hx_cov ⊢
    rcases hx_cov with ⟨y, hy, hxy⟩
    exact ⟨y, hy, hx, hxy⟩
  refine Set.Finite.subset (ht_fin.biUnion fun y _ ↦ ?_) hsub_union
  refine Set.Subsingleton.finite ?_
  intro x₁ hx₁ x₂ hx₂
  by_contra hne
  have hsep := hpack.dist_le hx₁.1 hx₂.1 hne
  have h1 : dist x₁ y < r := Metric.mem_ball.mp hx₁.2
  have h2 : dist y x₂ < r := by rw [dist_comm]; exact Metric.mem_ball.mp hx₂.2
  linarith [dist_triangle x₁ y x₂]

/-- Volumetric upper bound for a set-valued sphere packing inside `Metric.closedBall c R`. -/
theorem IsSpherePacking.ncard_mul_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {r R : ℝ} {c : E} {S : Set E}
    (hpack : IsSpherePacking r S) (hR : 0 ≤ R) (hsub : S ⊆ Metric.closedBall c R) :
    (S.ncard : ℝ) * r ^ Module.finrank ℝ E ≤ (R + r) ^ Module.finrank ℝ E := by
  have hfin : S.Finite := hpack.finite_of_subset_closedBall hsub
  have hpack_fin : IsSpherePacking r (hfin.toFinset : Set E) := by
    simpa [Set.Finite.coe_toFinset] using hpack
  have hsub_fin : ∀ x ∈ hfin.toFinset, dist x c ≤ R := fun x hx ↦
    Metric.mem_closedBall.mp (hsub (hfin.mem_toFinset.mp hx))
  have hcard := hpack_fin.card_mul_rpow_le hR hsub_fin
  rwa [Set.ncard_eq_toFinset_card S hfin]

/-- Ratio volumetric upper bound for a `Finset` sphere packing when `r ≤ R`. -/
theorem IsSpherePacking.card_le_two_mul_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {r R : ℝ} {c : E} {S : Finset E}
    (hpack : IsSpherePacking r (S : Set E)) (hrR : r ≤ R)
    (hsub : ∀ x ∈ S, dist x c ≤ R) :
    (S.card : ℝ) ≤ (2 * R / r) ^ Module.finrank ℝ E := by
  have hr : 0 < r := hpack.pos
  have hR : 0 ≤ R := hr.le.trans hrR
  have h1 := hpack.card_mul_rpow_le hR hsub
  have h2 : (R + r) ^ Module.finrank ℝ E ≤ (2 * R) ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (add_nonneg hR hr.le) (by linarith) _
  rw [div_pow, le_div_iff₀ (pow_pos hr _)]
  exact h1.trans h2

/-- Ratio volumetric upper bound for a set-valued sphere packing when `r ≤ R`. -/
theorem IsSpherePacking.ncard_le_two_mul_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {r R : ℝ} {c : E} {S : Set E}
    (hpack : IsSpherePacking r S) (hrR : r ≤ R) (hsub : S ⊆ Metric.closedBall c R) :
    (S.ncard : ℝ) ≤ (2 * R / r) ^ Module.finrank ℝ E := by
  have hr : 0 < r := hpack.pos
  have hR : 0 ≤ R := hr.le.trans hrR
  have h1 := hpack.ncard_mul_rpow_le hR hsub
  have h2 : (R + r) ^ Module.finrank ℝ E ≤ (2 * R) ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (add_nonneg hR hr.le) (by linarith) _
  rw [div_pow, le_div_iff₀ (pow_pos hr _)]
  exact h1.trans h2

/-- Indexed `Fin N → E` volumetric upper bound for pairwise `2 * r`-separated points inside
`Metric.closedBall c R`. -/
theorem card_mul_rpow_le_of_pairwise_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {N : ℕ} {r R : ℝ} {c : E} (hR : 0 ≤ R) (hr : 0 < r)
    {u : Fin N → E} (hsub : ∀ i, dist (u i) c ≤ R)
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ dist (u i) (u j)) :
    (N : ℝ) * r ^ Module.finrank ℝ E ≤ (R + r) ^ Module.finrank ℝ E := by
  classical
  have hinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hdist := hsep i j hne
    rw [hij, dist_self] at hdist
    linarith
  let S : Finset E := Finset.univ.image u
  have hpack : IsSpherePacking r (S : Set E) := by
    refine ⟨hr, ?_⟩
    intro x hx y hy hxy
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    exact hsep i j fun hij ↦ hxy (congrArg u hij)
  have hsubS : ∀ x ∈ S, dist x c ≤ R := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    exact hsub i
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  simpa [hcard] using hpack.card_mul_rpow_le hR hsubS

/-- Indexed `Fin N → E` ratio volumetric upper bound when `r ≤ R`. -/
theorem card_le_two_mul_div_of_pairwise_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {N : ℕ} {r R : ℝ} {c : E} (hr : 0 < r) (hrR : r ≤ R)
    {u : Fin N → E} (hsub : ∀ i, dist (u i) c ≤ R)
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ dist (u i) (u j)) :
    (N : ℝ) ≤ (2 * R / r) ^ Module.finrank ℝ E := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have h1 := card_mul_rpow_le_of_pairwise_dist hR hr hsub hsep
  have h2 : (R + r) ^ Module.finrank ℝ E ≤ (2 * R) ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (add_nonneg hR hr.le) (by linarith) _
  rw [div_pow, le_div_iff₀ (pow_pos hr _)]
  exact h1.trans h2

end VolumetricUpperBounds

/-! ### Volumetric lower bounds via maximal packings -/

section VolumetricLowerBounds

/-- Volumetric lower bound via a maximal packing inside `Metric.closedBall c R_in`: for any
`0 ≤ R_in` and `0 < r`, there exists a finite radius-`r` sphere packing `S : Finset E` inside
`Metric.closedBall c R_in` with `1 ≤ S.card` and
`(R_in / (2 * r)) ^ Module.finrank ℝ E ≤ (S.card : ℝ)`. -/
theorem exists_spherePacking_closedBall_lower_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {c : E} {R_in r : ℝ} (hR : 0 ≤ R_in) (hr : 0 < r) :
    ∃ S : Finset E,
      1 ≤ S.card ∧
      IsSpherePacking r (S : Set E) ∧
      (∀ x ∈ S, dist x c ≤ R_in) ∧
      (R_in / (2 * r)) ^ Module.finrank ℝ E ≤ (S.card : ℝ) := by
  classical
  by_cases htrivial : R_in = 0 ∨ ¬ Nontrivial E
  · refine ⟨{c}, by simp, ⟨hr, by simp⟩, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simpa using hR
    · rcases htrivial with rfl | hnot
      · rw [zero_div, Finset.card_singleton, Nat.cast_one]
        rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd | hd
        · rw [hd, pow_zero]
        · rw [zero_pow hd.ne']
          exact zero_le_one
      · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnot
        have hd : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
        rw [hd, pow_zero, Finset.card_singleton, Nat.cast_one]
  push Not at htrivial
  have hR_pos : 0 < R_in := lt_of_le_of_ne hR (Ne.symm htrivial.1)
  have hE : Nontrivial E := htrivial.2
  let IsValid : ℕ → Prop := fun k ↦
    ∃ S : Finset E, S.card = k ∧ IsSpherePacking r (S : Set E) ∧ (∀ x ∈ S, dist x c ≤ R_in)
  have h1_valid : IsValid 1 :=
    ⟨{c}, Finset.card_singleton c, ⟨hr, by simp⟩, fun x hx ↦ by
      rw [Finset.mem_singleton] at hx; subst hx; simpa using hR⟩
  have hbdd : BddAbove { k : ℕ | IsValid k } := by
    refine ⟨Nat.floor (((R_in + r) / r) ^ Module.finrank ℝ E), ?_⟩
    rintro k ⟨S, rfl, hpackS, hsubS⟩
    have hcard := hpackS.card_mul_rpow_le hR hsubS
    have hdiv : (S.card : ℝ) ≤ ((R_in + r) / r) ^ Module.finrank ℝ E := by
      rw [div_pow, le_div_iff₀ (pow_pos hr _)]
      exact hcard
    exact Nat.le_floor hdiv
  set N : ℕ := sSup { k : ℕ | IsValid k }
  have hN_mem : IsValid N := Nat.sSup_mem ⟨1, h1_valid⟩ hbdd
  have hN_ge_one : 1 ≤ N := le_csSup hbdd h1_valid
  rcases hN_mem with ⟨S, hScard, hpackS, hsubS⟩
  have hcover : Metric.closedBall c R_in ⊆ ⋃ x ∈ S, Metric.ball x (2 * r) := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    by_contra hnot
    simp only [mem_iUnion, Metric.mem_ball, exists_prop, not_exists, not_and, not_lt] at hnot
    have hy_not_mem : y ∉ S := by
      intro hyS
      have h0 := hnot y hyS
      rw [dist_self] at h0
      linarith
    let S' : Finset E := insert y S
    have hS'card : S'.card = N + 1 := by
      rw [Finset.card_insert_of_notMem hy_not_mem, hScard]
    have hpackS' : IsSpherePacking r (S' : Set E) := by
      refine ⟨hr, ?_⟩
      rw [Finset.coe_insert]
      refine hpackS.2.insert fun x hx _ ↦ ⟨?_, ?_⟩
      · exact hnot x (Finset.mem_coe.mp hx)
      · rw [dist_comm]
        exact hnot x (Finset.mem_coe.mp hx)
    have hsubS' : ∀ z ∈ S', dist z c ≤ R_in := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact hy
      · exact hsubS z hzS
    have hle : N + 1 ≤ N := le_csSup hbdd ⟨S', hS'card, hpackS', hsubS'⟩
    omega
  have hvol_le : volume (Metric.closedBall c R_in) ≤ ∑ x ∈ S, volume (Metric.ball x (2 * r)) := by
    calc
      volume (Metric.closedBall c R_in) ≤ volume (⋃ x ∈ S, Metric.ball x (2 * r)) :=
        measure_mono hcover
      _ ≤ ∑ x ∈ S, volume (Metric.ball x (2 * r)) := measure_biUnion_finset_le S _
  rw [volume.addHaar_closedBall_eq_addHaar_ball, volume.addHaar_ball_of_pos c hR_pos] at hvol_le
  have hball_x : ∀ x : E, volume (Metric.ball x (2 * r)) =
      ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ E) * volume (Metric.ball (0 : E) 1) :=
    fun x ↦ volume.addHaar_ball_of_pos x (by positivity)
  simp_rw [hball_x] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
  have hunit_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hunit_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hmul_le :
      ENNReal.ofReal (R_in ^ Module.finrank ℝ E) ≤
        (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left hunit_pos.ne' hunit_top).mp hvol_le
  have htop_rhs :
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ E) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono htop_rhs hmul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  refine ⟨S, hScard ▸ hN_ge_one, hpackS, hsubS, ?_⟩
  rw [div_pow, div_le_iff₀ (pow_pos (by positivity : (0 : ℝ) < 2 * r) _)]
  exact hreal

/-- Indexed `Fin N → EuclideanSpace ℝ (Fin n)` volumetric lower bound inside any closed ball
`Metric.closedBall c R_in`. -/
theorem exists_spherePacking_fin_closedBall_lower_bound {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {R_in r : ℝ} (hR : 0 ≤ R_in) (hr : 0 < r) :
    ∃ (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin n)),
      1 ≤ N ∧
      (∀ i, dist (u i) c ≤ R_in) ∧
      (∀ i j, i ≠ j → 2 * r ≤ dist (u i) (u j)) ∧
      (R_in / (2 * r)) ^ n ≤ (N : ℝ) := by
  rcases exists_spherePacking_closedBall_lower_bound hR hr (c := c) with
    ⟨S, hScard, hpackS, hsubS, hlow⟩
  rw [finrank_euclideanSpace_fin] at hlow
  let u : Fin S.card → EuclideanSpace ℝ (Fin n) := fun i ↦ (S.equivFin.symm i).1
  refine ⟨S.card, u, hScard, ?_, ?_, hlow⟩
  · intro i
    exact hsubS _ (S.equivFin.symm i).2
  · intro i j hij
    have hne : (S.equivFin.symm i).1 ≠ (S.equivFin.symm j).1 := fun heq ↦
      hij ((S.equivFin.symm).injective (Subtype.ext heq))
    exact hpackS.dist_le (Finset.mem_coe.mpr (S.equivFin.symm i).2)
      (Finset.mem_coe.mpr (S.equivFin.symm j).2) hne

end VolumetricLowerBounds

/-! ### Non-degenerate witnesses -/

section Witnesses

/-- Non-degenerate witness on `ℝ` showing sharpness of `IsSpherePacking.card_mul_rpow_le`:
`{0, 2, 4}` is a `3`-point radius-`1` packing in `Metric.closedBall (2 : ℝ) 2` achieving equality
`(3 : ℝ) * 1 ^ Module.finrank ℝ ℝ = (2 + 1) ^ Module.finrank ℝ ℝ`. -/
theorem exists_spherePacking_closedBall_real_sharp :
    ∃ (S : Finset ℝ) (c R r : ℝ),
      0 < r ∧ 0 ≤ R ∧ S.card = 3 ∧
      IsSpherePacking r (S : Set ℝ) ∧
      (∀ x ∈ S, dist x c ≤ R) ∧
      (S.card : ℝ) * r ^ Module.finrank ℝ ℝ = (R + r) ^ Module.finrank ℝ ℝ := by
  have hcard : ({0, 2, 4} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  refine ⟨{0, 2, 4}, 2, 2, 1, by norm_num, by norm_num, hcard, ⟨by norm_num, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | norm_num [Real.dist_eq]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num [Real.dist_eq]
  · rw [hcard]; norm_num [Module.finrank_self]

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`: the `4` axial points `(±2, 0)` and
`(0, ±2)` form a radius-`1` sphere packing in `Metric.closedBall 0 2` satisfying the volumetric
upper bound `4 ≤ (2 * 2 / 1) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_spherePacking_closedBall_fin_two :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))),
      S.card = 4 ∧
      IsSpherePacking 1 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x ∈ S, dist x 0 ≤ 2) ∧
      (S.card : ℝ) ≤ (2 * 2 / 1) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let p3 : EuclideanSpace ℝ (Fin 2) := !₂[0, -2]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {p0, p1, p2, p3}
  have hdist_sq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y ↦ by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hp01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [p0, p1] at this
  have hp02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [p0, p2] at this
  have hp03 : p0 ≠ p3 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [p0, p3] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [p1, p2] at this
  have hp13 : p1 ≠ p3 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [p1, p3] at this
  have hp23 : p2 ≠ p3 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num [p2, p3] at this
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hp01, hp02, hp03, hp12, hp13, hp23]
  have hpack : IsSpherePacking 1 (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨by norm_num, ?_⟩
    intro x hx y hy hxy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    have hsq : (2 * (1 : ℝ)) ^ 2 ≤ dist x y ^ 2 := by
      rw [hdist_sq]
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [p0, p1, p2, p3]
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hsub : ∀ x ∈ S, dist x 0 ≤ 2 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    have hsq : dist x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [hdist_sq]
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num [p0, p1, p2, p3]
    nlinarith [dist_nonneg (x := x) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  exact ⟨S, hcard, hpack, hsub, hpack.card_le_two_mul_div (by norm_num) hsub⟩

end Witnesses

end EuclideanGeometry
