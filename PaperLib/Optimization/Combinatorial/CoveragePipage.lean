module

public import PaperLib.Optimization.Combinatorial.MaxCoverage

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact

/-!
# Ageev–Sviridenko Pipage Rounding and Multilinear Maximum Coverage

Deterministic LP-relaxation and pipage-rounding theory for weighted Maximum `k`-Set Coverage on
bounded-frequency set systems (`elemFreq S u ≤ f`), following Ageev and Sviridenko (2004).

## Main definitions

* `PaperLib.Optimization.CoveragePipage.IsFracMaxCoverage`: fractional LP feasibility for Maximum
  `k`-Set Coverage.
* `PaperLib.Optimization.CoveragePipage.multilinearCoverage`: multilinear coverage extension `F(y)`.
* `PaperLib.Optimization.CoveragePipage.pipagePerturb`: sum-preserving pairwise see-saw
  perturbation `y + t(e_r - e_s)`.
* `PaperLib.Optimization.CoveragePipage.fracIndices`: set of strictly fractional coordinates
  `{i | 0 < y i < 1}`.
* `PaperLib.Optimization.CoveragePipage.pipageStep`,
  `PaperLib.Optimization.CoveragePipage.pipageSeq`,
  `PaperLib.Optimization.CoveragePipage.pipageRound`: deterministic pipage-rounding iteration and
  output set.
* `PaperLib.Optimization.CoveragePipage.bestMaxCoverage`: hybrid selector combining LP-optimal
  pipage rounding and greedy selection.

## Main results

* `PaperLib.Optimization.CoveragePipage.prod_one_sub_le_one_sub_sum_div_pow`: Bernoulli-induction
  padded AM-GM bound.
* `PaperLib.Optimization.CoveragePipage.coverageRatioNat_mul_sum_le_multilinearCoverage`:
  LP-to-multilinear bound.
* `PaperLib.Optimization.CoveragePipage.exists_quad_multilinearCoverage_pipagePerturb`,
  `PaperLib.Optimization.CoveragePipage.convexOn_multilinearCoverage_pipagePerturb`,
  `PaperLib.Optimization.CoveragePipage.multilinearCoverage_le_max_pipagePerturb`: algebraic
  see-saw convexity.
* `PaperLib.Optimization.CoveragePipage.card_pipageRound`,
  `PaperLib.Optimization.CoveragePipage.multilinearCoverage_le_weightedCoverage_pipageRound`,
  `PaperLib.Optimization.CoveragePipage.coverageRatioNat_mul_sum_le_weightedCoverage_pipageRound`:
  exact budget preservation and deterministic pipage-rounding guarantee.
* `PaperLib.Optimization.CoveragePipage.max_coverageRatioNat_mul_maxCoverageOpt_le_bestMaxCoverage`
  and `PaperLib.Optimization.CoveragePipage.coverageRatioNat_lt_three_quarters_of_three_le`:
  hybrid `max (ϱ_ℕ(f), ϱ_ℕ(k))` guarantee and frequency-2 separation over greedy.

## References

* A. A. Ageev and M. I. Sviridenko, *Pipage rounding: a new method of constructing algorithms with
  proven performance guarantee*, Journal of Combinatorial Optimization 8(3):307–328, 2004,
  doi:10.1023/B:JOCO.0000038913.96607.c2.

## Tags

pipage rounding, multilinear extension, maximum coverage, linear programming relaxation
-/

public section

namespace PaperLib.Optimization.CoveragePipage

/-! ### Fractional Maximum Coverage LP relaxation and multilinear coverage -/

section MultilinearCoverage
variable {U : Type*} [DecidableEq U] {m : ℕ}

/-- Fractional LP feasibility for Maximum `k`-Set Coverage on `S : Fin m → Finset U`:
`x u ∈ [0, 1]` with `x u ≤ ∑ i with u ∈ S i, y i`, and `y i ∈ [0, 1]` with `∑ i, y i = k`. -/
@[expose] def IsFracMaxCoverage (S : Fin m → Finset U) (k : ℕ) (x : U → ℝ) (y : Fin m → ℝ) :
    Prop :=
  (∀ u, 0 ≤ x u ∧ x u ≤ 1 ∧ x u ≤ ∑ i with u ∈ S i, y i) ∧
    (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = (k : ℝ)

/-- Equivalence unfolding `IsFracMaxCoverage S k x y`. -/
theorem isFracMaxCoverage_iff {S : Fin m → Finset U} {k : ℕ} {x : U → ℝ} {y : Fin m → ℝ} :
    IsFracMaxCoverage S k x y ↔
      (∀ u, 0 ≤ x u ∧ x u ≤ 1 ∧ x u ≤ ∑ i with u ∈ S i, y i) ∧
        (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = (k : ℝ) := Iff.rfl

/-- Any fractional Maximum `k`-Coverage solution on `m` sets forces `k ≤ m`. -/
theorem IsFracMaxCoverage.le_card {S : Fin m → Finset U} {k : ℕ} {x : U → ℝ} {y : Fin m → ℝ}
    (h : IsFracMaxCoverage S k x y) : k ≤ m := by
  have hle : (k : ℝ) ≤ (m : ℝ) := by
    rw [← h.2.2]; exact (Finset.sum_le_sum fun i _ ↦ (h.2.1 i).2).trans_eq (by simp)
  exact_mod_cast hle

/-- Indicator vectors of any exact `k`-element subset `I` satisfy `IsFracMaxCoverage S k`. -/
theorem isFracMaxCoverage_indicator (S : Fin m → Finset U) {I : Finset (Fin m)} {k : ℕ}
    (hI : I.card = k) :
    IsFracMaxCoverage S k (fun u ↦ if u ∈ coveredSet S I then (1 : ℝ) else 0)
      (fun i ↦ if i ∈ I then (1 : ℝ) else 0) := by
  refine ⟨fun u ↦ ⟨by dsimp only; positivity, by dsimp only; split_ifs <;> norm_num, ?_⟩,
    fun i ↦ by dsimp only; split_ifs <;> simp, by simp [← hI]⟩
  dsimp only
  by_cases hu : u ∈ coveredSet S I
  · simp only [hu, ↓reduceIte]
    rcases mem_coveredSet_iff.mp hu with ⟨i₀, hi₀I, huS⟩
    have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ u ∈ S i) := by simp [huS]
    have h1 : (1 : ℝ) ≤ (fun i ↦ if i ∈ I then (1 : ℝ) else 0) i₀ := by simp [hi₀I]
    exact h1.trans (Finset.single_le_sum
      (f := fun i ↦ if i ∈ I then (1 : ℝ) else 0) (fun i _ ↦ by positivity) hmem)
  · simp only [hu, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

section FintypeUniverse
variable [Fintype U]

/-- The multilinear coverage extension `F(y) = ∑ u, w u * (1 - ∏ i with u ∈ S i, (1 - y i))`. -/
@[expose] noncomputable def multilinearCoverage (w : U → ℝ) (S : Fin m → Finset U)
    (y : Fin m → ℝ) : ℝ :=
  ∑ u, w u * (1 - ∏ i with u ∈ S i, (1 - y i))

/-- At `y = 0`, `multilinearCoverage` vanishes. -/
@[simp, grind =] theorem multilinearCoverage_zero (w : U → ℝ) (S : Fin m → Finset U) :
    multilinearCoverage w S 0 = 0 := by simp [multilinearCoverage]

/-- On `[0, 1]^m` with `w ≥ 0`, `multilinearCoverage w S y ≥ 0`. -/
theorem multilinearCoverage_nonneg {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) : 0 ≤ multilinearCoverage w S y := by
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u) (sub_nonneg.mpr ?_)
  exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hy i).2)
    (fun i _ ↦ sub_le_self 1 (hy i).1)

/-- On any `{0, 1}`-valued vector `y`, `multilinearCoverage w S y` equals `weightedCoverage w S` at
the support `{i | y i = 1}`. -/
theorem multilinearCoverage_eq_weightedCoverage_of_binary (w : U → ℝ) (S : Fin m → Finset U)
    {y : Fin m → ℝ} (hy : ∀ i, y i = 0 ∨ y i = 1) :
    multilinearCoverage w S y = weightedCoverage w S (Finset.univ.filter fun i ↦ y i = 1) := by
  rw [multilinearCoverage, weightedCoverage_eq_sum_ite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let I := Finset.univ.filter fun i ↦ y i = 1
  by_cases hu : u ∈ coveredSet S I
  · rcases mem_coveredSet_iff.mp hu with ⟨i₀, hi₀I, huS⟩
    have hy1 : y i₀ = 1 := (Finset.mem_filter.mp hi₀I).2
    have hprod : (∏ i with u ∈ S i, (1 - y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, huS⟩) (by simp [hy1])
    simp [I, hu, hprod]
  · have hprod : (∏ i with u ∈ S i, (1 - y i)) = 1 := Finset.prod_eq_one fun i hi ↦ by
      have hiI : i ∉ I := fun hm ↦ hu (mem_coveredSet_iff.mpr ⟨i, hm, (Finset.mem_filter.mp hi).2⟩)
      rcases hy i with hy0 | hy1
      · simp [hy0]
      · exact absurd hy1 (by simpa [I] using hiI)
    simp [I, hu, hprod]

/-- On the `{0, 1}` indicator of `I`, `multilinearCoverage` equals `weightedCoverage w S I`. -/
theorem multilinearCoverage_indicator (w : U → ℝ) (S : Fin m → Finset U) (I : Finset (Fin m)) :
    multilinearCoverage w S (fun i ↦ if i ∈ I then (1 : ℝ) else 0) = weightedCoverage w S I := by
  have hbin : ∀ i : Fin m, (if i ∈ I then (1 : ℝ) else 0) = 0 ∨
      (if i ∈ I then (1 : ℝ) else 0) = 1 := fun i ↦ by by_cases h : i ∈ I <;> simp [h]
  rw [multilinearCoverage_eq_weightedCoverage_of_binary w S hbin]; congr 1; ext i; simp

/-! ### Elementary Bernoulli-induction AM-GM and Ageev–Sviridenko LP-to-multilinear bound -/

private lemma pow_mul_le_pow_succ_div {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (q : ℕ) :
    a ^ q * c ≤ ((q * a + c) / (q + 1)) ^ (q + 1) := by
  cases q with
  | zero => simp
  | succ n =>
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_pow (Nat.succ_ne_zero n), zero_mul]; positivity
    · set q : ℕ := n + 1
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      let b : ℝ := ((q : ℝ) * a + c) / ((q : ℝ) + 1)
      have hb_pos : 0 < b := div_pos (by nlinarith) hq1_pos
      let t : ℝ := (c - a) / (((q : ℝ) + 1) * a)
      have h1t : 1 + t = b / a := by dsimp [b, t]; field_simp [ha_pos.ne', hq1_pos.ne']; ring
      have ht_gt : -1 < t := by linarith [div_pos hb_pos ha_pos]
      have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) (q + 1)
      have hlin : 1 + ((q + 1 : ℕ) : ℝ) * t = c / a := by
        push_cast; dsimp [t]; field_simp [ha_pos.ne', hq1_pos.ne']; ring
      rw [hlin, h1t, div_pow] at hbern
      have hmul := (le_div_iff₀ (pow_pos ha_pos (q + 1))).mp hbern
      have hlhs : c / a * a ^ (q + 1) = a ^ q * c := by rw [pow_succ]; field_simp [ha_pos.ne']
      rwa [hlhs] at hmul

private lemma finset_prod_le_pow_mean {ι : Type*} (A : Finset ι) {z : ι → ℝ}
    (hz : ∀ i ∈ A, 0 ≤ z i) (hA : A.Nonempty) :
    ∏ i ∈ A, z i ≤ ((∑ i ∈ A, z i) / A.card) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hA
  | @insert j B hjB ih =>
    by_cases hB : B.Nonempty
    · have hj0 : 0 ≤ z j := hz j (Finset.mem_insert_self j B)
      have hB0 : ∀ i ∈ B, 0 ≤ z i := fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
      have hmean0 : 0 ≤ (∑ i ∈ B, z i) / B.card :=
        div_nonneg (Finset.sum_nonneg hB0) (Nat.cast_nonneg B.card)
      have hB_pos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
      have hstep := pow_mul_le_pow_succ_div hmean0 hj0 B.card
      have hsum_eq : (B.card : ℝ) * ((∑ i ∈ B, z i) / B.card) + z j = ∑ i ∈ insert j B, z i := by
        rw [Finset.sum_insert hjB]; field_simp [hB_pos]; ring
      rw [Finset.prod_insert hjB, Finset.card_insert_of_notMem hjB, Nat.cast_add, Nat.cast_one]
      calc
        z j * ∏ i ∈ B, z i ≤ z j * ((∑ i ∈ B, z i) / B.card) ^ B.card :=
          mul_le_mul_of_nonneg_left (ih hB0 hB) hj0
        _ = ((∑ i ∈ B, z i) / B.card) ^ B.card * z j := mul_comm _ _
        _ ≤ (((B.card : ℝ) * ((∑ i ∈ B, z i) / B.card) + z j) / ((B.card : ℝ) + 1)) ^
              (B.card + 1) := hstep
        _ = ((∑ i ∈ insert j B, z i) / ((B.card : ℝ) + 1)) ^ (B.card + 1) := by rw [hsum_eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp

private lemma one_sub_div_pow_mono_nat {s : ℝ} {q f : ℕ} (hq : 1 ≤ q) (hsq : s ≤ q)
    (hqf : q ≤ f) : (1 - s / q) ^ q ≤ (1 - s / f) ^ f := by
  induction hqf with
  | refl => exact le_rfl
  | @step n hqn ih =>
    have hn1 : 1 ≤ n := hq.trans hqn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsn : s ≤ n := hsq.trans (by exact_mod_cast hqn)
    have ha0 : 0 ≤ 1 - s / n := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hsn)
    have hstep := pow_mul_le_pow_succ_div ha0 zero_le_one n
    have hrew : ((n : ℝ) * (1 - s / n) + 1) / ((n : ℝ) + 1) = 1 - s / ((n : ℝ) + 1) := by
      field_simp [hn_ne, hn1_ne]; ring
    rw [mul_one, hrew] at hstep; rw [Nat.cast_succ]; exact ih.trans hstep

/-- For any finite index set `A` with `A.card ≤ f` and `y i ∈ [0, 1]`,
`∏ i ∈ A, (1 - y i) ≤ (1 - (∑ i ∈ A, y i) / f) ^ f`. -/
theorem prod_one_sub_le_one_sub_sum_div_pow {ι : Type*} (A : Finset ι)
    {y : ι → ℝ} {f : ℕ} (hAf : A.card ≤ f) (hy : ∀ i ∈ A, 0 ≤ y i ∧ y i ≤ 1) :
    ∏ i ∈ A, (1 - y i) ≤ (1 - (∑ i ∈ A, y i) / f) ^ f := by
  by_cases hA : A.Nonempty
  · have hq1 : 1 ≤ A.card := hA.card_pos
    have hq_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ham := finset_prod_le_pow_mean A (fun i hi ↦ sub_nonneg.mpr (hy i hi).2) hA
    have hmean : (∑ i ∈ A, (1 - y i)) / A.card = 1 - (∑ i ∈ A, y i) / A.card := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp [hq_ne]
    rw [hmean] at ham
    have hsum_le : ∑ i ∈ A, y i ≤ A.card :=
      (Finset.sum_le_sum fun i hi ↦ (hy i hi).2).trans_eq (by simp)
    exact ham.trans (one_sub_div_pow_mono_nat hq1 hsum_le hAf)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp

/-- **Ageev–Sviridenko LP-to-Multilinear Bound**: if `IsFracMaxCoverage S k x y`, `∀ u, 0 ≤ w u`,
`1 ≤ f`, and `∀ u, elemFreq S u ≤ f`, then
`coverageRatioNat f * (∑ u, w u * x u) ≤ multilinearCoverage w S y`. -/
theorem coverageRatioNat_mul_sum_le_multilinearCoverage {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    {S : Fin m → Finset U} {k f : ℕ} {x : U → ℝ} {y : Fin m → ℝ}
    (hfrac : IsFracMaxCoverage S k x y) (hf : 1 ≤ f) (hfreq : ∀ u, elemFreq S u ≤ f) :
    coverageRatioNat f * (∑ u, w u * x u) ≤ multilinearCoverage w S y := by
  rw [Finset.mul_sum, multilinearCoverage]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rcases hfrac.1 u with ⟨hxu0, hxu1, hxu_sum⟩
  let A := Finset.univ.filter fun i : Fin m ↦ u ∈ S i
  have hAf : A.card ≤ f := hfreq u
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have hprod := prod_one_sub_le_one_sub_sum_div_pow A hAf fun i _ ↦ hfrac.2.1 i
  have hsum_le_f : ∑ i ∈ A, y i ≤ f := by
    calc
      ∑ i ∈ A, y i ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hfrac.2.1 i).2
      _ = A.card := by simp
      _ ≤ f := by exact_mod_cast hAf
  have hpow_le : (1 - (∑ i ∈ A, y i) / f) ^ f ≤ (1 - x u / f) ^ f :=
    pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hf_pos).mpr hsum_le_f))
      (sub_le_sub_left (div_le_div_of_nonneg_right hxu_sum hf_pos.le) 1) f
  have hpoint : coverageRatioNat f * x u ≤ 1 - ∏ i ∈ A, (1 - y i) :=
    (coverageRatioNat_mul_le_one_sub_pow hf ⟨hxu0, hxu1⟩).trans
      (sub_le_sub_left (hprod.trans hpow_le) 1)
  calc
    coverageRatioNat f * (w u * x u) = w u * (coverageRatioNat f * x u) := by ring
    _ ≤ w u * (1 - ∏ i ∈ A, (1 - y i)) := mul_le_mul_of_nonneg_left hpoint (hw u)

/-! ### Algebraic pairwise see-saw convexity without calculus -/

/-- Balanced pairwise perturbation moving coordinate `r` by `+t` and coordinate `s` by `-t`. -/
@[expose] def pipagePerturb (y : Fin m → ℝ) (r s : Fin m) (t : ℝ) : Fin m → ℝ :=
  fun i ↦ if i = r then y r + t else if i = s then y s - t else y i

/-- Perturbing by `t = 0` leaves `y` unchanged. -/
@[simp, grind =] theorem pipagePerturb_zero (y : Fin m → ℝ) (r s : Fin m) :
    pipagePerturb y r s 0 = y := by ext i; dsimp [pipagePerturb]; split_ifs with h1 h2 <;> simp [*]

/-- Coordinate `r` of `pipagePerturb y r s t` equals `y r + t`. -/
@[simp, grind =] theorem pipagePerturb_apply_left (y : Fin m → ℝ) (r s : Fin m) (t : ℝ) :
    pipagePerturb y r s t r = y r + t := by simp [pipagePerturb]

/-- Coordinate `s` of `pipagePerturb y r s t` equals `y s - t` when `r ≠ s`. -/
@[simp, grind =] theorem pipagePerturb_apply_right (y : Fin m → ℝ) {r s : Fin m} (hrs : r ≠ s)
    (t : ℝ) : pipagePerturb y r s t s = y s - t := by simp [pipagePerturb, hrs.symm]

/-- Any coordinate `i` distinct from `r` and `s` is unchanged by `pipagePerturb`. -/
theorem pipagePerturb_apply_of_ne (y : Fin m → ℝ) {r s i : Fin m} (hir : i ≠ r) (his : i ≠ s)
    (t : ℝ) : pipagePerturb y r s t i = y i := by simp [pipagePerturb, hir, his]

/-- `pipagePerturb` preserves the coordinate sum `∑ i, y i` whenever `r ≠ s`. -/
@[simp, grind =] theorem sum_pipagePerturb (y : Fin m → ℝ) {r s : Fin m} (hrs : r ≠ s) (t : ℝ) :
    ∑ i, pipagePerturb y r s t i = ∑ i, y i := by
  have h1 := (Finset.add_sum_erase Finset.univ (pipagePerturb y r s t) (Finset.mem_univ r)).symm
  have h2 := (Finset.add_sum_erase (Finset.univ.erase r) (pipagePerturb y r s t)
    (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)).symm
  have h3 := (Finset.add_sum_erase Finset.univ y (Finset.mem_univ r)).symm
  have h4 := (Finset.add_sum_erase (Finset.univ.erase r) y
    (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)).symm
  have hrest : ∑ i ∈ (Finset.univ.erase r).erase s, pipagePerturb y r s t i =
      ∑ i ∈ (Finset.univ.erase r).erase s, y i :=
    Finset.sum_congr rfl fun i hi ↦ pipagePerturb_apply_of_ne y
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1 t
  rw [h1, h2, h3, h4, hrest, pipagePerturb_apply_left, pipagePerturb_apply_right y hrs]; ring

/-- **Algebraic Quadratic Decomposition**: for `r ≠ s`, `w ≥ 0`, and `y i ≤ 1`, the 1D slice
`t ↦ multilinearCoverage w S (pipagePerturb y r s t)` is quadratic with leading term `c₂ ≥ 0`. -/
theorem exists_quad_multilinearCoverage_pipagePerturb {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (S : Fin m → Finset U) {y : Fin m → ℝ} (hy1 : ∀ i, y i ≤ 1) {r s : Fin m} (hrs : r ≠ s) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ t : ℝ,
      multilinearCoverage w S (pipagePerturb y r s t) =
        multilinearCoverage w S y + c₁ * t + c₂ * t ^ 2 := by
  have hsplit : ∀ (A : Finset (Fin m)) (z : Fin m → ℝ),
      ∏ i ∈ A, (1 - z i) =
        (if r ∈ A then 1 - z r else 1) * (if s ∈ A then 1 - z s else 1) *
          ∏ i ∈ (A.erase r).erase s, (1 - z i) := fun A z ↦ by
    by_cases hr : r ∈ A <;> by_cases hs : s ∈ A
    · have hsr : s ∈ A.erase r := Finset.mem_erase.mpr ⟨hrs.symm, hs⟩
      simp only [hr, hs, ↓reduceIte]
      rw [← Finset.mul_prod_erase A _ hr, ← Finset.mul_prod_erase (A.erase r) _ hsr, mul_assoc]
    · have hB : (A.erase r).erase s = A.erase r :=
        Finset.erase_eq_of_notMem fun hmem ↦ hs (Finset.erase_subset r A hmem)
      simp only [hr, hs, ↓reduceIte, mul_one, hB]; exact (Finset.mul_prod_erase A _ hr).symm
    · have hB : (A.erase r).erase s = A.erase s := by rw [Finset.erase_eq_of_notMem hr]
      simp only [hr, hs, ↓reduceIte, one_mul, hB]; exact (Finset.mul_prod_erase A _ hs).symm
    · have hB : (A.erase r).erase s = A := by
        rw [Finset.erase_eq_of_notMem (by simp [hr, hs]), Finset.erase_eq_of_notMem hr]
      rw [hB]; simp [hr, hs]
  have hterm : ∀ u : U, ∃ b₁ b₂ : ℝ, 0 ≤ b₂ ∧ ∀ t : ℝ,
      1 - ∏ i with u ∈ S i, (1 - pipagePerturb y r s t i) =
        (1 - ∏ i with u ∈ S i, (1 - y i)) + b₁ * t + b₂ * t ^ 2 := fun u ↦ by
    let A := Finset.univ.filter fun i : Fin m ↦ u ∈ S i
    let P := ∏ i ∈ (A.erase r).erase s, (1 - y i)
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hy1 i)
    have hB_eq : ∀ t : ℝ, ∏ i ∈ (A.erase r).erase s, (1 - pipagePerturb y r s t i) = P := fun t ↦
      Finset.prod_congr rfl fun i hi ↦ by
        rw [pipagePerturb_apply_of_ne y
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]
    let α₀ : ℝ := if r ∈ A then 1 - y r else 1
    let α₁ : ℝ := if r ∈ A then 1 else 0
    let β₀ : ℝ := if s ∈ A then 1 - y s else 1
    let β₁ : ℝ := if s ∈ A then 1 else 0
    have hα : ∀ t, (if r ∈ A then 1 - pipagePerturb y r s t r else 1) = α₀ - α₁ * t := fun t ↦ by
      dsimp [α₀, α₁]; split_ifs <;> simp [pipagePerturb_apply_left]; ring
    have hβ : ∀ t, (if s ∈ A then 1 - pipagePerturb y r s t s else 1) = β₀ + β₁ * t := fun t ↦ by
      dsimp [β₀, β₁]; split_ifs <;> simp [pipagePerturb_apply_right y hrs]; ring
    have hc₂0 : 0 ≤ α₁ * β₁ * P := by
      have : 0 ≤ α₁ := by dsimp [α₁]; split_ifs <;> norm_num
      have : 0 ≤ β₁ := by dsimp [β₁]; split_ifs <;> norm_num
      positivity
    refine ⟨(α₁ * β₀ - α₀ * β₁) * P, α₁ * β₁ * P, hc₂0, fun t ↦ ?_⟩
    change 1 - ∏ i ∈ A, (1 - pipagePerturb y r s t i) =
      (1 - ∏ i ∈ A, (1 - y i)) + ((α₁ * β₀ - α₀ * β₁) * P) * t + (α₁ * β₁ * P) * t ^ 2
    rw [hsplit A (pipagePerturb y r s t), hsplit A y, hB_eq t, hα t, hβ t]
    change 1 - (α₀ - α₁ * t) * (β₀ + β₁ * t) * P =
      (1 - α₀ * β₀ * P) + ((α₁ * β₀ - α₀ * β₁) * P) * t + (α₁ * β₁ * P) * t ^ 2
    ring
  choose b₁ b₂ hb₂_nonneg hb_eq using hterm
  refine ⟨∑ u, w u * b₁ u, ∑ u, w u * b₂ u,
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u) (hb₂_nonneg u), fun t ↦ ?_⟩
  rw [multilinearCoverage, multilinearCoverage, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hb_eq u t]; ring

/-- For `r ≠ s`, `w ≥ 0`, and `y i ≤ 1`, `t ↦ multilinearCoverage w S (pipagePerturb y r s t)` is
convex on `ℝ`. -/
theorem convexOn_multilinearCoverage_pipagePerturb {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (S : Fin m → Finset U) {y : Fin m → ℝ} (hy1 : ∀ i, y i ≤ 1) {r s : Fin m} (hrs : r ≠ s) :
    ConvexOn ℝ Set.univ (fun t ↦ multilinearCoverage w S (pipagePerturb y r s t)) := by
  obtain ⟨c₁, c₂, hc₂, hquad⟩ := exists_quad_multilinearCoverage_pipagePerturb hw S hy1 hrs
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, hquad]
  have hsq : (a * t₁ + b * t₂) ^ 2 ≤ a * t₁ ^ 2 + b * t₂ ^ 2 := by
    have hdiff : (a * t₁ ^ 2 + b * t₂ ^ 2) - (a * t₁ + b * t₂) ^ 2 =
        a * b * (t₁ - t₂) ^ 2 + (1 - (a + b)) * (a * t₁ ^ 2 + b * t₂ ^ 2) := by ring
    have h0 : 0 ≤ a * b * (t₁ - t₂) ^ 2 := by positivity
    rw [hab] at hdiff; linarith
  have hmul := mul_le_mul_of_nonneg_left hsq hc₂
  have h1 : a * multilinearCoverage w S y + b * multilinearCoverage w S y =
      multilinearCoverage w S y := by
    calc
      a * multilinearCoverage w S y + b * multilinearCoverage w S y =
          (a + b) * multilinearCoverage w S y := by ring
      _ = multilinearCoverage w S y := by rw [hab, one_mul]
  linarith

/-- **One-Step See-Saw Inequality**: for `r ≠ s`, `w ≥ 0`, `y ∈ [0, 1]^m`, and boundary step sizes
`δ₁ = min (1 - y r) (y s)` and `δ₂ = min (y r) (1 - y s)`, `multilinearCoverage w S y` is at most
`max (F y⁺) (F y⁻)`. -/
theorem multilinearCoverage_le_max_pipagePerturb {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (S : Fin m → Finset U) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) {r s : Fin m}
    (hrs : r ≠ s) :
    multilinearCoverage w S y ≤
      max (multilinearCoverage w S (pipagePerturb y r s (min (1 - y r) (y s))))
        (multilinearCoverage w S (pipagePerturb y r s (-min (y r) (1 - y s)))) := by
  obtain ⟨c₁, c₂, hc₂, hquad⟩ :=
    exists_quad_multilinearCoverage_pipagePerturb hw S (fun i ↦ (hy i).2) hrs
  let δ₁ := min (1 - y r) (y s)
  let δ₂ := min (y r) (1 - y s)
  have hδ₁ : 0 ≤ δ₁ := le_min (sub_nonneg.mpr (hy r).2) (hy s).1
  have hδ₂ : 0 ≤ δ₂ := le_min (hy r).1 (sub_nonneg.mpr (hy s).2)
  by_cases hc₁ : 0 ≤ c₁
  · exact (by rw [hquad δ₁]; nlinarith [sq_nonneg δ₁] :
      multilinearCoverage w S y ≤ _).trans (le_max_left _ _)
  · exact (by rw [hquad (-δ₂)]; nlinarith [sq_nonneg δ₂] :
      multilinearCoverage w S y ≤ _).trans (le_max_right _ _)

/-! ### Fractional index reduction and finite-step deterministic pipage rounding -/

/-- The subset of strictly fractional coordinates `{i : Fin m | 0 < y i ∧ y i < 1}`. -/
noncomputable def fracIndices (y : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ 0 < y i ∧ y i < 1

/-- Membership characterization of `fracIndices`. -/
theorem mem_fracIndices_iff {y : Fin m → ℝ} {i : Fin m} :
    i ∈ fracIndices y ↔ 0 < y i ∧ y i < 1 := Finset.mem_filter_univ i

/-- At most `m` coordinates of `y : Fin m → ℝ` are strictly fractional. -/
theorem card_fracIndices_le (y : Fin m → ℝ) : (fracIndices y).card ≤ m := by
  simpa using Finset.card_le_univ (fracIndices y)

/-- On `[0, 1]^m`, `fracIndices y = ∅` iff `y` is `{0, 1}`-valued. -/
theorem card_fracIndices_eq_zero_iff {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    (fracIndices y).card = 0 ↔ ∀ i, y i = 0 ∨ y i = 1 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi := h i; rw [mem_fracIndices_iff] at hi
    rcases (hy i).1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · rcases (hy i).2.eq_or_lt with h1 | h1
      · exact Or.inr h1
      · exact absurd ⟨h0, h1⟩ hi
  · rcases mem_fracIndices_iff.mp hi with ⟨h0, h1⟩
    rcases h i with hy0 | hy1 <;> linarith

private lemma sum_eq_card_filter_one (A : Finset (Fin m)) {y : Fin m → ℝ}
    (hbin : ∀ i ∈ A, y i = 0 ∨ y i = 1) :
    ∑ i ∈ A, y i = ((A.filter fun i ↦ y i = 1).card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i ↦ y i = 1)]
  have h1 : ∑ i ∈ A.filter (fun i ↦ y i = 1), y i = ((A.filter fun i ↦ y i = 1).card : ℝ) :=
    (Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2).trans (by simp)
  have h0 : ∑ i ∈ A.filter (fun i ↦ ¬ y i = 1), y i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      (hbin i (Finset.mem_filter.mp hi).1).resolve_right (Finset.mem_filter.mp hi).2
  linarith

/-- Any vector `y ∈ [0, 1]^m` with integer coordinate sum `∑ i, y i = k` cannot have a single
strictly fractional coordinate. -/
theorem card_fracIndices_ne_one_of_sum_natCast {y : Fin m → ℝ} {k : ℕ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hsum : ∑ i, y i = (k : ℝ)) :
    (fracIndices y).card ≠ 1 := by
  intro hcard1
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
  have hr_frac : 0 < y r ∧ y r < 1 :=
    mem_fracIndices_iff.mp (hr_eq ▸ Finset.mem_singleton_self r)
  have hrest_bin : ∀ i ∈ Finset.univ.erase r, y i = 0 ∨ y i = 1 := fun i hi ↦ by
    have hnot : i ∉ fracIndices y := by simp [hr_eq, (Finset.mem_erase.mp hi).1]
    rw [mem_fracIndices_iff] at hnot
    rcases (hy i).1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · rcases (hy i).2.eq_or_lt with h1 | h1
      · exact Or.inr h1
      · exact absurd ⟨h0, h1⟩ hnot
  let J := (Finset.univ.erase r).filter fun i ↦ y i = 1
  have hsplit := (Finset.add_sum_erase Finset.univ y (Finset.mem_univ r)).symm
  rw [hsum, sum_eq_card_filter_one (Finset.univ.erase r) hrest_bin] at hsplit
  let z : ℤ := (k : ℤ) - (J.card : ℤ)
  have hyr_int : y r = (z : ℝ) := by dsimp [z, J] at hsplit ⊢; push_cast; linarith
  rw [hyr_int] at hr_frac
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hr_frac.1
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hr_frac.2
  omega

private lemma pipagePerturb_mem_unit {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    {r s : Fin m} (hrs : r ≠ s) {t : ℝ} (hr : 0 ≤ y r + t ∧ y r + t ≤ 1)
    (hs : 0 ≤ y s - t ∧ y s - t ≤ 1) (i : Fin m) :
    0 ≤ pipagePerturb y r s t i ∧ pipagePerturb y r s t i ≤ 1 := by
  by_cases hir : i = r
  · subst hir; simpa [pipagePerturb_apply_left] using hr
  · by_cases his : i = s
    · subst his; simpa [pipagePerturb_apply_right y hrs] using hs
    · rw [pipagePerturb_apply_of_ne y hir his]; exact hy i

private lemma card_fracIndices_pipagePerturb_lt {y : Fin m → ℝ} {r s : Fin m} (hrs : r ≠ s)
    (hr : r ∈ fracIndices y) (hs : s ∈ fracIndices y) {t : ℝ}
    (hbnd : y r + t = 0 ∨ y r + t = 1 ∨ y s - t = 0 ∨ y s - t = 1) :
    (fracIndices (pipagePerturb y r s t)).card < (fracIndices y).card := by
  let y' := pipagePerturb y r s t
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
  · by_cases hir : i = r
    · exact hir ▸ hr
    · by_cases his : i = s
      · exact his ▸ hs
      · rwa [mem_fracIndices_iff, pipagePerturb_apply_of_ne y hir his, ← mem_fracIndices_iff] at hi
  · rcases hbnd with hr0 | hr1 | hs0 | hs1
    · rcases mem_fracIndices_iff.mp (heq ▸ hr) with ⟨hpos, _⟩
      rw [pipagePerturb_apply_left] at hpos; linarith
    · rcases mem_fracIndices_iff.mp (heq ▸ hr) with ⟨_, hlt⟩
      rw [pipagePerturb_apply_left] at hlt; linarith
    · rcases mem_fracIndices_iff.mp (heq ▸ hs) with ⟨hpos, _⟩
      rw [pipagePerturb_apply_right y hrs] at hpos; linarith
    · rcases mem_fracIndices_iff.mp (heq ▸ hs) with ⟨_, hlt⟩
      rw [pipagePerturb_apply_right y hrs] at hlt; linarith

/-- Deterministic single pipage-rounding step choosing the two smallest indices in `fracIndices y`
when `2 ≤ (fracIndices y).card` and moving to the better boundary endpoint. -/
noncomputable def pipageStep (w : U → ℝ) (S : Fin m → Finset U) (y : Fin m → ℝ) : Fin m → ℝ :=
  if h2 : 2 ≤ (fracIndices y).card then
    let hne1 : (fracIndices y).Nonempty := Finset.card_pos.mp (by omega)
    let r := (fracIndices y).min' hne1
    let hne2 : ((fracIndices y).erase r).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem _ hne1)]; omega
    let s := ((fracIndices y).erase r).min' hne2
    let yPos := pipagePerturb y r s (min (1 - y r) (y s))
    let yNeg := pipagePerturb y r s (-min (y r) (1 - y s))
    if multilinearCoverage w S yNeg ≤ multilinearCoverage w S yPos then yPos else yNeg
  else
    y

private lemma pipageStep_props {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    (∀ i, 0 ≤ pipageStep w S y i ∧ pipageStep w S y i ≤ 1) ∧
      (∑ i, pipageStep w S y i = ∑ i, y i) ∧
      (multilinearCoverage w S y ≤ multilinearCoverage w S (pipageStep w S y)) ∧
      (2 ≤ (fracIndices y).card →
        (fracIndices (pipageStep w S y)).card < (fracIndices y).card) := by
  by_cases h2 : 2 ≤ (fracIndices y).card
  · let hne1 : (fracIndices y).Nonempty := Finset.card_pos.mp (by omega)
    let r := (fracIndices y).min' hne1
    have hr : r ∈ fracIndices y := Finset.min'_mem _ hne1
    have hne2 : ((fracIndices y).erase r).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hr]; omega
    let s := ((fracIndices y).erase r).min' hne2
    have hser : s ∈ (fracIndices y).erase r := Finset.min'_mem _ hne2
    have hrs : r ≠ s := (Finset.mem_erase.mp hser).1.symm
    have hs : s ∈ fracIndices y := Finset.erase_subset r _ hser
    let δ₁ := min (1 - y r) (y s)
    let δ₂ := min (y r) (1 - y s)
    have hδ₁0 : 0 ≤ δ₁ := le_min (sub_nonneg.mpr (hy r).2) (hy s).1
    have hδ₂0 : 0 ≤ δ₂ := le_min (hy r).1 (sub_nonneg.mpr (hy s).2)
    have hbnd₁ : y r + δ₁ = 0 ∨ y r + δ₁ = 1 ∨ y s - δ₁ = 0 ∨ y s - δ₁ = 1 := by
      rcases min_cases (1 - y r) (y s) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inr (Or.inl (by dsimp [δ₁]; rw [heq]; ring))
      · exact Or.inr (Or.inr (Or.inl (by dsimp [δ₁]; rw [heq]; ring)))
    have hbnd₂ : y r + (-δ₂) = 0 ∨ y r + (-δ₂) = 1 ∨ y s - (-δ₂) = 0 ∨ y s - (-δ₂) = 1 := by
      rcases min_cases (y r) (1 - y s) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inl (by dsimp [δ₂]; rw [heq]; ring)
      · exact Or.inr (Or.inr (Or.inr (by dsimp [δ₂]; rw [heq]; ring)))
    have hsee := multilinearCoverage_le_max_pipagePerturb hw S hy hrs
    have hstep_eq : pipageStep w S y =
        if multilinearCoverage w S (pipagePerturb y r s (-δ₂)) ≤
            multilinearCoverage w S (pipagePerturb y r s δ₁) then
          pipagePerturb y r s δ₁ else pipagePerturb y r s (-δ₂) := by
      simp [pipageStep, h2, r, s, δ₁, δ₂]
    rw [hstep_eq]; split_ifs with hcmp
    · refine ⟨pipagePerturb_mem_unit hy hrs
        ⟨by linarith [(hy r).1], by linarith [min_le_left (1 - y r) (y s)]⟩
        ⟨by linarith [min_le_right (1 - y r) (y s)], by linarith [(hy s).2]⟩,
        sum_pipagePerturb y hrs _, hsee.trans_eq (max_eq_left hcmp),
        fun _ ↦ card_fracIndices_pipagePerturb_lt hrs hr hs hbnd₁⟩
    · refine ⟨pipagePerturb_mem_unit hy hrs
        ⟨by linarith [min_le_left (y r) (1 - y s)], by linarith [(hy r).2]⟩
        ⟨by linarith [(hy s).1], by linarith [min_le_right (y r) (1 - y s)]⟩,
        sum_pipagePerturb y hrs _, hsee.trans_eq (max_eq_right (le_of_not_ge hcmp)),
        fun _ ↦ card_fracIndices_pipagePerturb_lt hrs hr hs hbnd₂⟩
  · simp [pipageStep, h2, hy]

/-- Iterated deterministic pipage-rounding trajectory starting from `y`. -/
noncomputable def pipageSeq (w : U → ℝ) (S : Fin m → Finset U) (y : Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => y
  | n + 1 => pipageStep w S (pipageSeq w S y n)

/-- At step `0`, `pipageSeq` equals the initial vector `y`. -/
@[simp, grind =] theorem pipageSeq_zero (w : U → ℝ) (S : Fin m → Finset U) (y : Fin m → ℝ) :
    pipageSeq w S y 0 = y := by rfl

/-- Recursive step of `pipageSeq`. -/
theorem pipageSeq_succ (w : U → ℝ) (S : Fin m → Finset U) (y : Fin m → ℝ) (n : ℕ) :
    pipageSeq w S y (n + 1) = pipageStep w S (pipageSeq w S y n) := by rfl

private lemma pipageSeq_invariants {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {y : Fin m → ℝ} {k : ℕ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hsum : ∑ i, y i = (k : ℝ)) (n : ℕ) :
    (∀ i, 0 ≤ pipageSeq w S y n i ∧ pipageSeq w S y n i ≤ 1) ∧
      ∑ i, pipageSeq w S y n i = (k : ℝ) ∧
      multilinearCoverage w S y ≤ multilinearCoverage w S (pipageSeq w S y n) ∧
      ((fracIndices (pipageSeq w S y n)).card = 0 ∨
        (fracIndices (pipageSeq w S y n)).card + n ≤ (fracIndices y).card) := by
  induction n with
  | zero => exact ⟨hy, hsum, le_rfl, Or.inr (Nat.add_zero _ ▸ le_rfl)⟩
  | succ j ih =>
    rcases ih with ⟨hyj, hsumj, hcovj, hcardj⟩
    rcases pipageStep_props hw S hyj with ⟨hy_next, hsum_next, hcov_next, hlt_next⟩
    refine ⟨hy_next, hsum_next.trans hsumj, hcovj.trans hcov_next, ?_⟩
    by_cases h2 : 2 ≤ (fracIndices (pipageSeq w S y j)).card
    · have hlt := hlt_next h2
      rcases hcardj with h0 | hle
      · omega
      · exact Or.inr (by rw [pipageSeq_succ]; omega)
    · have hne1 := card_fracIndices_ne_one_of_sum_natCast hyj hsumj
      have h0 : (fracIndices (pipageSeq w S y j)).card = 0 := by omega
      have hfix : pipageStep w S (pipageSeq w S y j) = pipageSeq w S y j := by simp [pipageStep, h2]
      exact Or.inl (by rw [pipageSeq_succ, hfix, h0])

/-- **Finite-Step Termination of Pipage Rounding**: for `y ∈ [0, 1]^m` with `∑ i, y i = k` and
`w ≥ 0`, there exists `t ≤ m` such that `pipageSeq w S y t` is `{0, 1}`-valued and stationary for
all `n ≥ t` (including `n = m`). -/
theorem exists_le_pipageSeq_binary {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {y : Fin m → ℝ} {k : ℕ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hsum : ∑ i, y i = (k : ℝ)) :
    ∃ t ≤ m, (∀ i, pipageSeq w S y t i = 0 ∨ pipageSeq w S y t i = 1) ∧
      ∀ n ≥ t, pipageSeq w S y n = pipageSeq w S y t := by
  let t := (fracIndices y).card
  have htm : t ≤ m := card_fracIndices_le y
  rcases pipageSeq_invariants hw S hy hsum t with ⟨hyt, hsumt, _, hcardt⟩
  have hne1 := card_fracIndices_ne_one_of_sum_natCast hyt hsumt
  have h0 : (fracIndices (pipageSeq w S y t)).card = 0 := by
    rcases hcardt with h0 | hle
    · exact h0
    · have hle' : (fracIndices (pipageSeq w S y t)).card + t ≤ t := hle
      omega
  refine ⟨t, htm, (card_fracIndices_eq_zero_iff hyt).mp h0, fun n hnt ↦ ?_⟩
  induction hnt with
  | refl => rfl
  | @step r _ ihr =>
    have hnot2 : ¬ 2 ≤ (fracIndices (pipageSeq w S y t)).card := by omega
    rw [pipageSeq_succ, ihr]; simp [pipageStep, hnot2]

/-- Ageev–Sviridenko deterministic pipage rounding: runs `m` steps of `pipageStep w S` from `y`
and outputs `{i : Fin m | pipageSeq w S y m i = 1}`. -/
noncomputable def pipageRound (w : U → ℝ) (S : Fin m → Finset U) (y : Fin m → ℝ) :
    Finset (Fin m) :=
  Finset.univ.filter fun i ↦ pipageSeq w S y m i = 1

/-- **Exact Budget Preservation of `pipageRound`**: `(pipageRound w S y).card = k`. -/
theorem card_pipageRound {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {y : Fin m → ℝ} {k : ℕ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hsum : ∑ i, y i = (k : ℝ)) :
    (pipageRound w S y).card = k := by
  obtain ⟨t, htm, hbin_t, hstat⟩ := exists_le_pipageSeq_binary hw S hy hsum
  have hbin_m : ∀ i, pipageSeq w S y m i = 0 ∨ pipageSeq w S y m i = 1 := by
    rw [hstat m htm]; exact hbin_t
  have hsum_m : ∑ i, pipageSeq w S y m i = (k : ℝ) := (pipageSeq_invariants hw S hy hsum m).2.1
  rw [pipageRound]
  have hcard := sum_eq_card_filter_one Finset.univ (fun i _ ↦ hbin_m i)
  exact_mod_cast hcard.symm.trans hsum_m

/-- **Lossless Rounding of Multilinear Coverage**:
`multilinearCoverage w S y ≤ weightedCoverage w S (pipageRound w S y)`. -/
theorem multilinearCoverage_le_weightedCoverage_pipageRound {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (S : Fin m → Finset U) {y : Fin m → ℝ} {k : ℕ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hsum : ∑ i, y i = (k : ℝ)) :
    multilinearCoverage w S y ≤ weightedCoverage w S (pipageRound w S y) := by
  obtain ⟨t, htm, hbin_t, hstat⟩ := exists_le_pipageSeq_binary hw S hy hsum
  have hbin_m : ∀ i, pipageSeq w S y m i = 0 ∨ pipageSeq w S y m i = 1 := by
    rw [hstat m htm]; exact hbin_t
  have hcov_le := (pipageSeq_invariants hw S hy hsum m).2.2.1
  rwa [multilinearCoverage_eq_weightedCoverage_of_binary w S hbin_m, ← pipageRound] at hcov_le

/-- **Ageev–Sviridenko Pipage-Rounding Guarantee**: for any fractional Maximum `k`-Coverage
solution `(x, y)`, `w ≥ 0`, and `∀ u, elemFreq S u ≤ f` (`1 ≤ f`), `I = pipageRound w S y` has
`I.card = k` and `coverageRatioNat f * (∑ u, w u * x u) ≤ weightedCoverage w S I`. -/
theorem coverageRatioNat_mul_sum_le_weightedCoverage_pipageRound {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    {S : Fin m → Finset U} {k f : ℕ} {x : U → ℝ} {y : Fin m → ℝ}
    (hfrac : IsFracMaxCoverage S k x y) (hf : 1 ≤ f) (hfreq : ∀ u, elemFreq S u ≤ f) :
    (pipageRound w S y).card = k ∧
      coverageRatioNat f * (∑ u, w u * x u) ≤ weightedCoverage w S (pipageRound w S y) :=
  ⟨card_pipageRound hw S hfrac.2.1 hfrac.2.2,
    (coverageRatioNat_mul_sum_le_multilinearCoverage hw hfrac hf hfreq).trans
      (multilinearCoverage_le_weightedCoverage_pipageRound hw S hfrac.2.1 hfrac.2.2)⟩

/-! ### Compact LP attainment and hybrid `max(ϱ(f), ϱ(k))` selector `bestMaxCoverage` -/

private noncomputable def lpReducedObj (w : U → ℝ) (S : Fin m → Finset U) (y : Fin m → ℝ) : ℝ :=
  ∑ u : U, w u * min 1 (∑ i with u ∈ S i, y i)

private lemma exists_optimal_fracMaxCoverage (w : U → ℝ) (S : Fin m → Finset U) {k : ℕ}
    (hkm : k ≤ m) :
    ∃ y : Fin m → ℝ,
      IsFracMaxCoverage S k (fun u ↦ min 1 (∑ i with u ∈ S i, y i)) y ∧
      ∀ I : Finset (Fin m), I.card = k → weightedCoverage w S I ≤ lpReducedObj w S y := by
  let H : Set (Fin m → ℝ) :=
    (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ∩ {y | ∑ i, y i = (k : ℝ)}
  have hcomp : IsCompact H := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨I₀, _, hI₀_card⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin m)))
    (by simp) (by simpa using hkm)
  let y₀ : Fin m → ℝ := fun i ↦ if i ∈ I₀ then 1 else 0
  have hy₀ : y₀ ∈ H := ⟨fun i _ ↦ by dsimp [y₀]; split_ifs <;> norm_num, by simp [y₀, ← hI₀_card]⟩
  have hcont : Continuous (lpReducedObj w S) := by unfold lpReducedObj; fun_prop
  obtain ⟨y, hyH, hmax⟩ := hcomp.exists_isMaxOn ⟨y₀, hy₀⟩ hcont.continuousOn
  have hy01 : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i ↦ hyH.1 i trivial
  have hfrac : IsFracMaxCoverage S k (fun u ↦ min 1 (∑ i with u ∈ S i, y i)) y :=
    ⟨fun u ↦ ⟨le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hy01 i).1),
      min_le_left _ _, min_le_right _ _⟩, hy01, hyH.2⟩
  refine ⟨y, hfrac, fun I hI ↦ ?_⟩
  let yI : Fin m → ℝ := fun i ↦ if i ∈ I then 1 else 0
  have hyI : yI ∈ H := ⟨fun i _ ↦ by dsimp [yI]; split_ifs <;> norm_num, by simp [yI, ← hI]⟩
  have heqI : lpReducedObj w S yI = weightedCoverage w S I := by
    rw [weightedCoverage_eq_sum_ite]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ coveredSet S I
    · have hge1 : (1 : ℝ) ≤ ∑ i with u ∈ S i, yI i := by
        simpa [hu, yI] using ((isFracMaxCoverage_indicator S hI).1 u).2.2
      simp [hu, min_eq_left hge1]
    · have h0 : (∑ i with u ∈ S i, yI i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hiI : i ∉ I := fun hm ↦
          hu (mem_coveredSet_iff.mpr ⟨i, hm, (Finset.mem_filter.mp hi).2⟩)
        simp [yI, hiI]
      simp [hu, h0]
  rw [← heqI]; exact hmax hyI

/-- Hybrid Maximum `k`-Set Coverage selector taking the better of LP-optimal pipage rounding and
deterministic greedy selection when `k ≤ m` (and `Finset.univ` when `m < k`). -/
noncomputable def bestMaxCoverage (w : U → ℝ) (S : Fin m → Finset U) (k : ℕ) : Finset (Fin m) :=
  if hkm : k ≤ m then
    let y := Classical.choose (exists_optimal_fracMaxCoverage w S hkm)
    let Ipip := pipageRound w S y
    let Igrd := greedyMaxCoverage w S k
    if weightedCoverage w S Ipip ≤ weightedCoverage w S Igrd then Igrd else Ipip
  else
    Finset.univ

/-- For nonnegative weights `w ≥ 0`, `(bestMaxCoverage w S k).card = min k m`. -/
theorem card_bestMaxCoverage {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U) (k : ℕ) :
    (bestMaxCoverage w S k).card = min k m := by
  by_cases hkm : k ≤ m
  · have hy_spec := Classical.choose_spec (exists_optimal_fracMaxCoverage w S hkm)
    have hpip : (pipageRound w S (Classical.choose (exists_optimal_fracMaxCoverage w S hkm))).card =
        k := card_pipageRound hw S hy_spec.1.2.1 hy_spec.1.2.2
    have hgrd : (greedyMaxCoverage w S k).card = k := card_greedyMaxCoverage_of_le w S hkm
    simp only [bestMaxCoverage, hkm, ↓reduceDIte]
    split_ifs
    · rw [hgrd, Nat.min_eq_left hkm]
    · rw [hpip, Nat.min_eq_left hkm]
  · simp only [bestMaxCoverage, hkm, ↓reduceDIte, Finset.card_univ, Fintype.card_fin]; omega

/-- When `k ≤ m` and `w ≥ 0`, `bestMaxCoverage w S k` selects an exact `k`-element subset. -/
theorem card_bestMaxCoverage_of_le {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U)
    {k : ℕ} (hkm : k ≤ m) : (bestMaxCoverage w S k).card = k := by
  rw [card_bestMaxCoverage hw S k, Nat.min_eq_left hkm]

/-- **Hybrid Pipage–Greedy Approximation Theorem**: for `∀ u, 0 ≤ w u`, `1 ≤ k`, `1 ≤ f`, and
`∀ u, elemFreq S u ≤ f`, `bestMaxCoverage w S k` achieves at least
`max (coverageRatioNat f) (coverageRatioNat k) * maxCoverageOpt w S k`. -/
theorem max_coverageRatioNat_mul_maxCoverageOpt_le_bestMaxCoverage {w : U → ℝ}
    (hw : ∀ u, 0 ≤ w u) (S : Fin m → Finset U) {k f : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hfreq : ∀ u, elemFreq S u ≤ f) :
    max (coverageRatioNat f) (coverageRatioNat k) * maxCoverageOpt w S k ≤
      weightedCoverage w S (bestMaxCoverage w S k) := by
  by_cases hkm : k ≤ m
  · let y := Classical.choose (exists_optimal_fracMaxCoverage w S hkm)
    rcases Classical.choose_spec (exists_optimal_fracMaxCoverage w S hkm) with ⟨hfrac, hlp_opt⟩
    obtain ⟨Iopt, hIopt_card, hIopt_eq⟩ :=
      exists_card_eq_weightedCoverage_eq_maxCoverageOpt hw S hkm
    have hopt_le_lp : maxCoverageOpt w S k ≤ lpReducedObj w S y :=
      hIopt_eq ▸ hlp_opt Iopt hIopt_card
    have hpip : coverageRatioNat f * maxCoverageOpt w S k ≤
        weightedCoverage w S (pipageRound w S y) :=
      (mul_le_mul_of_nonneg_left hopt_le_lp (coverageRatioNat_nonneg hf)).trans
        (coverageRatioNat_mul_sum_le_weightedCoverage_pipageRound hw hfrac hf hfreq).2
    have hgrd := coverageRatioNat_mul_maxCoverageOpt_le_greedyMaxCoverage hw S hk
    have hbest_eq : weightedCoverage w S (bestMaxCoverage w S k) =
        max (weightedCoverage w S (pipageRound w S y))
          (weightedCoverage w S (greedyMaxCoverage w S k)) := by
      simp only [bestMaxCoverage, hkm, ↓reduceDIte]
      split_ifs with hle
      · exact (max_eq_right hle).symm
      · exact (max_eq_left (le_of_not_ge hle)).symm
    rw [hbest_eq, max_mul_of_nonneg _ _ (maxCoverageOpt_nonneg w S k)]
    exact max_le_max hpip hgrd
  · have hmk : m ≤ k := by omega
    have hbest : bestMaxCoverage w S k = Finset.univ := by simp [bestMaxCoverage, hkm]
    rw [hbest, ← maxCoverageOpt_eq_univ_of_le hw S hmk]
    have hmax1 : max (coverageRatioNat f) (coverageRatioNat k) ≤ 1 :=
      max_le (coverageRatioNat_le_one hf) (coverageRatioNat_le_one hk)
    exact (mul_le_mul_of_nonneg_right hmax1 (maxCoverageOpt_nonneg w S k)).trans (one_mul _).le

end FintypeUniverse
end MultilinearCoverage

/-! ### Frequency-2 separation over greedy for `k ≥ 3` -/

section FrequencyTwoSeparation

/-- Whenever every element has frequency at most `2` and `3 ≤ k`, the pipage-rounding guarantee
`coverageRatioNat 2 = 3 / 4` strictly exceeds `coverageRatioNat k`. -/
theorem coverageRatioNat_lt_three_quarters_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    coverageRatioNat k < 3 / 4 ∧ max (coverageRatioNat 2) (coverageRatioNat k) = 3 / 4 := by
  have hlt : coverageRatioNat k < coverageRatioNat 2 :=
    coverageRatioNat_lt_coverageRatioNat (by omega) (by omega)
  rw [coverageRatioNat_two] at hlt
  exact ⟨hlt, by rw [coverageRatioNat_two, max_eq_left hlt.le]⟩

end FrequencyTwoSeparation

end PaperLib.Optimization.CoveragePipage
