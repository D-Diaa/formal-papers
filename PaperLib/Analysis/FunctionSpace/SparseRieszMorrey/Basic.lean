module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Axis-Aligned Dyadic Subcubes, Logarithmic Weights, and Sparse Families

Foundational geometric and combinatorial infrastructure for sparse Riesz–Morrey–Tadmor (RMT)
spaces on axis-aligned cubes and on `ι → ℝ` (`[Fintype ι]`): half-open axis-aligned cubes and
dyadic subcubes with bridges to `TauCeti.dyadicCube`, the logarithmic volume weight
`(1 - (log v)₋)^α`, `η`-sparse families and packings, finite/countable `Option`-encodings, and
non-vacuity witnesses on `Fin 2 → ℝ`.

## Main definitions

* `PaperLib.MeasureTheory.axisCube`, `PaperLib.MeasureTheory.dyadicSubcube`: half-open
  axis-aligned cubes and level-`k` dyadic subcubes.
* `PaperLib.MeasureTheory.logWeight`: the logarithmic volume weight `(1 - (log v)₋)^α`.
* `PaperLib.MeasureTheory.DyadicSubcubeIdx`, `PaperLib.MeasureTheory.DyadicCubeIdx`,
  `PaperLib.MeasureTheory.dyadicSubcubeOfIdx`, `PaperLib.MeasureTheory.dyadicCubeOfIdx`:
  index types and realization maps for dyadic subcubes and whole-space dyadic cubes.
* `PaperLib.MeasureTheory.IsSparseSetFamily`, `PaperLib.MeasureTheory.IsSparseSubcubeFamily`,
  `PaperLib.MeasureTheory.IsPackingSubcubeFamily`, `PaperLib.MeasureTheory.IsSparseDyadicFamily`,
  `PaperLib.MeasureTheory.IsPackingDyadicFamily`: `η`-sparseness and packing predicates.
* `PaperLib.MeasureTheory.encodeFinset`: canonical `ℕ → Option α` encoding of a `Finset α`.

## Main results

* `PaperLib.MeasureTheory.dyadicSubcube_unit_eq_dyadicCube`,
  `PaperLib.MeasureTheory.dyadicSubcube_centeredPow_eq_dyadicCube`: bridges to
  `TauCeti.dyadicCube`.
* `PaperLib.MeasureTheory.iUnion_dyadicSubcube_eq`,
  `PaperLib.MeasureTheory.dyadicSubcube_subset_or_disjoint`: partition and nesting properties of
  dyadic subcubes.
* `PaperLib.MeasureTheory.logWeight_pos`, `PaperLib.MeasureTheory.logWeight_of_one_le`,
  `PaperLib.MeasureTheory.logWeight_antitone_of_nonneg`,
  `PaperLib.MeasureTheory.logWeight_monotone_of_nonpos`: positivity and monotonicity of `logWeight`.
* `PaperLib.MeasureTheory.IsPackingSubcubeFamily.isSparse`,
  `PaperLib.MeasureTheory.IsPackingDyadicFamily.isSparse`: every packing is `η`-sparse for
  `η ≤ 1`.
* `PaperLib.MeasureTheory.exists_option_encoding`,
  `PaperLib.MeasureTheory.exists_isSparseSubcubeFamily_and_not`,
  `PaperLib.MeasureTheory.exists_isSparseDyadicFamily_and_not`: countable `Option`-encodings and
  non-vacuity/non-tautology witnesses on `Fin 2 → ℝ`.

## References

* D. R. Adams, *Morrey Spaces*, Springer, 2015, DOI: `10.1007/978-3-319-26681-7`.
* L. Grafakos, *Classical Fourier Analysis*, Springer, 2014, DOI: `10.1007/978-1-4939-1194-3`.
* L. Grafakos, *Modern Fourier Analysis*, Springer, 2014, DOI: `10.1007/978-1-4939-1230-8`.
* J. M. Conde-Alonso, A. Culiuc, F. Di Plinio, and Y. Ou, *A sparse domination principle for
  rough singular integrals*, Anal. PDE 10 (2017), no. 5, 1255–1284,
  DOI: `10.2140/apde.2017.10.1255`.
* D. R. Adams, *A note on Riesz potentials*, Duke Math. J. 42 (1975), 765–778,
  DOI: `10.1215/s0012-7094-75-04265-9`.
* E. Nakai, *Hardy–Littlewood maximal operator, singular integral operators and the Riesz
  potentials on generalized Morrey spaces*, Math. Nachr. 166 (1994), no. 1, 95–103,
  DOI: `10.1002/mana.19941660108`.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace PaperLib.MeasureTheory

public section

/-! ### Section 1: Axis-Aligned Cubes and Dyadic Subcubes -/

section AxisCubes

variable {ι : Type*}

/-- The half-open axis-aligned cube `∏ i, [c i, c i + L)` in `ι → ℝ`. -/
@[expose] def axisCube (c : ι → ℝ) (L : ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (c i) (c i + L)

lemma axisCube_def (c : ι → ℝ) (L : ℝ) :
    axisCube c L = Set.univ.pi fun i ↦ Set.Ico (c i) (c i + L) := rfl

@[simp, grind =]
theorem mem_axisCube {c x : ι → ℝ} {L : ℝ} :
    x ∈ axisCube c L ↔ ∀ i, c i ≤ x i ∧ x i < c i + L := by simp [axisCube]

/-- Every axis-aligned cube in `ι → ℝ` is measurable when `ι` is countable. -/
theorem measurableSet_axisCube [Countable ι] (c : ι → ℝ) (L : ℝ) :
    MeasurableSet (axisCube c L) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- An axis-aligned cube of positive side length `L` is nonempty. -/
theorem axisCube_nonempty (c : ι → ℝ) {L : ℝ} (hL : 0 < L) : (axisCube c L).Nonempty :=
  ⟨c, mem_axisCube.2 fun i ↦ ⟨le_rfl, lt_add_of_pos_right (c i) hL⟩⟩

/-- The Lebesgue measure of `axisCube c L` for `0 ≤ L` is `L ^ |ι|`. -/
theorem volume_axisCube [Fintype ι] (c : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume (axisCube c L) = ENNReal.ofReal (L ^ Fintype.card ι) := by
  rw [axisCube, Real.volume_pi_Ico]; simp [ENNReal.ofReal_pow hL]

/-- The level-`k` dyadic subcube of `axisCube c L` at grid coordinate `m : ι → Fin (2 ^ k)`. -/
@[expose] noncomputable def dyadicSubcube (c : ι → ℝ) (L : ℝ) (k : ℕ)
    (m : ι → Fin (2 ^ k)) : Set (ι → ℝ) :=
  axisCube (fun i ↦ c i + (m i : ℝ) * (L / 2 ^ k)) (L / 2 ^ k)

lemma dyadicSubcube_def (c : ι → ℝ) (L : ℝ) (k : ℕ) (m : ι → Fin (2 ^ k)) :
    dyadicSubcube c L k m =
      axisCube (fun i ↦ c i + (m i : ℝ) * (L / 2 ^ k)) (L / 2 ^ k) := rfl

@[simp]
theorem dyadicSubcube_zero (c : ι → ℝ) (L : ℝ) (m : ι → Fin (2 ^ 0)) :
    dyadicSubcube c L 0 m = axisCube c L := by ext x; simp [dyadicSubcube]

/-- Every dyadic subcube of `axisCube c L` is contained in `axisCube c L`. -/
theorem dyadicSubcube_subset_axisCube (c : ι → ℝ) (L : ℝ) (k : ℕ) (m : ι → Fin (2 ^ k)) :
    dyadicSubcube c L k m ⊆ axisCube c L := by
  intro x hx; rw [dyadicSubcube, mem_axisCube] at hx; rw [mem_axisCube]; intro i
  obtain ⟨hlo, hhi⟩ := hx i
  have hstep : 0 < L / (2 : ℝ) ^ k := by linarith
  have hm0 : (0 : ℝ) ≤ (m i : ℕ) := Nat.cast_nonneg _
  have hm1 : ((m i : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt (m i).isLt
  have hmul : (((m i : ℕ) : ℝ) + 1) * (L / (2 : ℝ) ^ k) ≤ L :=
    (mul_le_mul_of_nonneg_right hm1 hstep.le).trans_eq (mul_div_cancel₀ L (by positivity))
  exact ⟨by nlinarith [hm0], by linarith⟩

/-- Every dyadic subcube is measurable when `ι` is countable. -/
theorem measurableSet_dyadicSubcube [Countable ι] (c : ι → ℝ) (L : ℝ) (k : ℕ)
    (m : ι → Fin (2 ^ k)) : MeasurableSet (dyadicSubcube c L k m) := measurableSet_axisCube _ _

/-- Every dyadic subcube of a positive-side-length cube is nonempty. -/
theorem dyadicSubcube_nonempty (c : ι → ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) (m : ι → Fin (2 ^ k)) :
    (dyadicSubcube c L k m).Nonempty := axisCube_nonempty _ (div_pos hL (by positivity))

/-- The Lebesgue measure of a level-`k` dyadic subcube is `(L / 2 ^ k) ^ |ι|`. -/
theorem volume_dyadicSubcube [Fintype ι] (c : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (m : ι → Fin (2 ^ k)) :
    volume (dyadicSubcube c L k m) = ENNReal.ofReal ((L / 2 ^ k) ^ Fintype.card ι) :=
  volume_axisCube _ (div_nonneg hL (by positivity))

/-- Distinct dyadic subcubes of the same generation `k` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicSubcube (c : ι → ℝ) (L : ℝ) (k : ℕ) :
    Pairwise (Disjoint on dyadicSubcube c L k) := by
  intro m₁ m₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  have ⟨i, hi⟩ : ∃ i, m₁ i ≠ m₂ i := by by_contra h; push Not at h; exact hne (funext h)
  rw [dyadicSubcube, mem_axisCube] at hx₁ hx₂
  obtain ⟨h1l, h1u⟩ := hx₁ i; obtain ⟨h2l, h2u⟩ := hx₂ i
  have hstep : 0 < L / (2 : ℝ) ^ k := by linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · have : ((m₁ i : ℕ) : ℝ) + 1 ≤ (m₂ i : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [hstep]
  · have : ((m₂ i : ℕ) : ℝ) + 1 ≤ (m₁ i : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [hstep]

/-- The level-`k` dyadic subcubes partition `axisCube c L`. -/
theorem iUnion_dyadicSubcube_eq (c : ι → ℝ) (L : ℝ) (k : ℕ) :
    (⋃ m : ι → Fin (2 ^ k), dyadicSubcube c L k m) = axisCube c L := by
  refine Subset.antisymm (iUnion_subset fun m ↦ dyadicSubcube_subset_axisCube c L k m) fun x hx ↦ ?_
  rw [mem_axisCube] at hx
  by_cases hL : 0 < L
  · have hstep : 0 < L / (2 : ℝ) ^ k := div_pos hL (by positivity)
    let q := fun i ↦ (x i - c i) / (L / (2 : ℝ) ^ k)
    have hq0 : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (sub_nonneg.2 (hx i).1) hstep.le
    let m : ι → Fin (2 ^ k) := fun i ↦ ⟨⌊q i⌋.toNat, by
      have hq_lt : q i < (2 : ℝ) ^ k := by
        rw [div_lt_iff₀ hstep, mul_div_cancel₀ L (by positivity)]; linarith [(hx i).2]
      have hfl_lt : ⌊q i⌋ < ((2 ^ k : ℕ) : ℤ) := by rw [Int.floor_lt]; simpa using hq_lt
      have hfl0 : 0 ≤ ⌊q i⌋ := Int.floor_nonneg.2 (hq0 i); omega⟩
    refine mem_iUnion.2 ⟨m, mem_axisCube.2 fun i ↦ ?_⟩
    have hcast : ((m i : ℕ) : ℝ) = (⌊q i⌋ : ℝ) := by
      change ((⌊q i⌋.toNat : ℕ) : ℝ) = _
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 (hq0 i))
    rw [hcast]
    exact ⟨by linarith [(le_div_iff₀ hstep).1 (Int.floor_le (q i))],
      by linarith [(div_lt_iff₀ hstep).1 (Int.lt_floor_add_one (q i))]⟩
  · exact mem_iUnion.2 ⟨fun i ↦ False.elim (by linarith [(hx i).1, (hx i).2]),
      mem_axisCube.2 fun i ↦ False.elim (by linarith [(hx i).1, (hx i).2])⟩

private lemma div_two_pow_lt {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (hn : n < 2 ^ k₂) :
    n / 2 ^ (k₂ - k₁) < 2 ^ k₁ :=
  Nat.div_lt_of_lt_mul <| by rwa [mul_comm, ← pow_add, Nat.add_sub_of_le hk]

private lemma dyadicSubcube_subset_ancestor (c : ι → ℝ) (L : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (m : ι → Fin (2 ^ k₂)) :
    dyadicSubcube c L k₂ m ⊆
      dyadicSubcube c L k₁ fun i ↦
        ⟨(m i : ℕ) / 2 ^ (k₂ - k₁), div_two_pow_lt hk (m i).isLt⟩ := by
  intro x hx; rw [dyadicSubcube, mem_axisCube] at hx ⊢; intro i
  obtain ⟨hlo, hhi⟩ := hx i
  have hstep₂ : 0 < L / (2 : ℝ) ^ k₂ := by linarith
  have hstep_rel : L / (2 : ℝ) ^ k₁ = (2 : ℝ) ^ (k₂ - k₁) * (L / (2 : ℝ) ^ k₂) := by
    have hd : (2 : ℝ) ^ k₂ = (2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₂ - k₁) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hd, div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity)]
  have hq_le : (((m i : ℕ) / 2 ^ (k₂ - k₁) : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - k₁) ≤ (m i : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (m i : ℕ) (2 ^ (k₂ - k₁))
  have hlt_q : ((m i : ℕ) : ℝ) + 1 ≤
      ((((m i : ℕ) / 2 ^ (k₂ - k₁) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (k₂ - k₁) := by
    have hnat : (m i : ℕ) + 1 ≤ ((m i : ℕ) / 2 ^ (k₂ - k₁) + 1) * 2 ^ (k₂ - k₁) := by
      have := Nat.div_add_mod (m i : ℕ) (2 ^ (k₂ - k₁))
      have := Nat.mod_lt (m i : ℕ) (Nat.two_pow_pos (k₂ - k₁)); nlinarith
    exact_mod_cast hnat
  constructor
  · change c i + (((m i : ℕ) / 2 ^ (k₂ - k₁) : ℕ) : ℝ) * (L / (2 : ℝ) ^ k₁) ≤ x i
    rw [hstep_rel, ← mul_assoc]; nlinarith [hstep₂]
  · change x i <
      c i + (((m i : ℕ) / 2 ^ (k₂ - k₁) : ℕ) : ℝ) * (L / (2 : ℝ) ^ k₁) + L / (2 : ℝ) ^ k₁
    rw [hstep_rel]; nlinarith [hstep₂]

/-- Every dyadic subcube at generation `k ≥ 1` is contained in its parent at generation `k - 1`. -/
theorem dyadicSubcube_subset_parent (c : ι → ℝ) (L : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (m : ι → Fin (2 ^ k)) :
    dyadicSubcube c L k m ⊆
      dyadicSubcube c L (k - 1) fun i ↦
        ⟨(m i : ℕ) / 2, by
          have hlt : (m i : ℕ) < 2 ^ (k - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hk]; exact (m i).isLt
          omega⟩ := by
  have h := dyadicSubcube_subset_ancestor c L (Nat.sub_le k 1) m
  have hsub : k - (k - 1) = 1 := by omega
  simpa [hsub] using h

/-- Dyadic subcubes are nested: for `k₁ ≤ k₂`, a level-`k₂` subcube is either contained in a
level-`k₁` subcube or disjoint from it. -/
theorem dyadicSubcube_subset_or_disjoint (c : ι → ℝ) (L : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (m₁ : ι → Fin (2 ^ k₁)) (m₂ : ι → Fin (2 ^ k₂)) :
    dyadicSubcube c L k₂ m₂ ⊆ dyadicSubcube c L k₁ m₁ ∨
      Disjoint (dyadicSubcube c L k₂ m₂) (dyadicSubcube c L k₁ m₁) := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]; rintro ⟨x, hx₂, hx₁⟩
  let m' : ι → Fin (2 ^ k₁) := fun i ↦
    ⟨(m₂ i : ℕ) / 2 ^ (k₂ - k₁), div_two_pow_lt hk (m₂ i).isLt⟩
  have hsub : dyadicSubcube c L k₂ m₂ ⊆ dyadicSubcube c L k₁ m' :=
    dyadicSubcube_subset_ancestor c L hk m₂
  have hm_eq : m' = m₁ := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_dyadicSubcube c L k₁ hne) (hsub hx₂) hx₁
  rwa [hm_eq] at hsub

/-- Every dyadic subcube of `[0, 1)^ι` coincides with `TauCeti.dyadicCube` at scale `-k`. -/
theorem dyadicSubcube_unit_eq_dyadicCube (k : ℕ) (m : ι → Fin (2 ^ k)) :
    dyadicSubcube (0 : ι → ℝ) 1 k m =
      TauCeti.dyadicCube (-(k : ℤ)) (fun i ↦ (m i : ℤ)) := by
  rw [dyadicSubcube, axisCube, TauCeti.dyadicCube_eq_pi]
  refine Set.pi_congr rfl fun i _ ↦ ?_
  have hpow : (1 : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div]
  simp only [Pi.zero_apply, zero_add, hpow, Int.cast_natCast]; congr 1; ring

/-- For `Q_K = [-2 ^ K, 2 ^ K)^ι` and `k ≥ 1`, every dyadic subcube equals a whole-space
`TauCeti.dyadicCube` at scale `K + 1 - k`. -/
theorem dyadicSubcube_centeredPow_eq_dyadicCube (K : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (m : ι → Fin (2 ^ k)) :
    dyadicSubcube (fun _ : ι ↦ -(2 : ℝ) ^ K) ((2 : ℝ) ^ (K + 1)) k m =
      TauCeti.dyadicCube ((K : ℤ) + 1 - k)
        (fun i ↦ (m i : ℤ) - (2 ^ (k - 1) : ℤ)) := by
  rw [dyadicSubcube, axisCube, TauCeti.dyadicCube_eq_pi]
  refine Set.pi_congr rfl fun i _ ↦ ?_
  have hstep : (2 : ℝ) ^ (K + 1) / (2 : ℝ) ^ k = (2 : ℝ) ^ ((K : ℤ) + 1 - k) := by
    rw [zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one, zpow_natCast, zpow_natCast,
      pow_succ]
  have hbase : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ ((K : ℤ) + 1 - k) = (2 : ℝ) ^ K := by
    rw [← zpow_natCast (2 : ℝ) (k - 1), ← zpow_add₀ two_ne_zero]
    have hexp : ((k - 1 : ℕ) : ℤ) + ((K : ℤ) + 1 - k) = (K : ℤ) := by omega
    rw [hexp, zpow_natCast]
  rw [hstep]; push_cast; congr 1 <;> linarith

end AxisCubes

/-! ### Section 2: Logarithmic Weight -/

section LogWeight

/-- The logarithmic weight `(1 - min (Real.log v) 0) ^ α`, encoding `(1 - (log v)₋)^α`. -/
@[expose] noncomputable def logWeight (α v : ℝ) : ℝ := (1 - min (Real.log v) 0) ^ α

lemma logWeight_def (α v : ℝ) : logWeight α v = (1 - min (Real.log v) 0) ^ α := rfl

/-- `logWeight α v` is strictly positive for all `α, v ∈ ℝ`. -/
theorem logWeight_pos (α v : ℝ) : 0 < logWeight α v :=
  Real.rpow_pos_of_pos (by linarith [min_le_right (Real.log v) 0]) α

theorem logWeight_nonneg (α v : ℝ) : 0 ≤ logWeight α v := (logWeight_pos α v).le

@[simp] theorem logWeight_zero_exp (v : ℝ) : logWeight 0 v = 1 := by simp [logWeight]

/-- For `v ≥ 1`, `logWeight α v = 1`. -/
theorem logWeight_of_one_le (α : ℝ) {v : ℝ} (hv : 1 ≤ v) : logWeight α v = 1 := by
  simp [logWeight, min_eq_right (Real.log_nonneg hv)]

/-- For `α ≥ 0` and any `v : ℝ`, `1 ≤ logWeight α v`. -/
theorem one_le_logWeight_of_nonneg {α : ℝ} (hα : 0 ≤ α) (v : ℝ) : 1 ≤ logWeight α v :=
  Real.one_le_rpow (by linarith [min_le_right (Real.log v) 0]) hα

/-- For `α ≤ 0` and any `v : ℝ`, `logWeight α v ≤ 1`. -/
theorem logWeight_le_one_of_nonpos {α : ℝ} (hα : α ≤ 0) (v : ℝ) : logWeight α v ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [min_le_right (Real.log v) 0]) hα

/-- For `α ≥ 0`, `logWeight α` is antitone on `(0, ∞)`. -/
theorem logWeight_antitone_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    AntitoneOn (logWeight α) (Set.Ioi 0) := fun _ hu v _ huv ↦
  Real.rpow_le_rpow (by linarith [min_le_right (Real.log v) 0])
    (by linarith [min_le_min_right (0 : ℝ) (Real.log_le_log hu huv)]) hα

/-- For `α ≤ 0`, `logWeight α` is monotone on `(0, ∞)`. -/
theorem logWeight_monotone_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    MonotoneOn (logWeight α) (Set.Ioi 0) := fun _ hu v _ huv ↦
  Real.rpow_le_rpow_of_nonpos (by linarith [min_le_right (Real.log v) 0])
    (by linarith [min_le_min_right (0 : ℝ) (Real.log_le_log hu huv)]) hα

end LogWeight

/-! ### Section 3: Sparse Families and Packings -/

section SparseFamilies

variable {ι : Type*}

/-- Index type for dyadic subcubes of an axis-aligned cube: `(k, m)` with `m : ι → Fin (2 ^ k)`. -/
abbrev DyadicSubcubeIdx (ι : Type*) := Σ k : ℕ, (ι → Fin (2 ^ k))

/-- Index type for whole-space dyadic cubes in `ι → ℝ`: scale `k : ℤ` and position `m : ι → ℤ`. -/
abbrev DyadicCubeIdx (ι : Type*) := ℤ × (ι → ℤ)

/-- The dyadic subcube of `axisCube c L` indexed by `q : DyadicSubcubeIdx ι`. -/
@[expose] noncomputable def dyadicSubcubeOfIdx (c : ι → ℝ) (L : ℝ) (q : DyadicSubcubeIdx ι) :
    Set (ι → ℝ) :=
  dyadicSubcube c L q.1 q.2

lemma dyadicSubcubeOfIdx_def (c : ι → ℝ) (L : ℝ) (q : DyadicSubcubeIdx ι) :
    dyadicSubcubeOfIdx c L q = dyadicSubcube c L q.1 q.2 := rfl

@[simp] lemma dyadicSubcubeOfIdx_mk (c : ι → ℝ) (L : ℝ) (k : ℕ) (m : ι → Fin (2 ^ k)) :
    dyadicSubcubeOfIdx c L ⟨k, m⟩ = dyadicSubcube c L k m := rfl

theorem measurableSet_dyadicSubcubeOfIdx [Countable ι] (c : ι → ℝ) (L : ℝ)
    (q : DyadicSubcubeIdx ι) : MeasurableSet (dyadicSubcubeOfIdx c L q) :=
  measurableSet_dyadicSubcube c L q.1 q.2

theorem dyadicSubcubeOfIdx_subset_axisCube (c : ι → ℝ) (L : ℝ) (q : DyadicSubcubeIdx ι) :
    dyadicSubcubeOfIdx c L q ⊆ axisCube c L :=
  dyadicSubcube_subset_axisCube c L q.1 q.2

/-- The whole-space dyadic cube in `ι → ℝ` indexed by `q : DyadicCubeIdx ι`. -/
@[expose] def dyadicCubeOfIdx (q : DyadicCubeIdx ι) : Set (ι → ℝ) :=
  TauCeti.dyadicCube q.1 q.2

lemma dyadicCubeOfIdx_def (q : DyadicCubeIdx ι) :
    dyadicCubeOfIdx q = TauCeti.dyadicCube q.1 q.2 := rfl

@[simp] lemma dyadicCubeOfIdx_mk (k : ℤ) (m : ι → ℤ) :
    dyadicCubeOfIdx (k, m) = TauCeti.dyadicCube k m := rfl

theorem measurableSet_dyadicCubeOfIdx [Countable ι] (q : DyadicCubeIdx ι) :
    MeasurableSet (dyadicCubeOfIdx q) := TauCeti.measurableSet_dyadicCube q.1 q.2

/-- A family `Q : I → Set (ι → ℝ)` is `η`-sparse if there exist pairwise disjoint measurable sets
`E i ⊆ Q i` satisfying `η * volume (Q i) ≤ volume (E i)` for all `i`. -/
@[expose] def IsSparseSetFamily [Fintype ι] (η : ℝ≥0∞) {I : Type*}
    (Q : I → Set (ι → ℝ)) : Prop :=
  ∃ E : I → Set (ι → ℝ),
    (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ Q i) ∧ Pairwise (Disjoint on E) ∧
      ∀ i, η * volume (Q i) ≤ volume (E i)

lemma isSparseSetFamily_def [Fintype ι] (η : ℝ≥0∞) {I : Type*} (Q : I → Set (ι → ℝ)) :
    IsSparseSetFamily η Q = (∃ E : I → Set (ι → ℝ), (∀ i, MeasurableSet (E i)) ∧
      (∀ i, E i ⊆ Q i) ∧ Pairwise (Disjoint on E) ∧ ∀ i, η * volume (Q i) ≤ volume (E i)) := rfl

lemma isSparseSetFamily_iff [Fintype ι] (η : ℝ≥0∞) {I : Type*} (Q : I → Set (ι → ℝ)) :
    IsSparseSetFamily η Q ↔ ∃ E : I → Set (ι → ℝ), (∀ i, MeasurableSet (E i)) ∧
      (∀ i, E i ⊆ Q i) ∧ Pairwise (Disjoint on E) ∧ ∀ i, η * volume (Q i) ≤ volume (E i) :=
  Iff.rfl

/-- Sparseness is antitone in `η`. -/
theorem IsSparseSetFamily.mono_eta [Fintype ι] {η₁ η₂ : ℝ≥0∞} {I : Type*} {Q : I → Set (ι → ℝ)}
    (h : IsSparseSetFamily η₂ Q) (hη : η₁ ≤ η₂) : IsSparseSetFamily η₁ Q :=
  let ⟨E, hm, hs, hd, hv⟩ := h; ⟨E, hm, hs, hd, fun i ↦ (mul_le_mul_left hη _).trans (hv i)⟩

/-- Subfamilies extracted along an injective map preserve `η`-sparseness. -/
theorem IsSparseSetFamily.comp_injective [Fintype ι] {η : ℝ≥0∞} {I J : Type*}
    {Q : I → Set (ι → ℝ)} (h : IsSparseSetFamily η Q) {f : J → I} (hf : Function.Injective f) :
    IsSparseSetFamily η (Q ∘ f) :=
  let ⟨E, hm, hs, hd, hv⟩ := h
  ⟨E ∘ f, fun j ↦ hm (f j), fun j ↦ hs (f j), fun _ _ hne ↦ hd (hf.ne hne), fun j ↦ hv (f j)⟩

/-- Every pairwise disjoint family of measurable sets is `η`-sparse for any `η ≤ 1`. -/
theorem IsSparseSetFamily.of_pairwise_disjoint [Fintype ι] {η : ℝ≥0∞} {I : Type*}
    {Q : I → Set (ι → ℝ)} (hmeas : ∀ i, MeasurableSet (Q i))
    (hdisj : Pairwise (Disjoint on Q)) (hη : η ≤ 1) : IsSparseSetFamily η Q :=
  ⟨Q, hmeas, fun _ ↦ Subset.rfl, hdisj, fun _ ↦ mul_le_of_le_one_left' hη⟩

/-- An `η`-sparse family of dyadic subcubes of `axisCube c L`, parameterized by `ℕ → Option _`. -/
@[expose] def IsSparseSubcubeFamily [Fintype ι] (c : ι → ℝ) (L : ℝ) (η : ℝ≥0∞)
    (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) : Prop :=
  IsSparseSetFamily η fun n ↦ (𝒬 n).elim ∅ (dyadicSubcubeOfIdx c L)

lemma isSparseSubcubeFamily_def [Fintype ι] (c : ι → ℝ) (L : ℝ) (η : ℝ≥0∞)
    (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) :
    IsSparseSubcubeFamily c L η 𝒬 =
      IsSparseSetFamily η (fun n ↦ (𝒬 n).elim ∅ (dyadicSubcubeOfIdx c L)) := rfl

lemma isSparseSubcubeFamily_iff [Fintype ι] (c : ι → ℝ) (L : ℝ) (η : ℝ≥0∞)
    (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) :
    IsSparseSubcubeFamily c L η 𝒬 ↔
      IsSparseSetFamily η (fun n ↦ (𝒬 n).elim ∅ (dyadicSubcubeOfIdx c L)) := Iff.rfl

theorem IsSparseSubcubeFamily.mono_eta [Fintype ι] {c : ι → ℝ} {L : ℝ} {η₁ η₂ : ℝ≥0∞}
    {𝒬 : ℕ → Option (DyadicSubcubeIdx ι)} (h : IsSparseSubcubeFamily c L η₂ 𝒬) (hη : η₁ ≤ η₂) :
    IsSparseSubcubeFamily c L η₁ 𝒬 :=
  IsSparseSetFamily.mono_eta h hη

/-- A packing of dyadic subcubes of `axisCube c L` (pairwise disjoint on `some` entries). -/
@[expose] def IsPackingSubcubeFamily (c : ι → ℝ) (L : ℝ)
    (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) : Prop :=
  Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ (dyadicSubcubeOfIdx c L))

lemma isPackingSubcubeFamily_def (c : ι → ℝ) (L : ℝ) (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) :
    IsPackingSubcubeFamily c L 𝒬 =
      Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ (dyadicSubcubeOfIdx c L)) := rfl

lemma isPackingSubcubeFamily_iff (c : ι → ℝ) (L : ℝ) (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) :
    IsPackingSubcubeFamily c L 𝒬 ↔
      Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ (dyadicSubcubeOfIdx c L)) := Iff.rfl

/-- An `η`-sparse family of whole-space dyadic cubes in `ι → ℝ`. -/
@[expose] def IsSparseDyadicFamily [Fintype ι] (η : ℝ≥0∞)
    (𝒬 : ℕ → Option (DyadicCubeIdx ι)) : Prop :=
  IsSparseSetFamily η fun n ↦ (𝒬 n).elim ∅ dyadicCubeOfIdx

lemma isSparseDyadicFamily_def [Fintype ι] (η : ℝ≥0∞) (𝒬 : ℕ → Option (DyadicCubeIdx ι)) :
    IsSparseDyadicFamily η 𝒬 = IsSparseSetFamily η (fun n ↦ (𝒬 n).elim ∅ dyadicCubeOfIdx) := rfl

lemma isSparseDyadicFamily_iff [Fintype ι] (η : ℝ≥0∞) (𝒬 : ℕ → Option (DyadicCubeIdx ι)) :
    IsSparseDyadicFamily η 𝒬 ↔ IsSparseSetFamily η (fun n ↦ (𝒬 n).elim ∅ dyadicCubeOfIdx) :=
  Iff.rfl

theorem IsSparseDyadicFamily.mono_eta [Fintype ι] {η₁ η₂ : ℝ≥0∞}
    {𝒬 : ℕ → Option (DyadicCubeIdx ι)} (h : IsSparseDyadicFamily η₂ 𝒬) (hη : η₁ ≤ η₂) :
    IsSparseDyadicFamily η₁ 𝒬 :=
  IsSparseSetFamily.mono_eta h hη

/-- A packing of whole-space dyadic cubes in `ι → ℝ` (pairwise disjoint on `some` entries). -/
@[expose] def IsPackingDyadicFamily (𝒬 : ℕ → Option (DyadicCubeIdx ι)) : Prop :=
  Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ dyadicCubeOfIdx)

lemma isPackingDyadicFamily_def (𝒬 : ℕ → Option (DyadicCubeIdx ι)) :
    IsPackingDyadicFamily 𝒬 = Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ dyadicCubeOfIdx) := rfl

lemma isPackingDyadicFamily_iff (𝒬 : ℕ → Option (DyadicCubeIdx ι)) :
    IsPackingDyadicFamily 𝒬 ↔ Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ dyadicCubeOfIdx) :=
  Iff.rfl

/-- Every packing of dyadic subcubes is `η`-sparse for any `η ≤ 1` (in particular `η = 1 / 2`). -/
theorem IsPackingSubcubeFamily.isSparse [Fintype ι] {c : ι → ℝ} {L : ℝ} {η : ℝ≥0∞}
    {𝒬 : ℕ → Option (DyadicSubcubeIdx ι)} (h𝒬 : IsPackingSubcubeFamily c L 𝒬) (hη : η ≤ 1) :
    IsSparseSubcubeFamily c L η 𝒬 :=
  IsSparseSetFamily.of_pairwise_disjoint
    (fun n ↦ by cases 𝒬 n <;> simp [measurableSet_dyadicSubcubeOfIdx]) h𝒬 hη

/-- Every packing of whole-space dyadic cubes is `η`-sparse for any `η ≤ 1`. -/
theorem IsPackingDyadicFamily.isSparse [Fintype ι] {η : ℝ≥0∞}
    {𝒬 : ℕ → Option (DyadicCubeIdx ι)} (h𝒬 : IsPackingDyadicFamily 𝒬) (hη : η ≤ 1) :
    IsSparseDyadicFamily η 𝒬 :=
  IsSparseSetFamily.of_pairwise_disjoint
    (fun n ↦ by cases 𝒬 n <;> simp [measurableSet_dyadicCubeOfIdx]) h𝒬 hη

/-- Masking slots to `none` preserves `η`-sparseness of any `Option`-indexed set family. -/
theorem isSparseSetFamily_option_mask [Fintype ι] {α : Type*} {η : ℝ≥0∞}
    {Q : α → Set (ι → ℝ)} {𝒬 𝒬' : ℕ → Option α}
    (h𝒬 : IsSparseSetFamily η fun n ↦ (𝒬 n).elim ∅ Q)
    (hsub : ∀ n, 𝒬' n = none ∨ 𝒬' n = 𝒬 n) :
    IsSparseSetFamily η fun n ↦ (𝒬' n).elim ∅ Q := by
  obtain ⟨E, hmeas, hEsub, hdisj, hvol⟩ := h𝒬
  refine ⟨fun n ↦ (𝒬' n).elim ∅ fun _ ↦ E n, ?_, ?_, ?_, ?_⟩
  · intro n; dsimp only; cases 𝒬' n <;> simp [hmeas n]
  · intro n; dsimp only; rcases hsub n with h | h
    · simp [h]
    · rw [h]; cases hq : 𝒬 n
      · simp
      · simpa [hq] using hEsub n
  · intro n m hnm; dsimp only [Function.onFun]
    have h := hdisj hnm; cases 𝒬' n <;> cases 𝒬' m <;> simp [h]
  · intro n; dsimp only; rcases hsub n with h | h
    · simp [h]
    · rw [h]; cases hq : 𝒬 n
      · simp
      · simpa [hq] using hvol n

/-- Masking slots to `none` preserves pairwise disjointness of any `Option`-indexed set family. -/
theorem pairwise_disjoint_option_mask {α : Type*} {Q : α → Set (ι → ℝ)}
    {𝒬 𝒬' : ℕ → Option α} (h𝒬 : Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ Q))
    (hsub : ∀ n, 𝒬' n = none ∨ 𝒬' n = 𝒬 n) :
    Pairwise (Disjoint on fun n ↦ (𝒬' n).elim ∅ Q) := by
  intro n m hnm; dsimp only [Function.onFun]
  rcases hsub n with hn | hn <;> rcases hsub m with hm | hm
  · simp [hn, hm]
  · simp [hn]
  · simp [hm]
  · rw [hn, hm]; exact h𝒬 hnm

/-- A singleton `Option`-encoded set family is pairwise disjoint. -/
theorem pairwise_disjoint_option_singleton {α : Type*} (Q : α → Set (ι → ℝ)) (a : α) :
    Pairwise (Disjoint on fun n : ℕ ↦ (if n = 0 then some a else none).elim ∅ Q) := by
  intro n m hnm; dsimp only [Function.onFun]
  by_cases hn : n = 0
  · subst hn; simp [hnm.symm]
  · simp [hn]

/-- A singleton dyadic subcube family is a packing. -/
theorem isPackingSubcubeFamily_singleton (c : ι → ℝ) (L : ℝ) (q₀ : DyadicSubcubeIdx ι) :
    IsPackingSubcubeFamily c L fun n ↦ if n = 0 then some q₀ else none :=
  pairwise_disjoint_option_singleton (dyadicSubcubeOfIdx c L) q₀

/-- A singleton dyadic subcube family is `η`-sparse for every `η ≤ 1`. -/
theorem isSparseSubcubeFamily_singleton [Fintype ι] (c : ι → ℝ) (L : ℝ) {η : ℝ≥0∞}
    (hη : η ≤ 1) (q₀ : DyadicSubcubeIdx ι) :
    IsSparseSubcubeFamily c L η fun n ↦ if n = 0 then some q₀ else none :=
  (isPackingSubcubeFamily_singleton c L q₀).isSparse hη

/-- A singleton whole-space dyadic cube family is a packing. -/
theorem isPackingDyadicFamily_singleton (q₀ : DyadicCubeIdx ι) :
    IsPackingDyadicFamily fun n ↦ if n = 0 then some q₀ else none :=
  pairwise_disjoint_option_singleton dyadicCubeOfIdx q₀

/-- A singleton whole-space dyadic cube family is `η`-sparse for every `η ≤ 1`. -/
theorem isSparseDyadicFamily_singleton [Fintype ι] {η : ℝ≥0∞} (hη : η ≤ 1)
    (q₀ : DyadicCubeIdx ι) :
    IsSparseDyadicFamily η fun n ↦ if n = 0 then some q₀ else none :=
  (isPackingDyadicFamily_singleton q₀).isSparse hη

/-- Encodes a `Finset α` as a sequence `ℕ → Option α` via its duplicate-free list `S.toList`. -/
@[expose] noncomputable def encodeFinset {α : Type*} (S : Finset α) : ℕ → Option α :=
  fun n ↦ S.toList[n]?

lemma encodeFinset_def {α : Type*} (S : Finset α) : encodeFinset S = fun n ↦ S.toList[n]? := rfl

private lemma tsum_list_getElem?_elim {α : Type*} (l : List α) (F : α → ℝ≥0∞) :
    (∑' n : ℕ, l[n]?.elim 0 F) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [tsum_eq_zero_add' CompleteLattice.summable, List.map_cons, List.sum_cons, ← ih]
    simp

/-- Summing a nonnegative extended-real function over `encodeFinset S` recovers `∑ a ∈ S, F a`. -/
theorem tsum_encodeFinset {α : Type*} (S : Finset α) (F : α → ℝ≥0∞) :
    (∑' n, (encodeFinset S n).elim 0 F) = ∑ a ∈ S, F a := by
  classical
  change (∑' n : ℕ, S.toList[n]?.elim 0 F) = _
  rw [tsum_list_getElem?_elim, ← List.sum_toFinset F S.nodup_toList, Finset.toList_toFinset]

/-- Encoding a sparse `Finset` into `ℕ → Option α` preserves `η`-sparseness. -/
theorem isSparseSetFamily_encodeFinset [Fintype ι] {α : Type*} {η : ℝ≥0∞}
    (Q : α → Set (ι → ℝ)) {S : Finset α} (hS : IsSparseSetFamily η fun a : S ↦ Q a.1) :
    IsSparseSetFamily η fun n ↦ (encodeFinset S n).elim ∅ Q := by
  obtain ⟨E, hmeas, hsub, hdisj, hvol⟩ := hS
  refine ⟨fun n ↦
    if h : n < S.toList.length then
      E ⟨S.toList[n], Finset.mem_toList.1 (List.getElem_mem h)⟩
    else ∅, ?_, ?_, ?_, ?_⟩
  · intro n; dsimp only; split_ifs with h
    · exact hmeas _
    · exact MeasurableSet.empty
  · intro n; dsimp only; split_ifs with h
    · simp only [encodeFinset, List.getElem?_eq_getElem h, Option.elim_some]
      exact hsub _
    · simp [encodeFinset, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  · intro n m hnm; dsimp only [Function.onFun]; split_ifs with hn hm
    · exact hdisj fun heq ↦
        hnm ((List.Nodup.getElem_inj_iff S.nodup_toList).1 (congrArg Subtype.val heq))
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  · intro n; dsimp only; split_ifs with h
    · simp only [encodeFinset, List.getElem?_eq_getElem h, Option.elim_some]
      exact hvol ⟨S.toList[n], Finset.mem_toList.1 (List.getElem_mem h)⟩
    · simp [encodeFinset, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Encoding a pairwise disjoint `Finset` into `ℕ → Option α` yields a pairwise disjoint family. -/
theorem pairwise_disjoint_encodeFinset {α : Type*} (Q : α → Set (ι → ℝ)) {S : Finset α}
    (hS : Set.PairwiseDisjoint (S : Set α) Q) :
    Pairwise (Disjoint on fun n ↦ (encodeFinset S n).elim ∅ Q) := by
  intro n m hnm; dsimp only [Function.onFun, encodeFinset]
  by_cases hn : n < S.toList.length
  · by_cases hm : m < S.toList.length
    · simp only [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hm, Option.elim_some]
      exact hS (Finset.mem_toList.1 (List.getElem_mem hn))
        (Finset.mem_toList.1 (List.getElem_mem hm)) fun heq ↦
        hnm ((List.Nodup.getElem_inj_iff S.nodup_toList).1 heq)
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hm)]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)]

/-- Any countable family `g : I → α` can be encoded as `𝒬 : ℕ → Option α` preserving `tsum`,
`iSup`, `η`-sparseness, and pairwise disjointness. -/
theorem exists_option_encoding [Fintype ι] {I α : Type*} [Countable I] (g : I → α) :
    ∃ 𝒬 : ℕ → Option α,
      (∀ F : α → ℝ≥0∞, (∑' n, (𝒬 n).elim 0 F) = ∑' i, F (g i)) ∧
      (∀ F : α → ℝ≥0∞, (⨆ n, (𝒬 n).elim 0 F) = ⨆ i, F (g i)) ∧
      (∀ (η : ℝ≥0∞) (Q : α → Set (ι → ℝ)),
        IsSparseSetFamily η (Q ∘ g) → IsSparseSetFamily η fun n ↦ (𝒬 n).elim ∅ Q) ∧
      (∀ (Q : α → Set (ι → ℝ)),
        Pairwise (Disjoint on Q ∘ g) → Pairwise (Disjoint on fun n ↦ (𝒬 n).elim ∅ Q)) := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat I
  let 𝒬 : ℕ → Option α := fun n ↦ if h : ∃ i, f i = n then some (g h.choose) else none
  have h𝒬_f : ∀ i, 𝒬 (f i) = some (g i) := fun i ↦ by
    have h : ∃ j, f j = f i := ⟨i, rfl⟩
    simp only [𝒬, h, ↓reduceDIte, Option.some.injEq]
    exact congrArg g (hf h.choose_spec)
  have h𝒬_none : ∀ n, n ∉ Set.range f → 𝒬 n = none := fun n hn ↦ by
    have hn' : ¬ ∃ i, f i = n := hn; simp only [𝒬, hn', ↓reduceDIte]
  refine ⟨𝒬, ?_, ?_, ?_, ?_⟩
  · intro F
    have hcomp : (fun i ↦ (𝒬 (f i)).elim 0 F) = fun i ↦ F (g i) :=
      funext fun i ↦ by simp [h𝒬_f i]
    rw [← hcomp]
    exact (hf.tsum_eq fun n hn ↦ by by_contra h; exact hn (by simp [h𝒬_none n h])).symm
  · intro F
    refine le_antisymm (iSup_le fun n ↦ ?_)
      (iSup_le fun i ↦ by simpa [h𝒬_f i] using le_iSup (fun n ↦ (𝒬 n).elim 0 F) (f i))
    by_cases h : ∃ i, f i = n
    · obtain ⟨i, rfl⟩ := h; simpa [h𝒬_f i] using le_iSup (fun j ↦ F (g j)) i
    · simp [h𝒬_none n h]
  · intro η Q ⟨E, hmeas, hsub, hdisj, hvol⟩
    refine ⟨fun n ↦ if h : ∃ i, f i = n then E h.choose else ∅, ?_, ?_, ?_, ?_⟩
    · intro n; dsimp only; split_ifs with h
      · exact hmeas _
      · exact MeasurableSet.empty
    · intro n; dsimp only; by_cases h : ∃ i, f i = n
      · simp only [𝒬, h, ↓reduceDIte, Option.elim_some]; exact hsub _
      · simp [𝒬, h]
    · intro n m hnm; dsimp only [Function.onFun]; split_ifs with hn hm
      · exact hdisj fun heq ↦ hnm (by rw [← hn.choose_spec, ← hm.choose_spec, heq])
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    · intro n; dsimp only; by_cases h : ∃ i, f i = n
      · simp only [𝒬, h, ↓reduceDIte, Option.elim_some]; exact hvol _
      · simp [𝒬, h]
  · intro Q hdisj n m hnm; dsimp only [Function.onFun, 𝒬]; split_ifs with hn hm
    · simp only [Option.elim_some]
      exact hdisj fun heq ↦ hnm (by rw [← hn.choose_spec, ← hm.choose_spec, heq])
    · simp
    · simp
    · simp

end SparseFamilies

/-! ### Section 4: Non-Vacuity and Non-Tautology Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma half_le_one_ennreal : (1 / 2 : ℝ≥0∞) ≤ 1 := by
  rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two

private lemma not_isSparseSetFamily_three_unit {Q : ℕ → Set (Fin 2 → ℝ)}
    (h0 : Q 0 = axisCube (0 : Fin 2 → ℝ) 1) (h1 : Q 1 = axisCube (0 : Fin 2 → ℝ) 1)
    (h2 : Q 2 = axisCube (0 : Fin 2 → ℝ) 1) : ¬ IsSparseSetFamily (1 / 2) Q := by
  rintro ⟨E, hmeas, hsub, hdisj, hvol⟩
  have hvolU : volume (axisCube (0 : Fin 2 → ℝ) 1) = 1 := by
    simp [volume_axisCube (0 : Fin 2 → ℝ) zero_le_one]
  have hsum : (1 / 2 : ℝ≥0∞) + 1 / 2 + 1 / 2 ≤ 1 := calc
    (1 / 2 : ℝ≥0∞) + 1 / 2 + 1 / 2
      ≤ volume (E 0) + volume (E 1) + volume (E 2) :=
        add_le_add (add_le_add (by simpa [h0, hvolU] using hvol 0)
          (by simpa [h1, hvolU] using hvol 1)) (by simpa [h2, hvolU] using hvol 2)
    _ = volume (E 0 ∪ E 1 ∪ E 2) := by
        rw [measure_union (disjoint_union_left.2 ⟨hdisj (by decide), hdisj (by decide)⟩)
          (hmeas 2), measure_union (hdisj (by decide)) (hmeas 1)]
    _ ≤ volume (axisCube (0 : Fin 2 → ℝ) 1) := measure_mono <|
        union_subset (union_subset (by simpa [h0] using hsub 0) (by simpa [h1] using hsub 1))
          (by simpa [h2] using hsub 2)
    _ = 1 := hvolU
  rw [ENNReal.add_halves] at hsum
  exact ((ENNReal.lt_add_right ENNReal.one_ne_top (by simp)).trans_le hsum).false

/-- On `Fin 2 → ℝ`, `IsSparseSubcubeFamily` and `IsPackingSubcubeFamily` are neither vacuous nor
tautological. -/
theorem exists_isSparseSubcubeFamily_and_not :
    (∃ 𝒬 : ℕ → Option (DyadicSubcubeIdx (Fin 2)),
      IsPackingSubcubeFamily (0 : Fin 2 → ℝ) 1 𝒬 ∧
        IsSparseSubcubeFamily (0 : Fin 2 → ℝ) 1 (1 / 2) 𝒬) ∧
    (∃ 𝒬 : ℕ → Option (DyadicSubcubeIdx (Fin 2)),
      ¬ IsSparseSubcubeFamily (0 : Fin 2 → ℝ) 1 (1 / 2) 𝒬) := by
  let root : DyadicSubcubeIdx (Fin 2) := ⟨0, fun _ ↦ 0⟩
  have hp :
      IsPackingSubcubeFamily (0 : Fin 2 → ℝ) 1 (fun n ↦ if n = 0 then some root else none) :=
    isPackingSubcubeFamily_singleton (0 : Fin 2 → ℝ) 1 root
  exact ⟨⟨_, hp, hp.isSparse half_le_one_ennreal⟩,
    ⟨fun n ↦ if n < 3 then some root else none,
      not_isSparseSetFamily_three_unit (by simp [root, dyadicSubcubeOfIdx])
        (by simp [root, dyadicSubcubeOfIdx]) (by simp [root, dyadicSubcubeOfIdx])⟩⟩

/-- On `Fin 2 → ℝ`, `IsSparseDyadicFamily` and `IsPackingDyadicFamily` are neither vacuous nor
tautological. -/
theorem exists_isSparseDyadicFamily_and_not :
    (∃ 𝒬 : ℕ → Option (DyadicCubeIdx (Fin 2)),
      IsPackingDyadicFamily 𝒬 ∧ IsSparseDyadicFamily (1 / 2) 𝒬) ∧
    (∃ 𝒬 : ℕ → Option (DyadicCubeIdx (Fin 2)), ¬ IsSparseDyadicFamily (1 / 2) 𝒬) := by
  let root : DyadicCubeIdx (Fin 2) := (0, fun _ ↦ 0)
  have hroot : dyadicCubeOfIdx root = axisCube (0 : Fin 2 → ℝ) 1 := by
    simpa [root, dyadicCubeOfIdx] using
      (dyadicSubcube_unit_eq_dyadicCube (ι := Fin 2) 0 (fun _ ↦ 0)).symm
  have hp : IsPackingDyadicFamily (fun n ↦ if n = 0 then some root else none) :=
    isPackingDyadicFamily_singleton root
  exact ⟨⟨_, hp, hp.isSparse half_le_one_ennreal⟩,
    ⟨fun n ↦ if n < 3 then some root else none,
      not_isSparseSetFamily_three_unit (by simp [hroot]) (by simp [hroot]) (by simp [hroot])⟩⟩

end Witnesses

end

end PaperLib.MeasureTheory
