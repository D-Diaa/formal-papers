module

public import PaperLib.MeasureTheory.Geometric.LinearFormsPacking

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Inhomogeneous Linear-Form Ball Sets, Pairwise Independence, and Dependent Overlap Bounds

Exact Lebesgue measure, exact pairwise independence for linearly independent integer vectors, and
quantitative one-dimensional and $m$-dimensional overlap upper bounds for linearly dependent pairs
of inhomogeneous linear-form ball sets on the unit cube $[0, 1]^{nm}$ (`Fin n × Fin m → ℝ`).

## Main declarations

- **Inhomogeneous linear-form ball sets**: `MeasureTheory.linFormBallSet`,
  `MeasureTheory.linFormBallSet_def`, `MeasureTheory.mem_linFormBallSet`,
  `MeasureTheory.linFormBallSet_subset_Icc`, `MeasureTheory.linFormBallSet_zero_dim`,
  `MeasureTheory.linFormBallSet_eq_empty_of_nonpos`,
  `MeasureTheory.linFormBallSet_eq_linFormResonantSet`, `MeasureTheory.measurableSet_linFormBallSet`
- **Coordinate GCDs and supremum-norm shells**: `MeasureTheory.linFormGcd`,
  `MeasureTheory.linFormGcd_def`, `MeasureTheory.one_le_linFormGcd_iff`,
  `MeasureTheory.one_le_linFormGcd`, `MeasureTheory.linFormGcd_div_eq_one`,
  `MeasureTheory.linFormShellLe`, `MeasureTheory.linFormShellLe_def`,
  `MeasureTheory.mem_linFormShellLe`, `MeasureTheory.linFormShellEq`,
  `MeasureTheory.linFormShellEq_def`, `MeasureTheory.mem_linFormShellEq`,
  `MeasureTheory.filter_linFormShellLe_eq`, `MeasureTheory.card_linFormShellEq_ge`,
  `MeasureTheory.card_linFormShellEq_le`, `MeasureTheory.linFormSupNorm_smul_nat`,
  `MeasureTheory.sum_linFormShellLe_one`
- **Exact measure and pairwise independence**: `MeasureTheory.volume_linFormBallSet_eq`,
  `MeasureTheory.volume_real_linFormBallSet_eq`,
  `MeasureTheory.volume_linFormBallSet_inter_of_det_ne_zero`,
  `MeasureTheory.volume_real_linFormBallSet_inter_of_det_ne_zero`
- **Linearly dependent overlap bounds**: `MeasureTheory.volume_real_oneDim_overlap_le`,
  `MeasureTheory.exists_primitive_proportional_of_dep`,
  `MeasureTheory.volume_real_linFormBallSet_inter_le_of_dep`
- **Concrete evaluations and sharpness**: `MeasureTheory.volume_real_linFormBallSet_two_two_eighth`,
  `MeasureTheory.volume_real_linFormBallSet_inter_basis_two_one`,
  `MeasureTheory.volume_real_linFormBallSet_inter_self_ne_mul`,
  `MeasureTheory.exists_neg_radius_oneDim_overlap_gt_bound`
-/

@[expose] public section

open Filter Finset Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Inhomogeneous Linear-Form Ball Sets, Coordinate GCDs, and Norm Shells -/

section Definitions

/-- Inhomogeneous linear-form ball set in $[0, 1]^{nm}$ for $q \in \mathbb{Z}^n$, shift
$c \in \mathbb{R}^m$, and radius $r \in \mathbb{R}$. -/
def linFormBallSet (n m : ℕ) (q : Fin n → ℤ) (c : Fin m → ℝ) (r : ℝ) : Set (Fin n × Fin m → ℝ) :=
  {x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 |
    ∃ p : Fin m → ℤ, ∀ j : Fin m, |linFormMul q x j + (p j : ℝ) - c j| < r}

/-- Definitional unfolding of `MeasureTheory.linFormBallSet`. -/
theorem linFormBallSet_def (n m : ℕ) (q : Fin n → ℤ) (c : Fin m → ℝ) (r : ℝ) :
    linFormBallSet n m q c r = {x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 |
      ∃ p : Fin m → ℤ, ∀ j : Fin m, |linFormMul q x j + (p j : ℝ) - c j| < r} := rfl

@[simp, grind =]
theorem mem_linFormBallSet {n m : ℕ} {q : Fin n → ℤ} {c : Fin m → ℝ} {r : ℝ}
    {x : Fin n × Fin m → ℝ} :
    x ∈ linFormBallSet n m q c r ↔ x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∧
      ∃ p : Fin m → ℤ, ∀ j : Fin m, |linFormMul q x j + (p j : ℝ) - c j| < r := Iff.rfl

/-- Every `MeasureTheory.linFormBallSet` is contained in the unit cube $[0, 1]^{nm}$. -/
theorem linFormBallSet_subset_Icc (n m : ℕ) (q : Fin n → ℤ) (c : Fin m → ℝ) (r : ℝ) :
    linFormBallSet n m q c r ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 := fun _ hx ↦ hx.1

/-- In target dimension $m = 0$, the vacuous coordinate condition makes `linFormBallSet` equal to
the full unit cube $[0, 1]^{n \times 0}$. -/
theorem linFormBallSet_zero_dim (n : ℕ) (q : Fin n → ℤ) (c : Fin 0 → ℝ) (r : ℝ) :
    linFormBallSet n 0 q c r = Set.Icc (0 : Fin n × Fin 0 → ℝ) 1 := by
  ext x; simp only [mem_linFormBallSet, and_iff_left_iff_imp]
  exact fun _ ↦ ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- When $m \neq 0$ and $r \le 0$, `linFormBallSet n m q c r` is empty. -/
theorem linFormBallSet_eq_empty_of_nonpos {n m : ℕ} (hm : m ≠ 0) (q : Fin n → ℤ)
    (c : Fin m → ℝ) {r : ℝ} (hr : r ≤ 0) : linFormBallSet n m q c r = ∅ := by
  ext x; simp only [mem_linFormBallSet, mem_empty_iff_false, iff_false, not_and, not_exists]
  exact fun _ p hp ↦ (abs_nonneg _).not_gt ((hp ⟨0, Nat.pos_of_ne_zero hm⟩).trans_le hr)

/-- Bridge identifying `MeasureTheory.linFormBallSet` with `MeasureTheory.linFormResonantSet` of an
open torus ball when $0 < r$. -/
theorem linFormBallSet_eq_linFormResonantSet {n m : ℕ} (q : Fin n → ℤ) (c : Fin m → ℝ)
    {r : ℝ} (hr : 0 < r) :
    linFormBallSet n m q c r = linFormResonantSet n m q
        (Metric.ball (fun j : Fin m ↦ (c j : UnitAddCircle)) r) := by
  ext x; simp only [mem_linFormBallSet, mem_linFormResonantSet_iff, Metric.mem_ball,
    dist_pi_lt_iff hr, linFormTorusProj_apply]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ j ↦ ?_, fun h ↦ ?_⟩
  · refine dist_addCircle_lt_of_abs_sub_lt (p := -p j) ?_
    rw [show linFormMul q x j - (c j + ((-p j : ℤ) : ℝ)) =
      linFormMul q x j + (p j : ℝ) - c j by push_cast; ring]; exact hp j
  · choose p hp using fun j ↦ exists_int_abs_sub_lt_of_dist_addCircle_lt (h j)
    refine ⟨fun j ↦ -p j, fun j ↦ ?_⟩
    rw [show linFormMul q x j + ((-p j : ℤ) : ℝ) - c j =
      linFormMul q x j - (c j + (p j : ℝ)) by push_cast; ring]; exact hp j

/-- Measurability of `MeasureTheory.linFormBallSet` for all parameters. -/
theorem measurableSet_linFormBallSet (n m : ℕ) (q : Fin n → ℤ) (c : Fin m → ℝ) (r : ℝ) :
    MeasurableSet (linFormBallSet n m q c r) := by
  rcases lt_or_ge 0 r with hr | hr
  · rw [linFormBallSet_eq_linFormResonantSet q c hr]
    exact measurableSet_linFormResonantSet q Metric.isOpen_ball.measurableSet
  · rcases eq_or_ne m 0 with rfl | hm
    · rw [linFormBallSet_zero_dim]; exact measurableSet_Icc
    · rw [linFormBallSet_eq_empty_of_nonpos hm q c hr]; exact MeasurableSet.empty

/-- Coordinate greatest common divisor $\gcd_{i} |q_i|$ of an integer vector
$q \in \mathbb{Z}^n$. -/
def linFormGcd {n : ℕ} (q : Fin n → ℤ) : ℕ := Finset.univ.gcd fun i ↦ (q i).natAbs

/-- Definitional unfolding of `MeasureTheory.linFormGcd`. -/
theorem linFormGcd_def {n : ℕ} (q : Fin n → ℤ) :
    linFormGcd q = Finset.univ.gcd fun i ↦ (q i).natAbs := rfl

@[simp] theorem linFormGcd_zero (n : ℕ) : linFormGcd (0 : Fin n → ℤ) = 0 := by
  simp [linFormGcd_def, Finset.gcd_eq_zero_iff]

@[simp, grind =] theorem linFormGcd_eq_zero_iff {n : ℕ} {q : Fin n → ℤ} :
    linFormGcd q = 0 ↔ q = 0 := by simp [linFormGcd_def, Finset.gcd_eq_zero_iff, funext_iff]

/-- Equivalence between `1 ≤ linFormGcd q` and `q ≠ 0`. -/
theorem one_le_linFormGcd_iff {n : ℕ} {q : Fin n → ℤ} : 1 ≤ linFormGcd q ↔ q ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, linFormGcd_eq_zero_iff]

/-- Every nonzero integer vector has positive coordinate greatest common divisor. -/
theorem one_le_linFormGcd {n : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) : 1 ≤ linFormGcd q :=
  one_le_linFormGcd_iff.mpr hq

/-- Coordinatewise divisibility `linFormGcd q ∣ (q i).natAbs`. -/
theorem linFormGcd_dvd_natAbs {n : ℕ} (q : Fin n → ℤ) (i : Fin n) :
    linFormGcd q ∣ (q i).natAbs := gcd_dvd (mem_univ i)

/-- Divisibility `linFormGcd q ∣ linFormSupNorm q` whenever `1 ≤ n`. -/
theorem linFormGcd_dvd_linFormSupNorm {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℤ) :
    linFormGcd q ∣ linFormSupNorm q := by
  obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm hn q; exact hi₀ ▸ linFormGcd_dvd_natAbs q i₀

/-- In dimension $n = 1$, `linFormGcd q` equals `|q 0|`. -/
theorem linFormGcd_fin_one (q : Fin 1 → ℤ) : linFormGcd q = (q 0).natAbs := by
  rw [linFormGcd_def, show (Finset.univ : Finset (Fin 1)) = {0} by decide]; simp

/-- In dimension $n = 2$, `linFormGcd q` equals `Nat.gcd |q 0| |q 1|`. -/
theorem linFormGcd_fin_two (q : Fin 2 → ℤ) :
    linFormGcd q = Nat.gcd (q 0).natAbs (q 1).natAbs := by
  rw [linFormGcd_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    gcd_insert, gcd_singleton]; simp only [normalize_eq]; rfl

/-- Dividing a vector `q` with `linFormGcd q = s ≥ 1` by `s` yields a primitive vector. -/
theorem linFormGcd_div_eq_one {n : ℕ} {q : Fin n → ℤ} {s : ℕ} (hs : 1 ≤ s)
    (hgs : linFormGcd q = s) : linFormGcd (fun i ↦ q i / (s : ℤ)) = 1 := by
  rw [linFormGcd_def] at hgs ⊢
  have hmul : ∀ i, (s : ℤ) * (q i / (s : ℤ)) = q i := fun i ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (hgs ▸ gcd_dvd (mem_univ i)))
  have h1 : (Finset.univ.gcd fun i ↦ s * (q i / (s : ℤ)).natAbs) =
      s * (Finset.univ.gcd fun i ↦ (q i / (s : ℤ)).natAbs) := by
    simpa [normalize_eq] using
      (gcd_mul_left (s := Finset.univ) (f := fun i ↦ (q i / (s : ℤ)).natAbs) (a := s))
  have h2 : s * (Finset.univ.gcd fun i ↦ (q i / (s : ℤ)).natAbs) = s := by
    rw [← h1]
    exact (gcd_congr rfl fun i _ ↦ by
      calc s * (q i / (s : ℤ)).natAbs = (s : ℤ).natAbs * (q i / (s : ℤ)).natAbs := by simp
        _ = ((s : ℤ) * (q i / (s : ℤ))).natAbs := (Int.natAbs_mul _ _).symm
        _ = (q i).natAbs := by rw [hmul i]).trans hgs
  exact Nat.eq_of_mul_eq_mul_left hs (by simpa using h2)

/-- Punctured integer box of all nonzero `q : Fin n → ℤ` with `linFormSupNorm q ≤ Q`. -/
def linFormShellLe (n Q : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter
    fun q ↦ 1 ≤ linFormSupNorm q

/-- Definitional unfolding of `MeasureTheory.linFormShellLe`. -/
theorem linFormShellLe_def (n Q : ℕ) :
    linFormShellLe n Q = (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter
      fun q ↦ 1 ≤ linFormSupNorm q := rfl

@[simp, grind =]
theorem mem_linFormShellLe {n Q : ℕ} {q : Fin n → ℤ} :
    q ∈ linFormShellLe n Q ↔ 1 ≤ linFormSupNorm q ∧ linFormSupNorm q ≤ Q := by
  simp only [linFormShellLe_def, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hbox, h1⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, hle⟩ ↦ ⟨fun i ↦ ?_, h1⟩⟩
  · rw [linFormSupNorm_def]
    exact Finset.sup_le fun i _ ↦ by
      have h := abs_le.mpr (hbox i); rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  · refine abs_le.mp ?_; rw [Int.abs_eq_natAbs]
    exact_mod_cast (natAbs_le_linFormSupNorm q i).trans hle

/-- Exact supremum-norm shell of all `q : Fin n → ℤ` with `linFormSupNorm q = k`. -/
def linFormShellEq (n k : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    fun q ↦ linFormSupNorm q = k

/-- Definitional unfolding of `MeasureTheory.linFormShellEq`. -/
theorem linFormShellEq_def (n k : ℕ) :
    linFormShellEq n k = (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
      fun q ↦ linFormSupNorm q = k := rfl

@[simp, grind =]
theorem mem_linFormShellEq {n k : ℕ} {q : Fin n → ℤ} :
    q ∈ linFormShellEq n k ↔ linFormSupNorm q = k := by
  simp only [linFormShellEq_def, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h i; refine abs_le.mp ?_; rw [Int.abs_eq_natAbs]
  exact_mod_cast (natAbs_le_linFormSupNorm q i).trans_eq h

/-- Filtering `linFormShellLe n Q` to vectors of supremum norm $k \in [1, Q]$ yields
`linFormShellEq n k`. -/
theorem filter_linFormShellLe_eq {n Q k : ℕ} (hk : k ∈ Finset.Icc 1 Q) :
    (linFormShellLe n Q).filter (fun q ↦ linFormSupNorm q = k) = linFormShellEq n k := by
  ext q; simp only [mem_filter, mem_linFormShellLe, mem_linFormShellEq]
  exact ⟨And.right, fun h ↦ ⟨⟨h.symm ▸ (Finset.mem_Icc.mp hk).1,
    h.symm ▸ (Finset.mem_Icc.mp hk).2⟩, h⟩⟩

/-- Lower bound $k^{n - 1} \le |\{q \in \mathbb{Z}^n : |q|_\infty = k\}|$ for $n \ge 1$. -/
theorem card_linFormShellEq_ge {n k : ℕ} (hn : 1 ≤ n) :
    (k : ℝ) ^ (n - 1) ≤ ((linFormShellEq n k).card : ℝ) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let f : ({i : Fin n // i ≠ i₀} → Fin k) → (Fin n → ℤ) := fun a i ↦
    if h : i = i₀ then (k : ℤ) else (a ⟨i, h⟩ : ℤ)
  have hf_inj : Function.Injective f := fun a b hab ↦ funext fun ⟨i, hi⟩ ↦ by
    have h := congrFun hab i; simp only [f, hi, ↓reduceDIte] at h
    exact Fin.ext (by exact_mod_cast h)
  have hf_sub : Finset.univ.image f ⊆ linFormShellEq n k := fun q hq ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq; rw [mem_linFormShellEq, linFormSupNorm_def]
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_)
      (le_trans (by simp [f]) (le_sup (f := fun i ↦ (f a i).natAbs) (mem_univ i₀)))
    dsimp only [f]; split_ifs
    · simp
    · exact (a ⟨i, _⟩).isLt.le
  have hcard : k ^ (n - 1) ≤ (linFormShellEq n k).card := by
    have hpow : Fintype.card ({i : Fin n // i ≠ i₀} → Fin k) = k ^ (n - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    rw [← hpow, ← card_univ, ← Finset.card_image_of_injective _ hf_inj]
    exact Finset.card_le_card hf_sub
  exact_mod_cast hcard

/-- Upper bound $|\{q \in \mathbb{Z}^n : |q|_\infty = k\}| \le 2 n \cdot 3^{n - 1} k^{n - 1}$ for
$k \ge 1$. -/
theorem card_linFormShellEq_le {n k : ℕ} (hk : 1 ≤ k) :
    ((linFormShellEq n k).card : ℝ) ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (n - 1)) * (k : ℝ) ^ (n - 1) := by
  classical
  let face : Fin n → Finset (Fin n → ℤ) := fun i₀ ↦ Fintype.piFinset fun j ↦
    if j = i₀ then ({-(k : ℤ), (k : ℤ)} : Finset ℤ) else Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hsub : linFormShellEq n k ⊆ Finset.univ.biUnion face := fun q hq ↦ by
    rw [mem_linFormShellEq] at hq
    have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; simp [linFormSupNorm_def] at hq; omega
    obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm hn q
    refine mem_biUnion.mpr ⟨i₀, mem_univ _, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    split_ifs with hji
    · subst hji; rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (q j) with h | h <;> omega
    · refine Finset.mem_Icc.mpr (abs_le.mp ?_); rw [Int.abs_eq_natAbs]
      exact_mod_cast (natAbs_le_linFormSupNorm q j).trans_eq hq
  have hface : ∀ i₀ : Fin n, ((face i₀).card : ℝ) ≤ 2 * (3 * (k : ℝ)) ^ (n - 1) := fun i₀ ↦ by
    dsimp only [face]; rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, prod_ite, filter_eq', Finset.mem_univ, ↓reduceIte,
      prod_const, Finset.card_singleton, pow_one, Nat.cast_mul, Nat.cast_pow, filter_ne',
      card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hpair : ((({-(k : ℤ), (k : ℤ)} : Finset ℤ).card : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast card_insert_le (-(k : ℤ)) {(k : ℤ)}
    have hicc : ((Finset.Icc (-(k : ℤ)) (k : ℤ)).card : ℝ) ≤ 3 * (k : ℝ) := by
      rw [Int.card_Icc, show ((((k : ℤ) + 1 - -(k : ℤ)).toNat : ℕ) : ℝ) = 2 * (k : ℝ) + 1 by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ (k : ℤ) + 1 - -(k : ℤ))).trans
          (by ring : (k : ℤ) + 1 - -(k : ℤ) = 2 * (k : ℤ) + 1)]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact mul_le_mul hpair (pow_le_pow_left₀ (Nat.cast_nonneg _) hicc (n - 1))
      (by positivity) zero_le_two
  calc ((linFormShellEq n k).card : ℝ) ≤ ∑ i₀ : Fin n, ((face i₀).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (n - 1)) * (k : ℝ) ^ (n - 1) :=
        (sum_le_sum fun i₀ _ ↦ hface i₀).trans_eq (by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring)

/-- Homogeneity of `linFormSupNorm` under natural-number scalar multiplication. -/
theorem linFormSupNorm_smul_nat {n : ℕ} (s : ℕ) (v : Fin n → ℤ) :
    linFormSupNorm (fun i ↦ (s : ℤ) * v i) = s * linFormSupNorm v := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [linFormSupNorm_def]
  refine le_antisymm (Finset.sup_le fun i _ ↦ by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left s (natAbs_le_linFormSupNorm v i)) ?_
  obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm (Nat.pos_of_ne_zero hn) v
  rw [← hi₀, ← Int.natAbs_natCast s, ← Int.natAbs_mul]
  exact natAbs_le_linFormSupNorm (fun i ↦ (s : ℤ) * v i) i₀

/-- In dimension $n = 1$, `linFormSupNorm q` equals `|q 0|`. -/
theorem linFormSupNorm_fin_one (q : Fin 1 → ℤ) : linFormSupNorm q = (q 0).natAbs := by
  rw [linFormSupNorm_def, show (Finset.univ : Finset (Fin 1)) = {0} by decide]; simp

/-- In dimension $n = 2$, `linFormSupNorm q` equals `max |q 0| |q 1|`. -/
theorem linFormSupNorm_fin_two (q : Fin 2 → ℤ) :
    linFormSupNorm q = max (q 0).natAbs (q 1).natAbs := by
  rw [linFormSupNorm_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; simp

/-- Summing an even function of `q 0` over the one-dimensional punctured box `linFormShellLe 1 Q`
doubles the sum over $k \in [1, Q]$. -/
theorem sum_linFormShellLe_one {Q : ℕ} (f : ℕ → ℝ) :
    ∑ q ∈ linFormShellLe 1 Q, f (q 0).natAbs = 2 * ∑ k ∈ Finset.Icc 1 Q, f k := by
  let posM : ℕ → (Fin 1 → ℤ) := fun k _ ↦ (k : ℤ); let negM : ℕ → (Fin 1 → ℤ) := fun k _ ↦ -(k : ℤ)
  have hS_eq : linFormShellLe 1 Q =
      (Finset.Icc 1 Q).image posM ∪ (Finset.Icc 1 Q).image negM := by
    ext q; simp only [mem_linFormShellLe, linFormSupNorm_fin_one, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hq; rcases Int.natAbs_eq (q 0) with h | h
      · exact Or.inl ⟨(q 0).natAbs, hq, funext fun i ↦ by rw [Fin.eq_zero i]; exact h.symm⟩
      · exact Or.inr ⟨(q 0).natAbs, hq, funext fun i ↦ by rw [Fin.eq_zero i]; linarith⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> simpa [posM, negM] using hk
  have hdisj : Disjoint ((Finset.Icc 1 Q).image posM) ((Finset.Icc 1 Q).image negM) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp h2
    have := congrFun hEq 0; simp only [posM, negM] at this
    have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1; omega
  rw [hS_eq, sum_union hdisj, sum_image fun a _ b _ h ↦ by
      have := congrFun h 0; dsimp only [posM] at this; exact_mod_cast this,
    sum_image fun a _ b _ h ↦ by
      have := congrFun h 0; dsimp only [negM] at this; omega]
  simp only [posM, negM, Int.natAbs_neg, Int.natAbs_natCast]; ring

end Definitions

/-! ### Torus Haar-Measure Lifting, Exact Measure, and Pairwise Independence -/

section ExactMeasureAndIndependence
private lemma measurePreserving_torusProjCube (n m : ℕ) :
    MeasurePreserving (fun (x : Fin n × Fin m → ℝ) k ↦ (x k : UnitAddCircle))
      (volume.restrict (Set.Icc (0 : Fin n × Fin m → ℝ) 1))
      (volume : Measure (Fin n × Fin m → UnitAddCircle)) := by
  rw [(Set.pi_univ_Icc (0 : Fin n × Fin m → ℝ) 1).symm, volume_pi, Measure.restrict_pi_pi]
  refine measurePreserving_pi _ _ fun _ ↦ ?_
  rw [← restrict_Ioc_eq_restrict_Icc]; simpa [zero_add] using UnitAddCircle.measurePreserving_mk 0

private def torusLinFormHom {n m : ℕ} (q : Fin n → ℤ) :
    (Fin n × Fin m → UnitAddCircle) →+ (Fin m → UnitAddCircle) where
  toFun u j := ∑ i : Fin n, q i • u (i, j)
  map_zero' := by ext j; simp
  map_add' u v := by ext j; simp [smul_add, sum_add_distrib]

private lemma continuous_torusLinFormHom {n m : ℕ} (q : Fin n → ℤ) :
    Continuous (torusLinFormHom (n := n) (m := m) q) :=
  continuous_pi fun j ↦ by
    change Continuous fun u : Fin n × Fin m → UnitAddCircle ↦ ∑ i : Fin n, q i • u (i, j); fun_prop

private lemma torusLinFormHom_comp_coe {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) :
    torusLinFormHom q (fun k ↦ (x k : UnitAddCircle)) = linFormTorusProj q x := by
  ext j; simp only [torusLinFormHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    linFormTorusProj_apply, linFormMul_apply]
  simp_rw [show ∀ i : Fin n, q i • (x (i, j) : UnitAddCircle) =
    (((q i : ℝ) * x (i, j) : ℝ) : UnitAddCircle) from fun i ↦ by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun i ↦ (q i : ℝ) * x (i, j)) Finset.univ).symm

private lemma torusLinFormHom_surjective {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) :
    Function.Surjective (torusLinFormHom (n := n) (m := m) q) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hq; have hi₀R : (q i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
  intro y; choose yR hyR using fun j ↦ QuotientAddGroup.mk_surjective (y j)
  classical
  refine ⟨fun (i, j) ↦ if i = i₀ then ((yR j / (q i₀ : ℝ) : ℝ) : UnitAddCircle) else 0, ?_⟩
  ext j; simp only [torusLinFormHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [sum_eq_single i₀]
  · simp only [↓reduceIte]
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hi₀R, hyR j]
  · intro i _ hi; simp [hi]
  · intro h; exact (h (mem_univ i₀)).elim

private lemma volume_univ_pi_unitAddCircle (ι : Type*) [Fintype ι] :
    volume (Set.univ : Set (ι → UnitAddCircle)) = 1 := by
  rw [show (Set.univ : Set (ι → UnitAddCircle)) = Set.pi Set.univ fun _ ↦ Set.univ by ext; simp,
    volume_pi_pi]; simp

private lemma volume_unitAddCircle_ball (c : UnitAddCircle) (r : ℝ) :
    volume (Metric.ball c r) = ENNReal.ofReal (min (2 * r) 1) := by
  rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall, min_comm]

private lemma volume_linFormResonantSet_eq {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0)
    {B : Set (Fin m → UnitAddCircle)} (hB : MeasurableSet B) :
    volume (linFormResonantSet n m q B) = volume B := by
  have hmp : MeasurePreserving (linFormTorusProj (n := n) (m := m) q)
      (volume.restrict (Set.Icc (0 : Fin n × Fin m → ℝ) 1)) volume := by
    rw [show (linFormTorusProj (n := n) (m := m) q) =
        torusLinFormHom q ∘ (fun (x : Fin n × Fin m → ℝ) k ↦ (x k : UnitAddCircle)) from
      funext fun x ↦ (torusLinFormHom_comp_coe q x).symm]
    exact (AddMonoidHom.measurePreserving (continuous_torusLinFormHom q)
      (torusLinFormHom_surjective hq)
      (by rw [volume_univ_pi_unitAddCircle, volume_univ_pi_unitAddCircle])).comp
      (measurePreserving_torusProjCube n m)
  rw [linFormResonantSet_def, Set.inter_comm,
    ← Measure.restrict_apply (hB.preimage (measurable_linFormTorusProj q))]
  exact hmp.measure_preimage hB.nullMeasurableSet

/-- Exact Lebesgue measure of `MeasureTheory.linFormBallSet`: for $q \neq 0$, $c \in \mathbb{R}^m$,
and $0 \le r$, the measure equals $\min(2r, 1)^m$. -/
theorem volume_linFormBallSet_eq {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0)
    (c : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (linFormBallSet n m q c r) = ENNReal.ofReal ((min (2 * r) 1) ^ m) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rcases eq_or_ne m 0 with rfl | hm
    · rw [linFormBallSet_zero_dim, volume_Icc_zero_one]; simp
    · rw [linFormBallSet_eq_empty_of_nonpos hm q c le_rfl, measure_empty, mul_zero,
        min_eq_left zero_le_one, zero_pow hm, ENNReal.ofReal_zero]
  · rw [linFormBallSet_eq_linFormResonantSet q c hr_pos,
      volume_linFormResonantSet_eq hq Metric.isOpen_ball.measurableSet,
      show Metric.ball (fun j : Fin m ↦ (c j : UnitAddCircle)) r =
        Set.pi Set.univ fun j : Fin m ↦ Metric.ball (c j : UnitAddCircle) r by
        ext u; simp [Metric.mem_ball, dist_pi_lt_iff hr_pos],
      volume_pi_pi, prod_congr rfl fun j _ ↦ volume_unitAddCircle_ball (c j : UnitAddCircle) r,
      prod_const, card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (le_min (by positivity) zero_le_one)]

/-- Real-measure form of `MeasureTheory.volume_linFormBallSet_eq`. -/
theorem volume_real_linFormBallSet_eq {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0)
    (c : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (linFormBallSet n m q c r) = (min (2 * r) 1) ^ m := by
  rw [Measure.real_def, volume_linFormBallSet_eq hq c hr,
    ENNReal.toReal_ofReal (pow_nonneg (le_min (by positivity) zero_le_one) m)]

private def torusLinFormPairHom {n m : ℕ} (q₁ q₂ : Fin n → ℤ) :
    (Fin n × Fin m → UnitAddCircle) →+ (Fin 2 × Fin m → UnitAddCircle) where
  toFun u k := if k.1 = 0 then torusLinFormHom q₁ u k.2 else torusLinFormHom q₂ u k.2
  map_zero' := by ext k; simp
  map_add' u v := by ext ⟨b, j⟩; fin_cases b <;> simp [torusLinFormHom, sum_add_distrib]

private lemma continuous_torusLinFormPairHom {n m : ℕ} (q₁ q₂ : Fin n → ℤ) :
    Continuous (torusLinFormPairHom (n := n) (m := m) q₁ q₂) :=
  continuous_pi fun ⟨b, j⟩ ↦ by
    change Continuous fun u ↦ if b = 0 then torusLinFormHom q₁ u j else torusLinFormHom q₂ u j
    split_ifs
    · exact (continuous_apply j).comp (continuous_torusLinFormHom q₁)
    · exact (continuous_apply j).comp (continuous_torusLinFormHom q₂)

private lemma torusLinFormPairHom_surjective {n m : ℕ} {q₁ q₂ : Fin n → ℤ}
    (hdet : ∃ i₁ i₂ : Fin n, q₁ i₁ * q₂ i₂ - q₁ i₂ * q₂ i₁ ≠ 0) :
    Function.Surjective (torusLinFormPairHom (n := n) (m := m) q₁ q₂) := by
  obtain ⟨i₁, i₂, hdet_ne⟩ := hdet; have hi_ne : i₁ ≠ i₂ := fun h ↦ hdet_ne (by subst h; ring)
  set D : ℝ := (q₁ i₁ : ℝ) * (q₂ i₂ : ℝ) - (q₁ i₂ : ℝ) * (q₂ i₁ : ℝ)
  have hD : D ≠ 0 := by simpa [D] using Int.cast_ne_zero (α := ℝ).mpr hdet_ne
  intro y; choose yR hyR using fun k ↦ QuotientAddGroup.mk_surjective (y k)
  classical
  let u₁ : Fin m → ℝ := fun j ↦ ((q₂ i₂ : ℝ) * yR (0, j) - (q₁ i₂ : ℝ) * yR (1, j)) / D
  let u₂ : Fin m → ℝ := fun j ↦ (-(q₂ i₁ : ℝ) * yR (0, j) + (q₁ i₁ : ℝ) * yR (1, j)) / D
  let x : Fin n × Fin m → ℝ := fun (i, j) ↦ if i = i₁ then u₁ j else if i = i₂ then u₂ j else 0
  have heval : ∀ (q : Fin n → ℤ) (j : Fin m),
      linFormMul q x j = (q i₁ : ℝ) * u₁ j + (q i₂ : ℝ) * u₂ j := fun q j ↦ by
    rw [linFormMul_apply, ← add_sum_erase _ _ (mem_univ i₁),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hi_ne.symm, mem_univ _⟩),
      sum_eq_zero fun i hi ↦ by
        simp [x, (mem_erase.mp (mem_of_mem_erase hi)).1, (mem_erase.mp hi).1],
      add_zero]; simp [x, hi_ne.symm]
  refine ⟨fun k ↦ (x k : UnitAddCircle), ?_⟩
  ext ⟨b, j⟩; fin_cases b
  · change torusLinFormHom q₁ (fun k ↦ (x k : UnitAddCircle)) j = y (0, j)
    rw [torusLinFormHom_comp_coe, linFormTorusProj_apply, heval q₁ j,
      show (q₁ i₁ : ℝ) * u₁ j + (q₁ i₂ : ℝ) * u₂ j = yR (0, j) by
        dsimp only [u₁, u₂]; field_simp [hD]; dsimp only [D]; ring, hyR (0, j)]
  · change torusLinFormHom q₂ (fun k ↦ (x k : UnitAddCircle)) j = y (1, j)
    rw [torusLinFormHom_comp_coe, linFormTorusProj_apply, heval q₂ j,
      show (q₂ i₁ : ℝ) * u₁ j + (q₂ i₂ : ℝ) * u₂ j = yR (1, j) by
        dsimp only [u₁, u₂]; field_simp [hD]; dsimp only [D]; ring, hyR (1, j)]

/-- Exact pairwise independence of `MeasureTheory.linFormBallSet` for linearly independent integer
vectors `q₁, q₂ : Fin n → ℤ` admitting a nonvanishing $2 \times 2$ minor. -/
theorem volume_linFormBallSet_inter_of_det_ne_zero {n m : ℕ} {q₁ q₂ : Fin n → ℤ}
    (hdet : ∃ i₁ i₂ : Fin n, q₁ i₁ * q₂ i₂ - q₁ i₂ * q₂ i₁ ≠ 0)
    (c₁ c₂ : Fin m → ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    volume (linFormBallSet n m q₁ c₁ r₁ ∩ linFormBallSet n m q₂ c₂ r₂) =
      volume (linFormBallSet n m q₁ c₁ r₁) * volume (linFormBallSet n m q₂ c₂ r₂) := by
  have hq₁ : q₁ ≠ 0 := by rintro rfl; obtain ⟨_, _, h⟩ := hdet; simp at h
  have hq₂ : q₂ ≠ 0 := by rintro rfl; obtain ⟨_, _, h⟩ := hdet; simp at h
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · rcases eq_or_ne m 0 with rfl | hm
    · rw [linFormBallSet_zero_dim, Set.inter_eq_right.mpr (linFormBallSet_subset_Icc n 0 q₂ c₂ r₂),
        volume_Icc_zero_one, one_mul]
    · simp [linFormBallSet_eq_empty_of_nonpos hm q₁ c₁ le_rfl]
  rcases eq_or_lt_of_le hr₂ with rfl | hr₂_pos
  · rcases eq_or_ne m 0 with rfl | hm
    · rw [linFormBallSet_zero_dim n q₂ c₂ 0,
        Set.inter_eq_left.mpr (linFormBallSet_subset_Icc n 0 q₁ c₁ r₁),
        volume_Icc_zero_one, mul_one]
    · simp [linFormBallSet_eq_empty_of_nonpos hm q₂ c₂ le_rfl]
  rw [volume_linFormBallSet_eq hq₁ c₁ hr₁, volume_linFormBallSet_eq hq₂ c₂ hr₂]
  let B : Fin 2 × Fin m → Set UnitAddCircle := fun (b, j) ↦
    if b = 0 then Metric.ball (c₁ j : UnitAddCircle) r₁ else Metric.ball (c₂ j : UnitAddCircle) r₂
  have hB_meas : MeasurableSet (Set.pi Set.univ B) := MeasurableSet.univ_pi fun ⟨b, j⟩ ↦ by
    dsimp only [B]; split_ifs <;> exact Metric.isOpen_ball.measurableSet
  let φ : (Fin n × Fin m → ℝ) → (Fin 2 × Fin m → UnitAddCircle) :=
    torusLinFormPairHom q₁ q₂ ∘ fun x k ↦ (x k : UnitAddCircle)
  have hmp : MeasurePreserving φ (volume.restrict (Set.Icc (0 : Fin n × Fin m → ℝ) 1)) volume :=
    (AddMonoidHom.measurePreserving (continuous_torusLinFormPairHom q₁ q₂)
      (torusLinFormPairHom_surjective hdet)
      (by rw [volume_univ_pi_unitAddCircle, volume_univ_pi_unitAddCircle])).comp
      (measurePreserving_torusProjCube n m)
  have hinter : linFormBallSet n m q₁ c₁ r₁ ∩ linFormBallSet n m q₂ c₂ r₂ =
      φ ⁻¹' (Set.pi Set.univ B) ∩ Set.Icc (0 : Fin n × Fin m → ℝ) 1 := by
    rw [linFormBallSet_eq_linFormResonantSet q₁ c₁ hr₁_pos,
      linFormBallSet_eq_linFormResonantSet q₂ c₂ hr₂_pos]; ext x
    have hφ0 : ∀ j, φ x (0, j) = linFormTorusProj q₁ x j := fun j ↦
      congrFun (torusLinFormHom_comp_coe q₁ x) j
    have hφ1 : ∀ j, φ x (1, j) = linFormTorusProj q₂ x j := fun j ↦
      congrFun (torusLinFormHom_comp_coe q₂ x) j
    simp only [Set.mem_inter_iff, mem_linFormResonantSet_iff, Metric.mem_ball,
      dist_pi_lt_iff hr₁_pos, dist_pi_lt_iff hr₂_pos, Set.mem_preimage, Set.mem_univ_pi,
      Prod.forall, Fin.forall_fin_two, B, ↓reduceIte, Fin.one_eq_zero_iff, hφ0, hφ1]; tauto
  rw [hinter, ← Measure.restrict_apply (hB_meas.preimage hmp.measurable),
    hmp.measure_preimage hB_meas.nullMeasurableSet, volume_pi_pi,
    Fintype.prod_prod_type, Fin.prod_univ_two]
  have hp : ∀ (b : Fin 2) (c : Fin m → ℝ) (r : ℝ), 0 ≤ r →
      (∀ j, B (b, j) = Metric.ball (c j : UnitAddCircle) r) →
      ∏ j : Fin m, volume (B (b, j)) = ENNReal.ofReal ((min (2 * r) 1) ^ m) :=
    fun b c r hr hb ↦ by
      rw [prod_congr rfl fun j _ ↦ by rw [hb j, volume_unitAddCircle_ball],
        prod_const, card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (le_min (by positivity) zero_le_one)]
  rw [hp 0 c₁ r₁ hr₁ (fun _ ↦ rfl), hp 1 c₂ r₂ hr₂ (fun _ ↦ rfl)]

/-- Real-measure form of `MeasureTheory.volume_linFormBallSet_inter_of_det_ne_zero`. -/
theorem volume_real_linFormBallSet_inter_of_det_ne_zero {n m : ℕ} {q₁ q₂ : Fin n → ℤ}
    (hdet : ∃ i₁ i₂ : Fin n, q₁ i₁ * q₂ i₂ - q₁ i₂ * q₂ i₁ ≠ 0)
    (c₁ c₂ : Fin m → ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    volume.real (linFormBallSet n m q₁ c₁ r₁ ∩ linFormBallSet n m q₂ c₂ r₂) =
      volume.real (linFormBallSet n m q₁ c₁ r₁) *
        volume.real (linFormBallSet n m q₂ c₂ r₂) := by
  simp only [Measure.real_def,
    volume_linFormBallSet_inter_of_det_ne_zero hdet c₁ c₂ hr₁ hr₂, ENNReal.toReal_mul]

end ExactMeasureAndIndependence

/-! ### One-Dimensional and $m$-Dimensional Overlap Bounds for Linearly Dependent Vectors -/

section DependentOverlap
private lemma measure_unitCircle_preimage_zsmul_eq (d : ℕ) (hd : 1 ≤ d)
    {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    volume ((fun u : UnitAddCircle ↦ (d : ℤ) • u) ⁻¹' S) = volume S := by
  have hsurj : Function.Surjective (zsmulAddGroupHom (α := UnitAddCircle) (d : ℤ)) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    intro y; obtain ⟨yR, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨((yR / (d : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    change (d : ℤ) • ((yR / (d : ℝ) : ℝ) : UnitAddCircle) = (yR : UnitAddCircle)
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hdR]
  exact (AddMonoidHom.measurePreserving (continuous_zsmul (d : ℤ)) hsurj rfl).measure_preimage
    hS.nullMeasurableSet

private lemma oneDim_overlap_eq_torus_preimage (s t : ℕ) (c₁ c₂ r₁ r₂ : ℝ) :
    volume {u ∈ Set.Icc (0 : ℝ) 1 |
        (∃ p : ℤ, |(s : ℝ) * u + (p : ℝ) - c₁| < r₁) ∧
          (∃ p : ℤ, |(t : ℝ) * u + (p : ℝ) - c₂| < r₂)} =
      volume ({u : UnitAddCircle |
        dist ((s : ℤ) • u) (c₁ : UnitAddCircle) < r₁ ∧
          dist ((t : ℤ) • u) (c₂ : UnitAddCircle) < r₂}) := by
  let S : Set UnitAddCircle := {u |
    dist ((s : ℤ) • u) (c₁ : UnitAddCircle) < r₁ ∧
      dist ((t : ℤ) • u) (c₂ : UnitAddCircle) < r₂}
  have hS : MeasurableSet S :=
    (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (s : ℤ)).measurable).inter
      (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (t : ℤ)).measurable)
  have hpre : {u ∈ Set.Icc (0 : ℝ) 1 |
      (∃ p : ℤ, |(s : ℝ) * u + (p : ℝ) - c₁| < r₁) ∧
        (∃ p : ℤ, |(t : ℝ) * u + (p : ℝ) - c₂| < r₂)} =
      (((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ Set.Icc (0 : ℝ) 1 := by
    ext u
    have hiff : ∀ (k : ℕ) (c r : ℝ), (∃ p : ℤ, |(k : ℝ) * u + (p : ℝ) - c| < r) ↔
        dist ((k : ℤ) • (u : UnitAddCircle)) (c : UnitAddCircle) < r := fun k c r ↦ by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast]
      refine ⟨fun ⟨p, hp⟩ ↦ dist_addCircle_lt_of_abs_sub_lt (p := -p) ?_, fun hd ↦ ?_⟩
      · rwa [show (k : ℝ) * u - (c + ((-p : ℤ) : ℝ)) =
          (k : ℝ) * u + (p : ℝ) - c by push_cast; ring]
      · obtain ⟨p, hp⟩ := exists_int_abs_sub_lt_of_dist_addCircle_lt hd
        exact ⟨-p, by rwa [show (k : ℝ) * u + ((-p : ℤ) : ℝ) - c =
          (k : ℝ) * u - (c + (p : ℝ)) by push_cast; ring]⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, S,
      hiff s c₁ r₁, hiff t c₂ r₂]; tauto
  have hmp : MeasurePreserving (β := UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) volume := by
    rw [← restrict_Ioc_eq_restrict_Icc]; simpa [zero_add] using UnitAddCircle.measurePreserving_mk 0
  rw [hpre, ← Measure.restrict_apply (hS.preimage AddCircle.measurable_mk')]
  exact hmp.measure_preimage hS.nullMeasurableSet

private lemma volume_real_oneDim_overlap_coprime_le {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hcop : Nat.Coprime s t) (c₁ c₂ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    volume.real ({u : UnitAddCircle |
        dist ((s : ℤ) • u) (c₁ : UnitAddCircle) < r₁ ∧
          dist ((t : ℤ) • u) (c₂ : UnitAddCircle) < r₂}) ≤
      16 * r₁ * r₂ + 2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set S : Set UnitAddCircle := {u |
    dist ((s : ℤ) • u) (c₁ : UnitAddCircle) < r₁ ∧
      dist ((t : ℤ) • u) (c₂ : UnitAddCircle) < r₂}
  have hS : MeasurableSet S :=
    (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (s : ℤ)).measurable).inter
      (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (t : ℤ)).measurable)
  have hmin_nn : 0 ≤ min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) := le_min (by positivity) (by positivity)
  rcases le_or_gt (2 * r₁) 1 with hr₁_le | hr₁_gt
  · rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ dist_nonneg.not_gt h.1
      rw [hemp, measureReal_empty]; positivity
    rcases eq_or_lt_of_le hr₂ with rfl | hr₂_pos
    · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ dist_nonneg.not_gt h.2
      rw [hemp, measureReal_empty]; positivity
    let a : ℝ := (c₁ - r₁) / s; let R : ℝ := (t : ℝ) * r₁ + (s : ℝ) * r₂
    let deltaOff : ℝ := (t : ℝ) * c₁ - (s : ℝ) * c₂
    let M : Finset ℤ := Finset.Icc ⌈-deltaOff - R⌉ ⌊-deltaOff + R⌋
    let J : ℤ → Set ℝ := fun m ↦ {u | ∃ k l : ℤ, 0 ≤ k ∧ k < s ∧ (t : ℤ) * k - (s : ℤ) * l = m ∧
      |(s : ℝ) * u - (c₁ + k)| < r₁ ∧ |(t : ℝ) * u - (c₂ + l)| < r₂}
    have hcov : (((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ Set.Ioc a (a + 1) ⊆ ⋃ m ∈ M, J m := by
      rintro u ⟨⟨hu₁, hu₂⟩, hua⟩
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast] at hu₁ hu₂
      obtain ⟨k, hk⟩ := exists_int_abs_sub_lt_of_dist_addCircle_lt hu₁
      obtain ⟨l, hl⟩ := exists_int_abs_sub_lt_of_dist_addCircle_lt hu₂
      have hk_abs := abs_lt.mp hk; have hl_abs := abs_lt.mp hl
      have hsu_lo : c₁ - r₁ < (s : ℝ) * u := by have := (div_lt_iff₀ hs_pos).mp hua.1; linarith
      have hsu_hi : (s : ℝ) * u ≤ c₁ - r₁ + s := by
        have := mul_le_mul_of_nonneg_left hua.2 hs_pos.le
        have ha_eq : (s : ℝ) * a = c₁ - r₁ := mul_div_cancel₀ _ hs_pos.ne'; linarith
      have hk0 : 0 ≤ k := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
        omega
      have hks : k < s := by exact_mod_cast (by linarith : (k : ℝ) < s)
      have hdiff : |(((t : ℤ) * k - (s : ℤ) * l : ℤ) : ℝ) + deltaOff| < R := by
        rw [show (((t : ℤ) * k - (s : ℤ) * l : ℤ) : ℝ) + deltaOff =
          (s : ℝ) * ((t : ℝ) * u - (c₂ + l)) - (t : ℝ) * ((s : ℝ) * u - (c₁ + k)) by
            dsimp only [deltaOff]; push_cast; ring]
        calc |(s : ℝ) * ((t : ℝ) * u - (c₂ + l)) - (t : ℝ) * ((s : ℝ) * u - (c₁ + k))|
            ≤ |(s : ℝ) * ((t : ℝ) * u - (c₂ + l))| + |(t : ℝ) * ((s : ℝ) * u - (c₁ + k))| :=
              abs_sub _ _
          _ = (s : ℝ) * |(t : ℝ) * u - (c₂ + l)| + (t : ℝ) * |(s : ℝ) * u - (c₁ + k)| := by
              rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos ht_pos]
          _ < R := by dsimp only [R]; nlinarith
      have hlt := abs_lt.mp hdiff
      exact Set.mem_iUnion₂.mpr ⟨(t : ℤ) * k - (s : ℤ) * l,
        Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩,
        k, l, hk0, hks, rfl, hk, hl⟩
    have hpiece : ∀ m : ℤ,
        volume (J m) ≤ ENNReal.ofReal (2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ))) := by
      intro m
      rcases Set.eq_empty_or_nonempty (J m) with hemp | ⟨u₀, k₀, l₀, hk₀0, hk₀s, hm₀, _, _⟩
      · rw [hemp, measure_empty]; exact bot_le
      have hsub : J m ⊆ Set.Ioo (((k₀ : ℝ) + c₁ - r₁) / s) (((k₀ : ℝ) + c₁ + r₁) / s) ∩
          Set.Ioo (((l₀ : ℝ) + c₂ - r₂) / t) (((l₀ : ℝ) + c₂ + r₂) / t) := by
        rintro u ⟨k, l, hk0, hks, hm, hku, hlu⟩
        have hdeq : (t : ℤ) * (k - k₀) = (s : ℤ) * (l - l₀) := by linarith
        obtain ⟨q, hq⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left ⟨l - l₀, hdeq⟩
        have hq0 : q = 0 := by
          have hsZ : (1 : ℤ) ≤ s := by exact_mod_cast hs
          nlinarith
        have hk_eq : k = k₀ := by rw [hq0, mul_zero] at hq; omega
        have hl_eq : l = l₀ := by
          have hm' : (s : ℤ) * (l - l₀) = 0 := by rw [hk_eq, sub_self, mul_zero] at hdeq; linarith
          have := (mul_eq_zero.mp hm').resolve_left (by omega : (s : ℤ) ≠ 0); omega
        subst hk_eq hl_eq; have h1 := abs_lt.mp hku; have h2 := abs_lt.mp hlu
        exact ⟨⟨(div_lt_iff₀ hs_pos).mpr (by linarith), (lt_div_iff₀ hs_pos).mpr (by linarith)⟩,
          ⟨(div_lt_iff₀ ht_pos).mpr (by linarith), (lt_div_iff₀ ht_pos).mpr (by linarith)⟩⟩
      rcases le_total (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) with hle | hle
      · rw [min_eq_left hle]
        exact (measure_mono (hsub.trans Set.inter_subset_left)).trans_eq
          (by rw [Real.volume_Ioo]; congr 1; ring)
      · rw [min_eq_right hle]
        exact (measure_mono (hsub.trans Set.inter_subset_right)).trans_eq
          (by rw [Real.volume_Ioo]; congr 1; ring)
    have hM_card : (M.card : ℝ) ≤ 2 * R + 1 := by
      by_cases hle : ⌈-deltaOff - R⌉ ≤ ⌊-deltaOff + R⌋
      · rw [Int.card_Icc, show (((⌊-deltaOff + R⌋ + 1 - ⌈-deltaOff - R⌉).toNat : ℕ) : ℝ) =
          (⌊-deltaOff + R⌋ : ℝ) + 1 - (⌈-deltaOff - R⌉ : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg
              (by omega : 0 ≤ ⌊-deltaOff + R⌋ + 1 - ⌈-deltaOff - R⌉)]
        linarith [Int.floor_le (-deltaOff + R), Int.le_ceil (-deltaOff - R)]
      · have hemp : M = ∅ := Icc_eq_empty hle
        have hR_nn : 0 ≤ R := by positivity
        rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
    have hvol_le : volume S ≤
        ENNReal.ofReal ((M.card : ℝ) * (2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)))) := by
      rw [show volume S = volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ Set.Ioc a (a + 1)) by
        rw [← Measure.restrict_apply (hS.preimage AddCircle.measurable_mk')]
        exact ((UnitAddCircle.measurePreserving_mk a).measure_preimage hS.nullMeasurableSet).symm]
      calc volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ Set.Ioc a (a + 1))
          ≤ ∑ m ∈ M, volume (J m) := (measure_mono hcov).trans (measure_biUnion_finset_le M J)
        _ ≤ ∑ _m ∈ M, ENNReal.ofReal (2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ))) :=
            sum_le_sum fun m _ ↦ hpiece m
        _ = ENNReal.ofReal ((M.card : ℝ) * (2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)))) := by
            rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal_le : volume.real S ≤ (M.card : ℝ) * (2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ))) := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have h1 : (t : ℝ) * r₁ * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) ≤ r₁ * r₂ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [ht_pos.ne'])
    have h2 : (s : ℝ) * r₂ * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) ≤ r₁ * r₂ :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
        (by field_simp [hs_pos.ne'])
    calc volume.real S ≤ (2 * R + 1) * (2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ))) :=
          hreal_le.trans (mul_le_mul_of_nonneg_right hM_card (by positivity))
      _ = 4 * ((t : ℝ) * r₁ * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ))) +
            4 * ((s : ℝ) * r₂ * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ))) +
            2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) := by dsimp only [R]; ring
      _ ≤ 16 * r₁ * r₂ + 2 * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) := by nlinarith
  · have hsub : S ⊆ (fun u : UnitAddCircle ↦ (t : ℤ) • u) ⁻¹'
        Metric.ball (c₂ : UnitAddCircle) r₂ := fun _ h ↦ h.2
    have hvol : volume S ≤ ENNReal.ofReal (min (2 * r₂) 1) :=
      (measure_mono hsub).trans_eq <|
        (measure_unitCircle_preimage_zsmul_eq t ht Metric.isOpen_ball.measurableSet).trans
          (volume_unitAddCircle_ball (c₂ : UnitAddCircle) r₂)
    have hreal : volume.real S ≤ 2 * r₂ := by
      rw [Measure.real_def]
      exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
        (ENNReal.toReal_ofReal (le_min (by positivity) zero_le_one))).trans (min_le_left _ _)
    nlinarith

/-- Quantitative one-dimensional overlap bound on $[0, 1]$ for arbitrary positive integer
frequencies $s, t \ge 1$ and nonnegative radii $0 \le r_1, r_2$. -/
theorem volume_real_oneDim_overlap_le {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (c₁ c₂ : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    volume.real {u ∈ Set.Icc (0 : ℝ) 1 |
        (∃ p : ℤ, |(s : ℝ) * u + (p : ℝ) - c₁| < r₁) ∧
          (∃ p : ℤ, |(t : ℝ) * u + (p : ℝ) - c₂| < r₂)} ≤
      16 * r₁ * r₂ + 2 * (Nat.gcd s t : ℝ) * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) := by
  let d : ℕ := Nat.gcd s t; have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left t hs
  let s' : ℕ := s / d; let t' : ℕ := t / d
  have hs_eq : s' * d = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  have ht_eq : t' * d = t := Nat.div_mul_cancel (Nat.gcd_dvd_right s t)
  have hs'_pos : 1 ≤ s' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hs_eq; omega
  have ht'_pos : 1 ≤ t' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at ht_eq; omega
  let S' : Set UnitAddCircle := {u |
    dist ((s' : ℤ) • u) (c₁ : UnitAddCircle) < r₁ ∧
      dist ((t' : ℤ) • u) (c₂ : UnitAddCircle) < r₂}
  have hS' : MeasurableSet S' :=
    (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (s' : ℤ)).measurable).inter
      (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (t' : ℤ)).measurable)
  have hpre_eq : {u : UnitAddCircle |
      dist ((s : ℤ) • u) (c₁ : UnitAddCircle) < r₁ ∧
        dist ((t : ℤ) • u) (c₂ : UnitAddCircle) < r₂} =
      (fun u : UnitAddCircle ↦ (d : ℤ) • u) ⁻¹' S' := by
    ext u
    have hsm : ∀ (a a' : ℕ), a' * d = a → (a : ℤ) • u = (a' : ℤ) • ((d : ℤ) • u) :=
      fun a a' h ↦ by rw [← mul_zsmul]; congr 1; exact_mod_cast h.symm
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S', hsm s s' hs_eq, hsm t t' ht_eq]
  rw [Measure.real_def, oneDim_overlap_eq_torus_preimage, hpre_eq,
    measure_unitCircle_preimage_zsmul_eq d hd_pos hS', ← Measure.real_def]
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hs'_posR : (0 : ℝ) < s' := Nat.cast_pos.mpr hs'_pos
  have ht'_posR : (0 : ℝ) < t' := Nat.cast_pos.mpr ht'_pos
  have hmin_eq : (d : ℝ) * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) =
      min (r₁ / (s' : ℝ)) (r₂ / (t' : ℝ)) := by
    rw [mul_min_of_nonneg _ _ hd_posR.le, show (s : ℝ) = s' * d by exact_mod_cast hs_eq.symm,
      show (t : ℝ) = t' * d by exact_mod_cast ht_eq.symm]
    congr 1 <;> field_simp [hd_posR.ne', hs'_posR.ne', ht'_posR.ne']
  calc volume.real S' ≤ 16 * r₁ * r₂ + 2 * min (r₁ / (s' : ℝ)) (r₂ / (t' : ℝ)) :=
        volume_real_oneDim_overlap_coprime_le hs'_pos ht'_pos
          (Nat.coprime_div_gcd_div_gcd hd_pos) c₁ c₂ hr₁ hr₂
    _ = 16 * r₁ * r₂ + 2 * (d : ℝ) * min (r₁ / (s : ℝ)) (r₂ / (t : ℝ)) := by rw [← hmin_eq]; ring

/-- Any two nonzero linearly dependent integer vectors `q₁, q₂ : Fin n → ℤ` are signed
coordinate-gcd multiples of a common primitive vector `v : Fin n → ℤ`. -/
theorem exists_primitive_proportional_of_dep {n : ℕ} {q₁ q₂ : Fin n → ℤ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hdep : ∀ i₁ i₂ : Fin n, q₁ i₁ * q₂ i₂ = q₁ i₂ * q₂ i₁) :
    ∃ (v : Fin n → ℤ) (ε₁ ε₂ : ℤ), v ≠ 0 ∧ linFormGcd v = 1 ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      (∀ i, q₁ i = ε₁ * (linFormGcd q₁ : ℤ) * v i) ∧
      (∀ i, q₂ i = ε₂ * (linFormGcd q₂ : ℤ) * v i) := by
  set g₁ := linFormGcd q₁; set g₂ := linFormGcd q₂
  have hg₁_pos : 1 ≤ g₁ := one_le_linFormGcd hq₁; have hg₂_pos : 1 ≤ g₂ := one_le_linFormGcd hq₂
  let v : Fin n → ℤ := fun i ↦ q₁ i / (g₁ : ℤ); let w : Fin n → ℤ := fun i ↦ q₂ i / (g₂ : ℤ)
  have hv_mul : ∀ i, (g₁ : ℤ) * v i = q₁ i := fun i ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (linFormGcd_dvd_natAbs q₁ i))
  have hw_mul : ∀ i, (g₂ : ℤ) * w i = q₂ i := fun i ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (linFormGcd_dvd_natAbs q₂ i))
  have hv_ne : v ≠ 0 := fun h0 ↦ hq₁ (funext fun i ↦ by rw [← hv_mul i, h0]; simp)
  have hv_prim : linFormGcd v = 1 := linFormGcd_div_eq_one hg₁_pos rfl
  have hw_prim : linFormGcd w = 1 := linFormGcd_div_eq_one hg₂_pos rfl
  have hvw_dep : ∀ i₁ i₂ : Fin n, v i₁ * w i₂ = v i₂ * w i₁ := fun i₁ i₂ ↦ by
    have h := hdep i₁ i₂; rw [← hv_mul i₁, ← hw_mul i₂, ← hv_mul i₂, ← hw_mul i₁] at h
    linarith [(mul_eq_zero.mp (by linarith : ((g₁ : ℤ) * g₂) * (v i₁ * w i₂ - v i₂ * w i₁) = 0)
      ).resolve_left (by positivity : (g₁ : ℤ) * g₂ ≠ 0)]
  have hnatAbs_eq : ∀ i : Fin n, (v i).natAbs = (w i).natAbs := fun i ↦ by
    have hv_gcd : (Finset.univ.gcd fun j ↦ (v j).natAbs) = 1 := hv_prim
    have hw_gcd : (Finset.univ.gcd fun j ↦ (w j).natAbs) = 1 := hw_prim
    rw [show (v i).natAbs = Finset.univ.gcd fun j ↦ (v i).natAbs * (w j).natAbs by
      simpa [normalize_eq, hw_gcd] using (gcd_mul_left (s := Finset.univ)
        (f := fun j ↦ (w j).natAbs) (a := (v i).natAbs)).symm,
      show (w i).natAbs = Finset.univ.gcd fun j ↦ (w i).natAbs * (v j).natAbs by
      simpa [normalize_eq, hv_gcd] using (gcd_mul_left (s := Finset.univ)
        (f := fun j ↦ (v j).natAbs) (a := (w i).natAbs)).symm]
    exact gcd_congr rfl fun j _ ↦ by
      rw [← Int.natAbs_mul, mul_comm (w i).natAbs, ← Int.natAbs_mul, hvw_dep i j]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  rcases Int.natAbs_eq_natAbs_iff.mp (hnatAbs_eq i₀).symm with hpos | hneg
  · refine ⟨v, 1, 1, hv_ne, hv_prim, Or.inl rfl, Or.inl rfl,
      fun i ↦ by rw [one_mul, hv_mul i], fun i ↦ ?_⟩
    have hwi : w i = v i := by
      have h := hvw_dep i₀ i; rw [hpos] at h
      linarith [(mul_eq_zero.mp (by linarith : v i₀ * (w i - v i) = 0)).resolve_left hi₀]
    rw [one_mul, ← hwi, hw_mul i]
  · refine ⟨v, 1, -1, hv_ne, hv_prim, Or.inl rfl, Or.inr rfl,
      fun i ↦ by rw [one_mul, hv_mul i], fun i ↦ ?_⟩
    have hwi : w i = -v i := by
      have h := hvw_dep i₀ i; rw [hneg] at h
      linarith [(mul_eq_zero.mp (by linarith : v i₀ * (w i + v i) = 0)).resolve_left hi₀]
    rw [← hw_mul i, hwi]; ring

/-- Quantitative $m$-dimensional overlap upper bound for linearly dependent nonzero integer vectors
`q₁, q₂ : Fin n → ℤ` with coordinate gcds `linFormGcd q₁`, `linFormGcd q₂` and nonnegative radii
`0 ≤ r₁, r₂`. -/
theorem volume_real_linFormBallSet_inter_le_of_dep {n m : ℕ} {q₁ q₂ : Fin n → ℤ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hdep : ∀ i₁ i₂ : Fin n, q₁ i₁ * q₂ i₂ = q₁ i₂ * q₂ i₁)
    (c₁ c₂ : Fin m → ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    volume.real (linFormBallSet n m q₁ c₁ r₁ ∩ linFormBallSet n m q₂ c₂ r₂) ≤
      (16 : ℝ) ^ m * (2 * r₁) ^ m * (2 * r₂) ^ m +
        (2 : ℝ) ^ m * (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
          min ((2 * r₁) ^ m / (linFormGcd q₁ : ℝ) ^ m)
            ((2 * r₂) ^ m / (linFormGcd q₂ : ℝ) ^ m) := by
  set g₁ := linFormGcd q₁; set g₂ := linFormGcd q₂
  have hg₁_pos : 1 ≤ g₁ := one_le_linFormGcd hq₁; have hg₂_pos : 1 ≤ g₂ := one_le_linFormGcd hq₂
  rcases eq_or_ne m 0 with rfl | hm
  · have hle : volume.real (linFormBallSet n 0 q₁ c₁ r₁ ∩ linFormBallSet n 0 q₂ c₂ r₂) ≤ 1 :=
      (measureReal_mono (Set.inter_subset_left.trans (linFormBallSet_subset_Icc n 0 q₁ c₁ r₁))
        (by rw [volume_Icc_zero_one]; simp)).trans_eq
        (by rw [Measure.real_def, volume_Icc_zero_one]; simp)
    simpa using hle.trans (by norm_num : (1 : ℝ) ≤ 1 + 1)
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · rw [linFormBallSet_eq_empty_of_nonpos hm q₁ c₁ le_rfl, Set.empty_inter, measureReal_empty]
    have : 0 ≤ min ((2 * (0 : ℝ)) ^ m / (g₁ : ℝ) ^ m) ((2 * r₂) ^ m / (g₂ : ℝ) ^ m) :=
      le_min (by positivity) (by positivity); positivity
  rcases eq_or_lt_of_le hr₂ with rfl | hr₂_pos
  · rw [linFormBallSet_eq_empty_of_nonpos hm q₂ c₂ le_rfl, Set.inter_empty, measureReal_empty]
    have : 0 ≤ min ((2 * r₁) ^ m / (g₁ : ℝ) ^ m) ((2 * (0 : ℝ)) ^ m / (g₂ : ℝ) ^ m) :=
      le_min (by positivity) (by positivity); positivity
  obtain ⟨v, ε₁, ε₂, hv_ne, _, hε₁, hε₂, hq₁_eq, hq₂_eq⟩ :=
    exists_primitive_proportional_of_dep hq₁ hq₂ hdep
  let c₁' : Fin m → ℝ := fun j ↦ (ε₁ : ℝ) * c₁ j; let c₂' : Fin m → ℝ := fun j ↦ (ε₂ : ℝ) * c₂ j
  let S : Fin m → Set UnitAddCircle := fun j ↦
    {u | dist ((g₁ : ℤ) • u) (c₁' j : UnitAddCircle) < r₁ ∧
      dist ((g₂ : ℤ) • u) (c₂' j : UnitAddCircle) < r₂}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun _ ↦
    (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (g₁ : ℤ)).measurable).inter
      (Metric.isOpen_ball.measurableSet.preimage (continuous_zsmul (g₂ : ℤ)).measurable)
  have hdist_sign : ∀ {ε : ℤ}, (ε = 1 ∨ ε = -1) → ∀ a b : UnitAddCircle,
      dist (ε • a) b = dist a (ε • b) := by
    rintro ε (rfl | rfl) a b
    · simp
    · simp only [neg_smul, one_smul]; rw [← dist_neg_neg, neg_neg]
  have hinter_eq : linFormBallSet n m q₁ c₁ r₁ ∩ linFormBallSet n m q₂ c₂ r₂ =
      linFormResonantSet n m v (Set.pi Set.univ S) := by
    rw [linFormBallSet_eq_linFormResonantSet q₁ c₁ hr₁_pos,
      linFormBallSet_eq_linFormResonantSet q₂ c₂ hr₂_pos]; ext x
    have hproj : ∀ (q : Fin n → ℤ) (ε : ℤ) (g : ℕ), (∀ i, q i = ε * (g : ℤ) * v i) →
        ∀ j, linFormTorusProj q x j = ε • ((g : ℤ) • linFormTorusProj v x j) :=
      fun q ε g hq j ↦ by
        rw [← torusLinFormHom_comp_coe q x, ← torusLinFormHom_comp_coe v x]
        simp only [torusLinFormHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.smul_sum]
        exact sum_congr rfl fun i _ ↦ by rw [hq i, mul_zsmul, mul_zsmul]
    have hproj₁ := hproj q₁ ε₁ g₁ hq₁_eq; have hproj₂ := hproj q₂ ε₂ g₂ hq₂_eq
    have hc₁_eq : ∀ j, ε₁ • (c₁ j : UnitAddCircle) = (c₁' j : UnitAddCircle) := fun j ↦ by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    have hc₂_eq : ∀ j, ε₂ • (c₂ j : UnitAddCircle) = (c₂' j : UnitAddCircle) := fun j ↦ by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    simp only [Set.mem_inter_iff, mem_linFormResonantSet_iff, Metric.mem_ball,
      dist_pi_lt_iff hr₁_pos, dist_pi_lt_iff hr₂_pos, Set.mem_univ_pi, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxIcc, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hxIcc, fun j ↦ ⟨by have hj := h1 j; rwa [hproj₁ j, hdist_sign hε₁, hc₁_eq j] at hj,
        by have hj := h2 j; rwa [hproj₂ j, hdist_sign hε₂, hc₂_eq j] at hj⟩⟩
    · rintro ⟨hxIcc, h⟩
      exact ⟨⟨hxIcc, fun j ↦ by rw [hproj₁ j, hdist_sign hε₁, hc₁_eq j]; exact (h j).1⟩,
        ⟨hxIcc, fun j ↦ by rw [hproj₂ j, hdist_sign hε₂, hc₂_eq j]; exact (h j).2⟩⟩
  let A : ℝ := 16 * r₁ * r₂
  let B : ℝ := 2 * (Nat.gcd g₁ g₂ : ℝ) * min (r₁ / (g₁ : ℝ)) (r₂ / (g₂ : ℝ))
  have hSj_le : ∀ j : Fin m, volume.real (S j) ≤ A + B := fun j ↦ by
    have h1d := volume_real_oneDim_overlap_le hg₁_pos hg₂_pos (c₁' j) (c₂' j) hr₁ hr₂
    rwa [Measure.real_def, oneDim_overlap_eq_torus_preimage, ← Measure.real_def] at h1d
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ min (r₁ / (g₁ : ℝ)) (r₂ / (g₂ : ℝ)) := le_min (by positivity) (by positivity)
    positivity
  have hB_pow : (2 : ℝ) ^ m * B ^ m = (2 : ℝ) ^ m * (Nat.gcd g₁ g₂ : ℝ) ^ m *
      min ((2 * r₁) ^ m / (g₁ : ℝ) ^ m) ((2 * r₂) ^ m / (g₂ : ℝ) ^ m) := by
    have hpow_min : (min ((2 * r₁) / (g₁ : ℝ)) ((2 * r₂) / (g₂ : ℝ))) ^ m =
        min ((2 * r₁) ^ m / (g₁ : ℝ) ^ m) ((2 * r₂) ^ m / (g₂ : ℝ) ^ m) := by
      rcases le_total ((2 * r₁) / (g₁ : ℝ)) ((2 * r₂) / (g₂ : ℝ)) with hle | hle
      · rw [min_eq_left hle, div_pow, min_eq_left]; rw [← div_pow, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) hle m
      · rw [min_eq_right hle, div_pow, min_eq_right]; rw [← div_pow, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) hle m
    have hB_eq : B = (Nat.gcd g₁ g₂ : ℝ) * min ((2 * r₁) / (g₁ : ℝ)) ((2 * r₂) / (g₂ : ℝ)) := by
      have h2min : 2 * min (r₁ / (g₁ : ℝ)) (r₂ / (g₂ : ℝ)) =
          min ((2 * r₁) / (g₁ : ℝ)) ((2 * r₂) / (g₂ : ℝ)) := by
        rw [mul_min_of_nonneg _ _ zero_le_two]; congr 1 <;> ring
      dsimp only [B]; rw [← h2min]; ring
    rw [show (2 : ℝ) ^ m * B ^ m = (2 : ℝ) ^ m *
      ((Nat.gcd g₁ g₂ : ℝ) * min ((2 * r₁) / (g₁ : ℝ)) ((2 * r₂) / (g₂ : ℝ))) ^ m by rw [hB_eq],
      mul_pow, hpow_min, mul_assoc]
  have hA_pow : (2 : ℝ) ^ m * A ^ m ≤ (16 : ℝ) ^ m * (2 * r₁) ^ m * (2 * r₂) ^ m := by
    rw [← mul_pow, show (16 : ℝ) ^ m * (2 * r₁) ^ m * (2 * r₂) ^ m =
      (16 * (2 * r₁) * (2 * r₂)) ^ m by rw [← mul_pow, ← mul_pow]]
    exact pow_le_pow_left₀ (by positivity) (by dsimp only [A]; nlinarith) m
  have hadd_pow : (A + B) ^ m ≤ (2 : ℝ) ^ m * (A ^ m + B ^ m) := by
    rcases le_total A B with h | h
    · calc (A + B) ^ m ≤ (2 * B) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = (2 : ℝ) ^ m * B ^ m := mul_pow 2 B m
        _ ≤ (2 : ℝ) ^ m * (A ^ m + B ^ m) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc (A + B) ^ m ≤ (2 * A) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = (2 : ℝ) ^ m * A ^ m := mul_pow 2 A m
        _ ≤ (2 : ℝ) ^ m * (A ^ m + B ^ m) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hB_nn m)) (by positivity)
  calc volume.real (linFormBallSet n m q₁ c₁ r₁ ∩ linFormBallSet n m q₂ c₂ r₂)
      = ∏ j : Fin m, volume.real (S j) := by
        rw [hinter_eq, Measure.real_def,
          volume_linFormResonantSet_eq hv_ne (MeasurableSet.univ_pi hS_meas),
          volume_pi_pi, ENNReal.toReal_prod]; rfl
    _ ≤ (A + B) ^ m := (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦ hSj_le j
        ).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin])
    _ ≤ (2 : ℝ) ^ m * A ^ m + (2 : ℝ) ^ m * B ^ m := hadd_pow.trans_eq (mul_add _ _ _)
    _ ≤ (16 : ℝ) ^ m * (2 * r₁) ^ m * (2 * r₂) ^ m + (2 : ℝ) ^ m * (Nat.gcd g₁ g₂ : ℝ) ^ m *
            min ((2 * r₁) ^ m / (g₁ : ℝ) ^ m) ((2 * r₂) ^ m / (g₂ : ℝ) ^ m) := by
        rw [hB_pow]; linarith
end DependentOverlap

/-! ### Concrete Evaluations and Sharpness of Hypotheses -/

section ConcreteEvaluationsAndSharpness
/-- Concrete evaluation in dimension $(2, 2)$: for $q = (1, 2) \in \mathbb{Z}^2$, any shift
$c \in \mathbb{R}^2$, and $r = 1 / 8$, the Lebesgue measure of `linFormBallSet 2 2 q c (1 / 8)`
equals $(2 \cdot (1 / 8))^2 = 1 / 16$. -/
theorem volume_real_linFormBallSet_two_two_eighth (c : Fin 2 → ℝ) :
    volume.real (linFormBallSet 2 2 (fun i ↦ if i = 0 then 1 else 2) c (1 / 8)) = 1 / 16 := by
  have hq : (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 2) ≠ 0 :=
    fun h ↦ by have := congrFun h 0; simp at this
  rw [volume_real_linFormBallSet_eq hq c (by norm_num)]; norm_num

/-- Concrete pairwise independence evaluation in dimension $(2, 1)$ for the standard basis vectors
$q_1 = (1, 0)$ and $q_2 = (0, 1)$ at radius $r = 1 / 8$. -/
theorem volume_real_linFormBallSet_inter_basis_two_one (c₁ c₂ : Fin 1 → ℝ) :
    volume.real (linFormBallSet 2 1 (fun i ↦ if i = 0 then 1 else 0) c₁ (1 / 8) ∩
      linFormBallSet 2 1 (fun i ↦ if i = 0 then 0 else 1) c₂ (1 / 8)) = 1 / 16 := by
  let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  have hdet : ∃ i₁ i₂ : Fin 2, e₀ i₁ * e₁ i₂ - e₀ i₂ * e₁ i₁ ≠ 0 := ⟨0, 1, by decide⟩
  have he₀ : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e₀] at this
  have he₁ : e₁ ≠ 0 := fun h ↦ by have := congrFun h 1; simp [e₁] at this
  rw [volume_real_linFormBallSet_inter_of_det_ne_zero hdet c₁ c₂ (by norm_num) (by norm_num),
    volume_real_linFormBallSet_eq he₀ c₁ (by norm_num),
    volume_real_linFormBallSet_eq he₁ c₂ (by norm_num)]; norm_num

/-- Sharpness of linear independence in `volume_real_linFormBallSet_inter_of_det_ne_zero`: for the
linearly dependent pair $q_1 = q_2 = (1, 0) \in \mathbb{Z}^2$ at radius $r = 1 / 8$, the
intersection measure $1 / 4$ strictly disagrees with the product $(1 / 4)^2 = 1 / 16$. -/
theorem volume_real_linFormBallSet_inter_self_ne_mul :
    let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
    volume.real (linFormBallSet 2 1 e₀ 0 (1 / 8) ∩ linFormBallSet 2 1 e₀ 0 (1 / 8)) ≠
      volume.real (linFormBallSet 2 1 e₀ 0 (1 / 8)) *
        volume.real (linFormBallSet 2 1 e₀ 0 (1 / 8)) := by
  intro e₀; have he₀ : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e₀] at this
  rw [Set.inter_self, volume_real_linFormBallSet_eq he₀ 0 (by norm_num)]; norm_num

/-- Sharpness of radius nonnegativity `0 ≤ r₁` in `volume_real_oneDim_overlap_le`: at $s = t = 1$,
$r_1 = -1$, and $r_2 = 1 / 4$, the formal upper bound evaluates to $-6$, strictly below the
overlap measure $0$. -/
theorem exists_neg_radius_oneDim_overlap_gt_bound :
    16 * (-1 : ℝ) * (1 / 4 : ℝ) +
        2 * (Nat.gcd 1 1 : ℝ) * min ((-1 : ℝ) / (1 : ℝ)) ((1 / 4 : ℝ) / (1 : ℝ)) <
      volume.real {u ∈ Set.Icc (0 : ℝ) 1 |
        (∃ p : ℤ, |(1 : ℝ) * u + (p : ℝ) - 0| < -1) ∧
          (∃ p : ℤ, |(1 : ℝ) * u + (p : ℝ) - 0| < 1 / 4)} := by
  have hemp : {u ∈ Set.Icc (0 : ℝ) 1 |
      (∃ p : ℤ, |(1 : ℝ) * u + (p : ℝ) - 0| < -1) ∧
        (∃ p : ℤ, |(1 : ℝ) * u + (p : ℝ) - 0| < 1 / 4)} = ∅ := by
    ext u; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ ⟨p, hp⟩ _; linarith [abs_nonneg ((1 : ℝ) * u + (p : ℝ) - 0)]
  rw [hemp, measureReal_empty]; norm_num
end ConcreteEvaluationsAndSharpness

end MeasureTheory
