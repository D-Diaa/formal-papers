module

public import PaperLib.Probability.MarkovChain.StochasticOperator
public import TauCeti.Probability.MarkovChain.Period

/-!
# Countable Nonnegative Matrices, Perron Value, and Recurrence Classification

Matrix powers, finite-power hypotheses, irreducibility, periodicity, Perron value `lam`,
transience vs. recurrence, first-return taboo weights `firstReturnWeight`, and positive vs.
null recurrence for countable nonnegative matrices `F : V → V → ℝ`.

## Main declarations

- `ProbabilityTheory.Kernel.nonnegMatPowENNReal`, `ProbabilityTheory.Kernel.nonnegMatPow`,
  `ProbabilityTheory.Kernel.HasFiniteMatPowers`, `ProbabilityTheory.Kernel.IsIrreducibleMat`,
  `ProbabilityTheory.Kernel.matReturnLengths`, `ProbabilityTheory.Kernel.matStatePeriod`,
  `ProbabilityTheory.Kernel.matPeriod`, `ProbabilityTheory.Kernel.IsAperiodicMat`,
  `ProbabilityTheory.Kernel.HasPerronValue`, `ProbabilityTheory.Kernel.IsTransientMat`,
  `ProbabilityTheory.Kernel.IsRecurrentMat`,
  `ProbabilityTheory.Kernel.firstReturnWeightENNReal`,
  `ProbabilityTheory.Kernel.firstReturnWeight`,
  `ProbabilityTheory.Kernel.IsPositiveRecurrentMat`,
  `ProbabilityTheory.Kernel.IsNullRecurrentMat`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Matrix powers, irreducibility, periodicity, Perron value, and recurrence -/

section Definitions

variable {V : Type*}

/-- Extended nonnegative `(i, j)`-entry of `F ^ n`, clamping negative entries to `0`. -/
noncomputable def nonnegMatPowENNReal (F : V → V → ℝ) : ℕ → V → V → ℝ≥0∞
  | 0, i, j => by classical exact if i = j then 1 else 0
  | n + 1, i, j => ∑' k : V, nonnegMatPowENNReal F n i k * ENNReal.ofReal (F k j)

theorem nonnegMatPowENNReal_zero (F : V → V → ℝ) (i j : V) [Decidable (i = j)] :
    nonnegMatPowENNReal F 0 i j = if i = j then 1 else 0 := by
  classical change @ite _ (i = j) (Classical.propDecidable _) 1 0 = _; split_ifs <;> rfl

@[simp, grind =] theorem nonnegMatPowENNReal_zero_self (F : V → V → ℝ) (i : V) :
    nonnegMatPowENNReal F 0 i i = 1 := by classical simp [nonnegMatPowENNReal_zero]

@[simp, grind =] theorem nonnegMatPowENNReal_zero_of_ne (F : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    nonnegMatPowENNReal F 0 i j = 0 := by classical simp [nonnegMatPowENNReal_zero, hij]

@[simp, grind =] theorem nonnegMatPowENNReal_succ (F : V → V → ℝ) (n : ℕ) (i j : V) :
    nonnegMatPowENNReal F (n + 1) i j =
      ∑' k : V, nonnegMatPowENNReal F n i k * ENNReal.ofReal (F k j) := rfl

theorem nonnegMatPowENNReal_one (F : V → V → ℝ) (i j : V) :
    nonnegMatPowENNReal F 1 i j = ENNReal.ofReal (F i j) := by
  classical rw [nonnegMatPowENNReal_succ, tsum_eq_single i]
  · simp
  · intro k hki; rw [nonnegMatPowENNReal_zero_of_ne F (Ne.symm hki), zero_mul]

/-- Unconditional Chapman–Kolmogorov identity for `nonnegMatPowENNReal`. -/
theorem nonnegMatPowENNReal_add (F : V → V → ℝ) (m n : ℕ) (i j : V) :
    nonnegMatPowENNReal F (m + n) i j =
      ∑' k : V, nonnegMatPowENNReal F m i k * nonnegMatPowENNReal F n k j := by
  induction n generalizing j with
  | zero =>
    classical rw [add_zero, tsum_eq_single j]
    · simp
    · intro k hkj; rw [nonnegMatPowENNReal_zero_of_ne F hkj, mul_zero]
  | succ n ih =>
    rw [← add_assoc, nonnegMatPowENNReal_succ]
    calc ∑' r : V, nonnegMatPowENNReal F (m + n) i r * ENNReal.ofReal (F r j)
        = ∑' r : V, ∑' k : V, (nonnegMatPowENNReal F m i k * nonnegMatPowENNReal F n k r) *
            ENNReal.ofReal (F r j) := tsum_congr fun r ↦ by rw [ih r, ENNReal.tsum_mul_right]
      _ = ∑' k : V, ∑' r : V, nonnegMatPowENNReal F m i k *
            (nonnegMatPowENNReal F n k r * ENNReal.ofReal (F r j)) := by
          rw [tsum_comm]; exact tsum_congr fun k ↦ tsum_congr fun r ↦ mul_assoc _ _ _
      _ = ∑' k : V, nonnegMatPowENNReal F m i k * nonnegMatPowENNReal F (n + 1) k j :=
          tsum_congr fun k ↦ by rw [nonnegMatPowENNReal_succ, ENNReal.tsum_mul_left]

theorem nonnegMatPowENNReal_succ_left (F : V → V → ℝ) (n : ℕ) (i j : V) :
    nonnegMatPowENNReal F (n + 1) i j =
      ∑' k : V, ENNReal.ofReal (F i k) * nonnegMatPowENNReal F n k j := by
  rw [Nat.add_comm, nonnegMatPowENNReal_add]
  exact tsum_congr fun k ↦ by rw [nonnegMatPowENNReal_one]

theorem mul_le_nonnegMatPowENNReal_add (F : V → V → ℝ) (m n : ℕ) (i k j : V) :
    nonnegMatPowENNReal F m i k * nonnegMatPowENNReal F n k j ≤
      nonnegMatPowENNReal F (m + n) i j := by
  rw [nonnegMatPowENNReal_add]
  exact le_tsum (fun r ↦ nonnegMatPowENNReal F m i r * nonnegMatPowENNReal F n r j) k

@[simp] theorem nonnegMatPowENNReal_transpose (F : V → V → ℝ) (n : ℕ) (i j : V) :
    nonnegMatPowENNReal (fun a b ↦ F b a) n i j = nonnegMatPowENNReal F n j i := by
  induction n generalizing i j with
  | zero => classical simp [nonnegMatPowENNReal_zero, eq_comm]
  | succ n ih =>
    rw [nonnegMatPowENNReal_succ, nonnegMatPowENNReal_succ_left]
    exact tsum_congr fun k ↦ by rw [ih, mul_comm]

/-- Real-valued `(i, j)`-entry `(nonnegMatPowENNReal F n i j).toReal` of `F ^ n`. -/
noncomputable def nonnegMatPow (F : V → V → ℝ) (n : ℕ) (i j : V) : ℝ :=
  (nonnegMatPowENNReal F n i j).toReal

theorem nonnegMatPow_def (F : V → V → ℝ) (n : ℕ) (i j : V) :
    nonnegMatPow F n i j = (nonnegMatPowENNReal F n i j).toReal := rfl

theorem nonnegMatPow_nonneg (F : V → V → ℝ) (n : ℕ) (i j : V) :
    0 ≤ nonnegMatPow F n i j := ENNReal.toReal_nonneg

@[simp, grind =] theorem nonnegMatPow_zero_self (F : V → V → ℝ) (i : V) :
    nonnegMatPow F 0 i i = 1 := by simp [nonnegMatPow_def]

@[simp, grind =] theorem nonnegMatPow_zero_of_ne (F : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    nonnegMatPow F 0 i j = 0 := by simp [nonnegMatPow_def, hij]

theorem nonnegMatPow_zero_eq_ite (F : V → V → ℝ) (i j : V) [Decidable (i = j)] :
    nonnegMatPow F 0 i j = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact nonnegMatPow_zero_self F i
  · exact nonnegMatPow_zero_of_ne F h

theorem nonnegMatPow_one {F : V → V → ℝ} (hF : ∀ i j, 0 ≤ F i j) (i j : V) :
    nonnegMatPow F 1 i j = F i j := by
  rw [nonnegMatPow_def, nonnegMatPowENNReal_one, ENNReal.toReal_ofReal (hF i j)]

@[simp] theorem nonnegMatPow_transpose (F : V → V → ℝ) (n : ℕ) (i j : V) :
    nonnegMatPow (fun a b ↦ F b a) n i j = nonnegMatPow F n j i := by
  rw [nonnegMatPow_def, nonnegMatPowENNReal_transpose, ← nonnegMatPow_def]

/-- Predicate asserting that every power `F ^ n` has finite extended entries. -/
def HasFiniteMatPowers (F : V → V → ℝ) : Prop :=
  ∀ n : ℕ, ∀ i j : V, nonnegMatPowENNReal F n i j < ⊤

theorem hasFiniteMatPowers_def (F : V → V → ℝ) :
    HasFiniteMatPowers F = (∀ n : ℕ, ∀ i j : V, nonnegMatPowENNReal F n i j < ⊤) := rfl

@[simp, grind =] theorem hasFiniteMatPowers_iff {F : V → V → ℝ} :
    HasFiniteMatPowers F ↔ ∀ n : ℕ, ∀ i j : V, nonnegMatPowENNReal F n i j < ⊤ := Iff.rfl

theorem hasFiniteMatPowers_transpose_iff {F : V → V → ℝ} :
    HasFiniteMatPowers (fun a b ↦ F b a) ↔ HasFiniteMatPowers F := by
  simp only [hasFiniteMatPowers_iff, nonnegMatPowENNReal_transpose]
  exact ⟨fun h n i j ↦ h n j i, fun h n i j ↦ h n j i⟩

theorem ofReal_nonnegMatPow {F : V → V → ℝ} (hfin : HasFiniteMatPowers F) (n : ℕ) (i j : V) :
    ENNReal.ofReal (nonnegMatPow F n i j) = nonnegMatPowENNReal F n i j :=
  ENNReal.ofReal_toReal (hfin n i j).ne

theorem nonnegMatPow_pos_iff_ennreal {F : V → V → ℝ} (hfin : HasFiniteMatPowers F)
    (n : ℕ) (i j : V) : 0 < nonnegMatPow F n i j ↔ 0 < nonnegMatPowENNReal F n i j := by
  rw [nonnegMatPow_def, ENNReal.toReal_pos_iff, and_iff_left (hfin n i j)]

/-- Summability and Chapman–Kolmogorov identity for `nonnegMatPow` under
`HasFiniteMatPowers`. -/
theorem nonnegMatPow_add {F : V → V → ℝ} (hfin : HasFiniteMatPowers F) (m n : ℕ) (i j : V) :
    Summable (fun k : V ↦ nonnegMatPow F m i k * nonnegMatPow F n k j) ∧
      nonnegMatPow F (m + n) i j =
        ∑' k : V, nonnegMatPow F m i k * nonnegMatPow F n k j := by
  have hsum_enn :
      ∑' k : V, ENNReal.ofReal (nonnegMatPow F m i k * nonnegMatPow F n k j) < ⊤ := by
    simp_rw [ENNReal.ofReal_mul (nonnegMatPow_nonneg F m i _), ofReal_nonnegMatPow hfin,
      ← nonnegMatPowENNReal_add]
    exact hfin (m + n) i j
  have hsum : Summable (fun k : V ↦ nonnegMatPow F m i k * nonnegMatPow F n k j) := by
    have hs := ENNReal.summable_toReal hsum_enn.ne
    simpa [ENNReal.toReal_ofReal (mul_nonneg (nonnegMatPow_nonneg F m i _)
      (nonnegMatPow_nonneg F n _ j))] using hs
  refine ⟨hsum, (ENNReal.ofReal_eq_ofReal_iff (nonnegMatPow_nonneg F (m + n) i j)
    (tsum_nonneg fun k ↦
      mul_nonneg (nonnegMatPow_nonneg F m i k) (nonnegMatPow_nonneg F n k j))).mp ?_⟩
  rw [ofReal_nonnegMatPow hfin, nonnegMatPowENNReal_add,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦
      mul_nonneg (nonnegMatPow_nonneg F m i k) (nonnegMatPow_nonneg F n k j)) hsum]
  exact tsum_congr fun k ↦ by
    rw [ENNReal.ofReal_mul (nonnegMatPow_nonneg F m i k), ofReal_nonnegMatPow hfin,
      ofReal_nonnegMatPow hfin]

theorem mul_le_nonnegMatPow_add {F : V → V → ℝ} (hfin : HasFiniteMatPowers F)
    (m n : ℕ) (i k j : V) :
    nonnegMatPow F m i k * nonnegMatPow F n k j ≤ nonnegMatPow F (m + n) i j := by
  have h := nonnegMatPow_add hfin m n i j
  rw [h.2]; exact h.1.le_tsum k fun r _ ↦
    mul_nonneg (nonnegMatPow_nonneg F m i r) (nonnegMatPow_nonneg F n r j)

/-- A real matrix `F : V → V → ℝ` is **irreducible** if all entries are nonnegative and every
ordered pair `(i, j)` admits `n ≥ 1` with `0 < nonnegMatPow F n i j`. -/
def IsIrreducibleMat (F : V → V → ℝ) : Prop :=
  (∀ i j : V, 0 ≤ F i j) ∧ ∀ i j : V, ∃ n : ℕ, 0 < n ∧ 0 < nonnegMatPow F n i j

theorem isIrreducibleMat_def (F : V → V → ℝ) : IsIrreducibleMat F =
    ((∀ i j : V, 0 ≤ F i j) ∧ ∀ i j : V, ∃ n : ℕ, 0 < n ∧ 0 < nonnegMatPow F n i j) := rfl

@[simp, grind =] theorem isIrreducibleMat_iff {F : V → V → ℝ} : IsIrreducibleMat F ↔
    (∀ i j : V, 0 ≤ F i j) ∧ ∀ i j : V, ∃ n : ℕ, 0 < n ∧ 0 < nonnegMatPow F n i j := Iff.rfl

theorem IsIrreducibleMat.nonneg {F : V → V → ℝ} (hF : IsIrreducibleMat F) (i j : V) :
    0 ≤ F i j := hF.1 i j

theorem IsIrreducibleMat.exists_pos_pow {F : V → V → ℝ} (hF : IsIrreducibleMat F) (i j : V) :
    ∃ n : ℕ, 0 < n ∧ 0 < nonnegMatPow F n i j := hF.2 i j

theorem isIrreducibleMat_transpose_iff {F : V → V → ℝ} :
    IsIrreducibleMat (fun a b ↦ F b a) ↔ IsIrreducibleMat F := by
  simp only [isIrreducibleMat_iff, nonnegMatPow_transpose]
  exact and_congr ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩
    ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Positive return times `n ≥ 1` at state `i` with `0 < nonnegMatPow F n i i`. -/
def matReturnLengths (F : V → V → ℝ) (i : V) : Set ℕ :=
  {n : ℕ | 0 < n ∧ 0 < nonnegMatPow F n i i}

theorem matReturnLengths_def (F : V → V → ℝ) (i : V) :
    matReturnLengths F i = {n : ℕ | 0 < n ∧ 0 < nonnegMatPow F n i i} := rfl

@[simp, grind =] theorem mem_matReturnLengths {F : V → V → ℝ} {i : V} {n : ℕ} :
    n ∈ matReturnLengths F i ↔ 0 < n ∧ 0 < nonnegMatPow F n i i := Iff.rfl

/-- State period of `i` under `F`: the gcd of `matReturnLengths F i`. -/
noncomputable def matStatePeriod (F : V → V → ℝ) (i : V) : ℕ :=
  Nat.setGcd (matReturnLengths F i)

theorem matStatePeriod_def (F : V → V → ℝ) (i : V) :
    matStatePeriod F i = Nat.setGcd (matReturnLengths F i) := rfl

@[simp] theorem matStatePeriod_transpose (F : V → V → ℝ) (i : V) :
    matStatePeriod (fun a b ↦ F b a) i = matStatePeriod F i := by
  simp [matStatePeriod_def, matReturnLengths_def]

/-- Global period of `F`: the gcd of all positive return lengths across all states `i : V`. -/
noncomputable def matPeriod (F : V → V → ℝ) : ℕ :=
  Nat.setGcd (⋃ i : V, matReturnLengths F i)

theorem matPeriod_def (F : V → V → ℝ) :
    matPeriod F = Nat.setGcd (⋃ i : V, matReturnLengths F i) := rfl

@[simp] theorem matPeriod_transpose (F : V → V → ℝ) :
    matPeriod (fun a b ↦ F b a) = matPeriod F := by simp [matPeriod_def, matReturnLengths_def]

theorem matStatePeriod_dvd_of_pow_pos {F : V → V → ℝ} {i : V} {n : ℕ}
    (hn : 0 < n) (hpos : 0 < nonnegMatPow F n i i) : matStatePeriod F i ∣ n :=
  Nat.setGcd_dvd_of_mem ⟨hn, hpos⟩

theorem dvd_matStatePeriod_iff {F : V → V → ℝ} {i : V} {d : ℕ} :
    d ∣ matStatePeriod F i ↔ ∀ n : ℕ, 0 < n → 0 < nonnegMatPow F n i i → d ∣ n := by
  rw [matStatePeriod_def, Nat.dvd_setGcd_iff]
  exact ⟨fun h n hn hpos ↦ h n ⟨hn, hpos⟩, fun h n hn ↦ h n hn.1 hn.2⟩

theorem matStatePeriod_eq_of_isIrreducibleMat {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (i j : V) :
    matStatePeriod F i = matStatePeriod F j := by
  suffices h : ∀ {a b : V}, matStatePeriod F a ∣ matStatePeriod F b from Nat.dvd_antisymm h h
  intro a b
  obtain ⟨m, hm0, hm⟩ := hF.exists_pos_pow a b
  obtain ⟨n, _, hn⟩ := hF.exists_pos_pow b a
  have hmn : matStatePeriod F a ∣ m + n := matStatePeriod_dvd_of_pow_pos (Nat.add_pos_left hm0 n)
    (lt_of_lt_of_le (mul_pos hm hn) (mul_le_nonnegMatPow_add hfin m n a b a))
  refine dvd_matStatePeriod_iff.mpr fun k hk0 hk ↦ ?_
  have hlong : matStatePeriod F a ∣ m + k + n :=
    matStatePeriod_dvd_of_pow_pos (by omega) (lt_of_lt_of_le (mul_pos (mul_pos hm hk) hn)
      ((mul_le_mul_of_nonneg_right (mul_le_nonnegMatPow_add hfin m k a b b)
        (nonnegMatPow_nonneg F n b a)).trans (mul_le_nonnegMatPow_add hfin (m + k) n a b a)))
  rw [show m + k + n = k + (m + n) by omega] at hlong; exact (Nat.dvd_add_left hmn).mp hlong

theorem matPeriod_eq_matStatePeriod {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (i : V) :
    matPeriod F = matStatePeriod F i := by
  rw [matPeriod_def]
  refine Nat.dvd_antisymm (Nat.setGcd_mono (Set.subset_iUnion (matReturnLengths F) i)) ?_
  rw [Nat.dvd_setGcd_iff]; rintro n hn; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
  rw [matStatePeriod_eq_of_isIrreducibleMat hfin hF i j]
  exact matStatePeriod_dvd_of_pow_pos hj.1 hj.2

theorem one_le_matPeriod_of_isIrreducibleMat [Nonempty V] {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) : 1 ≤ matPeriod F := by
  obtain ⟨i⟩ := ‹Nonempty V›
  rw [matPeriod_eq_matStatePeriod hfin hF i]
  obtain ⟨n, hn0, hn⟩ := hF.exists_pos_pow i i
  refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
  have hd := matStatePeriod_dvd_of_pow_pos hn0 hn; rw [h0, zero_dvd_iff] at hd; omega

/-- Aperiodicity of `F`: every state has period `1`. -/
def IsAperiodicMat (F : V → V → ℝ) : Prop := ∀ i : V, matStatePeriod F i = 1

theorem isAperiodicMat_def (F : V → V → ℝ) :
    IsAperiodicMat F = (∀ i : V, matStatePeriod F i = 1) := rfl

@[simp, grind =] theorem isAperiodicMat_iff {F : V → V → ℝ} :
    IsAperiodicMat F ↔ ∀ i : V, matStatePeriod F i = 1 := Iff.rfl

theorem isAperiodicMat_iff_matPeriod_eq_one [Nonempty V] {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) :
    IsAperiodicMat F ↔ matPeriod F = 1 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  rw [isAperiodicMat_iff, matPeriod_eq_matStatePeriod hfin hF i]
  exact ⟨fun h ↦ h i, fun h j ↦ (matStatePeriod_eq_of_isIrreducibleMat hfin hF j i).trans h⟩

theorem isAperiodicMat_of_pos_diag {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) {i₀ : V} (hpos : 0 < F i₀ i₀) :
    IsAperiodicMat F := by
  have hi₀ : matStatePeriod F i₀ = 1 := Nat.dvd_one.mp
    (matStatePeriod_dvd_of_pow_pos one_pos (by rwa [nonnegMatPow_one hF.nonneg]))
  intro j; exact (matStatePeriod_eq_of_isIrreducibleMat hfin hF j i₀).trans hi₀

theorem eventually_pos_nonnegMatPow_matPeriod_mul {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (i : V) :
    ∀ᶠ k in atTop, 0 < nonnegMatPow F (k * matPeriod F) i i := by
  rw [matPeriod_eq_matStatePeriod hfin hF i]
  have hp : 0 < matStatePeriod F i := by
    have _ : Nonempty V := ⟨i⟩
    rw [← matPeriod_eq_matStatePeriod hfin hF i]; exact one_le_matPeriod_of_isIrreducibleMat hfin hF
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Nat.eventually_mem_of_setGcd_dvd
    (s := matReturnLengths F i) fun a ha b hb ↦ ⟨Nat.add_pos_left ha.1 _,
      lt_of_lt_of_le (mul_pos ha.2 hb.2) (mul_le_nonnegMatPow_add hfin a b i i i)⟩)
  exact eventually_atTop.mpr ⟨N, fun k hk ↦ (hN (k * matStatePeriod F i)
    (hk.trans (Nat.le_mul_of_pos_right k hp)) (dvd_mul_left _ _)).2⟩

theorem nonnegMatPow_self_eq_zero_of_not_dvd {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (i : V) {n : ℕ}
    (hndvd : ¬ matPeriod F ∣ n) : nonnegMatPow F n i i = 0 := by
  refine le_antisymm ?_ (nonnegMatPow_nonneg F n i i)
  by_contra hlt; push Not at hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact hndvd (dvd_zero _)
  · rw [matPeriod_eq_matStatePeriod hfin hF i] at hndvd
    exact hndvd (matStatePeriod_dvd_of_pow_pos hn0 hlt)

/-- `HasPerronValue F lam`: `lam > 0` is the limit of `(F ^ (k * p)_{ii}) ^ (1 / (k * p))`
for `p = matPeriod F`, working uniformly for all periods `p ≥ 1`. -/
def HasPerronValue (F : V → V → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ (Nonempty V → 0 < matPeriod F) ∧ ∀ i : V,
    Tendsto (fun k : ℕ ↦
      nonnegMatPow F (k * matPeriod F) i i ^ (1 / ((k * matPeriod F : ℕ) : ℝ)))
      atTop (𝓝 lam)

theorem hasPerronValue_def (F : V → V → ℝ) (lam : ℝ) : HasPerronValue F lam =
    (0 < lam ∧ (Nonempty V → 0 < matPeriod F) ∧ ∀ i : V, Tendsto (fun k : ℕ ↦
      nonnegMatPow F (k * matPeriod F) i i ^ (1 / ((k * matPeriod F : ℕ) : ℝ)))
      atTop (𝓝 lam)) := rfl

@[simp, grind =] theorem hasPerronValue_iff {F : V → V → ℝ} {lam : ℝ} : HasPerronValue F lam ↔
    0 < lam ∧ (Nonempty V → 0 < matPeriod F) ∧ ∀ i : V, Tendsto (fun k : ℕ ↦
      nonnegMatPow F (k * matPeriod F) i i ^ (1 / ((k * matPeriod F : ℕ) : ℝ)))
      atTop (𝓝 lam) := Iff.rfl

theorem HasPerronValue.pos {F : V → V → ℝ} {lam : ℝ} (hlam : HasPerronValue F lam) :
    0 < lam := hlam.1

theorem HasPerronValue.unique [Nonempty V] {F : V → V → ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : HasPerronValue F lam₁) (h₂ : HasPerronValue F lam₂) : lam₁ = lam₂ := by
  obtain ⟨i⟩ := ‹Nonempty V›; exact tendsto_nhds_unique (h₁.2.2 i) (h₂.2.2 i)

theorem hasPerronValue_transpose_iff {F : V → V → ℝ} {lam : ℝ} :
    HasPerronValue (fun a b ↦ F b a) lam ↔ HasPerronValue F lam := by simp [hasPerronValue_iff]

private lemma tendsto_rpow_const_mul_ratio {f : ℕ → ℝ} {a b : ℕ → ℕ} {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hf_nn : ∀ k, 0 ≤ f k)
    (hf : Tendsto (fun k : ℕ ↦ f k ^ (1 / ((a k : ℕ) : ℝ))) atTop (𝓝 lam))
    (ha : Tendsto (fun k : ℕ ↦ ((a k : ℕ) : ℝ)) atTop atTop)
    (hb : Tendsto (fun k : ℕ ↦ ((b k : ℕ) : ℝ)) atTop atTop)
    (hrat : Tendsto (fun k : ℕ ↦ ((a k : ℕ) : ℝ) / ((b k : ℕ) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ ↦ (c * f k) ^ (1 / ((b k : ℕ) : ℝ))) atTop (𝓝 lam) := by
  have hc_pow : Tendsto (fun k : ℕ ↦ c ^ ((1 : ℝ) / ((b k : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb) (Or.inl hc.ne')
  have hbase : Tendsto (fun k : ℕ ↦
      (f k ^ (1 / ((a k : ℕ) : ℝ))) ^ (((a k : ℕ) : ℝ) / ((b k : ℕ) : ℝ))) atTop (𝓝 lam) := by
    simpa [Real.rpow_one] using hf.rpow hrat (Or.inl hlam.ne')
  simpa only [one_mul] using (hc_pow.mul hbase).congr' (by
    filter_upwards [ha.eventually_gt_atTop 0, hb.eventually_gt_atTop 0] with k hka hkb
    rw [Real.mul_rpow hc.le (hf_nn k), ← Real.rpow_mul (hf_nn k)]
    congr 2; field_simp [hka.ne', hkb.ne'])

private lemma tendsto_nat_mul_add_div {p : ℕ} (hp : 0 < p) (a b c d : ℕ) :
    Tendsto (fun k : ℕ ↦ (((k + a) * p + b : ℕ) : ℝ) / (((k + c) * p + d : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hnum : Tendsto (fun k : ℕ ↦ (p : ℝ) + ((a * p + b : ℕ) : ℝ) / (k : ℝ))
      atTop (𝓝 (p : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (p : ℝ))).add
      ((tendsto_const_nhds (x := ((a * p + b : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hden : Tendsto (fun k : ℕ ↦ (p : ℝ) + ((c * p + d : ℕ) : ℝ) / (k : ℝ))
      atTop (𝓝 (p : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (p : ℝ))).add
      ((tendsto_const_nhds (x := ((c * p + d : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun k : ℕ ↦
      ((p : ℝ) + ((a * p + b : ℕ) : ℝ) / (k : ℝ)) /
        ((p : ℝ) + ((c * p + d : ℕ) : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
    simpa [Pi.div_def, div_self hp0] using hnum.div hden hp0
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hk0]; ring

private lemma tendsto_rpow_squeeze_mul {f g : ℕ → ℝ} {p q₁ q₂ m : ℕ} {lam c₁ c₂ : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ k, 0 ≤ g k)
    (hf : Tendsto (fun k : ℕ ↦ f k ^ (1 / ((k * p : ℕ) : ℝ))) atTop (𝓝 lam))
    (hlo : ∀ᶠ k in atTop, c₁ * f (k - q₁) ≤ g k) (hhi : ∀ᶠ k in atTop, g k ≤ c₂ * f (k + q₂)) :
    Tendsto (fun k : ℕ ↦ g k ^ (1 / ((k * p + m : ℕ) : ℝ))) atTop (𝓝 lam) := by
  have hkp : Tendsto (fun k : ℕ ↦ ((k * p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_id.atTop_mul_const' hp)
  have hkpm : Tendsto (fun k : ℕ ↦ ((k * p + m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (k * p) m)
      (Filter.tendsto_id.atTop_mul_const' hp))
  have hlow0 := tendsto_rpow_const_mul_ratio hlam hc₁ hf_nn hf hkp
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun k ↦ Nat.le_add_right ((k + q₁) * p) m) ((tendsto_add_atTop_nat q₁).atTop_mul_const' hp)))
    (tendsto_nat_mul_add_div hp 0 0 q₁ m)
  have hlow : Tendsto (fun k : ℕ ↦ (c₁ * f (k - q₁)) ^ (1 / ((k * p + m : ℕ) : ℝ)))
      atTop (𝓝 lam) := by
    refine (hlow0.comp (tendsto_sub_atTop_nat q₁)).congr' ?_
    filter_upwards [eventually_ge_atTop (q₁ + 1)] with k hk
    simp only [Function.comp_apply, Nat.sub_add_cancel (by omega : q₁ ≤ k)]
  have hhigh := tendsto_rpow_const_mul_ratio hlam hc₂ (fun k ↦ hf_nn (k + q₂))
    (hf.comp (tendsto_add_atTop_nat q₂))
    (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat q₂).atTop_mul_const' hp)) hkpm
    (tendsto_nat_mul_add_div hp q₂ 0 0 m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hlo.mono fun k hk ↦ Real.rpow_le_rpow (mul_nonneg hc₁.le (hf_nn _)) hk (by positivity))
    (hhi.mono fun k hk ↦ Real.rpow_le_rpow (hg_nn k) hk (by positivity))

theorem HasPerronValue.tendsto_rpow_off_diag {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (i j : V) {m : ℕ} (hm : 0 < nonnegMatPow F m i j) :
    Tendsto (fun k : ℕ ↦
      nonnegMatPow F (k * matPeriod F + m) i j ^
        (1 / ((k * matPeriod F + m : ℕ) : ℝ))) atTop (𝓝 lam) := by
  have _ : Nonempty V := ⟨i⟩
  set p := matPeriod F
  have hp : 0 < p := one_le_matPeriod_of_isIrreducibleMat hfin hF
  obtain ⟨r, hr0, hr⟩ := hF.exists_pos_pow j i
  have hdvd : p ∣ m + r := by
    have hpeq : p = matStatePeriod F i := matPeriod_eq_matStatePeriod hfin hF i; rw [hpeq]
    exact matStatePeriod_dvd_of_pow_pos (Nat.add_pos_right m hr0)
      (lt_of_lt_of_le (mul_pos hm hr) (mul_le_nonnegMatPow_add hfin m r i j i))
  obtain ⟨q, hq⟩ := hdvd
  refine tendsto_rpow_squeeze_mul (f := fun k ↦ nonnegMatPow F (k * p) i i)
    (g := fun k ↦ nonnegMatPow F (k * p + m) i j) (q₁ := 0) (q₂ := q) (m := m) hp hlam.pos hm
    (inv_pos.mpr hr) (fun _ ↦ nonnegMatPow_nonneg _ _ _ _) (fun _ ↦ nonnegMatPow_nonneg _ _ _ _)
    (hlam.2.2 i) (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
  · rw [Nat.sub_zero, mul_comm (nonnegMatPow F m i j)]
    exact mul_le_nonnegMatPow_add hfin (k * p) m i i j
  · have hbound := mul_le_nonnegMatPow_add hfin (k * p + m) r i j i
    have hidx : k * p + m + r = (k + q) * p := by have : p * q = m + r := hq.symm; nlinarith
    rw [hidx] at hbound; exact (le_inv_mul_iff₀ hr).mpr (by simpa [mul_comm] using hbound)

theorem HasPerronValue.tendsto_rpow_of_isAperiodicMat [Nonempty V] {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hap : IsAperiodicMat F)
    (hlam : HasPerronValue F lam) (i j : V) :
    Tendsto (fun n : ℕ ↦ nonnegMatPow F n i j ^ (1 / (n : ℝ))) atTop (𝓝 lam) := by
  obtain ⟨m, _, hm⟩ := hF.exists_pos_pow i j
  have ht := hlam.tendsto_rpow_off_diag hfin hF i j hm
  rw [(isAperiodicMat_iff_matPeriod_eq_one hfin hF).mp hap] at ht
  simp only [mul_one] at ht; exact (tendsto_add_atTop_iff_nat m).mp ht

theorem hasPerronValue_of_tendsto_at {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) {i₀ : V} {lam : ℝ}
    (hlam_pos : 0 < lam)
    (hlim : Tendsto (fun k : ℕ ↦
      nonnegMatPow F (k * matPeriod F) i₀ i₀ ^ (1 / ((k * matPeriod F : ℕ) : ℝ)))
      atTop (𝓝 lam)) :
    HasPerronValue F lam := by
  have _ : Nonempty V := ⟨i₀⟩; set p := matPeriod F
  have hp : 0 < p := one_le_matPeriod_of_isIrreducibleMat hfin hF
  refine ⟨hlam_pos, fun _ ↦ hp, fun i ↦ ?_⟩
  obtain ⟨a, ha0, ha⟩ := hF.exists_pos_pow i i₀; obtain ⟨b, _, hb⟩ := hF.exists_pos_pow i₀ i
  have hdvd : p ∣ a + b := by
    have hpeq : p = matStatePeriod F i₀ := matPeriod_eq_matStatePeriod hfin hF i₀; rw [hpeq]
    exact matStatePeriod_dvd_of_pow_pos (Nat.add_pos_left ha0 b) (lt_of_lt_of_le (mul_pos hb ha)
      (by rw [add_comm a b]; exact mul_le_nonnegMatPow_add hfin b a i₀ i i₀))
  obtain ⟨q, hq⟩ := hdvd
  refine tendsto_rpow_squeeze_mul (f := fun k ↦ nonnegMatPow F (k * p) i₀ i₀)
    (g := fun k ↦ nonnegMatPow F (k * p) i i) (q₁ := q) (q₂ := q) (m := 0) hp hlam_pos
    (mul_pos ha hb) (inv_pos.mpr (mul_pos hb ha))
    (fun _ ↦ nonnegMatPow_nonneg _ _ _ _) (fun _ ↦ nonnegMatPow_nonneg _ _ _ _) hlim
    (eventually_atTop.mpr ⟨q, fun k hk ↦ ?_⟩) (Eventually.of_forall fun k ↦ ?_)
  · have hk_eq : k * p = a + ((k - q) * p + b) := by
      have : p * q = a + b := hq.symm
      have : (k - q) * p + q * p = k * p := by rw [← add_mul, Nat.sub_add_cancel hk]
      nlinarith
    rw [hk_eq]
    calc nonnegMatPow F a i i₀ * nonnegMatPow F b i₀ i * nonnegMatPow F ((k - q) * p) i₀ i₀
        = nonnegMatPow F a i i₀ *
            (nonnegMatPow F ((k - q) * p) i₀ i₀ * nonnegMatPow F b i₀ i) := by ring
      _ ≤ nonnegMatPow F a i i₀ * nonnegMatPow F ((k - q) * p + b) i₀ i :=
          mul_le_mul_of_nonneg_left (mul_le_nonnegMatPow_add hfin ((k - q) * p) b i₀ i₀ i) ha.le
      _ ≤ nonnegMatPow F (a + ((k - q) * p + b)) i i :=
          mul_le_nonnegMatPow_add hfin a ((k - q) * p + b) i i₀ i
  · have hk_eq : b + k * p + a = (k + q) * p := by have : p * q = a + b := hq.symm; nlinarith
    have hbound : nonnegMatPow F b i₀ i * nonnegMatPow F (k * p) i i * nonnegMatPow F a i i₀ ≤
        nonnegMatPow F ((k + q) * p) i₀ i₀ := by
      rw [← hk_eq]; exact (mul_le_mul_of_nonneg_right
        (mul_le_nonnegMatPow_add hfin b (k * p) i₀ i i) ha.le).trans
        (mul_le_nonnegMatPow_add hfin (b + k * p) a i₀ i i₀)
    exact (le_inv_mul_iff₀ (mul_pos hb ha)).mpr (by linarith)

theorem exists_hasPerronValue_of_bddAbove [Nonempty V] {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (i₀ : V) {B : ℝ}
    (hB : ∀ k : ℕ, 0 < k →
      nonnegMatPow F (k * matPeriod F) i₀ i₀ ^ (1 / ((k * matPeriod F : ℕ) : ℝ)) ≤ B) :
    ∃ lam : ℝ, HasPerronValue F lam := by
  set p := matPeriod F; have hp : 0 < p := one_le_matPeriod_of_isIrreducibleMat hfin hF
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_pos_nonnegMatPow_matPeriod_mul hfin hF i₀)
  change ∀ k, K₀ ≤ k → 0 < nonnegMatPow F (k * p) i₀ i₀ at hK₀
  set K := max K₀ 1
  set f : ℕ → ℝ := fun k ↦ nonnegMatPow F (k * p) i₀ i₀ ^ (1 / ((k * p : ℕ) : ℝ))
  let S : Set ℝ := f '' Set.Ici K
  have hS_bdd : BddAbove S := ⟨B, by
    rintro _ ⟨k, hk, rfl⟩
    exact hB k (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K₀ 1).trans (Set.mem_Ici.mp hk)))⟩
  set lam := sSup S
  have hlam_pos : 0 < lam := (Real.rpow_pos_of_pos (hK₀ K (le_max_left _ _)) _).trans_le
    (le_csSup hS_bdd ⟨K, Set.mem_Ici.mpr le_rfl, rfl⟩)
  refine ⟨lam, hasPerronValue_of_tendsto_at hfin hF (i₀ := i₀) hlam_pos ?_⟩
  rw [tendsto_order]
  refine ⟨fun l hl ↦ ?_, fun L hL ↦ eventually_atTop.mpr ⟨K, fun k hk ↦
    lt_of_le_of_lt (le_csSup hS_bdd ⟨k, Set.mem_Ici.mpr hk, rfl⟩) hL⟩⟩
  obtain ⟨_, ⟨n, hnK, rfl⟩, hln⟩ :=
    exists_lt_of_lt_csSup (⟨f K, ⟨K, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ : S.Nonempty) hl
  have hnK' : K ≤ n := Set.mem_Ici.mp hnK
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K₀ 1).trans hnK')
  obtain ⟨m_min, hm_min_pos, hm_min_le⟩ : ∃ m_min : ℝ, 0 < m_min ∧
      ∀ r < n, m_min ≤ nonnegMatPow F ((n + r) * p) i₀ i₀ := by
    let t := Finset.range n
    refine ⟨t.inf' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun r ↦ nonnegMatPow F ((n + r) * p) i₀ i₀),
      (Finset.lt_inf'_iff _).mpr fun r _ ↦
        hK₀ (n + r) ((le_max_left K₀ 1).trans (hnK'.trans (Nat.le_add_right n r))),
      fun r hr ↦ Finset.inf'_le _ (Finset.mem_range.mpr hr)⟩
  have hfn_pos : 0 < nonnegMatPow F (n * p) i₀ i₀ := hK₀ n ((le_max_left K₀ 1).trans hnK')
  have hpow_le : ∀ s : ℕ, nonnegMatPow F (n * p) i₀ i₀ ^ s ≤
      nonnegMatPow F (s * n * p) i₀ i₀ := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, show (s + 1) * n * p = s * n * p + n * p by ring]
      exact (mul_le_mul_of_nonneg_right ih hfn_pos.le).trans
        (mul_le_nonnegMatPow_add hfin (s * n * p) (n * p) i₀ i₀ i₀)
  have hsub : Tendsto (fun m : ℕ ↦ (nonnegMatPow F (n * p) i₀ i₀ ^ (m / n - 1)) ^
      (1 / (((m / n - 1 : ℕ) * n * p : ℕ) : ℝ))) atTop (𝓝 (f n)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2 * n, fun m hm ↦ ?_⟩); dsimp only
    have hdiv2 : 2 ≤ m / n := (Nat.le_div_iff_mul_le hn_pos).mpr (by omega)
    have hmn1 : ((m / n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnp0 : (0 : ℝ) < ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn_pos hp
    have hexp0 : (0 : ℝ) < (((m / n - 1 : ℕ) * n * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) hn_pos) hp
    rw [show f n = nonnegMatPow F (n * p) i₀ i₀ ^ (1 / ((n * p : ℕ) : ℝ)) from rfl,
      ← Real.rpow_natCast _ (m / n - 1), ← Real.rpow_mul hfn_pos.le]
    congr 1; push_cast; field_simp [hmn1, hnp0.ne', hexp0.ne']
  have ha_top : Tendsto (fun m : ℕ ↦ (((m / n - 1 : ℕ) * n * p : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; obtain ⟨M, hM⟩ := exists_nat_gt b
    exact ⟨(M + 2) * n, fun m hm ↦ hM.le.trans (by
      have hdiv : M + 2 ≤ m / n := (Nat.le_div_iff_mul_le hn_pos).mpr hm
      exact_mod_cast (le_trans (by omega : M ≤ m / n - 1)
        (Nat.le_mul_of_pos_right _ hn_pos)).trans (Nat.le_mul_of_pos_right _ hp))⟩
  have hrat : Tendsto (fun m : ℕ ↦ (((m / n - 1 : ℕ) * n * p : ℕ) : ℝ) / ((m * p : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hlo : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (2 * n : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 * n : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 * n + 1)] with m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hmp0 : (0 : ℝ) < ((m * p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hp
      have hnat1 : m ≤ (m / n) * n + n := by
        have := Nat.div_add_mod m n; have := Nat.mod_lt m hn_pos; nlinarith
      have hsub' : m - 2 * n ≤ (m / n - 1) * n := by rw [Nat.sub_mul, one_mul]; omega
      have hr1 : ((m : ℝ) - 2 * n) * p ≤ (((m / n - 1 : ℕ) * n * p : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_right p hsub')
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this; push_cast at this ⊢; exact this
      have hdiv_eq : (2 * (n : ℝ)) / m * ((m : ℝ) * p) = 2 * (n : ℝ) * p := by
        field_simp [hm0.ne']
      rw [le_div_iff₀ hmp0, sub_mul, one_mul, Nat.cast_mul]; linarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hmp0 : (0 : ℝ) < ((m * p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hp
      refine (div_le_one hmp0).mpr ?_; exact_mod_cast Nat.mul_le_mul_right p
        ((Nat.mul_le_mul_right n (Nat.sub_le _ _)).trans (Nat.div_mul_le_self m n))
  have hlim_aux := tendsto_rpow_const_mul_ratio (Real.rpow_pos_of_pos hfn_pos _) hm_min_pos
    (fun m ↦ pow_nonneg hfn_pos.le _) hsub ha_top
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_id.atTop_mul_const' hp)) hrat
  filter_upwards [(hlim_aux.eventually (lt_mem_nhds hln)),
    eventually_ge_atTop (2 * n + 1)] with m hm_lt hm
  have hdiv1 : 1 ≤ m / n := (Nat.le_div_iff_mul_le hn_pos).mpr (by omega)
  have hstep : m * p = (n + m % n) * p + (m / n - 1) * n * p := calc
    m * p = (n * (m / n) + m % n) * p := by rw [Nat.div_add_mod m n]
    _ = (n * ((m / n - 1) + 1) + m % n) * p := by rw [Nat.sub_add_cancel hdiv1]
    _ = (n + m % n) * p + (m / n - 1) * n * p := by ring
  exact lt_of_lt_of_le hm_lt (Real.rpow_le_rpow
    (mul_nonneg hm_min_pos.le (pow_nonneg hfn_pos.le _)) (by
      rw [hstep]
      exact (mul_le_mul (hm_min_le (m % n) (Nat.mod_lt m hn_pos))
        (hpow_le (m / n - 1)) (pow_nonneg hfn_pos.le _) (nonnegMatPow_nonneg _ _ _ _)).trans
        (mul_le_nonnegMatPow_add hfin ((n + m % n) * p) ((m / n - 1) * n * p) i₀ i₀ i₀))
    (by positivity))

/-- Transience at `lam`: `0 < lam` and `∑_{n ≥ 1} F^n_{ij} lam^{-n} < ⊤` for all `i, j`. -/
def IsTransientMat (F : V → V → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ i j : V,
    (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i j * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤

theorem isTransientMat_def (F : V → V → ℝ) (lam : ℝ) : IsTransientMat F lam = (0 < lam ∧ ∀ i j : V,
    (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i j * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤) := rfl

@[simp, grind =] theorem isTransientMat_iff {F : V → V → ℝ} {lam : ℝ} :
    IsTransientMat F lam ↔ 0 < lam ∧ ∀ i j : V,
    (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i j * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤ := Iff.rfl

/-- Recurrence at `lam`: `0 < lam` and `∑_{n ≥ 1} F^n_{ij} lam^{-n} = ⊤` for all `i, j`. -/
def IsRecurrentMat (F : V → V → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ i j : V,
    (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i j * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = ⊤

theorem isRecurrentMat_def (F : V → V → ℝ) (lam : ℝ) : IsRecurrentMat F lam = (0 < lam ∧ ∀ i j : V,
    (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i j * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = ⊤) := rfl

@[simp, grind =] theorem isRecurrentMat_iff {F : V → V → ℝ} {lam : ℝ} :
    IsRecurrentMat F lam ↔ 0 < lam ∧ ∀ i j : V,
    (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i j * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = ⊤ := Iff.rfl

theorem isRecurrentMat_transpose_iff {F : V → V → ℝ} {lam : ℝ} :
    IsRecurrentMat (fun a b ↦ F b a) lam ↔ IsRecurrentMat F lam := by
  simp only [isRecurrentMat_iff, nonnegMatPowENNReal_transpose]
  exact and_congr Iff.rfl ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

theorem isRecurrentMat_iff_tsum_eq_top_at {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) {lam : ℝ} (hlam : 0 < lam)
    (i₀ j₀ : V) :
    IsRecurrentMat F lam ↔
      (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i₀ j₀ * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = ⊤ := by
  refine ⟨fun h ↦ h.2 i₀ j₀, fun htop ↦ ⟨hlam, fun i j ↦ ?_⟩⟩
  obtain ⟨a, _, ha⟩ := hF.exists_pos_pow i i₀; obtain ⟨b, _, hb⟩ := hF.exists_pos_pow j₀ j
  have ha_pos : (0 : ℝ≥0∞) < nonnegMatPowENNReal F a i i₀ * (ENNReal.ofReal lam)⁻¹ ^ a :=
    ENNReal.mul_pos ((nonnegMatPow_pos_iff_ennreal hfin a i i₀).mp ha).ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
  have hb_pos : (0 : ℝ≥0∞) < nonnegMatPowENNReal F b j₀ j * (ENNReal.ofReal lam)⁻¹ ^ b :=
    ENNReal.mul_pos ((nonnegMatPow_pos_iff_ennreal hfin b j₀ j).mp hb).ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
  have hmul_top :
      (nonnegMatPowENNReal F a i i₀ * (ENNReal.ofReal lam)⁻¹ ^ a) *
        (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i₀ j₀ * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) *
        (nonnegMatPowENNReal F b j₀ j * (ENNReal.ofReal lam)⁻¹ ^ b) = ⊤ := by
    rw [htop, ENNReal.mul_top ha_pos.ne', ENNReal.top_mul hb_pos.ne']
  refine top_unique (hmul_top ▸ ?_)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine (tsum_le_tsum fun n ↦ ?_).trans (tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ ↦ a + n + b) (fun m n h ↦ by dsimp only at h; omega)
    (fun n ↦ nonnegMatPowENNReal F (n + 1) i j * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)))
  have hpow : nonnegMatPowENNReal F a i i₀ * nonnegMatPowENNReal F (n + 1) i₀ j₀ *
      nonnegMatPowENNReal F b j₀ j ≤ nonnegMatPowENNReal F (a + n + b + 1) i j := by
    rw [show a + n + b + 1 = a + (n + 1) + b by omega]
    exact (mul_le_mul_left (mul_le_nonnegMatPowENNReal_add F a (n + 1) i i₀ j₀) _).trans
      (mul_le_nonnegMatPowENNReal_add F (a + (n + 1)) b i j₀ j)
  have hexp : (ENNReal.ofReal lam)⁻¹ ^ a * (ENNReal.ofReal lam)⁻¹ ^ (n + 1) *
      (ENNReal.ofReal lam)⁻¹ ^ b = (ENNReal.ofReal lam)⁻¹ ^ (a + n + b + 1) := by
    rw [← _root_.pow_add, ← _root_.pow_add, show a + (n + 1) + b = a + n + b + 1 by omega]
  calc nonnegMatPowENNReal F a i i₀ * (ENNReal.ofReal lam)⁻¹ ^ a *
        (nonnegMatPowENNReal F (n + 1) i₀ j₀ * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) *
        (nonnegMatPowENNReal F b j₀ j * (ENNReal.ofReal lam)⁻¹ ^ b)
      = (nonnegMatPowENNReal F a i i₀ * nonnegMatPowENNReal F (n + 1) i₀ j₀ *
          nonnegMatPowENNReal F b j₀ j) * ((ENNReal.ofReal lam)⁻¹ ^ a *
          (ENNReal.ofReal lam)⁻¹ ^ (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ b) := by ring
    _ ≤ nonnegMatPowENNReal F (a + n + b + 1) i j *
          (ENNReal.ofReal lam)⁻¹ ^ (a + n + b + 1) := by rw [hexp]; gcongr

theorem isTransientMat_iff_tsum_lt_top_at {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) {lam : ℝ} (hlam : 0 < lam)
    (i₀ j₀ : V) :
    IsTransientMat F lam ↔
      (∑' n : ℕ, nonnegMatPowENNReal F (n + 1) i₀ j₀ * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤ := by
  refine ⟨fun h ↦ h.2 i₀ j₀, fun hlt ↦ ⟨hlam, fun i j ↦ ?_⟩⟩
  by_contra hnot; rw [not_lt, top_le_iff] at hnot
  exact hlt.ne ((isRecurrentMat_iff_tsum_eq_top_at hfin hF hlam i j).mpr hnot |>.2 i₀ j₀)

theorem isTransientMat_iff_not_isRecurrentMat [Nonempty V] {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) {lam : ℝ} (hlam : 0 < lam) :
    IsTransientMat F lam ↔ ¬ IsRecurrentMat F lam := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [isTransientMat_iff_tsum_lt_top_at hfin hF hlam i₀ i₀,
    isRecurrentMat_iff_tsum_eq_top_at hfin hF hlam i₀ i₀, lt_top_iff_ne_top]

theorem isRecurrentMat_iff_tsum_zero_eq_top {F : V → V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) {lam : ℝ} (hlam : 0 < lam) (i₀ : V) :
    IsRecurrentMat F lam ↔
      (∑' n : ℕ, nonnegMatPowENNReal F n i₀ i₀ * (ENNReal.ofReal lam)⁻¹ ^ n) = ⊤ := by
  rw [isRecurrentMat_iff_tsum_eq_top_at hfin hF hlam i₀ i₀]
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp [ENNReal.add_eq_top]

/-- Extended nonnegative taboo / first-return weight `t_{ij}(n)`: `0` at `0`, `F_{ij}` at `1`,
and `∑_{k ≠ i} t_{ik}(n + 1) F_{kj}` at `n + 2`. -/
noncomputable def firstReturnWeightENNReal (F : V → V → ℝ) (i j : V) : ℕ → ℝ≥0∞
  | 0 => 0
  | 1 => ENNReal.ofReal (F i j)
  | n + 2 => by
    classical
    exact ∑' k : V, if k = i then 0 else
      firstReturnWeightENNReal F i k (n + 1) * ENNReal.ofReal (F k j)

@[simp, grind =] theorem firstReturnWeightENNReal_zero (F : V → V → ℝ) (i j : V) :
    firstReturnWeightENNReal F i j 0 = 0 := rfl

@[simp, grind =] theorem firstReturnWeightENNReal_one (F : V → V → ℝ) (i j : V) :
    firstReturnWeightENNReal F i j 1 = ENNReal.ofReal (F i j) := rfl

theorem firstReturnWeightENNReal_succ_succ (F : V → V → ℝ) (i j : V) (n : ℕ) [DecidableEq V] :
    firstReturnWeightENNReal F i j (n + 2) =
      ∑' k : V, if k = i then 0 else
        firstReturnWeightENNReal F i k (n + 1) * ENNReal.ofReal (F k j) := by
  classical change (∑' k : V, @ite _ (k = i) (Classical.propDecidable _) 0
    (firstReturnWeightENNReal F i k (n + 1) * ENNReal.ofReal (F k j))) = _; congr!

theorem firstReturnWeightENNReal_le_nonnegMatPowENNReal (F : V → V → ℝ) (i j : V) (n : ℕ) :
    firstReturnWeightENNReal F i j n ≤ nonnegMatPowENNReal F n i j := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => rw [firstReturnWeightENNReal_one, nonnegMatPowENNReal_one]
    | succ n =>
      classical rw [firstReturnWeightENNReal_succ_succ, nonnegMatPowENNReal_succ]
      refine tsum_le_tsum fun k ↦ ?_; split_ifs; exacts [bot_le, mul_le_mul_left (ih k) _]

/-- Real-valued taboo / first-return weight `t_{ij}(n)`. -/
noncomputable def firstReturnWeight (F : V → V → ℝ) (i j : V) (n : ℕ) : ℝ :=
  (firstReturnWeightENNReal F i j n).toReal

theorem firstReturnWeight_def (F : V → V → ℝ) (i j : V) (n : ℕ) :
    firstReturnWeight F i j n = (firstReturnWeightENNReal F i j n).toReal := rfl

theorem firstReturnWeight_nonneg (F : V → V → ℝ) (i j : V) (n : ℕ) :
    0 ≤ firstReturnWeight F i j n := ENNReal.toReal_nonneg

@[simp, grind =] theorem firstReturnWeight_zero (F : V → V → ℝ) (i j : V) :
    firstReturnWeight F i j 0 = 0 := by simp [firstReturnWeight_def]

theorem firstReturnWeight_one {F : V → V → ℝ} (hF : ∀ a b, 0 ≤ F a b) (i j : V) :
    firstReturnWeight F i j 1 = F i j := by
  rw [firstReturnWeight_def, firstReturnWeightENNReal_one, ENNReal.toReal_ofReal (hF i j)]

/-- Positive recurrence of `F` at `lam`: `F` is `lam`-recurrent and
`∑' n, (n + 1) * t_{ii}(n + 1) * lam ^ (-(n + 1)) < ⊤` for every `i : V`. -/
def IsPositiveRecurrentMat (F : V → V → ℝ) (lam : ℝ) : Prop :=
  IsRecurrentMat F lam ∧ ∀ i : V,
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
      firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤

theorem isPositiveRecurrentMat_def (F : V → V → ℝ) (lam : ℝ) : IsPositiveRecurrentMat F lam =
    (IsRecurrentMat F lam ∧ ∀ i : V, (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
      firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤) := rfl

@[simp, grind =] theorem isPositiveRecurrentMat_iff {F : V → V → ℝ} {lam : ℝ} :
    IsPositiveRecurrentMat F lam ↔ IsRecurrentMat F lam ∧ ∀ i : V,
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
        firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤ := Iff.rfl

/-- Null recurrence of `F` at `lam`: `F` is `lam`-recurrent and
`∑' n, (n + 1) * t_{ii}(n + 1) * lam ^ (-(n + 1)) = ⊤` for every `i : V`. -/
def IsNullRecurrentMat (F : V → V → ℝ) (lam : ℝ) : Prop :=
  IsRecurrentMat F lam ∧ ∀ i : V,
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
      firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = ⊤

theorem isNullRecurrentMat_def (F : V → V → ℝ) (lam : ℝ) : IsNullRecurrentMat F lam =
    (IsRecurrentMat F lam ∧ ∀ i : V, (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
      firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = ⊤) := rfl

@[simp, grind =] theorem isNullRecurrentMat_iff {F : V → V → ℝ} {lam : ℝ} :
    IsNullRecurrentMat F lam ↔ IsRecurrentMat F lam ∧ ∀ i : V,
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
        firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = ⊤ := Iff.rfl

theorem IsPositiveRecurrentMat.isRecurrentMat {F : V → V → ℝ} {lam : ℝ}
    (h : IsPositiveRecurrentMat F lam) : IsRecurrentMat F lam := h.1

theorem IsNullRecurrentMat.isRecurrentMat {F : V → V → ℝ} {lam : ℝ}
    (h : IsNullRecurrentMat F lam) : IsRecurrentMat F lam := h.1

theorem IsPositiveRecurrentMat.not_isNullRecurrentMat [Nonempty V] {F : V → V → ℝ} {lam : ℝ}
    (h : IsPositiveRecurrentMat F lam) : ¬ IsNullRecurrentMat F lam := by
  obtain ⟨i⟩ := ‹Nonempty V›; exact fun hnull ↦ (h.2 i).ne (hnull.2 i)

theorem IsNullRecurrentMat.not_isPositiveRecurrentMat [Nonempty V] {F : V → V → ℝ} {lam : ℝ}
    (h : IsNullRecurrentMat F lam) : ¬ IsPositiveRecurrentMat F lam :=
  fun hpos ↦ hpos.not_isNullRecurrentMat h

end Definitions

end ProbabilityTheory.Kernel
