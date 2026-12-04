module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Finite-Sample Hamming Neighborhoods and Breakdown Points of Point Estimators

This module develops the general finite-sample breakdown-point framework of Donoho and Huber (1983)
for point estimators $T : \mathcal{X}^n \to E$ taking values in a pseudometric or normed space:

1. **Sample Hamming balls**: `ProbabilityTheory.sampleHammingBall` defines the neighborhood
   $\mathcal{B}_H(X, m)$ of size-$n$ datasets differing from $X : \mathrm{Fin}\ n \to \mathcal{X}$
   in at most $m$ coordinates, together with reflexivity, monotonicity, and full-corruption
   characterization at $m \ge n$.
2. **Finite-sample breakdown counts and breakdown points**:
   - `ProbabilityTheory.EstimatorBreaksAt`, `ProbabilityTheory.HasEstimatorBreakdown`,
     `ProbabilityTheory.estimatorBreakdownENat`, `ProbabilityTheory.estimatorBreakdownCount`, and
     `ProbabilityTheory.estimatorBreakdownPoint` ($\varepsilon^*(T, X) = m^* / n$).
   - Monotonicity in the corruption budget, lower-bound criteria from bounded image diameters, and
     the minimal-count characterization of `estimatorBreakdownCount`.
3. **Donoho–Huber universal location breakdown upper bound**:
   `ProbabilityTheory.estimatorBreaksAt_half_ceil_of_translationEquivariant` and
   `ProbabilityTheory.estimatorBreakdownPoint_le_of_translationEquivariant` prove under standard
   Lean axioms that for every $n \ge 1$ and every translation-equivariant estimator
   $T(Y + c) = T(Y) + c$ on a nontrivial real normed space, corrupting $\lceil n / 2 \rceil =
   \lfloor (n + 1) / 2 \rfloor$ observations breaks $T$, so
   $\varepsilon^*(T, X) \le \lceil n / 2 \rceil / n$ (which equals $1 / 2$ whenever $n$ is even).
4. **Concrete sample-mean witness**: `ProbabilityTheory.estimatorBreakdownPoint_sampleMean` proves
   that the arithmetic sample mean on $\mathbb{R}$ breaks under a single corrupted observation
   ($\varepsilon^*(\bar{X}_n, X) = 1 / n$ for every $n \ge 1$).

## Main declarations

- `ProbabilityTheory.sampleHammingBall`, `ProbabilityTheory.mem_sampleHammingBall_iff`,
  `ProbabilityTheory.mem_sampleHammingBall_iff_card`,
  `ProbabilityTheory.self_mem_sampleHammingBall`, `ProbabilityTheory.sampleHammingBall_mono`,
  `ProbabilityTheory.sampleHammingBall_eq_univ`.
- `ProbabilityTheory.EstimatorBreaksAt`, `ProbabilityTheory.HasEstimatorBreakdown`,
  `ProbabilityTheory.estimatorBreakdownENat`, `ProbabilityTheory.estimatorBreakdownCount`,
  `ProbabilityTheory.estimatorBreakdownPoint`.
- `ProbabilityTheory.estimatorBreaksAt_half_ceil_of_translationEquivariant`,
  `ProbabilityTheory.estimatorBreakdownCount_le_half_ceil_of_translationEquivariant`,
  `ProbabilityTheory.estimatorBreakdownPoint_le_of_translationEquivariant`,
  `ProbabilityTheory.estimatorBreakdownPoint_sampleMean`.
-/

@[expose] public section

open Finset Set

namespace ProbabilityTheory

section HammingNeighborhood

/-- The finite-sample Hamming neighborhood $\mathcal{B}_H(X, m)$ of all samples `Y : Fin n → 𝒳`
differing from `X : Fin n → 𝒳` in at most `m` coordinates. -/
def sampleHammingBall {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳) (m : ℕ) : Set (Fin n → 𝒳) :=
  {Y : Fin n → 𝒳 | ∃ S : Finset (Fin n), S.card ≤ m ∧ ∀ i : Fin n, i ∉ S → Y i = X i}

/-- Unfolding equation for `ProbabilityTheory.sampleHammingBall`. -/
theorem sampleHammingBall_def {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳) (m : ℕ) :
    sampleHammingBall X m =
      {Y : Fin n → 𝒳 | ∃ S : Finset (Fin n), S.card ≤ m ∧ ∀ i : Fin n, i ∉ S → Y i = X i} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.sampleHammingBall`. -/
@[grind =]
theorem mem_sampleHammingBall_iff {𝒳 : Type*} {n : ℕ} {X Y : Fin n → 𝒳} {m : ℕ} :
    Y ∈ sampleHammingBall X m ↔
      ∃ S : Finset (Fin n), S.card ≤ m ∧ ∀ i : Fin n, i ∉ S → Y i = X i :=
  Iff.rfl

/-- Cardinality characterization of `sampleHammingBall` when `𝒳` has decidable equality. -/
theorem mem_sampleHammingBall_iff_card {𝒳 : Type*} [DecidableEq 𝒳] {n : ℕ} {X Y : Fin n → 𝒳}
    {m : ℕ} :
    Y ∈ sampleHammingBall X m ↔ #{i : Fin n | Y i ≠ X i} ≤ m := by
  rw [mem_sampleHammingBall_iff]
  constructor
  · rintro ⟨S, hScard, hS⟩
    refine (Finset.card_le_card fun i hi ↦ ?_).trans hScard
    rw [Finset.mem_filter] at hi
    by_contra hnot
    exact hi.2 (hS i hnot)
  · intro hcard
    refine ⟨Finset.univ.filter (fun i : Fin n ↦ Y i ≠ X i), hcard, fun i hi ↦ ?_⟩
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)

/-- Every sample lies in its own Hamming ball for any contamination budget `m`. -/
@[simp]
theorem self_mem_sampleHammingBall {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳) (m : ℕ) :
    X ∈ sampleHammingBall X m :=
  ⟨∅, Nat.zero_le m, fun _ _ ↦ rfl⟩

/-- At zero corruptions, `sampleHammingBall X 0` is the singleton `{X}`. -/
@[simp]
theorem sampleHammingBall_zero {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳) :
    sampleHammingBall X 0 = {X} := by
  ext Y
  rw [mem_sampleHammingBall_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hS0, hS⟩
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS0)
    funext i
    exact hS i (by simp [hSe])
  · rintro rfl
    exact ⟨∅, le_rfl, fun _ _ ↦ rfl⟩

/-- Monotonicity of `sampleHammingBall X m` in the contamination budget `m`. -/
theorem sampleHammingBall_mono {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    sampleHammingBall X m₁ ⊆ sampleHammingBall X m₂ := by
  rintro Y ⟨S, hScard, hS⟩
  exact ⟨S, hScard.trans hm, hS⟩

/-- When `n ≤ m`, every sample of length `n` belongs to `sampleHammingBall X m`. -/
theorem sampleHammingBall_eq_univ {𝒳 : Type*} {n m : ℕ} (X : Fin n → 𝒳) (hnm : n ≤ m) :
    sampleHammingBall X m = Set.univ := by
  ext Y
  simp only [mem_sampleHammingBall_iff, Set.mem_univ, iff_true]
  exact ⟨Finset.univ, by simpa using hnm, fun i hi ↦ absurd (Finset.mem_univ i) hi⟩

end HammingNeighborhood

section EstimatorBreakdown

/-- A point estimator `T : (Fin n → 𝒳) → E` breaks down at sample `X` under `m ≤ n`
corruptions (`EstimatorBreaksAt T X m`) when
$\sup_{Y \in \mathcal{B}_H(X, m)} \mathrm{dist}(T(Y), T(X)) = \infty$. -/
def EstimatorBreaksAt {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (T : (Fin n → 𝒳) → E) (X : Fin n → 𝒳) (m : ℕ) : Prop :=
  m ≤ n ∧ ¬ BddAbove ((fun Y ↦ dist (T Y) (T X)) '' sampleHammingBall X m)

/-- Unfolding characterization of `EstimatorBreaksAt`. -/
theorem estimatorBreaksAt_iff {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} {m : ℕ} :
    EstimatorBreaksAt T X m ↔
      m ≤ n ∧ ¬ BddAbove ((fun Y ↦ dist (T Y) (T X)) '' sampleHammingBall X m) :=
  Iff.rfl

/-- Existence of a finite-sample contamination count `m ≤ n` breaking `T` at `X`. -/
def HasEstimatorBreakdown {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (T : (Fin n → 𝒳) → E) (X : Fin n → 𝒳) : Prop :=
  ∃ m : ℕ, EstimatorBreaksAt T X m

/-- Unfolding characterization of `HasEstimatorBreakdown`. -/
theorem hasEstimatorBreakdown_iff {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} :
    HasEstimatorBreakdown T X ↔ ∃ m : ℕ, EstimatorBreaksAt T X m :=
  Iff.rfl

/-- The minimum contamination count in `ℕ∞` (`⊤` when the breakdown point does not exist) at which
`T` breaks down at `X`. -/
noncomputable def estimatorBreakdownENat {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (T : (Fin n → 𝒳) → E) (X : Fin n → 𝒳) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ EstimatorBreaksAt T X k}

/-- The minimum integer number of corruptions breaking `T` at `X` (`0` when no breakdown occurs). -/
noncomputable def estimatorBreakdownCount {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (T : (Fin n → 𝒳) → E) (X : Fin n → 𝒳) : ℕ :=
  sInf {m : ℕ | EstimatorBreaksAt T X m}

/-- The finite-sample breakdown point $\varepsilon^*(T, X) = m^* / n \in \mathbb{R}$. -/
noncomputable def estimatorBreakdownPoint {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (T : (Fin n → 𝒳) → E) (X : Fin n → 𝒳) : ℝ :=
  (estimatorBreakdownCount T X : ℝ) / n

/-- No estimator breaks down under zero corruptions. -/
@[simp]
theorem not_estimatorBreaksAt_zero {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (T : (Fin n → 𝒳) → E) (X : Fin n → 𝒳) :
    ¬ EstimatorBreaksAt T X 0 := by
  rintro ⟨_, hbdd⟩
  apply hbdd
  rw [sampleHammingBall_zero, Set.image_singleton]
  exact bddAbove_singleton

/-- Monotonicity of `EstimatorBreaksAt` in the contamination budget `m₁ ≤ m₂ ≤ n`. -/
theorem EstimatorBreaksAt.mono {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} {m₁ m₂ : ℕ}
    (h : EstimatorBreaksAt T X m₁) (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) :
    EstimatorBreaksAt T X m₂ :=
  ⟨hm₂, fun hbdd ↦ h.2 (hbdd.mono (Set.image_mono (sampleHammingBall_mono X hm)))⟩

/-- Upper bound on `estimatorBreakdownENat` from a breakdown witness `m`. -/
theorem estimatorBreakdownENat_le_of_breaks {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} {m : ℕ} (hm : EstimatorBreaksAt T X m) :
    estimatorBreakdownENat T X ≤ m :=
  sInf_le ⟨m, rfl, hm⟩

/-- Upper bound on `estimatorBreakdownCount` from a breakdown witness `m`. -/
theorem estimatorBreakdownCount_le_of_breaks {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} {m : ℕ} (hm : EstimatorBreaksAt T X m) :
    estimatorBreakdownCount T X ≤ m :=
  Nat.sInf_le hm

/-- Attainment of `estimatorBreakdownCount` when a breakdown occurs. -/
theorem estimatorBreakdownCount_mem {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} (h : HasEstimatorBreakdown T X) :
    EstimatorBreaksAt T X (estimatorBreakdownCount T X) := by
  obtain ⟨m, hm⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | EstimatorBreaksAt T X k}) ⟨m, hm⟩

/-- Lower-bound characterization for `estimatorBreakdownCount` when breakdown occurs. -/
theorem le_estimatorBreakdownCount_iff {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} (h : HasEstimatorBreakdown T X) {k : ℕ} :
    k ≤ estimatorBreakdownCount T X ↔ ∀ m < k, ¬ EstimatorBreaksAt T X m := by
  constructor
  · intro hle m hmk hm
    exact not_lt_of_ge (hle.trans (estimatorBreakdownCount_le_of_breaks hm)) hmk
  · intro hall
    by_contra! hlt
    exact hall _ hlt (estimatorBreakdownCount_mem h)

/-- Compatibility between `estimatorBreakdownENat` and `estimatorBreakdownCount`. -/
theorem estimatorBreakdownENat_eq_coe_of_has {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} (h : HasEstimatorBreakdown T X) :
    estimatorBreakdownENat T X = (estimatorBreakdownCount T X : ℕ∞) := by
  apply le_antisymm
  · exact estimatorBreakdownENat_le_of_breaks (estimatorBreakdownCount_mem h)
  · refine le_sInf ?_
    rintro m ⟨k, rfl, hk⟩
    exact Nat.cast_le.mpr (estimatorBreakdownCount_le_of_breaks hk)

/-- `estimatorBreakdownENat` equals `⊤` if and only if no contamination budget breaks `T` at `X`. -/
theorem estimatorBreakdownENat_eq_top_iff {𝒳 E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {T : (Fin n → 𝒳) → E} {X : Fin n → 𝒳} :
    estimatorBreakdownENat T X = ⊤ ↔ ¬ HasEstimatorBreakdown T X := by
  rw [estimatorBreakdownENat, sInf_eq_top]
  constructor
  · intro h ⟨k, hk⟩
    exact absurd (h (k : ℕ∞) ⟨k, rfl, hk⟩) (ENat.natCast_ne_top k)
  · rintro h m ⟨k, rfl, hk⟩
    exact absurd ⟨k, hk⟩ h

end EstimatorBreakdown

section DonohoHuber

/-- **Donoho–Huber universal location breakdown upper bound**: for any sample size `0 < n` and any
translation-equivariant estimator `T : (Fin n → E) → E` (`T (fun i ↦ Y i + c) = T Y + c`) on a
nontrivial normed vector space `E`, corrupting `⌈n / 2⌉ = (n + 1) / 2` points always breaks `T`. -/
theorem estimatorBreaksAt_half_ceil_of_translationEquivariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {n : ℕ} (hn : 0 < n) (T : (Fin n → E) → E)
    (hT : ∀ (Y : Fin n → E) (c : E), T (fun i ↦ Y i + c) = T Y + c)
    (X : Fin n → E) :
    EstimatorBreaksAt T X ((n + 1) / 2) := by
  set m : ℕ := (n + 1) / 2
  have hm_le : m ≤ n := by omega
  have hn_le_two_m : n ≤ m + m := by omega
  refine ⟨hm_le, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let R : ℝ := max 1 (2 * M + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * M + 1))
  let Z : Fin n → E := fun i ↦ if (i : ℕ) < m then X i else X i - R • u
  let Z' : Fin n → E := fun i ↦ Z i + R • u
  have hZ_ball : Z ∈ sampleHammingBall X m := by
    refine ⟨Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), ?_, ?_⟩
    · let f : Fin (n - m) → Fin n := fun k ↦ ⟨m + k.1, by omega⟩
      have himg : Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)) ⊆ Finset.univ.image f := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_image]
        refine ⟨⟨i.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only [f]
        omega
      exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans (by simp; omega))
    · intro i hi
      have hlt : (i : ℕ) < m := by
        by_contra hge
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩)
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
  have hZ'_ball : Z' ∈ sampleHammingBall X m := by
    refine ⟨Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), ?_, ?_⟩
    · let f : Fin m → Fin n := fun k ↦ ⟨k.1, by omega⟩
      have himg : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m) ⊆ Finset.univ.image f := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_image]
        exact ⟨⟨i.1, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans (by simp))
    · intro i hi
      have hnot : ¬ ((i : ℕ) < m) := fun hlt ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      dsimp only [Z', Z]
      rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot, sub_add_cancel]
  have hdZ : dist (T Z) (T X) ≤ M := hM ⟨Z, hZ_ball, rfl⟩
  have hdZ' : dist (T Z') (T X) ≤ M := hM ⟨Z', hZ'_ball, rfl⟩
  have hdist_eq : dist (T Z') (T Z) = R := by
    have hTZ' : T Z' = T Z + R • u := hT Z (R • u)
    rw [hTZ', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le, hu,
      mul_one]
  have htri : dist (T Z') (T Z) ≤ dist (T Z') (T X) + dist (T X) (T Z) := dist_triangle _ _ _
  rw [dist_comm (T X) (T Z)] at htri
  have hltR : 2 * M < R := lt_of_lt_of_le (by linarith) (le_max_right 1 (2 * M + 1))
  linarith

/-- Integer count form of the Donoho–Huber bound: for `0 < n`, any translation-equivariant
estimator on a nontrivial real normed space breaks down in at most `(n + 1) / 2` corruptions. -/
theorem estimatorBreakdownCount_le_half_ceil_of_translationEquivariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {n : ℕ} (hn : 0 < n) (T : (Fin n → E) → E)
    (hT : ∀ (Y : Fin n → E) (c : E), T (fun i ↦ Y i + c) = T Y + c)
    (X : Fin n → E) :
    estimatorBreakdownCount T X ≤ (n + 1) / 2 :=
  estimatorBreakdownCount_le_of_breaks
    (estimatorBreaksAt_half_ceil_of_translationEquivariant hn T hT X)

/-- Fraction form of the Donoho–Huber bound: for `0 < n`, any translation-equivariant estimator on
a nontrivial real normed space satisfies
`estimatorBreakdownPoint T X ≤ (((n + 1) / 2 : ℕ) : ℝ) / n`. -/
theorem estimatorBreakdownPoint_le_of_translationEquivariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {n : ℕ} (hn : 0 < n) (T : (Fin n → E) → E)
    (hT : ∀ (Y : Fin n → E) (c : E), T (fun i ↦ Y i + c) = T Y + c)
    (X : Fin n → E) :
    estimatorBreakdownPoint T X ≤ (((n + 1) / 2 : ℕ) : ℝ) / n := by
  rw [estimatorBreakdownPoint]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (estimatorBreakdownCount_le_half_ceil_of_translationEquivariant hn T hT X))
    (Nat.cast_nonneg n)

/-- Concrete benchmark: for every `0 < n` and sample `X : Fin n → ℝ`, the arithmetic sample mean
`fun Y ↦ (∑ i, Y i) / n` breaks down at a single corrupted observation, so its finite-sample
breakdown point is `1 / n`. -/
theorem estimatorBreakdownPoint_sampleMean {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) :
    let T : (Fin n → ℝ) → ℝ := fun Y ↦ (∑ i : Fin n, Y i) / n
    EstimatorBreaksAt T X 1 ∧ estimatorBreakdownCount T X = 1 ∧
      estimatorBreakdownPoint T X = 1 / (n : ℝ) := by
  classical
  intro T
  have h1 : EstimatorBreaksAt T X 1 := by
    refine ⟨hn, ?_⟩
    rintro ⟨M, hM⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let c : ℝ := (max 0 M + 1) * n
    let Y : Fin n → ℝ := Function.update X i₀ (X i₀ + c)
    have hY_ball : Y ∈ sampleHammingBall X 1 :=
      ⟨{i₀}, by simp, fun j hj ↦ Function.update_of_ne (Finset.notMem_singleton.mp hj) _ _⟩
    have hdist : dist (T Y) (T X) = max 0 M + 1 := by
      have hsum : ∑ i : Fin n, Y i = ∑ i : Fin n, X i + c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ X (Finset.mem_univ i₀)]
        simp only [Y, Function.update_self]
        have herase : ∑ x ∈ Finset.univ.erase i₀, Function.update X i₀ (X i₀ + c) x =
            ∑ x ∈ Finset.univ.erase i₀, X x :=
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [herase]
        ring
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hdiff : T Y - T X = max 0 M + 1 := by
        dsimp only [T, c]
        rw [hsum]
        field_simp [hn_ne]
        ring
      rw [Real.dist_eq, hdiff, abs_of_nonneg (by positivity)]
    have hle : dist (T Y) (T X) ≤ M := hM ⟨Y, hY_ball, rfl⟩
    linarith [le_max_right 0 M]
  have hcnt : estimatorBreakdownCount T X = 1 := by
    apply le_antisymm (estimatorBreakdownCount_le_of_breaks h1)
    rw [le_estimatorBreakdownCount_iff ⟨1, h1⟩]
    intro m hm
    have hm0 : m = 0 := by omega
    rw [hm0]
    exact not_estimatorBreaksAt_zero T X
  refine ⟨h1, hcnt, ?_⟩
  rw [estimatorBreakdownPoint, hcnt, Nat.cast_one]

end DonohoHuber

end ProbabilityTheory
