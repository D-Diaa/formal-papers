module

public import PaperLib.RingTheory.GradedResolution.BettiTable
public import PaperLib.RingTheory.GradedResolution.HerzogKuhl

/-!
# Minimal Resolution Conjecture, Green–Lazarsfeld Property $N_p$, and Gorenstein Self-Duality

Building on `BettiTable` and `HerzogKuhl`, this module formalizes syzygy-conjecture Betti
properties on `TauCeti.Bigraded.Series`:

1. **MRC (`SatisfiesMRC`) & Purity (`IsPureSeries`)**: each internal degree `j` sits in at most one
   homological degree `i` (`SatisfiesMRC`), dual to `IsPureSeries`. Strictly increasing
   `IsPureOfShifts` implies both; `single (0, 2) 1 + single (1, 2) 1` separates purity from MRC.
2. **Property $N_p$ (`HasPropertyNp`)**: `P.coeff (i, j) = 0` for `i ≤ p`, `j ≥ i + 2`, with Betti
   table characterization, monotonicity, additivity, inductive step `hasPropertyNp_iff_succ`, and
   sufficiency of `regularity P ≤ 1` or `IsSupportedOnStrand P 1`.
3. **Gorenstein Self-Duality (`IsGorensteinSymmetric`) & Odd-Genus Middle Symmetry**:
   `P.coeff (i, j) = P.coeff (c - i, s - j)` (`i ≤ c`). For `c = 2 * k - 3`, `s = 2 * k` (`k ≥ 2`),
   this forces `P.coeff (k - 1, k) = P.coeff (k - 2, k)`, refuting `SatisfiesMRC` and
   `HasPropertyNp (k - 2)` when nonzero, with two-strand (`r ∈ {1, 2}`) equivalences.
4. **Canonical Curve & Artinian Witnesses**: `quadraticArtinianSeries`, `farkasGenus7Deg14Series`,
   and `canonicalGenus15ExpectedSeries`.

## Main declarations

* `TauCeti.Bigraded.SatisfiesMRC`, `TauCeti.Bigraded.IsPureSeries`,
  `TauCeti.Bigraded.satisfiesMRC_iff_bettiTableEntry_of_nonneg`,
  `TauCeti.Bigraded.IsPureOfShifts.isPureSeries`, `TauCeti.Bigraded.IsPureOfShifts.satisfiesMRC`,
  `TauCeti.Bigraded.IsSupportedOnStrand.satisfiesMRC`, `TauCeti.Bigraded.HasPropertyNp`,
  `TauCeti.Bigraded.HasPropertyNp.mono`, `TauCeti.Bigraded.hasPropertyNp_iff_bettiTableEntry`,
  `TauCeti.Bigraded.hasPropertyNp_iff_succ`, `TauCeti.Bigraded.hasPropertyNp_of_regularity_le_one`,
  `TauCeti.Bigraded.IsSupportedOnStrand.hasPropertyNp`
* `TauCeti.Bigraded.IsGorensteinSymmetric`,
  `TauCeti.Bigraded.isGorensteinSymmetric_iff_bettiTableEntry`,
  `TauCeti.Bigraded.IsGorensteinSymmetric.coeff_middle_eq`,
  `TauCeti.Bigraded.IsGorensteinSymmetric.not_satisfiesMRC_of_middle_ne_zero`,
  `TauCeti.Bigraded.IsGorensteinSymmetric.not_hasPropertyNp_of_middle_ne_zero`,
  `TauCeti.Bigraded.IsGorensteinSymmetric.satisfiesMRC_of_hasPropertyNp_of_two_strand`,
  `TauCeti.Bigraded.IsGorensteinSymmetric.hasPropertyNp_iff_satisfiesMRC_of_two_strand`,
  `TauCeti.Bigraded.IsGorensteinSymmetric.hasPropertyNp_iff_satisfiesMRC_of_euler_pos`,
  `TauCeti.Bigraded.IsGorensteinSymmetric.hasPropertyNp_iff_middle_eq_zero_of_two_strand`
* `TauCeti.Bigraded.farkasGenus7Deg14Series`, `TauCeti.Bigraded.euler_farkasGenus7Deg14Series`,
  `TauCeti.Bigraded.canonicalGenus15ExpectedSeries`,
  `TauCeti.Bigraded.isGorensteinSymmetric_canonicalGenus15ExpectedSeries`
-/

@[expose] public section

namespace TauCeti.Bigraded

open AddMonoidAlgebra
open scoped LaurentPolynomial

/-! ### 1. Minimal Resolution Conjecture and pure bigraded series -/

/-- A series `P : Series` satisfies the **Minimal Resolution Conjecture** (`SatisfiesMRC P`) when
each internal degree `j : ℤ` appears in at most one homological degree `i : ℤ`. -/
def SatisfiesMRC (P : Series) : Prop :=
  ∀ j i₁ i₂ : ℤ, P.coeff (i₁, j) ≠ 0 → P.coeff (i₂, j) ≠ 0 → i₁ = i₂

/-- Definitional unfolding of `TauCeti.Bigraded.SatisfiesMRC`. -/
theorem satisfiesMRC_def (P : Series) :
    SatisfiesMRC P = ∀ j i₁ i₂ : ℤ, P.coeff (i₁, j) ≠ 0 → P.coeff (i₂, j) ≠ 0 → i₁ = i₂ := rfl

@[simp, grind =]
theorem satisfiesMRC_iff {P : Series} : SatisfiesMRC P ↔
    ∀ j i₁ i₂ : ℤ, P.coeff (i₁, j) ≠ 0 → P.coeff (i₂, j) ≠ 0 → i₁ = i₂ := Iff.rfl

/-- The zero series trivially satisfies the Minimal Resolution Conjecture. -/
theorem satisfiesMRC_zero : SatisfiesMRC 0 := fun _ _ _ h ↦ by simp at h

/-- Every series concentrated in a single bidegree `(i, j)` satisfies `SatisfiesMRC`. -/
theorem satisfiesMRC_single (i j : ℤ) (r : ℕ) : SatisfiesMRC (single (i, j) r) :=
  fun _ _ _ h₁ h₂ ↦ by
    rw [coeff_single, Finsupp.single_apply_ne_zero] at h₁ h₂
    exact (Prod.mk.inj h₁.1).1.trans (Prod.mk.inj h₂.1).1.symm

/-- On nonnegatively supported series, `SatisfiesMRC P` holds iff at most one
`bettiTableEntry P r n` is nonzero along each constant-internal-degree antidiagonal `n + r = c`. -/
theorem satisfiesMRC_iff_bettiTableEntry_of_nonneg {P : Series}
    (hnonneg : ∀ m a : ℤ, m < 0 → P.coeff (m, a) = 0) :
    SatisfiesMRC P ↔
      ∀ (n₁ n₂ : ℕ) (r₁ r₂ : ℤ), (n₁ : ℤ) + r₁ = (n₂ : ℤ) + r₂ →
        bettiTableEntry P r₁ n₁ ≠ 0 → bettiTableEntry P r₂ n₂ ≠ 0 → n₁ = n₂ := by
  refine ⟨fun h n₁ n₂ r₁ r₂ heq h₁ h₂ ↦ ?_, fun h j i₁ i₂ h₁ h₂ ↦ ?_⟩
  · rw [bettiTableEntry_def] at h₁ h₂
    exact Nat.cast_injective (h ((n₁ : ℤ) + r₁) n₁ n₂ h₁ (by rwa [heq]))
  · obtain ⟨n₁, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp fun hlt ↦ h₁ (hnonneg i₁ j hlt))
    obtain ⟨n₂, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp fun hlt ↦ h₂ (hnonneg i₂ j hlt))
    exact congrArg Int.ofNat (h n₁ n₂ (j - n₁) (j - n₂) (by omega)
      (by rw [bettiTableEntry_def]; simpa using h₁) (by rw [bettiTableEntry_def]; simpa using h₂))

/-- A series `P : Series` is **pure** (`IsPureSeries P`) when each homological degree `i : ℤ`
appears in at most one internal degree `j : ℤ`. -/
def IsPureSeries (P : Series) : Prop :=
  ∀ i j₁ j₂ : ℤ, P.coeff (i, j₁) ≠ 0 → P.coeff (i, j₂) ≠ 0 → j₁ = j₂

/-- Definitional unfolding of `TauCeti.Bigraded.IsPureSeries`. -/
theorem isPureSeries_def (P : Series) :
    IsPureSeries P = ∀ i j₁ j₂ : ℤ, P.coeff (i, j₁) ≠ 0 → P.coeff (i, j₂) ≠ 0 → j₁ = j₂ := rfl

@[simp, grind =]
theorem isPureSeries_iff {P : Series} : IsPureSeries P ↔
    ∀ i j₁ j₂ : ℤ, P.coeff (i, j₁) ≠ 0 → P.coeff (i, j₂) ≠ 0 → j₁ = j₂ := Iff.rfl

/-- The zero series is pure. -/
theorem isPureSeries_zero : IsPureSeries 0 := fun _ _ _ h ↦ by simp at h

/-- Every series concentrated in a single bidegree `(i, j)` is pure. -/
theorem isPureSeries_single (i j : ℤ) (r : ℕ) : IsPureSeries (single (i, j) r) :=
  fun _ _ _ h₁ h₂ ↦ by
    rw [coeff_single, Finsupp.single_apply_ne_zero] at h₁ h₂
    exact (Prod.mk.inj h₁.1).2.trans (Prod.mk.inj h₂.1).2.symm

/-- **Purity–MRC theorem (purity half)**: every `IsPureOfShifts P d` satisfies `IsPureSeries P`. -/
theorem IsPureOfShifts.isPureSeries {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ}
    (hpure : IsPureOfShifts P d) : IsPureSeries P := fun m j₁ j₂ h₁ h₂ ↦ by
  rw [isPureOfShifts_iff] at hpure
  obtain ⟨_, hm₁, hj₁⟩ := hpure m j₁ h₁; obtain ⟨_, hm₂, hj₂⟩ := hpure m j₂ h₂
  rw [hj₁, hj₂, Fin.ext (Nat.cast_injective (hm₁.symm.trans hm₂))]

/-- **Purity–MRC theorem (MRC half)**: `IsPureOfShifts P d` with `StrictMono d` satisfies
`SatisfiesMRC P`. -/
theorem IsPureOfShifts.satisfiesMRC {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ}
    (hpure : IsPureOfShifts P d) (hd : StrictMono d) : SatisfiesMRC P := fun j m₁ m₂ h₁ h₂ ↦ by
  rw [isPureOfShifts_iff] at hpure
  obtain ⟨_, hm₁, hj₁⟩ := hpure m₁ j h₁; obtain ⟨_, hm₂, hj₂⟩ := hpure m₂ j h₂
  rw [hm₁, hm₂, hd.injective (hj₁.symm.trans hj₂)]

/-- Any series supported on a single linear strand `j = d₀ + i` satisfies `IsPureSeries`. -/
theorem IsSupportedOnStrand.isPureSeries {P : Series} {d₀ : ℤ}
    (hstrand : IsSupportedOnStrand P d₀) : IsPureSeries P := fun i j₁ j₂ h₁ h₂ ↦ by
  rw [isSupportedOnStrand_iff] at hstrand; rw [hstrand i j₁ h₁, hstrand i j₂ h₂]

/-- Any series supported on a single linear strand `j = d₀ + i` satisfies `SatisfiesMRC`. -/
theorem IsSupportedOnStrand.satisfiesMRC {P : Series} {d₀ : ℤ}
    (hstrand : IsSupportedOnStrand P d₀) : SatisfiesMRC P := fun j i₁ i₂ h₁ h₂ ↦ by
  rw [isSupportedOnStrand_iff] at hstrand
  have h1 := hstrand i₁ j h₁; have h2 := hstrand i₂ j h₂; omega

/-- Two terms in distinct homological degrees `i₁ ≠ i₂` form an unordered pure series. -/
theorem isPureSeries_single_add_single_of_ne {i₁ i₂ : ℤ} (hne : i₁ ≠ i₂)
    (j₁ j₂ : ℤ) (r₁ r₂ : ℕ) : IsPureSeries (single (i₁, j₁) r₁ + single (i₂, j₂) r₂) := by
  intro i a₁ a₂ ha₁ ha₂
  simp only [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply] at ha₁ ha₂
  split_ifs at ha₁ ha₂ <;> simp_all

/-- Two nonzero terms in distinct homological degrees `i₁ ≠ i₂` with equal `j` refute
`SatisfiesMRC`. -/
theorem not_satisfiesMRC_single_add_single_of_ne {i₁ i₂ : ℤ} (hne : i₁ ≠ i₂) (j : ℤ)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    ¬ SatisfiesMRC (single (i₁, j) r₁ + single (i₂, j) r₂) :=
  fun h ↦ hne (h j i₁ i₂ (by simp [coeff_add, coeff_single, hr₁])
    (by simp [coeff_add, coeff_single, hr₂]))

/-- Separation witness: `single (0, 2) 1 + single (1, 2) 1` satisfies `IsPureSeries`. -/
theorem isPureSeries_single_zero_two_add_single_one_two :
    IsPureSeries (single (0, 2) 1 + single (1, 2) 1 : Series) :=
  isPureSeries_single_add_single_of_ne (by decide) 2 2 1 1

/-- Separation witness: `single (0, 2) 1 + single (1, 2) 1` fails `SatisfiesMRC` (showing strict
monotonicity of shifts is essential). -/
theorem not_satisfiesMRC_single_zero_two_add_single_one_two :
    ¬ SatisfiesMRC (single (0, 2) 1 + single (1, 2) 1 : Series) :=
  not_satisfiesMRC_single_add_single_of_ne (by decide) 2 one_ne_zero one_ne_zero

/-- Converse separation witness: `single (0, 0) 1 + single (0, 1) 1` satisfies `SatisfiesMRC`. -/
theorem satisfiesMRC_single_zero_zero_add_single_zero_one :
    SatisfiesMRC (single (0, 0) 1 + single (0, 1) 1 : Series) := fun _ _ _ h₁ h₂ ↦ by
  simp only [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply] at h₁ h₂
  split_ifs at h₁ h₂ <;> simp_all

/-- Converse separation witness: `single (0, 0) 1 + single (0, 1) 1` fails `IsPureSeries`. -/
theorem not_isPureSeries_single_zero_zero_add_single_zero_one :
    ¬ IsPureSeries (single (0, 0) 1 + single (0, 1) 1 : Series) := fun h ↦ by
  have := h 0 0 1 (by simp [coeff_add, coeff_single]) (by simp [coeff_add, coeff_single]); omega

/-! ### 2. Green–Lazarsfeld Property $N_p$ -/

/-- A bigraded Betti series `P : Series` satisfies **Green–Lazarsfeld property $N_p$**
(`HasPropertyNp p P`, `p : ℕ`) when `P.coeff (i, j) = 0` for all `i ≤ p` and `j ≥ i + 2`. -/
def HasPropertyNp (p : ℕ) (P : Series) : Prop :=
  ∀ (i : ℕ) (j : ℤ), i ≤ p → (i : ℤ) + 2 ≤ j → P.coeff ((i : ℤ), j) = 0

/-- Definitional unfolding of `TauCeti.Bigraded.HasPropertyNp`. -/
theorem hasPropertyNp_def (p : ℕ) (P : Series) : HasPropertyNp p P =
    ∀ (i : ℕ) (j : ℤ), i ≤ p → (i : ℤ) + 2 ≤ j → P.coeff ((i : ℤ), j) = 0 := rfl

@[simp, grind =]
theorem hasPropertyNp_iff {p : ℕ} {P : Series} : HasPropertyNp p P ↔
    ∀ (i : ℕ) (j : ℤ), i ≤ p → (i : ℤ) + 2 ≤ j → P.coeff ((i : ℤ), j) = 0 := Iff.rfl

/-- Green–Lazarsfeld property $N_p$ is downward closed in `p`. -/
theorem HasPropertyNp.mono {p q : ℕ} {P : Series} (hpq : p ≤ q) (h : HasPropertyNp q P) :
    HasPropertyNp p P := fun i j hip hij ↦ h i j (hip.trans hpq) hij

/-- The zero series satisfies property $N_p$ for every `p : ℕ`. -/
theorem hasPropertyNp_zero (p : ℕ) : HasPropertyNp p 0 := fun _ _ _ _ ↦ by simp

/-- Property $N_0$ holds iff `P` vanishes in bidegrees `(0, j)` with `j ≥ 2`. -/
theorem hasPropertyNp_zero_iff {P : Series} :
    HasPropertyNp 0 P ↔ ∀ j : ℤ, 2 ≤ j → P.coeff (0, j) = 0 :=
  ⟨fun h j hj ↦ h 0 j le_rfl (by simpa using hj), fun h i j hi hj ↦ by
    obtain rfl : i = 0 := Nat.le_zero.mp hi; exact h j (by simpa using hj)⟩

/-- Property $N_p$ splits across sums of nonnegative Betti series. -/
theorem hasPropertyNp_add_iff {p : ℕ} {P Q : Series} :
    HasPropertyNp p (P + Q) ↔ HasPropertyNp p P ∧ HasPropertyNp p Q := by
  simp only [hasPropertyNp_iff, coeff_add, Finsupp.add_apply, Nat.add_eq_zero_iff]
  exact ⟨fun h ↦ ⟨fun i j hip hij ↦ (h i j hip hij).1, fun i j hip hij ↦ (h i j hip hij).2⟩,
    fun ⟨hP, hQ⟩ i j hip hij ↦ ⟨hP i j hip hij, hQ i j hip hij⟩⟩

/-- A nonzero single-bidegree series `single (m, a) c` satisfies `HasPropertyNp p` iff whenever
`m = i ≤ p` (`i : ℕ`), `a < i + 2`. -/
theorem hasPropertyNp_single_iff {p : ℕ} {m a : ℤ} {c : ℕ} (hc : c ≠ 0) :
    HasPropertyNp p (single (m, a) c) ↔ ∀ i : ℕ, i ≤ p → m = (i : ℤ) → a < (i : ℤ) + 2 := by
  refine ⟨fun h i hip hmi ↦ by_contra fun hle ↦ ?_, fun h i j hip hij ↦ ?_⟩
  · have h0 := h i a hip (not_lt.mp hle)
    simp only [coeff_single, Finsupp.single_apply, hmi, ite_true] at h0; exact hc h0
  · rw [coeff_single, Finsupp.single_apply]; split_ifs with heq
    · obtain ⟨hmi, rfl⟩ := Prod.mk.inj heq; exact absurd hij (not_le_of_gt (h i hip hmi))
    · rfl

/-- Betti-table formulation of property $N_p$: `bettiTableEntry P r i = 0` for `i ≤ p`, `r ≥ 2`. -/
theorem hasPropertyNp_iff_bettiTableEntry {p : ℕ} {P : Series} :
    HasPropertyNp p P ↔ ∀ (i : ℕ) (r : ℤ), i ≤ p → 2 ≤ r → bettiTableEntry P r i = 0 :=
  ⟨fun h i r hip hr ↦ by rw [bettiTableEntry_def]; exact h i ((i : ℤ) + r) hip (by omega),
    fun h i j hip hij ↦ by
      have hbt := h i (j - (i : ℤ)) hip (by omega)
      rw [bettiTableEntry_def] at hbt; simpa [add_sub_cancel] using hbt⟩

/-- Inductive step for property $N_p$: `HasPropertyNp (p + 1) P` iff `HasPropertyNp p P` and
column `p + 1` vanishes for `j ≥ p + 3`. -/
theorem hasPropertyNp_iff_succ {p : ℕ} {P : Series} :
    HasPropertyNp (p + 1) P ↔
      HasPropertyNp p P ∧ ∀ j : ℤ, (p : ℤ) + 3 ≤ j → P.coeff (((p + 1 : ℕ) : ℤ), j) = 0 :=
  ⟨fun h ↦ ⟨h.mono (Nat.le_succ p), fun j hj ↦ h (p + 1) j le_rfl (by push_cast; omega)⟩,
    fun ⟨hp, hsucc⟩ i j hip hij ↦ by
      rcases eq_or_ne i (p + 1) with rfl | hne
      · exact hsucc j (by push_cast at hij; omega)
      · exact hp i j (Nat.le_of_lt_succ (lt_of_le_of_ne hip hne)) hij⟩

/-- Betti-table inductive step: `HasPropertyNp (p + 1) P` iff `HasPropertyNp p P` and column
`p + 1` vanishes in all rows `r ≥ 2`. -/
theorem hasPropertyNp_succ_iff_bettiTableEntry {p : ℕ} {P : Series} :
    HasPropertyNp (p + 1) P ↔
      HasPropertyNp p P ∧ ∀ r : ℤ, 2 ≤ r → bettiTableEntry P r (p + 1) = 0 := by
  rw [hasPropertyNp_iff_bettiTableEntry, hasPropertyNp_iff_bettiTableEntry]
  exact ⟨fun h ↦ ⟨fun i r hip hr ↦ h i r (hip.trans (Nat.le_succ p)) hr,
      fun r hr ↦ h (p + 1) r le_rfl hr⟩,
    fun ⟨hp, hsucc⟩ i r hip hr ↦ (eq_or_ne i (p + 1)).elim (fun h ↦ h ▸ hsucc r hr)
      fun hne ↦ hp i r (Nat.le_of_lt_succ (lt_of_le_of_ne hip hne)) hr⟩

/-- Any series with syzygetic regularity `regularity P ≤ 1` satisfies property $N_p$ for all `p`. -/
theorem hasPropertyNp_of_regularity_le_one {P : Series}
    (hreg : regularity P ≤ (1 : ℤ)) (p : ℕ) : HasPropertyNp p P := fun i j _ hij ↦
  by_contra fun hne ↦ by
    have := WithBot.coe_le_coe.mp ((regularity_le_iff.mp hreg) (i : ℤ) j hne); omega

/-- Any series supported on a single strand `d₀ ≤ 1` satisfies `HasPropertyNp p` for all `p`. -/
theorem IsSupportedOnStrand.hasPropertyNp_of_le_one {P : Series} {d₀ : ℤ}
    (hstrand : IsSupportedOnStrand P d₀) (hd₀ : d₀ ≤ 1) (p : ℕ) : HasPropertyNp p P := by
  rw [isSupportedOnStrand_iff] at hstrand
  intro i j _ hij; by_contra hne; have := hstrand (i : ℤ) j hne; omega

/-- Any series supported on the `1`-strand (`j = 1 + i`) satisfies `HasPropertyNp p` for all `p`. -/
theorem IsSupportedOnStrand.hasPropertyNp {P : Series}
    (hstrand : IsSupportedOnStrand P 1) (p : ℕ) : HasPropertyNp p P :=
  hstrand.hasPropertyNp_of_le_one le_rfl p

/-- Negative non-vacuity witness: `single (0, 2) 1` fails `HasPropertyNp p` for every `p : ℕ`. -/
theorem not_hasPropertyNp_single_zero_two (p : ℕ) :
    ¬ HasPropertyNp p (single (0, 2) 1 : Series) := by
  rw [hasPropertyNp_single_iff one_ne_zero]; push Not; exact ⟨0, Nat.zero_le p, rfl, by omega⟩

/-- Separation witness between `N_0` and `N_1`: `single (0, 0) 1 + single (1, 3) 1` satisfies
`HasPropertyNp 0`. -/
theorem hasPropertyNp_zero_single_zero_zero_add_single_one_three :
    HasPropertyNp 0 (single (0, 0) 1 + single (1, 3) 1 : Series) := by
  rw [hasPropertyNp_add_iff, hasPropertyNp_single_iff one_ne_zero,
    hasPropertyNp_single_iff one_ne_zero]
  constructor <;> intro i hi hm <;> omega

/-- Negative companion: `single (0, 0) 1 + single (1, 3) 1` fails `HasPropertyNp 1`. -/
theorem not_hasPropertyNp_one_single_zero_zero_add_single_one_three :
    ¬ HasPropertyNp 1 (single (0, 0) 1 + single (1, 3) 1 : Series) := fun h ↦ by
  have h0 := h 1 3 le_rfl (by omega); simp [coeff_add, coeff_single] at h0

/-! ### 3. Gorenstein symmetry and odd-genus middle duality -/

/-- A series `P : Series` is **Gorenstein symmetric** of length `c : ℕ` and socle shift `s : ℤ`
(`IsGorensteinSymmetric c s P`) when `P.coeff (i, j) = P.coeff (c - i, s - j)` for `i ≤ c`. -/
def IsGorensteinSymmetric (c : ℕ) (s : ℤ) (P : Series) : Prop :=
  ∀ (i : ℕ) (j : ℤ), i ≤ c → P.coeff ((i : ℤ), j) = P.coeff (((c - i : ℕ) : ℤ), s - j)

/-- Definitional unfolding of `TauCeti.Bigraded.IsGorensteinSymmetric`. -/
theorem isGorensteinSymmetric_def (c : ℕ) (s : ℤ) (P : Series) : IsGorensteinSymmetric c s P =
    ∀ (i : ℕ) (j : ℤ), i ≤ c → P.coeff ((i : ℤ), j) = P.coeff (((c - i : ℕ) : ℤ), s - j) := rfl

@[simp, grind =]
theorem isGorensteinSymmetric_iff {c : ℕ} {s : ℤ} {P : Series} : IsGorensteinSymmetric c s P ↔
    ∀ (i : ℕ) (j : ℤ), i ≤ c → P.coeff ((i : ℤ), j) = P.coeff (((c - i : ℕ) : ℤ), s - j) :=
  Iff.rfl

/-- The zero series is Gorenstein symmetric for all `(c, s)`. -/
theorem isGorensteinSymmetric_zero (c : ℕ) (s : ℤ) : IsGorensteinSymmetric c s 0 :=
  fun _ _ _ ↦ by simp

/-- Gorenstein symmetry of a fixed `(c, s)` is closed under addition. -/
theorem IsGorensteinSymmetric.add {c : ℕ} {s : ℤ} {P Q : Series}
    (hP : IsGorensteinSymmetric c s P) (hQ : IsGorensteinSymmetric c s Q) :
    IsGorensteinSymmetric c s (P + Q) := fun i j hic ↦ by
  simp only [coeff_add, Finsupp.add_apply]; rw [hP i j hic, hQ i j hic]

private lemma single_coeff_eq_dual {c : ℕ} (s : ℤ) {i m : ℕ} (hi : i ≤ c) (hm : m ≤ c)
    (j a : ℤ) (r : ℕ) :
    (single ((i : ℤ), j) r : Series).coeff ((m : ℤ), a) =
      (single (((c - i : ℕ) : ℤ), s - j) r : Series).coeff (((c - m : ℕ) : ℤ), s - a) := by
  rw [coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  have heq : (((i : ℤ), j) = ((m : ℤ), a)) ↔
      (((c - i : ℕ) : ℤ), s - j) = (((c - m : ℕ) : ℤ), s - a) := by
    simp only [Prod.mk.injEq, Int.ofNat_sub hi, Int.ofNat_sub hm]; omega
  by_cases hL : ((i : ℤ), j) = ((m : ℤ), a) <;> [simp [hL, heq.mp hL]; simp [hL, mt heq.mpr hL]]

/-- A symmetric pair `single (i, j) r + single (c - i, s - j) r` (`i ≤ c`) is Gorenstein
symmetric. -/
theorem isGorensteinSymmetric_single_add_single (c : ℕ) (s : ℤ) {i : ℕ} (hi : i ≤ c)
    (j : ℤ) (r : ℕ) :
    IsGorensteinSymmetric c s (single ((i : ℤ), j) r + single (((c - i : ℕ) : ℤ), s - j) r) :=
  fun m a hmc ↦ by
    have h1 := single_coeff_eq_dual s hi hmc j a r
    have h2 := single_coeff_eq_dual s (Nat.sub_le c i) hmc (s - j) a r
    rw [Nat.sub_sub_self hi, sub_sub_cancel s j] at h2
    simp only [coeff_add, Finsupp.add_apply]; rw [h1, h2, add_comm]

/-- Negative witness: `single (0, 0) 1` is not Gorenstein symmetric when `c ≠ 0 ∨ s ≠ 0`. -/
theorem not_isGorensteinSymmetric_single_zero_zero {c : ℕ} {s : ℤ} (hcs : c ≠ 0 ∨ s ≠ 0) :
    ¬ IsGorensteinSymmetric c s (single (0, 0) 1 : Series) := fun hsym ↦ by
  have h0 := hsym 0 0 (Nat.zero_le c)
  simp only [Nat.cast_zero, Nat.sub_zero, sub_zero, coeff_single, Finsupp.single_apply,
    ite_true] at h0
  split_ifs at h0 with heq; obtain ⟨hc, hs⟩ := Prod.mk.inj heq
  exact hcs.elim (fun h ↦ h (Nat.cast_injective hc.symm)) (fun h ↦ h hs.symm)

/-- Betti-table formulation of Gorenstein symmetry:
`bettiTableEntry P r i = bettiTableEntry P (s - c - r) (c - i)` for `i ≤ c`. -/
theorem isGorensteinSymmetric_iff_bettiTableEntry {c : ℕ} {s : ℤ} {P : Series} :
    IsGorensteinSymmetric c s P ↔
      ∀ (i : ℕ) (r : ℤ), i ≤ c →
        bettiTableEntry P r i = bettiTableEntry P (s - (c : ℤ) - r) (c - i) :=
  ⟨fun h i r hic ↦ by
    rw [bettiTableEntry_def, bettiTableEntry_def, h i ((i : ℤ) + r) hic, Int.ofNat_sub hic]
    rw [show s - ((i : ℤ) + r) = ((c : ℤ) - (i : ℤ)) + (s - (c : ℤ) - r) by omega],
  fun h i j hic ↦ by
    have hbt := h i (j - (i : ℤ)) hic; rw [bettiTableEntry_def, bettiTableEntry_def] at hbt
    rw [Int.ofNat_sub hic, show (i : ℤ) + (j - (i : ℤ)) = j by omega,
      show (c : ℤ) - (i : ℤ) + (s - (c : ℤ) - (j - (i : ℤ))) = s - j by omega] at hbt
    rwa [Int.ofNat_sub hic]⟩

/-- **Odd-genus Gorenstein middle symmetry**: for `c = 2 * k - 3` and `s = 2 * k` (`k ≥ 2`),
Gorenstein symmetry forces `P.coeff (k - 1, k) = P.coeff (k - 2, k)`. -/
theorem IsGorensteinSymmetric.coeff_middle_eq {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P) :
    P.coeff (((k - 1 : ℕ) : ℤ), (k : ℤ)) = P.coeff (((k - 2 : ℕ) : ℤ), (k : ℤ)) := by
  simpa [show (2 * k - 3) - (k - 1) = k - 2 by omega,
    show 2 * (k : ℤ) - (k : ℤ) = (k : ℤ) by omega] using hsym (k - 1) (k : ℤ) (by omega)

/-- Betti-table form of odd-genus middle symmetry: `T_{1, k - 1}(P) = T_{2, k - 2}(P)`. -/
theorem IsGorensteinSymmetric.bettiTableEntry_middle_eq {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P) :
    bettiTableEntry P 1 (k - 1) = bettiTableEntry P 2 (k - 2) := by
  rw [bettiTableEntry_def, bettiTableEntry_def, show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega,
    show ((k - 2 : ℕ) : ℤ) + 2 = (k : ℤ) by omega]
  exact hsym.coeff_middle_eq hk

/-- If an odd-genus Gorenstein symmetric series (`c = 2 * k - 3`, `s = 2 * k`, `k ≥ 2`) has
`P.coeff (k - 1, k) ≠ 0`, then `P` violates `SatisfiesMRC`. -/
theorem IsGorensteinSymmetric.not_satisfiesMRC_of_middle_ne_zero {k : ℕ} (hk : 2 ≤ k)
    {P : Series} (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hne : P.coeff (((k - 1 : ℕ) : ℤ), (k : ℤ)) ≠ 0) : ¬ SatisfiesMRC P := fun hmrc ↦ by
  have hne₂ : P.coeff (((k - 2 : ℕ) : ℤ), (k : ℤ)) ≠ 0 := by rwa [← hsym.coeff_middle_eq hk]
  have := hmrc (k : ℤ) ((k - 1 : ℕ) : ℤ) ((k - 2 : ℕ) : ℤ) hne hne₂; omega

/-- If an odd-genus Gorenstein symmetric series (`c = 2 * k - 3`, `s = 2 * k`, `k ≥ 2`) has
`P.coeff (k - 1, k) ≠ 0`, then `P` violates `HasPropertyNp (k - 2)`. -/
theorem IsGorensteinSymmetric.not_hasPropertyNp_of_middle_ne_zero {k : ℕ} (hk : 2 ≤ k)
    {P : Series} (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hne : P.coeff (((k - 1 : ℕ) : ℤ), (k : ℤ)) ≠ 0) : ¬ HasPropertyNp (k - 2) P := fun hnp ↦ by
  have hzero := hnp (k - 2) (k : ℤ) le_rfl (by omega)
  rw [← hsym.coeff_middle_eq hk] at hzero; exact hne hzero

private lemma two_strand_support_cases {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hbound : ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → P.coeff (m, j) = 0)
    (hzero : ∀ j : ℤ, P.coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry P r i ≠ 0 → r = 1 ∨ r = 2) {m j : ℤ} (hne : P.coeff (m, j) ≠ 0) :
    (m = 0 ∧ j = 0) ∨
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 * k - 4 ∧ m = (i : ℤ) ∧ (j = (i : ℤ) + 1 ∨ j = (i : ℤ) + 2)) ∨
      (m = ((2 * k - 3 : ℕ) : ℤ) ∧ j = 2 * (k : ℤ)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp fun hlt ↦ hne (hbound m j (Or.inl hlt)))
  have hnc : n ≤ 2 * k - 3 := Int.ofNat_le.mp (not_lt.mp fun hgt ↦ hne (hbound n j (Or.inr hgt)))
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl ⟨rfl, hzero j hne⟩
  · rcases eq_or_ne n (2 * k - 3) with rfl | hnc'
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      have hs := hsym 0 (2 * (k : ℤ) - j) (Nat.zero_le _)
      simp only [Nat.cast_zero, Nat.sub_zero, sub_sub_cancel] at hs
      have := hzero (2 * (k : ℤ) - j) (hs ▸ hne); omega
    · refine Or.inr (Or.inl ⟨n, Nat.pos_of_ne_zero hn0, by omega, rfl, ?_⟩)
      have hr := hstrand n (Nat.pos_of_ne_zero hn0) (by omega) (j - (n : ℤ))
        (by rw [bettiTableEntry_def]; simpa [add_sub_cancel] using hne)
      omega

/-- In the odd-genus Gorenstein two-strand setting (`c = 2 * k - 3`, `s = 2 * k`, `k ≥ 2`),
property `N_{k - 2}` guarantees `SatisfiesMRC P`. -/
theorem IsGorensteinSymmetric.satisfiesMRC_of_hasPropertyNp_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hbound : ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → P.coeff (m, j) = 0)
    (hzero : ∀ j : ℤ, P.coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry P r i ≠ 0 → r = 1 ∨ r = 2)
    (hnp : HasPropertyNp (k - 2) P) : SatisfiesMRC P := by
  have hcol : ∀ (m j : ℤ), P.coeff (m, j) ≠ 0 →
      (m = 0 ∧ j = 0) ∨ (∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 2 ∧ m = (i : ℤ) ∧ j = (i : ℤ) + 1) ∨
        (∃ i : ℕ, k - 1 ≤ i ∧ i ≤ 2 * k - 4 ∧ m = (i : ℤ) ∧ j = (i : ℤ) + 2) ∨
        (m = ((2 * k - 3 : ℕ) : ℤ) ∧ j = 2 * (k : ℤ)) := fun m j hne ↦ by
    rcases two_strand_support_cases hk hsym hbound hzero hstrand hne with
      ⟨rfl, rfl⟩ | ⟨n, hn1, hn2, rfl, hj⟩ | ⟨rfl, hj⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases le_or_gt n (k - 2) with hle | hgt
      · exact Or.inr (Or.inl ⟨n, hn1, hle, rfl,
          hj.elim id fun _ ↦ absurd (hnp n j hle (by omega)) hne⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨n, by omega, hn2, rfl, ?_⟩))
        have hdual : P.coeff (((2 * k - 3 - n : ℕ) : ℤ), 2 * (k : ℤ) - j) ≠ 0 := by
          simpa [hsym (2 * k - 3 - n) (2 * (k : ℤ) - j) (by omega),
            show (2 * k - 3) - (2 * k - 3 - n) = n by omega,
            show 2 * (k : ℤ) - (2 * (k : ℤ) - j) = j by omega] using hne
        rcases two_strand_support_cases hk hsym hbound hzero hstrand hdual with
          ⟨_, _⟩ | ⟨i', _, _, hi', hj'⟩ | ⟨_, _⟩
        · omega
        · have : i' = 2 * k - 3 - n := Nat.cast_injective hi'.symm
          exact hj'.elim (fun _ ↦ by omega)
            (fun _ ↦ absurd (hnp (2 * k - 3 - n) (2 * (k : ℤ) - j) (by omega) (by omega)) hdual)
        · omega
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hj⟩))
  intro j m₁ m₂ h₁ h₂
  rcases hcol m₁ j h₁ with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases hcol m₂ j h₂ with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨rfl, _⟩ <;>
    omega

/-- Exact equivalence `HasPropertyNp (k - 2) P ↔ SatisfiesMRC P` in the odd-genus two-strand
setting when no `r = 2` entry (`1 ≤ i ≤ k - 3`) has a vanishing linear neighbor `(i + 1, i + 2)`. -/
theorem IsGorensteinSymmetric.hasPropertyNp_iff_satisfiesMRC_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hbound : ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → P.coeff (m, j) = 0)
    (hzero : ∀ j : ℤ, P.coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry P r i ≠ 0 → r = 1 ∨ r = 2)
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      P.coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 → P.coeff (((i + 1 : ℕ) : ℤ), (i : ℤ) + 2) ≠ 0) :
    HasPropertyNp (k - 2) P ↔ SatisfiesMRC P :=
  ⟨hsym.satisfiesMRC_of_hasPropertyNp_of_two_strand hk hbound hzero hstrand, fun hmrc i j hik hij ↦
    by_contra fun hne ↦ by
      rcases eq_or_ne i 0 with rfl | hi0
      · have := hzero j hne; omega
      · have hr := hstrand i (Nat.pos_of_ne_zero hi0) (by omega) (j - (i : ℤ))
          (by rw [bettiTableEntry_def]; simpa [add_sub_cancel] using hne)
        obtain rfl : j = (i : ℤ) + 2 := by omega
        rcases eq_or_ne i (k - 2) with rfl | hik'
        · have hmid : P.coeff (((k - 1 : ℕ) : ℤ), (k : ℤ)) ≠ 0 := by
            rw [hsym.coeff_middle_eq hk]
            simpa [show ((k - 2 : ℕ) : ℤ) + 2 = (k : ℤ) by omega] using hne
          exact (hsym.not_satisfiesMRC_of_middle_ne_zero hk hmid) hmrc
        · have := hmrc ((i : ℤ) + 2) (i : ℤ) ((i + 1 : ℕ) : ℤ) hne
            (hdiag i (Nat.pos_of_ne_zero hi0) (by omega) hne); omega⟩

/-- Expected Koszul Euler sign condition (`0 < (-1)^(i+1) * (euler P).coeff (i + 2)`) yields
non-cancellation and makes `HasPropertyNp (k - 2) P ↔ SatisfiesMRC P` exact. -/
theorem IsGorensteinSymmetric.hasPropertyNp_iff_satisfiesMRC_of_euler_pos
    {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hbound : ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → P.coeff (m, j) = 0)
    (hzero : ∀ j : ℤ, P.coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry P r i ≠ 0 → r = 1 ∨ r = 2)
    (heuler : ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      0 < (-1 : ℤ) ^ (i + 1) * (euler P).coeff ((i : ℤ) + 2)) :
    HasPropertyNp (k - 2) P ↔ SatisfiesMRC P := by
  refine hsym.hasPropertyNp_iff_satisfiesMRC_of_two_strand hk hbound hzero hstrand
    fun i hi1 hi3 hne hnext0 ↦ ?_
  have hpos := heuler i hi1 hi3; rw [coeff_euler, Finsupp.sum] at hpos
  have hterm : ∀ g ∈ P.coeff.support,
      (if g.2 = (i : ℤ) + 2 then (g.1.negOnePow : ℤ) * (P.coeff g : ℤ) else 0) =
        if g = ((i : ℤ), (i : ℤ) + 2) then
          ((i : ℤ).negOnePow : ℤ) * (P.coeff ((i : ℤ), (i : ℤ) + 2) : ℤ) else 0 := fun g hg ↦ by
    by_cases hg0 : g = ((i : ℤ), (i : ℤ) + 2)
    · simp [hg0]
    · suffices g.2 ≠ (i : ℤ) + 2 by simp [this, hg0]
      intro hg2
      rcases two_strand_support_cases hk hsym hbound hzero hstrand
          (Finsupp.mem_support_iff.mp hg) with ⟨_, _⟩ | ⟨m, _, _, hm, hmj⟩ | ⟨_, _⟩
      · omega
      · exact hmj.elim (fun _ ↦ Finsupp.mem_support_iff.mp hg (by
            rw [show g = (((i + 1 : ℕ) : ℤ), (i : ℤ) + 2) from Prod.ext (by omega) hg2]
            exact hnext0))
          fun _ ↦ hg0 (Prod.ext (by omega) hg2)
      · omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hpos
  simp only [Finsupp.mem_support_iff.mpr hne, ite_true, Int.coe_negOnePow_natCast] at hpos
  have hpow : (-1 : ℤ) ^ (i + 1) * ((-1 : ℤ) ^ i * (P.coeff ((i : ℤ), (i : ℤ) + 2) : ℤ)) =
      -(P.coeff ((i : ℤ), (i : ℤ) + 2) : ℤ) := by
    rw [← mul_assoc, ← pow_add, show i + 1 + i = 2 * i + 1 by omega, pow_add, pow_mul]; norm_num
  rw [hpow] at hpos; omega

/-- Under odd-genus Gorenstein symmetry and upward persistence along `r = 2`, property
`N_{k - 2}` is equivalent to vanishing of the single middle entry `P.coeff (k - 1, k)`. -/
theorem IsGorensteinSymmetric.hasPropertyNp_iff_middle_eq_zero_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hzero : ∀ j : ℤ, P.coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ i : ℕ, 1 ≤ i → i ≤ k - 2 → ∀ r : ℤ,
      bettiTableEntry P r i ≠ 0 → r = 1 ∨ r = 2)
    (hpersist : ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      P.coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      P.coeff (((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ) + 2) ≠ 0) :
    HasPropertyNp (k - 2) P ↔ P.coeff (((k - 1 : ℕ) : ℤ), (k : ℤ)) = 0 := by
  refine ⟨fun hnp ↦ by_contra fun hne ↦ (hsym.not_hasPropertyNp_of_middle_ne_zero hk hne) hnp,
    fun hmid i j hik hij ↦ by_contra fun hne ↦ ?_⟩
  have hstep : ∀ n : ℕ, 1 ≤ n → n ≤ k - 2 → P.coeff ((n : ℤ), (n : ℤ) + 2) = 0 := by
    intro n hn1 hn2; obtain ⟨d, hd⟩ : ∃ d : ℕ, n + d = k - 2 := ⟨(k - 2) - n, by omega⟩
    induction d generalizing n with
    | zero =>
      obtain rfl : n = k - 2 := by omega
      rw [show ((k - 2 : ℕ) : ℤ) + 2 = (k : ℤ) by omega, ← hsym.coeff_middle_eq hk]; exact hmid
    | succ d ih =>
      by_contra hnz
      exact (hpersist n hn1 (by omega) hnz) (ih (n + 1) (by omega) (by omega) (by omega))
  rcases eq_or_ne i 0 with rfl | hi0
  · have := hzero j hne; omega
  · have hr := hstrand i (Nat.pos_of_ne_zero hi0) hik (j - (i : ℤ))
      (by rw [bettiTableEntry_def]; simpa [add_sub_cancel] using hne)
    obtain rfl : j = (i : ℤ) + 2 := by omega
    exact hne (hstep i (Nat.pos_of_ne_zero hi0) hik)

/-- Sharpness witness for `hasPropertyNp_iff_satisfiesMRC_of_two_strand` at `k = 4`:
`single (0, 0) 1 + single (1, 3) 1 + single (4, 5) 1 + single (5, 8) 1` satisfies
`IsGorensteinSymmetric 5 8`, two-strand support, and `SatisfiesMRC`, yet fails `HasPropertyNp 2`. -/
theorem exists_isGorensteinSymmetric_two_strand_satisfiesMRC_not_hasPropertyNp :
    ∃ P : Series,
      IsGorensteinSymmetric (2 * 4 - 3) (2 * 4) P ∧
        (∀ m j : ℤ, m < 0 ∨ ((2 * 4 - 3 : ℕ) : ℤ) < m → P.coeff (m, j) = 0) ∧
        (∀ j : ℤ, P.coeff (0, j) ≠ 0 → j = 0) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 2 * 4 - 4 → ∀ r : ℤ,
          bettiTableEntry P r i ≠ 0 → r = 1 ∨ r = 2) ∧
        SatisfiesMRC P ∧ ¬ HasPropertyNp (4 - 2) P := by
  let P : Series := single (0, 0) 1 + single (1, 3) 1 + single (4, 5) 1 + single (5, 8) 1
  have hsupp : ∀ x y : ℤ, P.coeff (x, y) ≠ 0 →
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 3) ∨ (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 8) := fun x y hne ↦ by
    simp only [P, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply] at hne
    rcases eq_or_ne (x, y) (0, 0) with h | h <;> [exact Or.inl (Prod.mk.inj h); skip]
    rcases eq_or_ne (x, y) (1, 3) with h | h <;> [exact Or.inr (Or.inl (Prod.mk.inj h)); skip]
    rcases eq_or_ne (x, y) (4, 5) with h | h <;>
      [exact Or.inr (Or.inr (Or.inl (Prod.mk.inj h))); skip]
    rcases eq_or_ne (x, y) (5, 8) with h | h <;>
      [exact Or.inr (Or.inr (Or.inr (Prod.mk.inj h))); simp [eq_comm, *] at hne]
  refine ⟨P, ?_, fun m j hm ↦ by_contra fun hne ↦ ?_, fun j hj ↦ ?_,
      fun i hi1 hi4 r hr ↦ ?_, fun j m₁ m₂ h₁ h₂ ↦ ?_, fun hnp ↦ ?_⟩
  · simpa [P, add_assoc, add_left_comm, add_comm] using
      (isGorensteinSymmetric_single_add_single 5 8 (i := 0) (by decide) 0 1).add
        (isGorensteinSymmetric_single_add_single 5 8 (i := 1) (by decide) 3 1)
  · rcases hsupp m j hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rcases hsupp 0 j hj with ⟨_, rfl⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rw [bettiTableEntry_def] at hr
    rcases hsupp (i : ℤ) ((i : ℤ) + r) hr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hsupp m₁ j h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hsupp m₂ j h₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  · have h13 := hnp 1 3 (by decide) (by omega); simp [P, coeff_add, coeff_single] at h13

/-! ### 4. Quadratic Artinian, Farkas $(g = 7, d = 14)$, and canonical genus-$15$ witnesses -/

/-- `quadraticArtinianSeries` satisfies the Minimal Resolution Conjecture. -/
theorem satisfiesMRC_quadraticArtinianSeries : SatisfiesMRC quadraticArtinianSeries :=
  isPureOfShifts_quadraticArtinianSeries.satisfiesMRC (Fin.strictMono_iff_lt_succ.mpr (by decide))

/-- `quadraticArtinianSeries` is pure in the sense of `IsPureSeries`. -/
theorem isPureSeries_quadraticArtinianSeries : IsPureSeries quadraticArtinianSeries :=
  isPureOfShifts_quadraticArtinianSeries.isPureSeries

/-- `quadraticArtinianSeries` (`regularity = 1`) satisfies property $N_p$ for every `p : ℕ`. -/
theorem hasPropertyNp_quadraticArtinianSeries (p : ℕ) :
    HasPropertyNp p quadraticArtinianSeries :=
  hasPropertyNp_of_regularity_le_one (by
    rw [quadraticArtinianSeries_def, regularity_add, regularity_add,
      regularity_single (by decide), regularity_single (by decide), regularity_single (by decide)]
    decide) p

/-- In particular, `quadraticArtinianSeries` satisfies property $N_0$. -/
theorem hasPropertyNp_zero_quadraticArtinianSeries : HasPropertyNp 0 quadraticArtinianSeries :=
  hasPropertyNp_quadraticArtinianSeries 0

/-- `quadraticArtinianSeries` is NOT Gorenstein symmetric. -/
theorem not_isGorensteinSymmetric_quadraticArtinianSeries (s : ℤ) :
    ¬ IsGorensteinSymmetric 2 s quadraticArtinianSeries := fun hsym ↦ by
  have h0 := hsym 0 0 (by decide)
  rw [Nat.cast_zero, Nat.sub_zero, Nat.cast_ofNat, sub_zero,
    coeff_quadraticArtinianSeries.1, quadraticArtinianSeries_def] at h0
  by_cases hs : s = 3 <;> simp [coeff_add, coeff_single, hs, eq_comm] at h0

private lemma coeff_sum_single {ι : Type*} (s : Finset ι) (f : ι → Series) (g : ℤ × ℤ) :
    (∑ u ∈ s, f u).coeff g = ∑ u ∈ s, (f u).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, coeff_add, Finsupp.add_apply, ih,
      Finset.sum_insert ha]

private lemma isPureOfShifts_sum_fin {c : ℕ} (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ) :
    IsPureOfShifts (∑ u : Fin (c + 1), single ((u : ℤ), d u) (b u)) d := by
  rw [isPureOfShifts_iff]; intro m a hne; rw [coeff_sum_single] at hne
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [coeff_single, Finsupp.single_apply_ne_zero] at hu
  exact ⟨u, (Prod.mk.inj hu.1).1, (Prod.mk.inj hu.1).2⟩

private lemma coeff_sum_fin_nat_eq_ite {c : ℕ} (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ)
    {i : ℕ} (hi : i ≤ c) (j : ℤ) :
    (∑ v : Fin (c + 1), single ((v : ℤ), d v) (b v) : Series).coeff ((i : ℤ), j) =
      if d ⟨i, Nat.lt_succ_of_le hi⟩ = j then b ⟨i, Nat.lt_succ_of_le hi⟩ else 0 := by
  let u₀ : Fin (c + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  rw [coeff_sum_single, Finset.sum_eq_single u₀]
  · rw [coeff_single, Finsupp.single_apply]; simp [u₀]
  · intro v _ hne; rw [coeff_single, Finsupp.single_apply]; split_ifs with heq
    · exact absurd (Fin.ext (Nat.cast_injective (Prod.mk.inj heq).1)) hne
    · rfl
  · exact fun hu ↦ absurd (Finset.mem_univ u₀) hu

private lemma hasPropertyNp_sum_fin_of_forall {c p : ℕ} (d : Fin (c + 1) → ℤ)
    (b : Fin (c + 1) → ℕ) (hd : ∀ u : Fin (c + 1), (u : ℕ) ≤ p → d u < (u : ℤ) + 2) :
    HasPropertyNp p (∑ u : Fin (c + 1), single ((u : ℤ), d u) (b u)) := fun i j hip hij ↦ by
  rw [coeff_sum_single]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [coeff_single, Finsupp.single_apply]; split_ifs with heq
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj heq; have := hd u ((Nat.cast_injective h1) ▸ hip); omega
  · rfl

private lemma isGorensteinSymmetric_sum_fin_of_forall {c : ℕ} (s : ℤ)
    (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ)
    (hdual : ∀ u : Fin (c + 1), b u = b ⟨c - u, by omega⟩ ∧ d u + d ⟨c - u, by omega⟩ = s) :
    IsGorensteinSymmetric c s (∑ u : Fin (c + 1), single ((u : ℤ), d u) (b u)) := fun i j hic ↦ by
  rw [coeff_sum_fin_nat_eq_ite d b hic j, coeff_sum_fin_nat_eq_ite d b (Nat.sub_le c i) (s - j)]
  obtain ⟨hb, hd⟩ := hdual ⟨i, Nat.lt_succ_of_le hic⟩; dsimp at hb hd
  have hiff : d ⟨i, Nat.lt_succ_of_le hic⟩ = j ↔
      d ⟨c - i, Nat.lt_succ_of_le (Nat.sub_le c i)⟩ = s - j := by omega
  by_cases hj : d ⟨i, Nat.lt_succ_of_le hic⟩ = j
  · simp [hj, hiff.mp hj, hb]
  · simp [hj, mt hiff.mpr hj]

/-- Explicit bigraded Betti series `(1, 14, 28, 56, 70, 36, 7)` in bidegrees `(0, 0), (1, 2),
(2, 3), (3, 5), (4, 6), (5, 7), (6, 8)` (Farkas's `g = 7, d = 14` curve in `ℙ⁷`). -/
noncomputable def farkasGenus7Deg14Series : Series :=
  single (0, 0) 1 + single (1, 2) 14 + single (2, 3) 28 + single (3, 5) 56 +
    single (4, 6) 70 + single (5, 7) 36 + single (6, 8) 7

/-- Definitional unfolding of `TauCeti.Bigraded.farkasGenus7Deg14Series`. -/
theorem farkasGenus7Deg14Series_def :
    farkasGenus7Deg14Series =
      single (0, 0) 1 + single (1, 2) 14 + single (2, 3) 28 + single (3, 5) 56 +
        single (4, 6) 70 + single (5, 7) 36 + single (6, 8) 7 := rfl

private theorem farkasGenus7Deg14Series_eq_sum :
    farkasGenus7Deg14Series = ∑ u : Fin 7,
      single ((u : ℤ), (![0, 2, 3, 5, 6, 7, 8] : Fin 7 → ℤ) u)
        ((![1, 14, 28, 56, 70, 36, 7] : Fin 7 → ℕ) u) := by
  rw [farkasGenus7Deg14Series_def, Fin.sum_univ_seven]; simp [add_assoc]

/-- `farkasGenus7Deg14Series` is pure of length `6` along `![0, 2, 3, 5, 6, 7, 8]`. -/
theorem isPureOfShifts_farkasGenus7Deg14Series :
    IsPureOfShifts farkasGenus7Deg14Series ![0, 2, 3, 5, 6, 7, 8] :=
  farkasGenus7Deg14Series_eq_sum ▸ isPureOfShifts_sum_fin _ _

/-- `farkasGenus7Deg14Series` satisfies the Minimal Resolution Conjecture. -/
theorem satisfiesMRC_farkasGenus7Deg14Series : SatisfiesMRC farkasGenus7Deg14Series :=
  isPureOfShifts_farkasGenus7Deg14Series.satisfiesMRC (Fin.strictMono_iff_lt_succ.mpr (by decide))

/-- `farkasGenus7Deg14Series` satisfies Green–Lazarsfeld property $N_2$. -/
theorem hasPropertyNp_two_farkasGenus7Deg14Series : HasPropertyNp 2 farkasGenus7Deg14Series :=
  farkasGenus7Deg14Series_eq_sum ▸ hasPropertyNp_sum_fin_of_forall (p := 2) _ _ (by decide)

/-- `farkasGenus7Deg14Series` fails Green–Lazarsfeld property $N_3$ (`β_{3, 5} = 56 ≠ 0`). -/
theorem not_hasPropertyNp_three_farkasGenus7Deg14Series :
    ¬ HasPropertyNp 3 farkasGenus7Deg14Series := fun hnp ↦ by
  have h35 := hnp 3 5 le_rfl (by omega)
  rw [farkasGenus7Deg14Series_eq_sum, coeff_sum_fin_nat_eq_ite _ _ (by decide) 5] at h35
  simp at h35

/-- The total Betti dimension of `farkasGenus7Deg14Series` equals `212`. -/
theorem totalDim_farkasGenus7Deg14Series : totalDim farkasGenus7Deg14Series = 212 := by
  rw [farkasGenus7Deg14Series_def]; simp only [map_add, totalDim_single]

/-- The Euler Laurent polynomial of `farkasGenus7Deg14Series` factors as
`(1 - T) ^ 6 * (1 + 6 * T + 7 * T ^ 2)`. -/
theorem euler_farkasGenus7Deg14Series :
    euler farkasGenus7Deg14Series =
      (1 - LaurentPolynomial.T 1) ^ 6 *
        (1 + 6 * LaurentPolynomial.T 1 + 7 * LaurentPolynomial.T 1 ^ 2) := by
  have hT (m : ℤ) (n : ℕ) (h : m = n) :
      (LaurentPolynomial.T m : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ^ n := by
    subst h; symm; rw [LaurentPolynomial.T_pow, mul_one]
  have hneg (m : ℤ) (n : ℕ) (h : m = n) : (m.negOnePow : ℤ) = (-1 : ℤ) ^ n := by
    subst h; exact Int.coe_negOnePow_natCast n
  rw [farkasGenus7Deg14Series_def]; simp only [map_add, euler_single,
    LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.C_eq_algebraMap]
  rw [hT 0 0 rfl, hT 2 2 rfl, hT 3 3 rfl, hT 5 5 rfl, hT 6 6 rfl, hT 7 7 rfl, hT 8 8 rfl,
    hneg 0 0 rfl, hneg 1 1 rfl, hneg 2 2 rfl, hneg 3 3 rfl, hneg 4 4 rfl, hneg 5 5 rfl,
    hneg 6 6 rfl]; push_cast; ring

/-- `farkasGenus7Deg14Series` is not Gorenstein symmetric for any `c ≠ 0` and `s : ℤ`. -/
theorem not_isGorensteinSymmetric_farkasGenus7Deg14Series {c : ℕ} (hc : c ≠ 0) (s : ℤ) :
    ¬ IsGorensteinSymmetric c s farkasGenus7Deg14Series := fun hsym ↦ by
  have h0 := hsym 0 0 (Nat.zero_le c)
  rw [Nat.sub_zero, sub_zero, farkasGenus7Deg14Series_eq_sum,
    coeff_sum_fin_nat_eq_ite _ _ (Nat.zero_le 6) 0] at h0
  change 1 = _ at h0
  by_cases hc6 : c ≤ 6
  · rw [coeff_sum_fin_nat_eq_ite _ _ hc6 s] at h0
    have hge : 2 ≤ (![1, 14, 28, 56, 70, 36, 7] : Fin 7 → ℕ) ⟨c, Nat.lt_succ_of_le hc6⟩ :=
      (by decide : ∀ u : Fin 7, u ≠ 0 → 2 ≤ (![1, 14, 28, 56, 70, 36, 7] : Fin 7 → ℕ) u)
        ⟨c, Nat.lt_succ_of_le hc6⟩ (fun h ↦ hc (congrArg Fin.val h))
    by_cases hd : (![0, 2, 3, 5, 6, 7, 8] : Fin 7 → ℤ) ⟨c, Nat.lt_succ_of_le hc6⟩ = s
    · simp only [hd, ↓reduceIte] at h0; omega
    · simp [hd] at h0
  · rw [coeff_sum_single] at h0
    have hrhs : ∑ u : Fin 7, (single ((u : ℤ), (![0, 2, 3, 5, 6, 7, 8] : Fin 7 → ℤ) u)
        ((![1, 14, 28, 56, 70, 36, 7] : Fin 7 → ℕ) u) : Series).coeff ((c : ℤ), s) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
        intro heq; have huc : (u : ℕ) = c := Nat.cast_injective (Prod.mk.inj heq).1; omega
    exact one_ne_zero (hrhs ▸ h0)

/-- Expected bigraded Betti series of a general canonical curve of genus `g = 15` (`c = 13`,
`s = 16`) with Betti numbers `(1, 78, 560, 2002, 4368, 6006, 4576, 4576, 6006, 4368, 2002, 560, 78,
1)` on shifts `(0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16)`. -/
noncomputable def canonicalGenus15ExpectedSeries : Series := ∑ u : Fin 14,
  single ((u : ℤ), (![0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16] : Fin 14 → ℤ) u)
    ((![1, 78, 560, 2002, 4368, 6006, 4576, 4576, 6006, 4368, 2002, 560, 78, 1] : Fin 14 → ℕ) u)

/-- Definitional unfolding of `TauCeti.Bigraded.canonicalGenus15ExpectedSeries`. -/
theorem canonicalGenus15ExpectedSeries_def : canonicalGenus15ExpectedSeries = ∑ u : Fin 14,
    single ((u : ℤ), (![0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16] : Fin 14 → ℤ) u)
      ((![1, 78, 560, 2002, 4368, 6006, 4576, 4576, 6006, 4368, 2002, 560, 78, 1] :
        Fin 14 → ℕ) u) := rfl

/-- `canonicalGenus15ExpectedSeries` is pure of length `13` along `![0, 2, ..., 16]`. -/
theorem isPureOfShifts_canonicalGenus15ExpectedSeries : IsPureOfShifts
    canonicalGenus15ExpectedSeries ![0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16] :=
  canonicalGenus15ExpectedSeries_def ▸ isPureOfShifts_sum_fin _ _

/-- `canonicalGenus15ExpectedSeries` is Gorenstein symmetric of length `13` and socle shift `16`. -/
theorem isGorensteinSymmetric_canonicalGenus15ExpectedSeries :
    IsGorensteinSymmetric 13 16 canonicalGenus15ExpectedSeries :=
  canonicalGenus15ExpectedSeries_def ▸ isGorensteinSymmetric_sum_fin_of_forall 16 _ _ (by decide)

/-- `canonicalGenus15ExpectedSeries` satisfies the Minimal Resolution Conjecture. -/
theorem satisfiesMRC_canonicalGenus15ExpectedSeries :
    SatisfiesMRC canonicalGenus15ExpectedSeries :=
  isPureOfShifts_canonicalGenus15ExpectedSeries.satisfiesMRC
    (Fin.strictMono_iff_lt_succ.mpr (by decide))

/-- `canonicalGenus15ExpectedSeries` satisfies Green–Lazarsfeld property $N_6$. -/
theorem hasPropertyNp_six_canonicalGenus15ExpectedSeries :
    HasPropertyNp 6 canonicalGenus15ExpectedSeries :=
  canonicalGenus15ExpectedSeries_def ▸ hasPropertyNp_sum_fin_of_forall (p := 6) _ _ (by decide)

/-- `canonicalGenus15ExpectedSeries` fails Green–Lazarsfeld property $N_7$
(`β_{7, 9} = 4576 ≠ 0`). -/
theorem not_hasPropertyNp_seven_canonicalGenus15ExpectedSeries :
    ¬ HasPropertyNp 7 canonicalGenus15ExpectedSeries := fun hnp ↦ by
  have h79 := hnp 7 9 le_rfl (by omega)
  rw [canonicalGenus15ExpectedSeries_def, coeff_sum_fin_nat_eq_ite _ _ (by decide) 9] at h79
  simp at h79

/-- The total Betti dimension of `canonicalGenus15ExpectedSeries` equals `35182`. -/
theorem totalDim_canonicalGenus15ExpectedSeries : totalDim canonicalGenus15ExpectedSeries = 35182 :=
  by rw [canonicalGenus15ExpectedSeries_def, map_sum]; simp only [totalDim_single]; decide

end TauCeti.Bigraded
