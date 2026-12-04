module

public import PaperLib.Combinatorics.Ramsey.Diffsequence.Basic
public import PaperLib.Combinatorics.Ramsey.Diffsequence.Criteria
public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Mathlib.Data.ENat.Lattice

import PaperLib.Combinatorics.Ramsey.Diffsequence.Compactness
import Mathlib.Topology.Compactness.Compact

/-!
# Difference-Restricted Arithmetic Progressions and Degree of Regularity

This module develops the finitary and infinitary Ramsey theory of arithmetic progressions whose
common differences lie in a prescribed difference set `D : Set ℕ`, bridging van der Waerden theory
(`PaperLib.Combinatorics.Ramsey.VanDerWaerden`) and diffsequence accessibility theory
(`PaperLib.Combinatorics.Ramsey.Diffsequence`):

1. **`D`-restricted arithmetic progressions (`PaperLib.Combinatorics.IsDiffArithProg`)**: finite
   progressions `a, a + d, ..., a + (k - 1) * d` in `S : Set ℕ` with positive step
   `d ∈ D ∩ Set.Ioi 0`, functoriality, truncation, translation laws, and embedding into
   `PaperLib.Combinatorics.IsDiffsequence`.
2. **Monochromatic `D`-progressions (`PaperLib.Combinatorics.IsMonoDiffArithProg`,
   `PaperLib.Combinatorics.HasMonoDiffArithProg`)**: monochromaticity predicates, length `0, 1`
   evaluations, `ℕ`-coloring bridge, functoriality, embedding into
   `PaperLib.Combinatorics.HasMonoDiffsequence`, and equivalence with `Nat.HasMonoArithProg` when
   `D = Set.Ici 1`.
3. **Arithmetic-progression regularity (`PaperLib.Combinatorics.IsDiffArithProgRegular`,
   `PaperLib.Combinatorics.IsDiffArithProgFullyRegular`)**: infinitary `r`-regularity and full
   regularity on `Set.Ici 1`, monotonicity in `D` and `r`, reduction to
   `PaperLib.Combinatorics.IsAccessible`, `r = 0, 1` characterizations, and coloring refutations.
4. **Finitary arrow relation and Ramsey numbers (`PaperLib.Combinatorics.DiffArithProgArrow`,
   `PaperLib.Combinatorics.diffArithProgRamseySet`,
   `PaperLib.Combinatorics.diffArithProgRamseyNumber`,
   `PaperLib.Combinatorics.diffArithProgRamseyNumber₂`)**: threshold APIs, monotonicity, lower
   bounds via `PaperLib.Combinatorics.diffseqRamseyNumber`, degenerate values,
   `Disjoint D (Set.Ioi 0)` refutation, and the exact one-color formula.
5. **Compactness equivalence and non-divisibility obstructions**: Tychonoff compactness lifting on
   `Set.Ici (1 : ℕ) → Fin r` equating `IsDiffArithProgRegular D r` with finitary thresholds for all
   `k`, plus residue obstructions from non-divisibility.
6. **Degree of regularity (`PaperLib.Combinatorics.degreeOfRegularityENat`,
   `PaperLib.Combinatorics.degreeOfRegularity`)**: extended `ℕ∞` and guarded `ℕ`-valued degrees
   of regularity, exact threshold characterizations, monotonicity, and empty-Ramsey-set bounds.
7. **Van der Waerden, multiples, and negative benchmarks**: exact bridges
   `diffArithProgRamseyNumber (Set.Ici 1) k r = Nat.vanDerWaerden r k` (`1 ≤ k`),
   `diffArithProgRamseyNumber (Set.Ici 1) 3 2 = 9`, the exact multiples formula
   `diffArithProgRamseyNumber (multiplesDiffSet m) k r = 1 + m * (Nat.vanDerWaerden r k - 1)`
   (`1 ≤ m, 1 ≤ k`), full regularity of `Set.Ici 1` and `multiplesDiffSet m`, and exact degrees
   `degreeOfRegularityENat ∅ = 0` and `degreeOfRegularityENat {1} = 1`.

## Main declarations

- `PaperLib.Combinatorics.IsDiffArithProg`, `PaperLib.Combinatorics.IsMonoDiffArithProg`,
  `PaperLib.Combinatorics.HasMonoDiffArithProg`,
  `PaperLib.Combinatorics.IsDiffArithProg.isDiffsequence`,
  `PaperLib.Combinatorics.HasMonoDiffArithProg.hasMonoDiffsequence`,
  `PaperLib.Combinatorics.hasMonoDiffArithProg_Ici_one_iff_nat`.
- `PaperLib.Combinatorics.IsDiffArithProgRegular`,
  `PaperLib.Combinatorics.IsDiffArithProgFullyRegular`,
  `PaperLib.Combinatorics.IsDiffArithProgRegular.isAccessible`,
  `PaperLib.Combinatorics.isDiffArithProgRegular_zero`,
  `PaperLib.Combinatorics.isDiffArithProgRegular_one_iff`,
  `PaperLib.Combinatorics.not_isDiffArithProgRegular_of_coloring`.
- `PaperLib.Combinatorics.DiffArithProgArrow`, `PaperLib.Combinatorics.diffArithProgRamseySet`,
  `PaperLib.Combinatorics.diffArithProgRamseyNumber`,
  `PaperLib.Combinatorics.diffArithProgRamseyNumber₂`,
  `PaperLib.Combinatorics.diffArithProgRamseyNumber_le_iff`,
  `PaperLib.Combinatorics.lt_diffArithProgRamseyNumber_iff`,
  `PaperLib.Combinatorics.DiffArithProgArrow.diffseqArrow`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_le_diffArithProgRamseyNumber`,
  `PaperLib.Combinatorics.diffArithProgRamseyNumber_one_color`.
- `PaperLib.Combinatorics.exists_coloring_not_hasMonoDiffArithProg_of_forall_not_diffArithProgArrow`
  and `exists_nat_coloring_not_hasMonoDiffArithProg_of_diffArithProgRamseySet_eq_empty`,
  `PaperLib.Combinatorics.isDiffArithProgRegular_iff_forall_exists_diffArithProgArrow`,
  `PaperLib.Combinatorics.isDiffArithProgRegular_iff_forall_nonempty_diffArithProgRamseySet`,
  `PaperLib.Combinatorics.not_isDiffArithProgRegular_iff_exists_diffArithProgRamseySet_eq_empty`,
  `PaperLib.Combinatorics.not_diffArithProgArrow_two_of_not_dvd`,
  `PaperLib.Combinatorics.not_isDiffArithProgRegular_of_not_dvd`.
- `PaperLib.Combinatorics.degreeOfRegularityENat`, `PaperLib.Combinatorics.degreeOfRegularity`,
  `PaperLib.Combinatorics.coe_le_degreeOfRegularityENat_iff`,
  `PaperLib.Combinatorics.degreeOfRegularityENat_eq_top_iff`,
  `PaperLib.Combinatorics.degreeOfRegularityENat_eq_coe_iff`,
  `PaperLib.Combinatorics.degreeOfRegularityENat_le_pred_of_diffArithProgRamseySet_eq_empty`.
- `PaperLib.Combinatorics.diffArithProgArrow_Ici_one_iff_isArithProgRamsey`,
  `PaperLib.Combinatorics.isDiffArithProgFullyRegular_Ici_one`,
  `PaperLib.Combinatorics.degreeOfRegularityENat_Ici_one`,
  `PaperLib.Combinatorics.diffArithProgRamseyNumber_Ici_one`,
  `PaperLib.Combinatorics.diffArithProgRamseyNumber_Ici_one_three_two`,
  `PaperLib.Combinatorics.diffArithProgRamseyNumber_multiplesDiffSet`,
  `PaperLib.Combinatorics.isDiffArithProgFullyRegular_multiplesDiffSet`,
  `PaperLib.Combinatorics.degreeOfRegularityENat_empty`,
  `PaperLib.Combinatorics.degreeOfRegularityENat_singleton_one`.

## References

* B. M. Landman and A. Robertson, *Ramsey Theory on the Integers*, Student Mathematical Library,
  Vol. 24, American Mathematical Society, 2003, doi:10.1090/stml/024.
* T. C. Brown, R. L. Graham, and B. M. Landman, *On the set of common differences in van der
  Waerden's theorem on arithmetic progressions*, Canad. Math. Bull. 42 (1999), no. 1, 25–36,
  doi:10.4153/cmb-1999-003-9.
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Difference-Restricted Arithmetic Progressions -/

section IsDiffArithProg

/-- A `k`-term arithmetic progression starting at `a` with step `d` is a `D`-progression in `S`
if `d ∈ D`, `0 < d`, and `a + u * d ∈ S` for every `u < k`. -/
def IsDiffArithProg (D S : Set ℕ) (k a d : ℕ) : Prop :=
  d ∈ D ∧ 0 < d ∧ ∀ u : ℕ, u < k → a + u * d ∈ S

/-- Definitional equality for `PaperLib.Combinatorics.IsDiffArithProg`. -/
theorem isDiffArithProg_def (D S : Set ℕ) (k a d : ℕ) :
    IsDiffArithProg D S k a d = (d ∈ D ∧ 0 < d ∧ ∀ u : ℕ, u < k → a + u * d ∈ S) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsDiffArithProg`. -/
@[grind =] theorem isDiffArithProg_iff {D S : Set ℕ} {k a d : ℕ} :
    IsDiffArithProg D S k a d ↔ d ∈ D ∧ 0 < d ∧ ∀ u : ℕ, u < k → a + u * d ∈ S := by
  exact Iff.rfl

/-- Characterization of length-`0` `D`-progressions: only `d ∈ D` and `0 < d` are required. -/
theorem isDiffArithProg_zero_iff {D S : Set ℕ} {a d : ℕ} :
    IsDiffArithProg D S 0 a d ↔ d ∈ D ∧ 0 < d := by simp [isDiffArithProg_iff]

/-- Characterization of length-`1` `D`-progressions: `d ∈ D`, `0 < d`, and `a ∈ S`. -/
theorem isDiffArithProg_one_iff {D S : Set ℕ} {a d : ℕ} :
    IsDiffArithProg D S 1 a d ↔ d ∈ D ∧ 0 < d ∧ a ∈ S := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, by simpa using h.2.2 0 Nat.zero_lt_one⟩, fun ⟨hd, hd0, ha⟩ ↦
    ⟨hd, hd0, fun u hu ↦ by obtain rfl : u = 0 := (by omega); simpa using ha⟩⟩

/-- Membership of the common difference `d` in `D`. -/
theorem IsDiffArithProg.diff_mem {D S : Set ℕ} {k a d : ℕ} (h : IsDiffArithProg D S k a d) :
    d ∈ D := h.1

/-- Positivity of the common difference `d`. -/
theorem IsDiffArithProg.step_pos {D S : Set ℕ} {k a d : ℕ} (h : IsDiffArithProg D S k a d) :
    0 < d := h.2.1

/-- Membership of every term `a + u * d` (`u < k`) in `S`. -/
theorem IsDiffArithProg.mem {D S : Set ℕ} {k a d : ℕ} (h : IsDiffArithProg D S k a d)
    (u : ℕ) (hu : u < k) : a + u * d ∈ S := h.2.2 u hu

/-- Enlarging `D` preserves `PaperLib.Combinatorics.IsDiffArithProg`. -/
theorem IsDiffArithProg.mono_diff {D₁ D₂ S : Set ℕ} {k a d : ℕ} (hD : D₁ ⊆ D₂)
    (h : IsDiffArithProg D₁ S k a d) : IsDiffArithProg D₂ S k a d :=
  ⟨hD h.diff_mem, h.step_pos, h.2.2⟩

/-- Enlarging `S` preserves `PaperLib.Combinatorics.IsDiffArithProg`. -/
theorem IsDiffArithProg.mono_set {D S₁ S₂ : Set ℕ} {k a d : ℕ} (hS : S₁ ⊆ S₂)
    (h : IsDiffArithProg D S₁ k a d) : IsDiffArithProg D S₂ k a d :=
  ⟨h.diff_mem, h.step_pos, fun u hu ↦ hS (h.mem u hu)⟩

/-- Truncating to a shorter length `k₁ ≤ k₂` preserves
`PaperLib.Combinatorics.IsDiffArithProg`. -/
theorem IsDiffArithProg.take {D S : Set ℕ} {k₁ k₂ a d : ℕ} (hk : k₁ ≤ k₂)
    (h : IsDiffArithProg D S k₂ a d) : IsDiffArithProg D S k₁ a d :=
  ⟨h.diff_mem, h.step_pos, fun u hu ↦ h.mem u (lt_of_lt_of_le hu hk)⟩

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.IsDiffArithProg`. -/
theorem isDiffArithProg_inter_Ioi_iff {D S : Set ℕ} {k a d : ℕ} :
    IsDiffArithProg (D ∩ Set.Ioi 0) S k a d ↔ IsDiffArithProg D S k a d :=
  ⟨fun h ↦ h.mono_diff Set.inter_subset_left,
   fun h ↦ ⟨⟨h.diff_mem, h.step_pos⟩, h.step_pos, h.2.2⟩⟩

/-- Every `D`-restricted arithmetic progression induces a `D`-diffsequence. -/
theorem IsDiffArithProg.isDiffsequence {D S : Set ℕ} {k a d : ℕ}
    (h : IsDiffArithProg D S k a d) :
    IsDiffsequence D S (fun u : Fin k ↦ a + u.1 * d) := by
  rw [isDiffsequence_iff]
  refine ⟨fun u ↦ h.mem u.1 u.2, fun u v huv ↦ ?_, fun j _ ↦ ?_⟩
  · have hlt : u.1 < v.1 := huv
    have hmul : u.1 * d < v.1 * d := Nat.mul_lt_mul_of_pos_right hlt h.step_pos
    dsimp only; omega
  · have hdiff : a + (j + 1) * d - (a + j * d) = d := by rw [Nat.add_mul, Nat.one_mul]; omega
    simpa [hdiff] using h.diff_mem

/-- Left-translation characterization of `PaperLib.Combinatorics.IsDiffArithProg`. -/
theorem isDiffArithProg_add_left_iff {D S : Set ℕ} {k a d : ℕ} (t : ℕ) :
    IsDiffArithProg D S k (t + a) d ↔ IsDiffArithProg D ((t + ·) ⁻¹' S) k a d := by
  simp only [isDiffArithProg_iff, Set.mem_preimage, Nat.add_assoc]

/-- Translating a `D`-progression on the left by `t` into `T`. -/
theorem IsDiffArithProg.add_left {D S T : Set ℕ} {k a d : ℕ}
    (h : IsDiffArithProg D S k a d) (t : ℕ) (hST : ∀ x ∈ S, t + x ∈ T) :
    IsDiffArithProg D T k (t + a) d :=
  (isDiffArithProg_add_left_iff t).mpr (h.mono_set hST)

/-- Right-translation characterization of `PaperLib.Combinatorics.IsDiffArithProg`. -/
theorem isDiffArithProg_add_right_iff {D S : Set ℕ} {k a d : ℕ} (t : ℕ) :
    IsDiffArithProg D S k (a + t) d ↔ IsDiffArithProg D ((· + t) ⁻¹' S) k a d := by
  simpa [Nat.add_comm] using
    isDiffArithProg_add_left_iff (D := D) (S := S) (k := k) (a := a) (d := d) t

/-- Translating a `D`-progression on the right by `t` into `T`. -/
theorem IsDiffArithProg.add_right {D S T : Set ℕ} {k a d : ℕ}
    (h : IsDiffArithProg D S k a d) (t : ℕ) (hST : ∀ x ∈ S, x + t ∈ T) :
    IsDiffArithProg D T k (a + t) d :=
  (isDiffArithProg_add_right_iff t).mpr (h.mono_set hST)

/-- Leftward subtraction characterization of `PaperLib.Combinatorics.IsDiffArithProg` when
`t ≤ a`. -/
theorem isDiffArithProg_sub_left_iff {D S : Set ℕ} {k a d : ℕ} (t : ℕ) (ht : t ≤ a) :
    IsDiffArithProg D S k (a - t) d ↔ IsDiffArithProg D ((· - t) ⁻¹' S) k a d := by
  simp only [isDiffArithProg_iff, Set.mem_preimage]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  have heq : a - t + u * d = a + u * d - t := by omega
  rw [heq]

/-- Shifting a `D`-progression down by `t ≤ a` into `T`. -/
theorem IsDiffArithProg.sub_left {D S T : Set ℕ} {k a d : ℕ}
    (h : IsDiffArithProg D S k a d) (t : ℕ) (ht : t ≤ a) (hST : ∀ x ∈ S, t ≤ x → x - t ∈ T) :
    IsDiffArithProg D T k (a - t) d :=
  (isDiffArithProg_sub_left_iff t ht).mpr
    ⟨h.diff_mem, h.step_pos, fun u hu ↦ hST _ (h.mem u hu) (le_trans ht (Nat.le_add_right a _))⟩

end IsDiffArithProg

/-! ### 2. Monochromatic Difference-Restricted Arithmetic Progressions -/

section MonoDiffArithProg

/-- A progression `(k, a, d)` is an `i`-monochromatic `D`-progression in `S` under `c : S → κ` if
`IsDiffArithProg D S k a d` holds and every term `a + u * d` (`u < k`) has color `i`. -/
def IsMonoDiffArithProg (D S : Set ℕ) {κ : Type*} (c : S → κ) (i : κ) (k a d : ℕ) : Prop :=
  ∃ h : IsDiffArithProg D S k a d, ∀ (u : ℕ) (hu : u < k), c ⟨a + u * d, h.mem u hu⟩ = i

/-- Definitional equality for `PaperLib.Combinatorics.IsMonoDiffArithProg`. -/
theorem isMonoDiffArithProg_def (D S : Set ℕ) {κ : Type*} (c : S → κ) (i : κ) (k a d : ℕ) :
    IsMonoDiffArithProg D S c i k a d =
      (∃ h : IsDiffArithProg D S k a d, ∀ (u : ℕ) (hu : u < k), c ⟨a + u * d, h.mem u hu⟩ = i) :=
  by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsMonoDiffArithProg`. -/
@[grind =] theorem isMonoDiffArithProg_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ}
    {k a d : ℕ} :
    IsMonoDiffArithProg D S c i k a d ↔
      ∃ h : IsDiffArithProg D S k a d, ∀ (u : ℕ) (hu : u < k), c ⟨a + u * d, h.mem u hu⟩ = i :=
  by exact Iff.rfl

/-- Underlying `PaperLib.Combinatorics.IsDiffArithProg` proof from
`PaperLib.Combinatorics.IsMonoDiffArithProg`. -/
theorem IsMonoDiffArithProg.isDiffArithProg {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ}
    {k a d : ℕ} (h : IsMonoDiffArithProg D S c i k a d) : IsDiffArithProg D S k a d := h.1

/-- Constant color value along an `i`-monochromatic `D`-progression. -/
theorem IsMonoDiffArithProg.color_eq {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ} {k a d : ℕ}
    (h : IsMonoDiffArithProg D S c i k a d) (u : ℕ) (hu : u < k) :
    c ⟨a + u * d, h.isDiffArithProg.mem u hu⟩ = i := h.2 u hu

/-- Enlarging `D` preserves `PaperLib.Combinatorics.IsMonoDiffArithProg`. -/
theorem IsMonoDiffArithProg.mono_diff {D₁ D₂ S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ}
    {k a d : ℕ} (hD : D₁ ⊆ D₂) (h : IsMonoDiffArithProg D₁ S c i k a d) :
    IsMonoDiffArithProg D₂ S c i k a d :=
  ⟨h.isDiffArithProg.mono_diff hD, h.2⟩

/-- Pushing forward an `i`-monochromatic `D`-progression along `S₁ ⊆ S₂`. -/
theorem IsMonoDiffArithProg.mono_set {D S₁ S₂ : Set ℕ} {κ : Type*} {c : S₂ → κ} {i : κ}
    {k a d : ℕ} (hS : S₁ ⊆ S₂)
    (h : IsMonoDiffArithProg D S₁ (fun x : S₁ ↦ c ⟨x.1, hS x.2⟩) i k a d) :
    IsMonoDiffArithProg D S₂ c i k a d :=
  ⟨h.isDiffArithProg.mono_set hS, fun u hu ↦ h.color_eq u hu⟩

/-- Truncating to a shorter length `k₁ ≤ k₂` preserves
`PaperLib.Combinatorics.IsMonoDiffArithProg`. -/
theorem IsMonoDiffArithProg.take {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ}
    {k₁ k₂ a d : ℕ} (hk : k₁ ≤ k₂) (h : IsMonoDiffArithProg D S c i k₂ a d) :
    IsMonoDiffArithProg D S c i k₁ a d :=
  ⟨h.isDiffArithProg.take hk, fun u hu ↦ h.color_eq u (lt_of_lt_of_le hu hk)⟩

/-- Pushing forward a coloring along `f : κ → κ'` preserves
`PaperLib.Combinatorics.IsMonoDiffArithProg`. -/
theorem IsMonoDiffArithProg.map_color {D S : Set ℕ} {κ κ' : Type*} {c : S → κ} {i : κ}
    {k a d : ℕ} (f : κ → κ') (h : IsMonoDiffArithProg D S c i k a d) :
    IsMonoDiffArithProg D S (f ∘ c) (f i) k a d :=
  ⟨h.isDiffArithProg, fun u hu ↦ congrArg f (h.color_eq u hu)⟩

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.IsMonoDiffArithProg`. -/
theorem isMonoDiffArithProg_inter_Ioi_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ}
    {k a d : ℕ} :
    IsMonoDiffArithProg (D ∩ Set.Ioi 0) S c i k a d ↔ IsMonoDiffArithProg D S c i k a d :=
  ⟨fun ⟨h, hc⟩ ↦ ⟨isDiffArithProg_inter_Ioi_iff.mp h, hc⟩,
   fun ⟨h, hc⟩ ↦ ⟨isDiffArithProg_inter_Ioi_iff.mpr h, hc⟩⟩

/-- Every monochromatic `D`-restricted arithmetic progression yields a monochromatic
`D`-diffsequence. -/
theorem IsMonoDiffArithProg.isMonoDiffsequence {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ}
    {k a d : ℕ} (h : IsMonoDiffArithProg D S c i k a d) :
    IsMonoDiffsequence D S c i (fun u : Fin k ↦ a + u.1 * d) :=
  isMonoDiffsequence_iff.mpr ⟨h.isDiffArithProg.isDiffsequence, fun u ↦ h.color_eq u.1 u.2⟩

/-- A coloring `c : S → κ` admits a monochromatic `k`-term `D`-progression in `S` if there exist
`i : κ` and `a, d : ℕ` satisfying `IsMonoDiffArithProg D S c i k a d`. -/
def HasMonoDiffArithProg (D S : Set ℕ) {κ : Type*} (c : S → κ) (k : ℕ) : Prop :=
  ∃ (i : κ) (a d : ℕ), IsMonoDiffArithProg D S c i k a d

/-- Definitional equality for `PaperLib.Combinatorics.HasMonoDiffArithProg`. -/
theorem hasMonoDiffArithProg_def (D S : Set ℕ) {κ : Type*} (c : S → κ) (k : ℕ) :
    HasMonoDiffArithProg D S c k =
      ∃ (i : κ) (a d : ℕ), IsMonoDiffArithProg D S c i k a d := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.HasMonoDiffArithProg`. -/
@[grind =] theorem hasMonoDiffArithProg_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {k : ℕ} :
    HasMonoDiffArithProg D S c k ↔ ∃ (i : κ) (a d : ℕ), IsMonoDiffArithProg D S c i k a d := by
  exact Iff.rfl

/-- Length-`0` monochromatic `D`-progressions exist iff `κ` and `D ∩ Set.Ioi 0` are nonempty. -/
theorem hasMonoDiffArithProg_zero_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} :
    HasMonoDiffArithProg D S c 0 ↔ Nonempty κ ∧ (D ∩ Set.Ioi 0).Nonempty := by
  refine ⟨fun ⟨i, _, d, h, _⟩ ↦ ⟨⟨i⟩, d, h.diff_mem, h.step_pos⟩,
    fun ⟨⟨i⟩, d, hd, hd0⟩ ↦ ⟨i, 0, d, isDiffArithProg_zero_iff.mpr ⟨hd, hd0⟩,
      fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩⟩

/-- Length-`1` monochromatic `D`-progressions exist in `S` iff `S` and `D ∩ Set.Ioi 0` are
nonempty. -/
theorem hasMonoDiffArithProg_one_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} :
    HasMonoDiffArithProg D S c 1 ↔ S.Nonempty ∧ (D ∩ Set.Ioi 0).Nonempty := by
  refine ⟨fun ⟨_, a, d, h, _⟩ ↦ ⟨⟨a, by simpa using h.mem 0 Nat.zero_lt_one⟩,
      d, h.diff_mem, h.step_pos⟩,
    fun ⟨⟨x, hx⟩, d, hd, hd0⟩ ↦ ⟨c ⟨x, hx⟩, x, d, isDiffArithProg_one_iff.mpr ⟨hd, hd0, hx⟩,
      fun u hu ↦ by obtain rfl : u = 0 := (by omega); simp⟩⟩

/-- Characterization of `PaperLib.Combinatorics.HasMonoDiffArithProg` for global colorings
`c : ℕ → κ`. -/
theorem hasMonoDiffArithProg_nat_iff {D S : Set ℕ} {κ : Type*} {c : ℕ → κ} {k : ℕ} :
    HasMonoDiffArithProg D S (fun x : S ↦ c x.1) k ↔
      ∃ (i : κ) (a d : ℕ), IsDiffArithProg D S k a d ∧ ∀ u : ℕ, u < k → c (a + u * d) = i :=
  ⟨fun ⟨i, a, d, h, hc⟩ ↦ ⟨i, a, d, h, hc⟩, fun ⟨i, a, d, h, hc⟩ ↦ ⟨i, a, d, h, hc⟩⟩

/-- Negation characterization of `PaperLib.Combinatorics.HasMonoDiffArithProg` for global
colorings. -/
theorem not_hasMonoDiffArithProg_nat_iff {D S : Set ℕ} {κ : Type*} {c : ℕ → κ} {k : ℕ} :
    ¬ HasMonoDiffArithProg D S (fun x : S ↦ c x.1) k ↔
      ∀ (i : κ) (a d : ℕ), IsDiffArithProg D S k a d → ∃ u : ℕ, u < k ∧ c (a + u * d) ≠ i := by
  rw [hasMonoDiffArithProg_nat_iff]; push Not; rfl

/-- Enlarging `D` preserves `PaperLib.Combinatorics.HasMonoDiffArithProg`. -/
theorem HasMonoDiffArithProg.mono_diff {D₁ D₂ S : Set ℕ} {κ : Type*} {c : S → κ} {k : ℕ}
    (hD : D₁ ⊆ D₂) (h : HasMonoDiffArithProg D₁ S c k) : HasMonoDiffArithProg D₂ S c k :=
  let ⟨i, a, d, hmono⟩ := h; ⟨i, a, d, hmono.mono_diff hD⟩

/-- Pushing forward a monochromatic `D`-progression along `S₁ ⊆ S₂`. -/
theorem HasMonoDiffArithProg.mono_set {D S₁ S₂ : Set ℕ} {κ : Type*} {c : S₂ → κ} {k : ℕ}
    (hS : S₁ ⊆ S₂) (h : HasMonoDiffArithProg D S₁ (fun x : S₁ ↦ c ⟨x.1, hS x.2⟩) k) :
    HasMonoDiffArithProg D S₂ c k :=
  let ⟨i, a, d, hmono⟩ := h; ⟨i, a, d, hmono.mono_set hS⟩

/-- Truncating length `k₁ ≤ k₂` preserves `PaperLib.Combinatorics.HasMonoDiffArithProg`. -/
theorem HasMonoDiffArithProg.mono_length {D S : Set ℕ} {κ : Type*} {c : S → κ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : HasMonoDiffArithProg D S c k₂) : HasMonoDiffArithProg D S c k₁ :=
  let ⟨i, a, d, hmono⟩ := h; ⟨i, a, d, hmono.take hk⟩

/-- Reindexing colors along `f : κ → κ'` preserves
`PaperLib.Combinatorics.HasMonoDiffArithProg`. -/
theorem HasMonoDiffArithProg.map_color {D S : Set ℕ} {κ κ' : Type*} {c : S → κ} {k : ℕ}
    (f : κ → κ') (h : HasMonoDiffArithProg D S c k) : HasMonoDiffArithProg D S (f ∘ c) k :=
  let ⟨i, a, d, hmono⟩ := h; ⟨f i, a, d, hmono.map_color f⟩

/-- Equivalence invariance of `PaperLib.Combinatorics.HasMonoDiffArithProg` under palette
bijections. -/
theorem hasMonoDiffArithProg_comp_equiv {D S : Set ℕ} {κ κ' : Type*} (e : κ ≃ κ')
    {c : S → κ} {k : ℕ} :
    HasMonoDiffArithProg D S (e ∘ c) k ↔ HasMonoDiffArithProg D S c k :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_color e.symm, fun h ↦ h.map_color e⟩

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.HasMonoDiffArithProg`. -/
theorem hasMonoDiffArithProg_inter_Ioi_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {k : ℕ} :
    HasMonoDiffArithProg (D ∩ Set.Ioi 0) S c k ↔ HasMonoDiffArithProg D S c k := by
  simp only [hasMonoDiffArithProg_iff, isMonoDiffArithProg_inter_Ioi_iff]

/-- Every monochromatic `D`-restricted arithmetic progression induces a monochromatic
`D`-diffsequence. -/
theorem HasMonoDiffArithProg.hasMonoDiffsequence {D S : Set ℕ} {κ : Type*} {c : S → κ} {k : ℕ}
    (h : HasMonoDiffArithProg D S c k) : HasMonoDiffsequence D S c k :=
  let ⟨i, a, d, hmono⟩ := h
  hasMonoDiffsequence_iff.mpr ⟨i, fun u ↦ a + u.1 * d, hmono.isMonoDiffsequence⟩

/-- For `D = Set.Ici 1`, monochromatic `D`-restricted arithmetic progressions in `Set.Icc 1 N`
coincide with `Nat.HasMonoArithProg` under the `+ 1` shift equivalence `Nat.finEquivIccOne`. -/
theorem hasMonoDiffArithProg_Ici_one_iff_nat {N k : ℕ} {κ : Type*} {c : Set.Icc (1 : ℕ) N → κ} :
    HasMonoDiffArithProg (Set.Ici 1) (Set.Icc 1 N) c k ↔
      Nat.HasMonoArithProg N (fun _ : κ ↦ k) (c ∘ Nat.finEquivIccOne N) := by
  let c' : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ := fun x ↦ c ⟨x.1, x.2⟩
  have heq : c ∘ Nat.finEquivIccOne N = c' ∘ Nat.finEquivIccOne N := rfl
  rw [heq, Nat.hasMonoArithProg_comp_finEquivIccOne_iff]
  refine ⟨fun ⟨i, a, d, hprog, hc⟩ ↦ ?_, fun ⟨i, a, d, _, hd, hhu⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨i, 1, d, le_rfl, hprog.step_pos, fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
    · have ha1 : 1 ≤ a := by simpa using (hprog.mem 0 hk).1
      exact ⟨i, a, d, ha1, hprog.step_pos, fun u hu ↦ ⟨hprog.mem u hu, hc u hu⟩⟩
  · exact ⟨i, a, d, ⟨Nat.succ_le_of_lt hd, hd, fun u hu ↦ (hhu u hu).1⟩,
      fun u hu ↦ (hhu u hu).2⟩

private lemma hasMonoDiffArithProg_of_castLE {D S : Set ℕ} {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hr₁ : 1 ≤ r₁) {c : S → Fin r₁}
    (h : HasMonoDiffArithProg D S (Fin.castLE hr ∘ c) k) : HasMonoDiffArithProg D S c k := by
  rcases h with ⟨_, a, d, hprog, hc⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨⟨0, hr₁⟩, a, d, hprog, fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
  · exact ⟨c ⟨a + 0 * d, hprog.mem 0 hk⟩, a, d, hprog,
      fun u hu ↦ Fin.castLE_injective hr ((hc u hu).trans (hc 0 hk).symm)⟩

end MonoDiffArithProg

/-! ### 3. Arithmetic-Progression Regularity -/

section Regularity

/-- A difference set `D : Set ℕ` is `r`-regular for arithmetic progressions if every `r`-coloring
`c : Set.Ici 1 → Fin r` admits monochromatic `D`-progressions of every length `k : ℕ`. -/
def IsDiffArithProgRegular (D : Set ℕ) (r : ℕ) : Prop :=
  ∀ (c : Set.Ici (1 : ℕ) → Fin r) (k : ℕ), HasMonoDiffArithProg D (Set.Ici 1) c k

/-- Definitional equality for `PaperLib.Combinatorics.IsDiffArithProgRegular`. -/
theorem isDiffArithProgRegular_def (D : Set ℕ) (r : ℕ) :
    IsDiffArithProgRegular D r =
      (∀ (c : Set.Ici (1 : ℕ) → Fin r) (k : ℕ), HasMonoDiffArithProg D (Set.Ici 1) c k) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsDiffArithProgRegular`. -/
@[grind =] theorem isDiffArithProgRegular_iff {D : Set ℕ} {r : ℕ} :
    IsDiffArithProgRegular D r ↔
      ∀ (c : Set.Ici (1 : ℕ) → Fin r) (k : ℕ), HasMonoDiffArithProg D (Set.Ici 1) c k := by
  exact Iff.rfl

/-- A difference set `D : Set ℕ` is fully regular for arithmetic progressions if it is `r`-regular
for every `r : ℕ`. -/
def IsDiffArithProgFullyRegular (D : Set ℕ) : Prop :=
  ∀ r : ℕ, IsDiffArithProgRegular D r

/-- Definitional equality for `PaperLib.Combinatorics.IsDiffArithProgFullyRegular`. -/
theorem isDiffArithProgFullyRegular_def (D : Set ℕ) :
    IsDiffArithProgFullyRegular D = ∀ r : ℕ, IsDiffArithProgRegular D r := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsDiffArithProgFullyRegular`. -/
@[grind =] theorem isDiffArithProgFullyRegular_iff {D : Set ℕ} :
    IsDiffArithProgFullyRegular D ↔ ∀ r : ℕ, IsDiffArithProgRegular D r := by exact Iff.rfl

/-- Removing `0` from `D` does not affect `PaperLib.Combinatorics.IsDiffArithProgRegular`. -/
theorem isDiffArithProgRegular_inter_Ioi_iff {D : Set ℕ} {r : ℕ} :
    IsDiffArithProgRegular (D ∩ Set.Ioi 0) r ↔ IsDiffArithProgRegular D r := by
  simp only [isDiffArithProgRegular_iff, hasMonoDiffArithProg_inter_Ioi_iff]

/-- Enlarging `D` preserves `PaperLib.Combinatorics.IsDiffArithProgRegular`. -/
theorem IsDiffArithProgRegular.mono_diff {D₁ D₂ : Set ℕ} {r : ℕ} (hD : D₁ ⊆ D₂)
    (h : IsDiffArithProgRegular D₁ r) : IsDiffArithProgRegular D₂ r :=
  fun c k ↦ (h c k).mono_diff hD

/-- Enlarging `D` preserves `PaperLib.Combinatorics.IsDiffArithProgFullyRegular`. -/
theorem IsDiffArithProgFullyRegular.mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂)
    (h : IsDiffArithProgFullyRegular D₁) : IsDiffArithProgFullyRegular D₂ :=
  fun r ↦ (h r).mono_diff hD

/-- Decreasing the number of colors `r₁ ≤ r₂` preserves
`PaperLib.Combinatorics.IsDiffArithProgRegular`. -/
theorem IsDiffArithProgRegular.mono_colors {D : Set ℕ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : IsDiffArithProgRegular D r₂) : IsDiffArithProgRegular D r₁ := by
  intro c k
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · exact (c ⟨1, by simp⟩).elim0
  · exact hasMonoDiffArithProg_of_castLE hr hr₁ (h (Fin.castLE hr ∘ c) k)

/-- Every `r`-regular difference set is `r`-accessible. -/
theorem IsDiffArithProgRegular.isAccessible {D : Set ℕ} {r : ℕ}
    (h : IsDiffArithProgRegular D r) : IsAccessible D r :=
  isAccessible_iff.mpr fun c k ↦ (h c k).hasMonoDiffsequence

/-- Equivalence between `r`-regularity on `Set.Ici 1` and on all global colorings
`c : ℕ → Fin r`. -/
theorem isDiffArithProgRegular_iff_forall_nat {D : Set ℕ} {r : ℕ} :
    IsDiffArithProgRegular D r ↔
      ∀ (c : ℕ → Fin r) (k : ℕ),
        HasMonoDiffArithProg D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k := by
  refine ⟨fun h c k ↦ h (fun x ↦ c x.1) k, fun h c k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (c ⟨1, by simp⟩).elim0
  · let c' : ℕ → Fin r := fun n ↦ if hn : 1 ≤ n then c ⟨n, hn⟩ else ⟨0, hr⟩
    have hc : (fun x : Set.Ici (1 : ℕ) ↦ c' x.1) = c := by
      funext x; have hx : 1 ≤ x.1 := x.2; dsimp only [c']; rw [dite_eq_left hx]
    simpa [hc] using h c' k

/-- Every difference set `D : Set ℕ` is vacuously `0`-regular. -/
theorem isDiffArithProgRegular_zero (D : Set ℕ) : IsDiffArithProgRegular D 0 :=
  fun c _ ↦ (c ⟨1, by simp⟩).elim0

/-- Characterization of `1`-regularity: `IsDiffArithProgRegular D 1 ↔ (D ∩ Set.Ioi 0).Nonempty`. -/
theorem isDiffArithProgRegular_one_iff {D : Set ℕ} :
    IsDiffArithProgRegular D 1 ↔ (D ∩ Set.Ioi 0).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hd, hd0⟩ c k ↦ ?_⟩
  · obtain ⟨_, _, d, hprog, _⟩ := h (fun _ ↦ 0) 2
    exact ⟨d, hprog.diff_mem, hprog.step_pos⟩
  · exact ⟨0, 1, d, ⟨hd, hd0, fun u _ ↦ by simp⟩, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Refuting `r`-regularity of `D` from a single coloring `c : ℕ → Fin r` avoiding
monochromatic `D`-progressions of length `k` in `Set.Ici 1`. -/
theorem not_isDiffArithProgRegular_of_coloring {D : Set ℕ} {r : ℕ} (c : ℕ → Fin r) (k : ℕ)
    (hc : ¬ HasMonoDiffArithProg D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k) :
    ¬ IsDiffArithProgRegular D r :=
  fun h ↦ hc (h (fun x ↦ c x.1) k)

end Regularity

/-! ### 4. Finitary Arrow Relation, Ramsey Numbers, and Degenerate Values -/

section ArrowAndNumbers

/-- The finitary difference-progression arrow relation `DiffArithProgArrow D N k r` holds if every
`r`-coloring `c : Set.Icc 1 N → Fin r` admits a monochromatic `k`-term `D`-progression in
`Set.Icc 1 N`. -/
def DiffArithProgArrow (D : Set ℕ) (N k r : ℕ) : Prop :=
  ∀ c : Set.Icc (1 : ℕ) N → Fin r, HasMonoDiffArithProg D (Set.Icc 1 N) c k

/-- Definitional equality for `PaperLib.Combinatorics.DiffArithProgArrow`. -/
theorem diffArithProgArrow_def (D : Set ℕ) (N k r : ℕ) :
    DiffArithProgArrow D N k r =
      (∀ c : Set.Icc (1 : ℕ) N → Fin r, HasMonoDiffArithProg D (Set.Icc 1 N) c k) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.DiffArithProgArrow`. -/
@[grind =] theorem diffArithProgArrow_iff {D : Set ℕ} {N k r : ℕ} :
    DiffArithProgArrow D N k r ↔
      ∀ c : Set.Icc (1 : ℕ) N → Fin r, HasMonoDiffArithProg D (Set.Icc 1 N) c k := by
  exact Iff.rfl

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.DiffArithProgArrow`. -/
theorem diffArithProgArrow_inter_Ioi_iff {D : Set ℕ} {N k r : ℕ} :
    DiffArithProgArrow (D ∩ Set.Ioi 0) N k r ↔ DiffArithProgArrow D N k r := by
  simp only [diffArithProgArrow_iff, hasMonoDiffArithProg_inter_Ioi_iff]

/-- Characterization of `PaperLib.Combinatorics.DiffArithProgArrow D N k r` by global colorings
`c : ℕ → Fin r`, valid whenever `1 ≤ N ∨ 1 ≤ r`. -/
theorem diffArithProgArrow_iff_forall_nat {D : Set ℕ} {N k r : ℕ} (hNr : 1 ≤ N ∨ 1 ≤ r) :
    DiffArithProgArrow D N k r ↔
      ∀ c : ℕ → Fin r, HasMonoDiffArithProg D (Set.Icc 1 N) (fun x : Set.Icc 1 N ↦ c x.1) k := by
  refine ⟨fun h c ↦ h (fun x ↦ c x.1), fun h c ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases hNr with hN | h0
    · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
    · exact absurd h0 (by omega)
  · let c' : ℕ → Fin r := fun n ↦ if hn : 1 ≤ n ∧ n ≤ N then c ⟨n, hn⟩ else ⟨0, hr⟩
    have hc : (fun x : Set.Icc (1 : ℕ) N ↦ c' x.1) = c := by
      funext x; have hx : 1 ≤ x.1 ∧ x.1 ≤ N := x.2; dsimp only [c']; rw [dite_eq_left hx]
    simpa [hc] using h c'

/-- Refuting `PaperLib.Combinatorics.DiffArithProgArrow D N k r` from a global coloring
`c : ℕ → Fin r`. -/
theorem not_diffArithProgArrow_of_coloring {D : Set ℕ} {N k r : ℕ} (c : ℕ → Fin r)
    (hc : ¬ HasMonoDiffArithProg D (Set.Icc 1 N) (fun x : Set.Icc 1 N ↦ c x.1) k) :
    ¬ DiffArithProgArrow D N k r :=
  fun h ↦ hc (h (fun x ↦ c x.1))

/-- Enlarging `D` preserves `PaperLib.Combinatorics.DiffArithProgArrow`. -/
theorem DiffArithProgArrow.mono_diff {D₁ D₂ : Set ℕ} {N k r : ℕ} (hD : D₁ ⊆ D₂)
    (h : DiffArithProgArrow D₁ N k r) : DiffArithProgArrow D₂ N k r :=
  fun c ↦ (h c).mono_diff hD

/-- Enlarging the ambient interval `M ≤ N` preserves
`PaperLib.Combinatorics.DiffArithProgArrow`. -/
theorem DiffArithProgArrow.mono_domain {D : Set ℕ} {M N k r : ℕ} (hMN : M ≤ N)
    (h : DiffArithProgArrow D M k r) : DiffArithProgArrow D N k r := by
  intro c
  have hsub : Set.Icc (1 : ℕ) M ⊆ Set.Icc (1 : ℕ) N := Set.Icc_subset_Icc_right hMN
  exact (h (fun x ↦ c ⟨x.1, hsub x.2⟩)).mono_set hsub

/-- Shortening the target length `k₁ ≤ k₂` preserves
`PaperLib.Combinatorics.DiffArithProgArrow`. -/
theorem DiffArithProgArrow.mono_length {D : Set ℕ} {N k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂)
    (h : DiffArithProgArrow D N k₂ r) : DiffArithProgArrow D N k₁ r :=
  fun c ↦ (h c).mono_length hk

/-- Decreasing the number of colors `r₁ ≤ r₂` preserves
`PaperLib.Combinatorics.DiffArithProgArrow` whenever `1 ≤ N ∨ 1 ≤ r₁ ∨ 1 ≤ k`. -/
theorem DiffArithProgArrow.mono_colors {D : Set ℕ} {N k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hNrk : 1 ≤ N ∨ 1 ≤ r₁ ∨ 1 ≤ k) (h : DiffArithProgArrow D N k r₂) :
    DiffArithProgArrow D N k r₁ := by
  intro c
  rcases hNrk with hN | hr₁ | hk
  · rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
    · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
    · exact hasMonoDiffArithProg_of_castLE hr hr₁ (h (Fin.castLE hr ∘ c))
  · exact hasMonoDiffArithProg_of_castLE hr hr₁ (h (Fin.castLE hr ∘ c))
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂
      · obtain ⟨i, _⟩ := h fun x ↦ absurd x.2 (by simp)
        exact Fin.elim0 i
      · obtain ⟨_, a, d, hprog, _⟩ := h (fun _ ↦ ⟨0, hr₂⟩)
        have ha0 := hprog.mem 0 hk
        simp only [Set.mem_Icc] at ha0; omega
    · rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
      · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
      · exact hasMonoDiffArithProg_of_castLE hr hr₁ (h (Fin.castLE hr ∘ c))

/-- Every `D`-progression arrow relation implies the corresponding diffsequence arrow relation. -/
theorem DiffArithProgArrow.diffseqArrow {D : Set ℕ} {N k r : ℕ}
    (h : DiffArithProgArrow D N k r) : DiffseqArrow D N k r :=
  diffseqArrow_iff.mpr fun c ↦ (h c).hasMonoDiffsequence

/-- The set of positive thresholds `N ≥ 1` satisfying `DiffArithProgArrow D N k r`. -/
def diffArithProgRamseySet (D : Set ℕ) (k r : ℕ) : Set ℕ :=
  {N : ℕ | 1 ≤ N ∧ DiffArithProgArrow D N k r}

/-- Definitional equality for `PaperLib.Combinatorics.diffArithProgRamseySet`. -/
theorem diffArithProgRamseySet_def (D : Set ℕ) (k r : ℕ) :
    diffArithProgRamseySet D k r = {N : ℕ | 1 ≤ N ∧ DiffArithProgArrow D N k r} := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.diffArithProgRamseySet`. -/
@[simp, grind =] theorem mem_diffArithProgRamseySet_iff {D : Set ℕ} {k r N : ℕ} :
    N ∈ diffArithProgRamseySet D k r ↔ 1 ≤ N ∧ DiffArithProgArrow D N k r := by exact Iff.rfl

/-- The difference-restricted progression Ramsey number `sInf (diffArithProgRamseySet D k r)`.
When `diffArithProgRamseySet D k r` is empty, `sInf` defaults to `0` in `ℕ`. -/
noncomputable def diffArithProgRamseyNumber (D : Set ℕ) (k r : ℕ) : ℕ :=
  sInf (diffArithProgRamseySet D k r)

/-- Definitional equality for `PaperLib.Combinatorics.diffArithProgRamseyNumber`. -/
theorem diffArithProgRamseyNumber_def (D : Set ℕ) (k r : ℕ) :
    diffArithProgRamseyNumber D k r = sInf (diffArithProgRamseySet D k r) := by rfl

/-- Two-color difference-restricted progression Ramsey number `diffArithProgRamseyNumber D k 2`. -/
noncomputable def diffArithProgRamseyNumber₂ (D : Set ℕ) (k : ℕ) : ℕ :=
  diffArithProgRamseyNumber D k 2

/-- Definitional equality for `PaperLib.Combinatorics.diffArithProgRamseyNumber₂`. -/
theorem diffArithProgRamseyNumber₂_def (D : Set ℕ) (k : ℕ) :
    diffArithProgRamseyNumber₂ D k = diffArithProgRamseyNumber D k 2 := by rfl

/-- Attainment of `PaperLib.Combinatorics.diffArithProgRamseyNumber` when nonempty. -/
theorem diffArithProgRamseyNumber_mem {D : Set ℕ} {k r : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) :
    diffArithProgRamseyNumber D k r ∈ diffArithProgRamseySet D k r :=
  Nat.sInf_mem hne

/-- Positivity `1 ≤ diffArithProgRamseyNumber D k r` when nonempty. -/
theorem one_le_diffArithProgRamseyNumber {D : Set ℕ} {k r : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) :
    1 ≤ diffArithProgRamseyNumber D k r :=
  (diffArithProgRamseyNumber_mem hne).1

/-- Attainment of `PaperLib.Combinatorics.DiffArithProgArrow` at
`diffArithProgRamseyNumber D k r`. -/
theorem diffArithProgArrow_diffArithProgRamseyNumber {D : Set ℕ} {k r : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) :
    DiffArithProgArrow D (diffArithProgRamseyNumber D k r) k r :=
  (diffArithProgRamseyNumber_mem hne).2

/-- Upward persistence of `PaperLib.Combinatorics.DiffArithProgArrow` above
`diffArithProgRamseyNumber D k r`. -/
theorem diffArithProgArrow_of_diffArithProgRamseyNumber_le {D : Set ℕ} {k r N : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty)
    (h : diffArithProgRamseyNumber D k r ≤ N) : DiffArithProgArrow D N k r :=
  (diffArithProgArrow_diffArithProgRamseyNumber hne).mono_domain h

/-- Every positive arrow witness `1 ≤ N` upper-bounds `diffArithProgRamseyNumber D k r`. -/
theorem diffArithProgRamseyNumber_le {D : Set ℕ} {k r N : ℕ} (hN : 1 ≤ N)
    (h : DiffArithProgArrow D N k r) : diffArithProgRamseyNumber D k r ≤ N :=
  Nat.sInf_le ⟨hN, h⟩

/-- Threshold equivalence `diffArithProgRamseyNumber D k r ≤ N ↔ DiffArithProgArrow D N k r`
for `N ≥ 1` whenever `diffArithProgRamseySet D k r` is nonempty. -/
theorem diffArithProgRamseyNumber_le_iff {D : Set ℕ} {k r N : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) (hN : 1 ≤ N) :
    diffArithProgRamseyNumber D k r ≤ N ↔ DiffArithProgArrow D N k r :=
  ⟨diffArithProgArrow_of_diffArithProgRamseyNumber_le hne, diffArithProgRamseyNumber_le hN⟩

/-- Strict lower-bound witness from `¬ DiffArithProgArrow D N k r` when nonempty. -/
theorem lt_diffArithProgRamseyNumber {D : Set ℕ} {k r N : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) (h : ¬ DiffArithProgArrow D N k r) :
    N < diffArithProgRamseyNumber D k r := by
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact one_le_diffArithProgRamseyNumber hne
  · exact lt_of_not_ge fun hle ↦ h (diffArithProgArrow_of_diffArithProgRamseyNumber_le hne hle)

/-- Strict lower-bound equivalence for `N ≥ 1` whenever `diffArithProgRamseySet D k r` is
nonempty. -/
theorem lt_diffArithProgRamseyNumber_iff {D : Set ℕ} {k r N : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) (hN : 1 ≤ N) :
    N < diffArithProgRamseyNumber D k r ↔ ¬ DiffArithProgArrow D N k r := by
  rw [← not_le, diffArithProgRamseyNumber_le_iff hne hN]

/-- Lower bound `N + 1 ≤ diffArithProgRamseyNumber D k r` from `¬ DiffArithProgArrow D N k r`. -/
theorem succ_le_diffArithProgRamseyNumber {D : Set ℕ} {k r N : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) (h : ¬ DiffArithProgArrow D N k r) :
    N + 1 ≤ diffArithProgRamseyNumber D k r :=
  lt_diffArithProgRamseyNumber hne h

/-- Removing `0` from `D` leaves `PaperLib.Combinatorics.diffArithProgRamseySet` unchanged. -/
theorem diffArithProgRamseySet_inter_Ioi (D : Set ℕ) (k r : ℕ) :
    diffArithProgRamseySet (D ∩ Set.Ioi 0) k r = diffArithProgRamseySet D k r := by
  ext N; simp only [mem_diffArithProgRamseySet_iff, diffArithProgArrow_inter_Ioi_iff]

/-- Removing `0` from `D` leaves `PaperLib.Combinatorics.diffArithProgRamseyNumber` unchanged. -/
theorem diffArithProgRamseyNumber_inter_Ioi (D : Set ℕ) (k r : ℕ) :
    diffArithProgRamseyNumber (D ∩ Set.Ioi 0) k r = diffArithProgRamseyNumber D k r := by
  rw [diffArithProgRamseyNumber_def, diffArithProgRamseyNumber_def,
    diffArithProgRamseySet_inter_Ioi]

/-- Upward inclusion of `PaperLib.Combinatorics.diffArithProgRamseySet` under enlarging `D`. -/
theorem diffArithProgRamseySet_mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂) (k r : ℕ) :
    diffArithProgRamseySet D₁ k r ⊆ diffArithProgRamseySet D₂ k r :=
  fun _ hN ↦ ⟨hN.1, hN.2.mono_diff hD⟩

/-- Antitonicity in `D` of `PaperLib.Combinatorics.diffArithProgRamseyNumber` when nonempty. -/
theorem diffArithProgRamseyNumber_mono_diff {D₁ D₂ : Set ℕ} {k r : ℕ} (hD : D₁ ⊆ D₂)
    (hne : (diffArithProgRamseySet D₁ k r).Nonempty) :
    diffArithProgRamseyNumber D₂ k r ≤ diffArithProgRamseyNumber D₁ k r :=
  let ⟨h1, harrow⟩ := diffArithProgRamseyNumber_mem hne
  diffArithProgRamseyNumber_le h1 (harrow.mono_diff hD)

/-- Upward inclusion of `PaperLib.Combinatorics.diffArithProgRamseySet` under shortening
`k₁ ≤ k₂`. -/
theorem diffArithProgRamseySet_mono_length (D : Set ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : ℕ) :
    diffArithProgRamseySet D k₂ r ⊆ diffArithProgRamseySet D k₁ r :=
  fun _ hN ↦ ⟨hN.1, hN.2.mono_length hk⟩

/-- Monotonicity in `k` of `PaperLib.Combinatorics.diffArithProgRamseyNumber` when nonempty. -/
theorem diffArithProgRamseyNumber_mono_length {D : Set ℕ} {k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂)
    (hne : (diffArithProgRamseySet D k₂ r).Nonempty) :
    diffArithProgRamseyNumber D k₁ r ≤ diffArithProgRamseyNumber D k₂ r :=
  let ⟨h1, harrow⟩ := diffArithProgRamseyNumber_mem hne
  diffArithProgRamseyNumber_le h1 (harrow.mono_length hk)

/-- Upward inclusion of `PaperLib.Combinatorics.diffArithProgRamseySet` under decreasing
`r₁ ≤ r₂`. -/
theorem diffArithProgRamseySet_mono_colors (D : Set ℕ) (k : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    diffArithProgRamseySet D k r₂ ⊆ diffArithProgRamseySet D k r₁ :=
  fun _ hN ↦ ⟨hN.1, hN.2.mono_colors hr (Or.inl hN.1)⟩

/-- Monotonicity in `r` of `PaperLib.Combinatorics.diffArithProgRamseyNumber` when nonempty. -/
theorem diffArithProgRamseyNumber_mono_colors {D : Set ℕ} {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hne : (diffArithProgRamseySet D k r₂).Nonempty) :
    diffArithProgRamseyNumber D k r₁ ≤ diffArithProgRamseyNumber D k r₂ :=
  let ⟨h1, harrow⟩ := diffArithProgRamseyNumber_mem hne
  diffArithProgRamseyNumber_le h1 (harrow.mono_colors hr (Or.inl h1))

/-- Every diffsequence Ramsey number is bounded above by the corresponding difference-restricted
arithmetic-progression Ramsey number whenever `diffArithProgRamseySet D k r` is nonempty. -/
theorem diffseqRamseyNumber_le_diffArithProgRamseyNumber {D : Set ℕ} {k r : ℕ}
    (hne : (diffArithProgRamseySet D k r).Nonempty) :
    diffseqRamseyNumber D k r ≤ diffArithProgRamseyNumber D k r :=
  let ⟨h1, harrow⟩ := diffArithProgRamseyNumber_mem hne
  diffseqRamseyNumber_le h1 harrow.diffseqArrow

/-- Attainment of `DiffArithProgArrow` at `diffArithProgRamseyNumber₂ D k` when nonempty. -/
theorem diffArithProgArrow_diffArithProgRamseyNumber₂ {D : Set ℕ} {k : ℕ}
    (hne : (diffArithProgRamseySet D k 2).Nonempty) :
    DiffArithProgArrow D (diffArithProgRamseyNumber₂ D k) k 2 :=
  diffArithProgArrow_diffArithProgRamseyNumber hne

/-- Upper-bound witness for `diffArithProgRamseyNumber₂`. -/
theorem diffArithProgRamseyNumber₂_le {D : Set ℕ} {k N : ℕ} (hN : 1 ≤ N)
    (h : DiffArithProgArrow D N k 2) : diffArithProgRamseyNumber₂ D k ≤ N :=
  diffArithProgRamseyNumber_le hN h

/-- Threshold equivalence for `diffArithProgRamseyNumber₂` when `N ≥ 1`. -/
theorem diffArithProgRamseyNumber₂_le_iff {D : Set ℕ} {k N : ℕ}
    (hne : (diffArithProgRamseySet D k 2).Nonempty) (hN : 1 ≤ N) :
    diffArithProgRamseyNumber₂ D k ≤ N ↔ DiffArithProgArrow D N k 2 :=
  diffArithProgRamseyNumber_le_iff hne hN

/-- Strict lower-bound witness for `diffArithProgRamseyNumber₂`. -/
theorem lt_diffArithProgRamseyNumber₂ {D : Set ℕ} {k N : ℕ}
    (hne : (diffArithProgRamseySet D k 2).Nonempty) (h : ¬ DiffArithProgArrow D N k 2) :
    N < diffArithProgRamseyNumber₂ D k :=
  lt_diffArithProgRamseyNumber hne h

/-- Two-color diffsequence lower bound `Δ(D, k) ≤ diffArithProgRamseyNumber₂ D k`. -/
theorem diffseqRamseyNumber₂_le_diffArithProgRamseyNumber₂ {D : Set ℕ} {k : ℕ}
    (hne : (diffArithProgRamseySet D k 2).Nonempty) :
    diffseqRamseyNumber₂ D k ≤ diffArithProgRamseyNumber₂ D k := by
  rw [diffseqRamseyNumber₂_def, diffArithProgRamseyNumber₂_def]
  exact diffseqRamseyNumber_le_diffArithProgRamseyNumber hne

/-- With `0` colors and empty domain `N = 0`, `DiffArithProgArrow D 0 k 0` always fails. -/
theorem not_diffArithProgArrow_zero_zero (D : Set ℕ) (k : ℕ) : ¬ DiffArithProgArrow D 0 k 0 := by
  intro h; obtain ⟨i, _⟩ := h fun x ↦ absurd x.2 (by simp); exact Fin.elim0 i

/-- With `0` colors, `DiffArithProgArrow D N k 0` holds whenever `1 ≤ N`. -/
theorem diffArithProgArrow_zero_colors_of_one_le {D : Set ℕ} {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    DiffArithProgArrow D N k 0 :=
  fun c ↦ (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0

/-- Nonemptiness of `diffArithProgRamseySet D k 0`. -/
theorem nonempty_diffArithProgRamseySet_zero_colors (D : Set ℕ) (k : ℕ) :
    (diffArithProgRamseySet D k 0).Nonempty :=
  ⟨1, le_rfl, diffArithProgArrow_zero_colors_of_one_le le_rfl k⟩

/-- Exact evaluation `diffArithProgRamseyNumber D k 0 = 1` for every `D` and `k`. -/
@[simp] theorem diffArithProgRamseyNumber_zero_colors (D : Set ℕ) (k : ℕ) :
    diffArithProgRamseyNumber D k 0 = 1 :=
  le_antisymm
    (diffArithProgRamseyNumber_le le_rfl (diffArithProgArrow_zero_colors_of_one_le le_rfl k))
    (one_le_diffArithProgRamseyNumber (nonempty_diffArithProgRamseySet_zero_colors D k))

/-- If `D` contains no positive integer (`Disjoint D (Set.Ioi 0)`), then
`DiffArithProgArrow D N k r` fails for all `k : ℕ` (including `k = 0, 1`) whenever `1 ≤ r`. -/
theorem not_diffArithProgArrow_of_disjoint_Ioi {D : Set ℕ} (hD : Disjoint D (Set.Ioi 0))
    (N k : ℕ) {r : ℕ} (hr : 1 ≤ r) : ¬ DiffArithProgArrow D N k r := by
  refine not_diffArithProgArrow_of_coloring (fun _ ↦ ⟨0, hr⟩) ?_
  rintro ⟨_, _, d, hprog, _⟩
  exact Set.disjoint_left.mp hD hprog.diff_mem hprog.step_pos

/-- If `Disjoint D (Set.Ioi 0)` and `1 ≤ r`, then `diffArithProgRamseySet D k r = ∅` for every
`k : ℕ`. -/
theorem diffArithProgRamseySet_eq_empty_of_disjoint_Ioi {D : Set ℕ} (hD : Disjoint D (Set.Ioi 0))
    (k : ℕ) {r : ℕ} (hr : 1 ≤ r) : diffArithProgRamseySet D k r = ∅ := by
  ext N
  simp only [mem_diffArithProgRamseySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_diffArithProgArrow_of_disjoint_Ioi hD N k hr

/-- For `k = 0` and `(D ∩ Set.Ioi 0).Nonempty`, `DiffArithProgArrow D N 0 r` holds whenever
`1 ≤ N ∨ 1 ≤ r`. -/
theorem diffArithProgArrow_zero_length_iff {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty)
    {N r : ℕ} : DiffArithProgArrow D N 0 r ↔ 1 ≤ N ∨ 1 ≤ r := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    have hN : N = 0 := by omega
    have hr : r = 0 := by omega
    subst hN; subst hr
    exact not_diffArithProgArrow_zero_zero D 0 h
  · rintro (hN | hr)
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact diffArithProgArrow_zero_colors_of_one_le hN 0
      · exact fun _ ↦ hasMonoDiffArithProg_zero_iff.mpr ⟨⟨⟨0, hr⟩⟩, hD⟩
    · exact fun _ ↦ hasMonoDiffArithProg_zero_iff.mpr ⟨⟨⟨0, hr⟩⟩, hD⟩

/-- Nonemptiness of `diffArithProgRamseySet D 0 r` when `(D ∩ Set.Ioi 0).Nonempty`. -/
theorem nonempty_diffArithProgRamseySet_zero_length {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty)
    (r : ℕ) : (diffArithProgRamseySet D 0 r).Nonempty :=
  ⟨1, le_rfl, (diffArithProgArrow_zero_length_iff hD).mpr (Or.inl le_rfl)⟩

/-- Exact evaluation `diffArithProgRamseyNumber D 0 r = 1` when `(D ∩ Set.Ioi 0).Nonempty`. -/
theorem diffArithProgRamseyNumber_zero_length {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty)
    (r : ℕ) : diffArithProgRamseyNumber D 0 r = 1 :=
  le_antisymm
    (diffArithProgRamseyNumber_le le_rfl
      ((diffArithProgArrow_zero_length_iff hD).mpr (Or.inl le_rfl)))
    (one_le_diffArithProgRamseyNumber (nonempty_diffArithProgRamseySet_zero_length hD r))

/-- For length `k = 1` and `(D ∩ Set.Ioi 0).Nonempty`, `DiffArithProgArrow D N 1 r` holds
whenever `1 ≤ N`. -/
theorem diffArithProgArrow_one_length_of_one_le {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty)
    {N : ℕ} (hN : 1 ≤ N) (r : ℕ) : DiffArithProgArrow D N 1 r := by
  intro c
  rcases Nat.eq_zero_or_pos r with rfl | _
  · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
  · exact hasMonoDiffArithProg_one_iff.mpr ⟨⟨1, le_rfl, hN⟩, hD⟩

/-- Nonemptiness of `diffArithProgRamseySet D 1 r` when `(D ∩ Set.Ioi 0).Nonempty`. -/
theorem nonempty_diffArithProgRamseySet_one_length {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty)
    (r : ℕ) : (diffArithProgRamseySet D 1 r).Nonempty :=
  ⟨1, le_rfl, diffArithProgArrow_one_length_of_one_le hD le_rfl r⟩

/-- Exact evaluation `diffArithProgRamseyNumber D 1 r = 1` when `(D ∩ Set.Ioi 0).Nonempty`. -/
theorem diffArithProgRamseyNumber_one_length {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty)
    (r : ℕ) : diffArithProgRamseyNumber D 1 r = 1 :=
  le_antisymm
    (diffArithProgRamseyNumber_le le_rfl (diffArithProgArrow_one_length_of_one_le hD le_rfl r))
    (one_le_diffArithProgRamseyNumber (nonempty_diffArithProgRamseySet_one_length hD r))

/-- Sufficient arithmetic-progression threshold for `1`-color arrows when
`(D ∩ Set.Ioi 0).Nonempty`. -/
theorem diffArithProgArrow_one_color_of_le {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty) {k N : ℕ}
    (hN : 1 + (k - 1) * sInf (D ∩ Set.Ioi 0) ≤ N) : DiffArithProgArrow D N k 1 := by
  intro _; obtain ⟨hdD, hd0⟩ := Nat.sInf_mem hD; let d := sInf (D ∩ Set.Ioi 0)
  have hprog : IsDiffArithProg D (Set.Icc 1 N) k 1 d := by
    refine ⟨hdD, hd0, fun u hu ↦ ⟨Nat.le_add_right 1 _, ?_⟩⟩
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt hu)) 1) hN
  exact ⟨0, 1, d, hprog, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Nonemptiness of `diffArithProgRamseySet D k 1` whenever `(D ∩ Set.Ioi 0).Nonempty`. -/
theorem nonempty_diffArithProgRamseySet_one_color {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty)
    (k : ℕ) : (diffArithProgRamseySet D k 1).Nonempty :=
  ⟨1 + (k - 1) * sInf (D ∩ Set.Ioi 0), Nat.le_add_right 1 _,
    diffArithProgArrow_one_color_of_le hD le_rfl⟩

/-- Exact `1`-color formula
`diffArithProgRamseyNumber D k 1 = 1 + (k - 1) * min(D ∩ Set.Ioi 0)` for `1 ≤ k` and
`(D ∩ Set.Ioi 0).Nonempty`. -/
theorem diffArithProgRamseyNumber_one_color {D : Set ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hD : (D ∩ Set.Ioi 0).Nonempty) :
    diffArithProgRamseyNumber D k 1 = 1 + (k - 1) * sInf (D ∩ Set.Ioi 0) := by
  refine le_antisymm
    (diffArithProgRamseyNumber_le (Nat.le_add_right 1 _)
      (diffArithProgArrow_one_color_of_le hD le_rfl)) ?_
  calc
    1 + (k - 1) * sInf (D ∩ Set.Ioi 0) = diffseqRamseyNumber D k 1 :=
      (diffseqRamseyNumber_one_color hk hD).symm
    _ ≤ diffArithProgRamseyNumber D k 1 :=
      diffseqRamseyNumber_le_diffArithProgRamseyNumber
        (nonempty_diffArithProgRamseySet_one_color hD k)

/-- Universal length lower bound `k ≤ diffArithProgRamseyNumber D k r` whenever `1 ≤ k`,
`1 ≤ r`, and `diffArithProgRamseySet D k r` is nonempty. -/
theorem le_diffArithProgRamseyNumber {D : Set ℕ} {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hne : (diffArithProgRamseySet D k r).Nonempty) :
    k ≤ diffArithProgRamseyNumber D k r := by
  obtain ⟨N, h1, harrow⟩ := hne
  exact le_trans
    (le_diffseqRamseyNumber hk hr ⟨N, mem_diffseqRamseySet_iff.mpr ⟨h1, harrow.diffseqArrow⟩⟩)
    (diffseqRamseyNumber_le_diffArithProgRamseyNumber ⟨N, h1, harrow⟩)

/-- Nonemptiness of `diffArithProgRamseySet D k r` for `1 ≤ r` forces
`(D ∩ Set.Ioi 0).Nonempty`. -/
theorem nonempty_inter_Ioi_of_nonempty_diffArithProgRamseySet {D : Set ℕ} {k r : ℕ}
    (hr : 1 ≤ r) (hne : (diffArithProgRamseySet D k r).Nonempty) :
    (D ∩ Set.Ioi 0).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨N, _, harrow⟩ := hne
  exact not_diffArithProgArrow_of_disjoint_Ioi (Set.disjoint_iff_inter_eq_empty.mpr hemp) N k hr
    harrow

/-- Minimum-gap lower bound `1 + (k - 1) * min(D ∩ Set.Ioi 0) ≤ diffArithProgRamseyNumber D k r`
whenever `1 ≤ k`, `1 ≤ r`, and `diffArithProgRamseySet D k r` is nonempty. -/
theorem one_add_mul_sInf_le_diffArithProgRamseyNumber {D : Set ℕ} {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hne : (diffArithProgRamseySet D k r).Nonempty) :
    1 + (k - 1) * sInf (D ∩ Set.Ioi 0) ≤ diffArithProgRamseyNumber D k r := by
  have hD := nonempty_inter_Ioi_of_nonempty_diffArithProgRamseySet hr hne
  calc
    1 + (k - 1) * sInf (D ∩ Set.Ioi 0) = diffArithProgRamseyNumber D k 1 :=
      (diffArithProgRamseyNumber_one_color hk hD).symm
    _ ≤ diffArithProgRamseyNumber D k r := diffArithProgRamseyNumber_mono_colors hr hne

end ArrowAndNumbers

/-! ### 5. Compactness Equivalence and Non-Divisibility Obstructions -/

section Compactness

private def arithAvoidanceSet (D : Set ℕ) (N k r : ℕ) : Set (Set.Ici (1 : ℕ) → Fin r) :=
  {c | ¬ HasMonoDiffArithProg D (Set.Icc 1 N) (fun x : Set.Icc 1 N ↦ c ⟨x.1, x.2.1⟩) k}

private lemma isClosed_arithAvoidanceSet (D : Set ℕ) (N k r : ℕ) :
    IsClosed (arithAvoidanceSet D N k r) := by
  have heq : arithAvoidanceSet D N k r =
      ⋂ (i : Fin r) (a : ℕ) (d : ℕ) (h : IsDiffArithProg D (Set.Icc 1 N) k a d),
        ⋃ u : Fin k, {c : Set.Ici (1 : ℕ) → Fin r |
          c ⟨a + u.1 * d, (h.mem u.1 u.2).1⟩ ≠ i} := by
    ext c
    simp only [arithAvoidanceSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      hasMonoDiffArithProg_iff, isMonoDiffArithProg_iff]
    constructor
    · intro hc i a d h; by_contra hcon; push Not at hcon
      exact hc ⟨i, a, d, h, fun u hu ↦ hcon ⟨u, hu⟩⟩
    · rintro hc ⟨i, a, d, h, hca⟩; obtain ⟨u, hu⟩ := hc i a d h; exact hu (hca u.1 u.2)
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun a ↦ isClosed_iInter fun d ↦
    isClosed_iInter fun h ↦ isClosed_iUnion_of_finite fun u ↦ ?_
  have hpre : {c : Set.Ici (1 : ℕ) → Fin r | c ⟨a + u.1 * d, (h.mem u.1 u.2).1⟩ ≠ i} =
      (fun c : Set.Ici (1 : ℕ) → Fin r ↦ c ⟨a + u.1 * d, (h.mem u.1 u.2).1⟩) ⁻¹'
        ({i}ᶜ) := rfl
  rw [hpre]
  exact (isClosed_discrete ({i}ᶜ : Set (Fin r))).preimage
    (continuous_apply (⟨a + u.1 * d, (h.mem u.1 u.2).1⟩ : Set.Ici (1 : ℕ)))

private lemma arithAvoidanceSet_succ_subset (D : Set ℕ) (N k r : ℕ) :
    arithAvoidanceSet D (N + 1) k r ⊆ arithAvoidanceSet D N k r :=
  fun _ hc hmono ↦ hc (hmono.mono_set (Set.Icc_subset_Icc_right (Nat.le_succ N)))

private lemma arithAvoidanceSet_nonempty {D : Set ℕ} {N k r : ℕ} (hr : 1 ≤ r)
    (hnot : ¬ DiffArithProgArrow D N k r) : (arithAvoidanceSet D N k r).Nonempty := by
  rw [diffArithProgArrow_iff] at hnot; push Not at hnot; obtain ⟨f, hf⟩ := hnot
  let c : Set.Ici (1 : ℕ) → Fin r := fun x ↦
    if hx : x.1 ≤ N then f ⟨x.1, x.2, hx⟩ else ⟨0, hr⟩
  refine ⟨c, fun hmono ↦ hf ?_⟩
  have hfeq : (fun x : Set.Icc (1 : ℕ) N ↦ c ⟨x.1, x.2.1⟩) = f := by
    funext x; have hx : x.1 ≤ N := x.2.2; dsimp only [c]; rw [dite_eq_left hx]
  rwa [hfeq] at hmono

/-- Tychonoff compactness lifting of finitary avoidance: if `1 ≤ r` and
`DiffArithProgArrow D N k r` fails for every `N ≥ 1`, then there exists an infinite `r`-coloring
`c : Set.Ici 1 → Fin r` admitting no monochromatic `k`-term `D`-progression. -/
theorem exists_coloring_not_hasMonoDiffArithProg_of_forall_not_diffArithProgArrow
    {D : Set ℕ} {k r : ℕ} (hr : 1 ≤ r)
    (hnot : ∀ N : ℕ, 1 ≤ N → ¬ DiffArithProgArrow D N k r) :
    ∃ c : Set.Ici (1 : ℕ) → Fin r, ¬ HasMonoDiffArithProg D (Set.Ici 1) c k := by
  have hne : (⋂ n : ℕ, arithAvoidanceSet D (n + 1) k r).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ arithAvoidanceSet D (n + 1) k r)
      (fun n ↦ arithAvoidanceSet_succ_subset D (n + 1) k r)
      (fun n ↦ arithAvoidanceSet_nonempty hr (hnot (n + 1) (Nat.le_add_left 1 n)))
      (isClosed_arithAvoidanceSet D 1 k r).isCompact
      (fun n ↦ isClosed_arithAvoidanceSet D (n + 1) k r)
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, fun hmono ↦ ?_⟩
  rw [hasMonoDiffArithProg_iff] at hmono
  obtain ⟨i, a, d, hprog, hca⟩ := hmono
  let N : ℕ := a + k * d
  have hmemN : ∀ u : ℕ, u < k → a + u * d ∈ Set.Icc 1 (N + 1) := by
    intro u hu; refine ⟨hprog.mem u hu, ?_⟩
    have hmul : u * d ≤ k * d := Nat.mul_le_mul_right d (le_of_lt hu); dsimp only [N]; omega
  exact Set.mem_iInter.mp hc N ⟨i, a, d, ⟨hprog.diff_mem, hprog.step_pos, hmemN⟩, hca⟩

/-- Characterization of emptiness of `PaperLib.Combinatorics.diffArithProgRamseySet` as failure of
`PaperLib.Combinatorics.DiffArithProgArrow` for every positive threshold `N ≥ 1`. -/
theorem diffArithProgRamseySet_eq_empty_iff {D : Set ℕ} {k r : ℕ} :
    diffArithProgRamseySet D k r = ∅ ↔ ∀ N : ℕ, 1 ≤ N → ¬ DiffArithProgArrow D N k r := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_diffArithProgRamseySet_iff, not_and]

/-- Global `ℕ`-coloring version of compactness avoidance: if `diffArithProgRamseySet D k r = ∅`,
there exists `c : ℕ → Fin r` whose restriction to `Set.Ici 1` admits no monochromatic `k`-term
`D`-progression. -/
theorem exists_nat_coloring_not_hasMonoDiffArithProg_of_diffArithProgRamseySet_eq_empty
    {D : Set ℕ} {k r : ℕ} (hemp : diffArithProgRamseySet D k r = ∅) :
    ∃ c : ℕ → Fin r,
      ¬ HasMonoDiffArithProg D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k := by
  have hr : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    have hne := nonempty_diffArithProgRamseySet_zero_colors D k
    rw [hemp] at hne
    simp at hne
  obtain ⟨c₀, hc₀⟩ := exists_coloring_not_hasMonoDiffArithProg_of_forall_not_diffArithProgArrow hr
    (diffArithProgRamseySet_eq_empty_iff.mp hemp)
  let c : ℕ → Fin r := fun n ↦ if hn : 1 ≤ n then c₀ ⟨n, hn⟩ else ⟨0, hr⟩
  refine ⟨c, ?_⟩
  have hceq : (fun x : Set.Ici (1 : ℕ) ↦ c x.1) = c₀ := by
    funext x; have hx : 1 ≤ x.1 := x.2; dsimp only [c]; rw [dite_eq_left hx]
  rwa [hceq]

/-- Compactness forward implication: if `D` is `r`-regular, then for every `k : ℕ` there exists
a finite threshold `N ≥ 1` satisfying `DiffArithProgArrow D N k r`. -/
theorem IsDiffArithProgRegular.exists_diffArithProgArrow {D : Set ℕ} {r : ℕ}
    (h : IsDiffArithProgRegular D r) (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ DiffArithProgArrow D N k r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, le_rfl, diffArithProgArrow_zero_colors_of_one_le le_rfl k⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨c, hc⟩ :=
      exists_coloring_not_hasMonoDiffArithProg_of_forall_not_diffArithProgArrow hr hnot
    exact hc (h c k)

/-- Compactness equivalence for regularity: `IsDiffArithProgRegular D r` holds iff for every
`k : ℕ` there exists `N ≥ 1` satisfying `DiffArithProgArrow D N k r`. -/
theorem isDiffArithProgRegular_iff_forall_exists_diffArithProgArrow {D : Set ℕ} {r : ℕ} :
    IsDiffArithProgRegular D r ↔ ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ DiffArithProgArrow D N k r := by
  refine ⟨fun h k ↦ h.exists_diffArithProgArrow k, fun h c k ↦ ?_⟩
  obtain ⟨N, _, harrow⟩ := h k
  have hsub : Set.Icc (1 : ℕ) N ⊆ Set.Ici 1 := fun _ hx ↦ hx.1
  exact (harrow fun x ↦ c ⟨x.1, hsub x.2⟩).mono_set hsub

/-- Every `r`-regular difference set has nonempty Ramsey threshold set
`diffArithProgRamseySet D k r` for every `k : ℕ`. -/
theorem IsDiffArithProgRegular.nonempty_diffArithProgRamseySet {D : Set ℕ} {r : ℕ}
    (h : IsDiffArithProgRegular D r) (k : ℕ) : (diffArithProgRamseySet D k r).Nonempty :=
  let ⟨N, hN, harrow⟩ := h.exists_diffArithProgArrow k; ⟨N, hN, harrow⟩

/-- Compactness equivalence in terms of Ramsey threshold sets. -/
theorem isDiffArithProgRegular_iff_forall_nonempty_diffArithProgRamseySet {D : Set ℕ} {r : ℕ} :
    IsDiffArithProgRegular D r ↔ ∀ k : ℕ, (diffArithProgRamseySet D k r).Nonempty := by
  simp only [isDiffArithProgRegular_iff_forall_exists_diffArithProgArrow, Set.Nonempty,
    mem_diffArithProgRamseySet_iff]

/-- When `D` is `r`-regular, `1 ≤ diffArithProgRamseyNumber D k r` for every `k : ℕ`. -/
theorem IsDiffArithProgRegular.one_le_diffArithProgRamseyNumber {D : Set ℕ} {r : ℕ}
    (h : IsDiffArithProgRegular D r) (k : ℕ) : 1 ≤ diffArithProgRamseyNumber D k r :=
  (diffArithProgRamseyNumber_mem (h.nonempty_diffArithProgRamseySet k)).1

/-- When `D` is `r`-regular, `diffArithProgRamseyNumber D k r` attains
`DiffArithProgArrow D (diffArithProgRamseyNumber D k r) k r` for every `k : ℕ`. -/
theorem IsDiffArithProgRegular.diffArithProgArrow_diffArithProgRamseyNumber {D : Set ℕ} {r : ℕ}
    (h : IsDiffArithProgRegular D r) (k : ℕ) :
    DiffArithProgArrow D (diffArithProgRamseyNumber D k r) k r :=
  (diffArithProgRamseyNumber_mem (h.nonempty_diffArithProgRamseySet k)).2

/-- Characterization of non-regularity in terms of empty Ramsey threshold sets. -/
theorem not_isDiffArithProgRegular_iff_exists_diffArithProgRamseySet_eq_empty
    {D : Set ℕ} {r : ℕ} :
    ¬ IsDiffArithProgRegular D r ↔ ∃ k : ℕ, diffArithProgRamseySet D k r = ∅ := by
  rw [isDiffArithProgRegular_iff_forall_nonempty_diffArithProgRamseySet]; push Not; rfl

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then `DiffArithProgArrow D N 2 p`
fails for every `N : ℕ`. -/
theorem not_diffArithProgArrow_two_of_not_dvd {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) (N : ℕ) : ¬ DiffArithProgArrow D N 2 p :=
  fun harrow ↦ not_diffseqArrow_two_of_not_dvd hp hD N harrow.diffseqArrow

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then
`diffArithProgRamseySet D 2 p = ∅`. -/
theorem diffArithProgRamseySet_two_eq_empty_of_not_dvd {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) : diffArithProgRamseySet D 2 p = ∅ := by
  ext N; simp only [mem_diffArithProgRamseySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_diffArithProgArrow_two_of_not_dvd hp hD N

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then `D` is not `p`-regular. -/
theorem not_isDiffArithProgRegular_of_not_dvd {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) : ¬ IsDiffArithProgRegular D p :=
  fun hreg ↦ not_isAccessible_of_not_dvd hp hD hreg.isAccessible

end Compactness

/-! ### 6. Degree of Regularity -/

section DegreeOfRegularity

/-- Extended `ℕ∞`-valued degree of arithmetic-progression regularity of `D`, defined as the
supremum of all `r : ℕ` for which `D` is `r`-regular. -/
noncomputable def degreeOfRegularityENat (D : Set ℕ) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : IsDiffArithProgRegular D r), (r : ℕ∞)

/-- Definitional equality for `PaperLib.Combinatorics.degreeOfRegularityENat`. -/
theorem degreeOfRegularityENat_def (D : Set ℕ) :
    degreeOfRegularityENat D = ⨆ (r : ℕ) (_ : IsDiffArithProgRegular D r), (r : ℕ∞) := by rfl

/-- `ℕ`-valued degree of arithmetic-progression regularity `(degreeOfRegularityENat D).toNat`,
meaningful when `D` is not fully regular (`¬ IsDiffArithProgFullyRegular D`). -/
noncomputable def degreeOfRegularity (D : Set ℕ) : ℕ :=
  (degreeOfRegularityENat D).toNat

/-- Definitional equality for `PaperLib.Combinatorics.degreeOfRegularity`. -/
theorem degreeOfRegularity_def (D : Set ℕ) :
    degreeOfRegularity D = (degreeOfRegularityENat D).toNat := by rfl

/-- Exact lower-bound characterization for `PaperLib.Combinatorics.degreeOfRegularityENat`:
`(r : ℕ∞) ≤ degreeOfRegularityENat D ↔ IsDiffArithProgRegular D r`. -/
@[simp, grind =] theorem coe_le_degreeOfRegularityENat_iff {D : Set ℕ} {r : ℕ} :
    (r : ℕ∞) ≤ degreeOfRegularityENat D ↔ IsDiffArithProgRegular D r := by
  refine ⟨fun h ↦ ?_, fun hr ↦ ?_⟩
  · cases r with
    | zero => exact isDiffArithProgRegular_zero D
    | succ r =>
      by_contra hnot
      have hle : degreeOfRegularityENat D ≤ (r : ℕ∞) := by
        refine iSup₂_le fun _ hs ↦ ENat.natCast_le_natCast.mpr ?_
        by_contra hlt; exact hnot (hs.mono_colors (by omega))
      exact not_lt_of_ge (le_trans h hle) (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self r))
  · exact le_iSup₂ (f := fun (s : ℕ) (_ : IsDiffArithProgRegular D s) ↦ (s : ℕ∞)) r hr

/-- Strict upper-bound characterization `degreeOfRegularityENat D < (r : ℕ∞)`. -/
theorem degreeOfRegularityENat_lt_coe_iff {D : Set ℕ} {r : ℕ} :
    degreeOfRegularityENat D < (r : ℕ∞) ↔ ¬ IsDiffArithProgRegular D r := by
  rw [← not_le, coe_le_degreeOfRegularityENat_iff]

/-- `degreeOfRegularityENat D = ⊤ ↔ IsDiffArithProgFullyRegular D`. -/
theorem degreeOfRegularityENat_eq_top_iff {D : Set ℕ} :
    degreeOfRegularityENat D = ⊤ ↔ IsDiffArithProgFullyRegular D := by
  refine ⟨fun h r ↦ coe_le_degreeOfRegularityENat_iff.mp (h ▸ le_top), fun h ↦ ?_⟩
  rw [eq_top_iff]
  rcases eq_or_ne (degreeOfRegularityENat D) ⊤ with htop | hne
  · exact htop ▸ le_rfl
  · lift degreeOfRegularityENat D to ℕ using hne with n hn
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
      rw [hn]; exact coe_le_degreeOfRegularityENat_iff.mpr (h (n + 1))
    have hlt := ENat.natCast_le_natCast.mp hle; omega

/-- `degreeOfRegularityENat D ≠ ⊤ ↔ ¬ IsDiffArithProgFullyRegular D`. -/
theorem degreeOfRegularityENat_ne_top_iff {D : Set ℕ} :
    degreeOfRegularityENat D ≠ ⊤ ↔ ¬ IsDiffArithProgFullyRegular D :=
  not_congr degreeOfRegularityENat_eq_top_iff

/-- Upper-bound characterization `degreeOfRegularityENat D ≤ (r : ℕ∞)`. -/
theorem degreeOfRegularityENat_le_coe_iff {D : Set ℕ} {r : ℕ} :
    degreeOfRegularityENat D ≤ (r : ℕ∞) ↔ ¬ IsDiffArithProgRegular D (r + 1) := by
  rw [← degreeOfRegularityENat_lt_coe_iff]
  rcases eq_or_ne (degreeOfRegularityENat D) ⊤ with htop | hne
  · simp [htop]
  · lift degreeOfRegularityENat D to ℕ using hne with n hn; norm_cast; omega

/-- Exact finite-value characterization of `PaperLib.Combinatorics.degreeOfRegularityENat`. -/
theorem degreeOfRegularityENat_eq_coe_iff {D : Set ℕ} {r : ℕ} :
    degreeOfRegularityENat D = (r : ℕ∞) ↔
      IsDiffArithProgRegular D r ∧ ¬ IsDiffArithProgRegular D (r + 1) := by
  rw [le_antisymm_iff, and_comm, coe_le_degreeOfRegularityENat_iff,
    degreeOfRegularityENat_le_coe_iff]

/-- Monotonicity of `PaperLib.Combinatorics.degreeOfRegularityENat` in `D`. -/
theorem degreeOfRegularityENat_mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂) :
    degreeOfRegularityENat D₁ ≤ degreeOfRegularityENat D₂ :=
  iSup₂_le fun _ hr ↦ coe_le_degreeOfRegularityENat_iff.mpr (hr.mono_diff hD)

/-- Removing `0` from `D` leaves `PaperLib.Combinatorics.degreeOfRegularityENat` unchanged. -/
theorem degreeOfRegularityENat_inter_Ioi (D : Set ℕ) :
    degreeOfRegularityENat (D ∩ Set.Ioi 0) = degreeOfRegularityENat D := by
  simp only [degreeOfRegularityENat_def, isDiffArithProgRegular_inter_Ioi_iff]

/-- Guarded casting identity from `degreeOfRegularity D` to `degreeOfRegularityENat D` when
`¬ IsDiffArithProgFullyRegular D`. -/
theorem coe_degreeOfRegularity {D : Set ℕ} (h : ¬ IsDiffArithProgFullyRegular D) :
    (degreeOfRegularity D : ℕ∞) = degreeOfRegularityENat D :=
  ENat.natCast_toNat (degreeOfRegularityENat_ne_top_iff.mpr h)

/-- Guarded lower-bound characterization for `degreeOfRegularity D`. -/
theorem le_degreeOfRegularity_iff {D : Set ℕ} (h : ¬ IsDiffArithProgFullyRegular D) {r : ℕ} :
    r ≤ degreeOfRegularity D ↔ IsDiffArithProgRegular D r := by
  rw [← ENat.natCast_le_natCast, coe_degreeOfRegularity h, coe_le_degreeOfRegularityENat_iff]

/-- Guarded upper-bound characterization for `degreeOfRegularity D`. -/
theorem degreeOfRegularity_le_iff {D : Set ℕ} (h : ¬ IsDiffArithProgFullyRegular D) {r : ℕ} :
    degreeOfRegularity D ≤ r ↔ ¬ IsDiffArithProgRegular D (r + 1) := by
  rw [← ENat.natCast_le_natCast, coe_degreeOfRegularity h, degreeOfRegularityENat_le_coe_iff]

/-- Upper bound `degreeOfRegularity D ≤ r` from `¬ IsDiffArithProgRegular D (r + 1)`. -/
theorem degreeOfRegularity_le_of_not_isDiffArithProgRegular {D : Set ℕ} {r : ℕ}
    (hr : ¬ IsDiffArithProgRegular D (r + 1)) : degreeOfRegularity D ≤ r :=
  ENat.toNat_le_of_le_natCast (degreeOfRegularityENat_le_coe_iff.mpr hr)

/-- Exact evaluation of `degreeOfRegularity D` from positive and negative regularity witnesses. -/
theorem degreeOfRegularity_eq_of_regular_of_not_regular {D : Set ℕ} {r : ℕ}
    (h1 : IsDiffArithProgRegular D r) (h2 : ¬ IsDiffArithProgRegular D (r + 1)) :
    degreeOfRegularity D = r := by
  have hne : ¬ IsDiffArithProgFullyRegular D := fun hfull ↦ h2 (hfull (r + 1))
  rw [← ENat.natCast_inj, coe_degreeOfRegularity hne]
  exact degreeOfRegularityENat_eq_coe_iff.mpr ⟨h1, h2⟩

/-- Guarded exact-value characterization for `degreeOfRegularity D`. -/
theorem degreeOfRegularity_eq_iff {D : Set ℕ} (h : ¬ IsDiffArithProgFullyRegular D) {r : ℕ} :
    degreeOfRegularity D = r ↔
      IsDiffArithProgRegular D r ∧ ¬ IsDiffArithProgRegular D (r + 1) := by
  rw [← ENat.natCast_inj, coe_degreeOfRegularity h, degreeOfRegularityENat_eq_coe_iff]

/-- Guarded monotonicity of `degreeOfRegularity` in `D` when `D₂` is not fully regular. -/
theorem degreeOfRegularity_mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂)
    (h₂ : ¬ IsDiffArithProgFullyRegular D₂) :
    degreeOfRegularity D₁ ≤ degreeOfRegularity D₂ := by
  have h₁ : ¬ IsDiffArithProgFullyRegular D₁ := fun hfull ↦ h₂ (hfull.mono_diff hD)
  rw [← ENat.natCast_le_natCast, coe_degreeOfRegularity h₁, coe_degreeOfRegularity h₂]
  exact degreeOfRegularityENat_mono_diff hD

/-- Upper bound `degreeOfRegularityENat D ≤ ((r - 1 : ℕ) : ℕ∞)` whenever
`diffArithProgRamseySet D k r = ∅`. -/
theorem degreeOfRegularityENat_le_pred_of_diffArithProgRamseySet_eq_empty {D : Set ℕ}
    {k r : ℕ} (hemp : diffArithProgRamseySet D k r = ∅) :
    degreeOfRegularityENat D ≤ ((r - 1 : ℕ) : ℕ∞) := by
  have hr : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    have hne := nonempty_diffArithProgRamseySet_zero_colors D k
    rw [hemp] at hne
    simp at hne
  have hnot : ¬ IsDiffArithProgRegular D r :=
    not_isDiffArithProgRegular_iff_exists_diffArithProgRamseySet_eq_empty.mpr ⟨k, hemp⟩
  rw [degreeOfRegularityENat_le_coe_iff, Nat.sub_add_cancel hr]; exact hnot

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then
`degreeOfRegularityENat D ≤ ((p - 1 : ℕ) : ℕ∞)`. -/
theorem degreeOfRegularityENat_le_pred_of_not_dvd {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) :
    degreeOfRegularityENat D ≤ ((p - 1 : ℕ) : ℕ∞) :=
  degreeOfRegularityENat_le_pred_of_diffArithProgRamseySet_eq_empty
    (diffArithProgRamseySet_two_eq_empty_of_not_dvd hp hD)

end DegreeOfRegularity

/-! ### 7. Van der Waerden, Multiples Bridges, and Benchmark Witnesses -/

section BridgesAndBenchmarks

/-- For `1 ≤ N`, `DiffArithProgArrow (Set.Ici 1) N k r` is equivalent to
`Nat.IsArithProgRamsey N (fun _ : Fin r ↦ k)`. -/
theorem diffArithProgArrow_Ici_one_iff_isArithProgRamsey {N k r : ℕ} (hN : 1 ≤ N) :
    DiffArithProgArrow (Set.Ici 1) N k r ↔ Nat.IsArithProgRamsey N (fun _ : Fin r ↦ k) := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · refine ⟨fun _ c ↦ isEmptyElim (c ⟨0, hN⟩),
      fun _ ↦ diffArithProgArrow_zero_colors_of_one_le hN k⟩
  · rw [diffArithProgArrow_iff, Nat.isArithProgRamsey_iff]
    refine ⟨fun h c ↦ ?_, fun h c ↦ hasMonoDiffArithProg_Ici_one_iff_nat.mpr (h _)⟩
    let c₀ : Set.Icc (1 : ℕ) N → Fin r := fun x ↦ c ((Nat.finEquivIccOne N).symm ⟨x.1, x.2⟩)
    have h' := hasMonoDiffArithProg_Ici_one_iff_nat.mp (h c₀)
    have hcomp : c₀ ∘ Nat.finEquivIccOne N = c := by
      funext x; dsimp [c₀]; exact congrArg c ((Nat.finEquivIccOne N).left_inv x)
    rwa [hcomp] at h'

/-- Nonemptiness of `diffArithProgRamseySet (Set.Ici 1) k r` for all `k, r : ℕ`. -/
theorem nonempty_diffArithProgRamseySet_Ici_one (k r : ℕ) :
    (diffArithProgRamseySet (Set.Ici 1) k r).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact nonempty_diffArithProgRamseySet_zero_length ⟨1, by simp, Nat.zero_lt_one⟩ r
  · have hW : 1 ≤ Nat.vanDerWaerden r k := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · exact le_trans hk (Nat.le_vanDerWaerden hr k)
    exact ⟨Nat.vanDerWaerden r k, hW,
      (diffArithProgArrow_Ici_one_iff_isArithProgRamsey hW).mpr
        (Nat.isArithProgRamsey_vanDerWaerden r k)⟩

/-- `Set.Ici 1` is `r`-regular for every `r : ℕ`. -/
theorem isDiffArithProgRegular_Ici_one (r : ℕ) : IsDiffArithProgRegular (Set.Ici 1) r :=
  isDiffArithProgRegular_iff_forall_nonempty_diffArithProgRamseySet.mpr
    fun k ↦ nonempty_diffArithProgRamseySet_Ici_one k r

/-- `Set.Ici 1` is fully regular for arithmetic progressions. -/
theorem isDiffArithProgFullyRegular_Ici_one : IsDiffArithProgFullyRegular (Set.Ici 1) :=
  isDiffArithProgRegular_Ici_one

/-- `degreeOfRegularityENat (Set.Ici 1) = ⊤`. -/
@[simp] theorem degreeOfRegularityENat_Ici_one : degreeOfRegularityENat (Set.Ici 1) = ⊤ :=
  degreeOfRegularityENat_eq_top_iff.mpr isDiffArithProgFullyRegular_Ici_one

/-- Exact van der Waerden identification: `diffArithProgRamseyNumber (Set.Ici 1) k r =
Nat.vanDerWaerden r k` whenever `1 ≤ k` (including `r = 0`). -/
theorem diffArithProgRamseyNumber_Ici_one {k r : ℕ} (hk : 1 ≤ k) :
    diffArithProgRamseyNumber (Set.Ici 1) k r = Nat.vanDerWaerden r k := by
  have hset : diffArithProgRamseySet (Set.Ici 1) k r =
      {N : ℕ | Nat.IsArithProgRamsey N (fun _ : Fin r ↦ k)} := by
    ext N
    refine ⟨fun ⟨hN, harrow⟩ ↦ (diffArithProgArrow_Ici_one_iff_isArithProgRamsey hN).mp harrow,
      fun hram ↦ ?_⟩
    have hW : 1 ≤ Nat.vanDerWaerden r k := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · exact le_trans hk (Nat.le_vanDerWaerden hr k)
    have hN : 1 ≤ N := le_trans hW (Nat.vanDerWaerden_le_iff.mpr hram)
    exact ⟨hN, (diffArithProgArrow_Ici_one_iff_isArithProgRamsey hN).mpr hram⟩
  rw [diffArithProgRamseyNumber_def, hset, Nat.vanDerWaerden_def, Nat.multicolorVanDerWaerden_def]

/-- Benchmark evaluation: `diffArithProgRamseyNumber (Set.Ici 1) 2 2 = 3`. -/
theorem diffArithProgRamseyNumber_Ici_one_two_two :
    diffArithProgRamseyNumber (Set.Ici 1) 2 2 = 3 := by
  rw [diffArithProgRamseyNumber_Ici_one (by omega), Nat.vanDerWaerden_two_two]

/-- Benchmark evaluation: `diffArithProgRamseyNumber (Set.Ici 1) 3 2 = 9`. -/
theorem diffArithProgRamseyNumber_Ici_one_three_two :
    diffArithProgRamseyNumber (Set.Ici 1) 3 2 = 9 := by
  rw [diffArithProgRamseyNumber_Ici_one (by omega), Nat.vanDerWaerden_two_three]

/-- Upper-bound arrow for `PaperLib.Combinatorics.multiplesDiffSet m`: when `1 ≤ m`,
`DiffArithProgArrow (multiplesDiffSet m) (1 + m * (Nat.vanDerWaerden r k - 1)) k r`. -/
theorem diffArithProgArrow_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) (k r : ℕ) :
    DiffArithProgArrow (multiplesDiffSet m) (1 + m * (Nat.vanDerWaerden r k - 1)) k r := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · exact diffArithProgArrow_zero_colors_of_one_le (Nat.le_add_right 1 _) k
  · intro c; let W := Nat.vanDerWaerden r k
    have hmem : ∀ j : Fin W, 1 + j.1 * m ∈ Set.Icc 1 (1 + m * (W - 1)) := by
      intro j; refine ⟨Nat.le_add_right 1 _, ?_⟩
      have hmul : j.1 * m ≤ m * (W - 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right m (Nat.le_sub_one_of_lt j.2)
      omega
    let c' : Fin W → Fin r := fun j ↦ c ⟨1 + j.1 * m, hmem j⟩
    obtain ⟨i, a, d, hd, hmono⟩ := Nat.isArithProgRamsey_vanDerWaerden r k c'
    have hprog : IsDiffArithProg (multiplesDiffSet m) (Set.Icc 1 (1 + m * (W - 1))) k
        (1 + a * m) (m * d) := by
      refine ⟨mul_mem_multiplesDiffSet (m := m) hd, Nat.mul_pos hm hd, fun u hu ↦ ?_⟩
      obtain ⟨hWlt, _⟩ := hmono u hu
      have heq : 1 + a * m + u * (m * d) = 1 + (a + u * d) * m := by
        rw [Nat.add_mul, Nat.mul_comm m d, Nat.mul_assoc]; omega
      have hmul : (a + u * d) * m ≤ m * (W - 1) := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right m (Nat.le_sub_one_of_lt hWlt)
      rw [heq]; exact ⟨Nat.le_add_right 1 _, by omega⟩
    refine ⟨i, 1 + a * m, m * d, hprog, fun u hu ↦ ?_⟩
    obtain ⟨hWlt, hc'⟩ := hmono u hu
    have heq : 1 + a * m + u * (m * d) = 1 + (a + u * d) * m := by
      rw [Nat.add_mul, Nat.mul_comm m d, Nat.mul_assoc]; omega
    have hsub : (⟨1 + a * m + u * (m * d), hprog.mem u hu⟩ : Set.Icc 1 (1 + m * (W - 1))) =
        ⟨1 + (a + u * d) * m, hmem ⟨a + u * d, hWlt⟩⟩ := by ext; exact heq
    rw [hsub]; exact hc'

/-- Sharpness lower bound for `PaperLib.Combinatorics.multiplesDiffSet m`: when `1 ≤ m`,
`2 ≤ k`, and `1 ≤ r`,
`DiffArithProgArrow (multiplesDiffSet m) (m * (Nat.vanDerWaerden r k - 1)) k r` fails. -/
theorem not_diffArithProgArrow_multiplesDiffSet_pred {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {r : ℕ} (hr : 1 ≤ r) :
    ¬ DiffArithProgArrow (multiplesDiffSet m) (m * (Nat.vanDerWaerden r k - 1)) k r := by
  let W := Nat.vanDerWaerden r k
  have hkW : 2 ≤ W := le_trans hk (Nat.le_vanDerWaerden hr k)
  have hnot : ¬ Nat.IsArithProgRamsey (W - 1) (fun _ : Fin r ↦ k) :=
    Nat.lt_vanDerWaerden_iff.mp (by omega)
  rw [Nat.not_isArithProgRamsey_iff] at hnot; obtain ⟨f, hf⟩ := hnot
  let c : ℕ → Fin r := fun x ↦ if h : (x - 1) / m < W - 1 then f ⟨(x - 1) / m, h⟩ else ⟨0, hr⟩
  refine not_diffArithProgArrow_of_coloring c ?_; rw [hasMonoDiffArithProg_nat_iff]
  rintro ⟨i, a, d, hprog, hc⟩
  obtain ⟨q, hq, rfl⟩ := mem_multiplesDiffSet_iff.mp hprog.diff_mem
  have h0mem := hprog.mem 0 (by omega); simp only [Nat.zero_mul, Nat.add_zero, Set.mem_Icc] at h0mem
  refine hf ⟨i, (a - 1) / m, q, hq, fun u hu ↦ ?_⟩
  have humem := hprog.mem u hu; simp only [Set.mem_Icc] at humem
  have hsub_lt : a + u * (m * q) - 1 < m * (W - 1) := by
    have h2 : a + u * (m * q) ≤ m * (W - 1) := humem.2
    omega
  have heuc : a + u * (m * q) - 1 = (a - 1) + m * (u * q) := by
    rw [Nat.mul_left_comm u m q]; omega
  have hdiv : (a + u * (m * q) - 1) / m = (a - 1) / m + u * q := by
    rw [heuc, Nat.add_mul_div_left _ _ hm]
  have hltW : (a - 1) / m + u * q < W - 1 := by
    rw [← hdiv, Nat.div_lt_iff_lt_mul hm]; simpa [Nat.mul_comm (W - 1) m] using hsub_lt
  refine ⟨hltW, ?_⟩
  have hltW' : (a + u * (m * q) - 1) / m < W - 1 := by rwa [hdiv]
  have hcu := hc u hu; dsimp only [c] at hcu; rw [dite_eq_left hltW'] at hcu
  have hfin : (⟨(a - 1) / m + u * q, hltW⟩ : Fin (W - 1)) =
      ⟨(a + u * (m * q) - 1) / m, hltW'⟩ := by ext; exact hdiv.symm
  rwa [hfin]

/-- Whenever `1 ≤ m`, `diffArithProgRamseySet (multiplesDiffSet m) k r` is nonempty for all
`k, r : ℕ`. -/
theorem nonempty_diffArithProgRamseySet_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) (k r : ℕ) :
    (diffArithProgRamseySet (multiplesDiffSet m) k r).Nonempty :=
  ⟨1 + m * (Nat.vanDerWaerden r k - 1), Nat.le_add_right 1 _,
    diffArithProgArrow_multiplesDiffSet hm k r⟩

/-- Exact formula for multiples difference sets:
`diffArithProgRamseyNumber (multiplesDiffSet m) k r = 1 + m * (Nat.vanDerWaerden r k - 1)`
for all `1 ≤ m`, `1 ≤ k`, and `r : ℕ`. -/
theorem diffArithProgRamseyNumber_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k)
    (r : ℕ) :
    diffArithProgRamseyNumber (multiplesDiffSet m) k r = 1 + m * (Nat.vanDerWaerden r k - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rcases Nat.lt_or_eq_of_le hk with hk2 | rfl
    · have hub := diffArithProgRamseyNumber_le (Nat.le_add_right 1 _)
        (diffArithProgArrow_multiplesDiffSet hm k r)
      have hlb := succ_le_diffArithProgRamseyNumber
        (nonempty_diffArithProgRamseySet_multiplesDiffSet hm k r)
        (not_diffArithProgArrow_multiplesDiffSet_pred hm hk2 hr)
      omega
    · have hD : (multiplesDiffSet m ∩ Set.Ioi 0).Nonempty :=
        ⟨m, by simpa using mul_mem_multiplesDiffSet (m := m) le_rfl, hm⟩
      rw [diffArithProgRamseyNumber_one_length hD r]; simp

/-- Whenever `1 ≤ m`, `multiplesDiffSet m` is `r`-regular for every `r : ℕ`. -/
theorem isDiffArithProgRegular_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    IsDiffArithProgRegular (multiplesDiffSet m) r :=
  isDiffArithProgRegular_iff_forall_nonempty_diffArithProgRamseySet.mpr
    fun k ↦ nonempty_diffArithProgRamseySet_multiplesDiffSet hm k r

/-- Whenever `1 ≤ m`, `multiplesDiffSet m` is fully regular for arithmetic progressions. -/
theorem isDiffArithProgFullyRegular_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) :
    IsDiffArithProgFullyRegular (multiplesDiffSet m) :=
  isDiffArithProgRegular_multiplesDiffSet hm

/-- Whenever `1 ≤ m`, `degreeOfRegularityENat (multiplesDiffSet m) = ⊤`. -/
theorem degreeOfRegularityENat_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) :
    degreeOfRegularityENat (multiplesDiffSet m) = ⊤ :=
  degreeOfRegularityENat_eq_top_iff.mpr (isDiffArithProgFullyRegular_multiplesDiffSet hm)

/-- Any difference set `D` with `Disjoint D (Set.Ioi 0)` fails to be `r`-regular for `1 ≤ r`. -/
theorem not_isDiffArithProgRegular_of_disjoint_Ioi {D : Set ℕ} (hD : Disjoint D (Set.Ioi 0))
    {r : ℕ} (hr : 1 ≤ r) : ¬ IsDiffArithProgRegular D r :=
  not_isDiffArithProgRegular_iff_exists_diffArithProgRamseySet_eq_empty.mpr
    ⟨2, diffArithProgRamseySet_eq_empty_of_disjoint_Ioi hD 2 hr⟩

/-- Any difference set `D` with `Disjoint D (Set.Ioi 0)` has `degreeOfRegularityENat D = 0`. -/
theorem degreeOfRegularityENat_eq_zero_of_disjoint_Ioi {D : Set ℕ}
    (hD : Disjoint D (Set.Ioi 0)) : degreeOfRegularityENat D = 0 :=
  degreeOfRegularityENat_eq_coe_iff.mpr
    ⟨isDiffArithProgRegular_zero D, not_isDiffArithProgRegular_of_disjoint_Ioi hD le_rfl⟩

/-- Any difference set `D` with `Disjoint D (Set.Ioi 0)` has `degreeOfRegularity D = 0`. -/
theorem degreeOfRegularity_eq_zero_of_disjoint_Ioi {D : Set ℕ}
    (hD : Disjoint D (Set.Ioi 0)) : degreeOfRegularity D = 0 :=
  degreeOfRegularity_eq_of_regular_of_not_regular
    (isDiffArithProgRegular_zero D) (not_isDiffArithProgRegular_of_disjoint_Ioi hD le_rfl)

/-- Sharpness witness for `multiplesDiffSet`: at `m = 0`,
`degreeOfRegularityENat (multiplesDiffSet 0) = 0`. -/
@[simp] theorem degreeOfRegularityENat_multiplesDiffSet_zero :
    degreeOfRegularityENat (multiplesDiffSet 0) = 0 := by
  refine degreeOfRegularityENat_eq_zero_of_disjoint_Ioi (Set.disjoint_left.mpr ?_)
  intro d hd hd0
  obtain ⟨q, _, rfl⟩ := mem_multiplesDiffSet_iff.mp hd
  simp at hd0

/-- Negative witness: `degreeOfRegularityENat ∅ = 0`. -/
@[simp] theorem degreeOfRegularityENat_empty : degreeOfRegularityENat (∅ : Set ℕ) = 0 :=
  degreeOfRegularityENat_eq_zero_of_disjoint_Ioi (Set.empty_disjoint _)

/-- Negative witness: `degreeOfRegularity ∅ = 0`. -/
@[simp] theorem degreeOfRegularity_empty : degreeOfRegularity (∅ : Set ℕ) = 0 :=
  degreeOfRegularity_eq_zero_of_disjoint_Ioi (Set.empty_disjoint _)

/-- `{1}` is `1`-regular for arithmetic progressions. -/
theorem isDiffArithProgRegular_singleton_one_one : IsDiffArithProgRegular {1} 1 :=
  isDiffArithProgRegular_one_iff.mpr ⟨1, by simp⟩

/-- `{1}` is not `2`-regular for arithmetic progressions. -/
theorem not_isDiffArithProgRegular_singleton_one_two : ¬ IsDiffArithProgRegular {1} 2 := by
  intro hreg
  refine not_isAccessible_two_of_mod_eq_one (D := {1}) le_rfl ?_ hreg.isAccessible
  intro d hd; rw [Set.mem_singleton_iff] at hd; subst hd; decide

/-- Negative witness: `degreeOfRegularityENat {1} = 1`. -/
@[simp] theorem degreeOfRegularityENat_singleton_one : degreeOfRegularityENat {1} = 1 :=
  degreeOfRegularityENat_eq_coe_iff.mpr
    ⟨isDiffArithProgRegular_singleton_one_one, not_isDiffArithProgRegular_singleton_one_two⟩

/-- Negative witness: `degreeOfRegularity {1} = 1`. -/
@[simp] theorem degreeOfRegularity_singleton_one : degreeOfRegularity {1} = 1 :=
  degreeOfRegularity_eq_of_regular_of_not_regular
    isDiffArithProgRegular_singleton_one_one not_isDiffArithProgRegular_singleton_one_two

end BridgesAndBenchmarks

end PaperLib.Combinatorics
