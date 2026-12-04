module

public import Mathlib.Order.Lattice.Nat

/-!
# Diffsequences, Accessibility, and Diffsequence Ramsey Numbers

This module develops the foundational definitions, functoriality and shift laws, degenerate
evaluations, one-color characterization, and basic lower bounds for `D`-diffsequences on `ℕ`:

1. **`D`-diffsequences (`PaperLib.Combinatorics.IsDiffsequence`)**: strictly increasing finite
   sequences
   `a : Fin k → ℕ` taking values in `S : Set ℕ` with consecutive differences in `D : Set ℕ`,
   together with length truncation, positive-gap reduction `D ∩ Set.Ioi 0`, translation invariance
   (`add_left`, `add_right`, `sub_left`), and unit-shift equivalences between `Set.Ici 1` /
   `Set.Icc 1 N` and `Set.univ` / `Set.Iio N`.
2. **Monochromatic diffsequences (`PaperLib.Combinatorics.IsMonoDiffsequence`,
   `PaperLib.Combinatorics.HasMonoDiffsequence`)**: monochromaticity predicates for arbitrary
   colorings
   `c : S → κ`, boundary evaluations at lengths `0` and `1`, `ℕ`-coloring bridge
   `hasMonoDiffsequence_nat_iff`, functoriality in `D`, `S`, `k`, and `κ`, equivalence invariance,
   and positive-gap reduction.
3. **`r`-accessibility (`PaperLib.Combinatorics.IsAccessible`)**: infinitary accessibility on
   `Set.Ici 1`
   colored by `Fin r`, global `ℕ`-coloring and `0`-indexed `Set.univ` characterizations, finite
   palette invariance (`Fintype.card κ = r`), monotonicity in `D` and `r`, and coloring refutations.
4. **Finitary arrow relation and diffsequence Ramsey numbers (`PaperLib.Combinatorics.DiffseqArrow`,
   `PaperLib.Combinatorics.diffseqRamseySet`, `PaperLib.Combinatorics.diffseqRamseyNumber`,
   `PaperLib.Combinatorics.diffseqRamseyNumber₂`)**: finitary arrow predicate on `Set.Icc 1 N → Fin
   r`,
   `0`-indexed `Fin N` and `Set.Iio N` equivalence, finite palette and `ℕ`-coloring bridges,
   monotonicity in `D`, `N`, `k`, and `r`, and guarded threshold/monotonicity APIs for `sInf` over
   `{N | 1 ≤ N ∧ DiffseqArrow D N k r}`.
5. **Degenerate regimes, one-color formula, lower bounds, and benchmark witnesses**: exact
   evaluations for `r = 0`, `k = 0`, `k = 1`, `Disjoint D (Set.Ioi 0)` refutation, the
   `1`-accessibility characterization `IsAccessible D 1 ↔ (D ∩ Set.Ioi 0).Nonempty`, the exact
   one-color formula `diffseqRamseyNumber D k 1 = 1 + (k - 1) * sInf (D ∩ Set.Ioi 0)`, universal
   lower bounds `k ≤ Δ(D, k; r)` and `1 + (k - 1) * sInf (D ∩ Set.Ioi 0) ≤ Δ(D, k; r)`, and
   concrete witnesses `¬ IsAccessible (∅ : Set ℕ) 1` and `diffseqRamseyNumber {2} 3 1 = 5`.

## Main declarations

- `PaperLib.Combinatorics.IsDiffsequence`, `PaperLib.Combinatorics.isDiffsequence_def`,
  `PaperLib.Combinatorics.isDiffsequence_iff`, `PaperLib.Combinatorics.isDiffsequence_zero`,
  `PaperLib.Combinatorics.isDiffsequence_one_iff`, `PaperLib.Combinatorics.IsDiffsequence.mem`,
  `PaperLib.Combinatorics.IsDiffsequence.strictMono`,
  `PaperLib.Combinatorics.IsDiffsequence.sub_mem`,
  `PaperLib.Combinatorics.IsDiffsequence.sub_pos`,
  `PaperLib.Combinatorics.IsDiffsequence.mono_diff`,
  `PaperLib.Combinatorics.IsDiffsequence.mono_set`, `PaperLib.Combinatorics.IsDiffsequence.take`,
  `PaperLib.Combinatorics.isDiffsequence_inter_Ioi_iff`,
  `PaperLib.Combinatorics.isDiffsequence_add_left_iff`,
  `PaperLib.Combinatorics.IsDiffsequence.add_left`,
  `PaperLib.Combinatorics.isDiffsequence_add_right_iff`,
  `PaperLib.Combinatorics.IsDiffsequence.add_right`,
  `PaperLib.Combinatorics.isDiffsequence_sub_left_iff`,
  `PaperLib.Combinatorics.IsDiffsequence.sub_left`,
  `PaperLib.Combinatorics.isDiffsequence_add_one_Ici_iff`,
  `PaperLib.Combinatorics.isDiffsequence_add_one_Icc_iff`,
  `PaperLib.Combinatorics.isDiffsequence_sub_one_univ_iff`,
  `PaperLib.Combinatorics.isDiffsequence_sub_one_Iio_iff`.
- `PaperLib.Combinatorics.IsMonoDiffsequence`, `PaperLib.Combinatorics.isMonoDiffsequence_def`,
  `PaperLib.Combinatorics.isMonoDiffsequence_iff`,
  `PaperLib.Combinatorics.IsMonoDiffsequence.isDiffsequence`,
  `PaperLib.Combinatorics.IsMonoDiffsequence.color_eq`,
  `PaperLib.Combinatorics.IsMonoDiffsequence.mono_diff`,
  `PaperLib.Combinatorics.IsMonoDiffsequence.take`,
  `PaperLib.Combinatorics.IsMonoDiffsequence.map_color`,
  `PaperLib.Combinatorics.isMonoDiffsequence_inter_Ioi_iff`.
- `PaperLib.Combinatorics.HasMonoDiffsequence`, `PaperLib.Combinatorics.hasMonoDiffsequence_def`,
  `PaperLib.Combinatorics.hasMonoDiffsequence_iff`,
  `PaperLib.Combinatorics.hasMonoDiffsequence_zero_iff`,
  `PaperLib.Combinatorics.hasMonoDiffsequence_one_iff`,
  `PaperLib.Combinatorics.hasMonoDiffsequence_nat_iff`,
  `PaperLib.Combinatorics.not_hasMonoDiffsequence_nat_iff`,
  `PaperLib.Combinatorics.HasMonoDiffsequence.mono_diff`,
  `PaperLib.Combinatorics.HasMonoDiffsequence.mono_set`,
  `PaperLib.Combinatorics.HasMonoDiffsequence.mono_length`,
  `PaperLib.Combinatorics.HasMonoDiffsequence.map_color`,
  `PaperLib.Combinatorics.hasMonoDiffsequence_comp_equiv`,
  `PaperLib.Combinatorics.hasMonoDiffsequence_inter_Ioi_iff`.
- `PaperLib.Combinatorics.IsAccessible`, `PaperLib.Combinatorics.isAccessible_def`,
  `PaperLib.Combinatorics.isAccessible_iff`,
  `PaperLib.Combinatorics.isAccessible_inter_Ioi_iff`,
  `PaperLib.Combinatorics.IsAccessible.hasMonoDiffsequence_nat`,
  `PaperLib.Combinatorics.isAccessible_iff_forall_nat`,
  `PaperLib.Combinatorics.isAccessible_iff_forall_zeroIndexed`,
  `PaperLib.Combinatorics.isAccessible_iff_of_card_eq`,
  `PaperLib.Combinatorics.IsAccessible.mono_diff`,
  `PaperLib.Combinatorics.IsAccessible.mono_colors`,
  `PaperLib.Combinatorics.not_isAccessible_of_coloring`.
- `PaperLib.Combinatorics.DiffseqArrow`, `PaperLib.Combinatorics.diffseqArrow_def`,
  `PaperLib.Combinatorics.diffseqArrow_iff`,
  `PaperLib.Combinatorics.diffseqArrow_inter_Ioi_iff`,
  `PaperLib.Combinatorics.diffseqArrow_iff_fin`,
  `PaperLib.Combinatorics.diffseqArrow_iff_of_card_eq`,
  `PaperLib.Combinatorics.DiffseqArrow.hasMonoDiffsequence_nat`,
  `PaperLib.Combinatorics.diffseqArrow_iff_forall_nat`,
  `PaperLib.Combinatorics.not_diffseqArrow_of_coloring`,
  `PaperLib.Combinatorics.DiffseqArrow.mono_diff`,
  `PaperLib.Combinatorics.DiffseqArrow.mono_domain`,
  `PaperLib.Combinatorics.DiffseqArrow.mono_length`,
  `PaperLib.Combinatorics.DiffseqArrow.mono_colors`.
- `PaperLib.Combinatorics.diffseqRamseySet`, `PaperLib.Combinatorics.diffseqRamseySet_def`,
  `PaperLib.Combinatorics.mem_diffseqRamseySet_iff`, `PaperLib.Combinatorics.diffseqRamseyNumber`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_def`, `PaperLib.Combinatorics.diffseqRamseyNumber₂`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_def`,
  `PaperLib.Combinatorics.one_le_diffseqRamseyNumber`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_mem`,
  `PaperLib.Combinatorics.diffseqArrow_diffseqRamseyNumber`,
  `PaperLib.Combinatorics.diffseqArrow_of_diffseqRamseyNumber_le`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_le`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_le_iff`,
  `PaperLib.Combinatorics.lt_diffseqRamseyNumber`,
  `PaperLib.Combinatorics.lt_diffseqRamseyNumber_iff`,
  `PaperLib.Combinatorics.succ_le_diffseqRamseyNumber`,
  `PaperLib.Combinatorics.diffseqRamseySet_inter_Ioi`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_inter_Ioi`,
  `PaperLib.Combinatorics.diffseqRamseySet_mono_diff`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_mono_diff`,
  `PaperLib.Combinatorics.diffseqRamseySet_mono_length`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_mono_length`,
  `PaperLib.Combinatorics.diffseqRamseySet_mono_colors`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_mono_colors`,
  `PaperLib.Combinatorics.diffseqArrow_diffseqRamseyNumber₂`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_le`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_le_iff`,
  `PaperLib.Combinatorics.lt_diffseqRamseyNumber₂`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_mono_diff`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_mono_length`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_zero_length`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_one_length`.
- `PaperLib.Combinatorics.isAccessible_zero`, `PaperLib.Combinatorics.not_diffseqArrow_zero_zero`,
  `PaperLib.Combinatorics.diffseqArrow_zero_colors_of_one_le`,
  `PaperLib.Combinatorics.diffseqArrow_zero_colors_iff`,
  `PaperLib.Combinatorics.diffseqRamseySet_zero_colors`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_zero_colors`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_zero_colors`,
  `PaperLib.Combinatorics.diffseqArrow_zero_length_of_one_le`,
  `PaperLib.Combinatorics.diffseqArrow_zero_length_iff`,
  `PaperLib.Combinatorics.diffseqRamseySet_zero_length`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_zero_length`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_zero_length`,
  `PaperLib.Combinatorics.not_diffseqArrow_zero_one`,
  `PaperLib.Combinatorics.diffseqArrow_one_length_of_one_le`,
  `PaperLib.Combinatorics.diffseqArrow_one_length_iff`,
  `PaperLib.Combinatorics.diffseqRamseySet_one_length`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_one_length`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_one_length`,
  `PaperLib.Combinatorics.not_diffseqArrow_of_disjoint_Ioi`,
  `PaperLib.Combinatorics.diffseqRamseySet_eq_empty_of_disjoint_Ioi`,
  `PaperLib.Combinatorics.isAccessible_one_iff`,
  `PaperLib.Combinatorics.diffseqArrow_one_color_of_le`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_one_color`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_one_color`,
  `PaperLib.Combinatorics.le_diffseqRamseyNumber`,
  `PaperLib.Combinatorics.nonempty_inter_Ioi_of_nonempty_diffseqRamseySet`,
  `PaperLib.Combinatorics.one_add_mul_sInf_le_diffseqRamseyNumber`,
  `PaperLib.Combinatorics.not_isAccessible_empty_one`,
  `PaperLib.Combinatorics.diffseqArrow_singleton_two_five_three_one`,
  `PaperLib.Combinatorics.not_diffseqArrow_singleton_two_four_three_one`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_singleton_two_three_one`.
## References

* B. M. Landman and A. Robertson, *Ramsey Theory on the Integers*, Student Mathematical Library,
  Vol. 24, American Mathematical Society, 2003, doi:10.1090/stml/024.
* T. C. Brown, R. L. Graham, and B. M. Landman, *On the set of common differences in van der
  Waerden's theorem on arithmetic progressions*, Canad. Math. Bull. 42 (1999), no. 1, 25–36,
  doi:10.4153/cmb-1999-003-9.
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Diffsequences -/

section IsDiffsequence

/-- A finite sequence `a : Fin k → ℕ` is a `D`-diffsequence in `S` if every term lies in `S`,
`a` is strictly increasing, and every consecutive gap `a (j + 1) - a j` belongs to `D`. -/
def IsDiffsequence (D S : Set ℕ) {k : ℕ} (a : Fin k → ℕ) : Prop :=
  (∀ j : Fin k, a j ∈ S) ∧ StrictMono a ∧
    ∀ (j : ℕ) (hj : j + 1 < k), a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ ∈ D

/-- Definitional equality for `PaperLib.Combinatorics.IsDiffsequence`. -/
theorem isDiffsequence_def (D S : Set ℕ) {k : ℕ} (a : Fin k → ℕ) :
    IsDiffsequence D S a =
      ((∀ j : Fin k, a j ∈ S) ∧ StrictMono a ∧
        ∀ (j : ℕ) (hj : j + 1 < k), a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ ∈ D) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsDiffsequence`. -/
@[grind =] theorem isDiffsequence_iff {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ} :
    IsDiffsequence D S a ↔
      (∀ j : Fin k, a j ∈ S) ∧ StrictMono a ∧
        ∀ (j : ℕ) (hj : j + 1 < k), a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ ∈ D := by exact
        Iff.rfl

/-- Every empty tuple `a : Fin 0 → ℕ` is vacuously a `D`-diffsequence in `S`. -/
theorem isDiffsequence_zero (D S : Set ℕ) (a : Fin 0 → ℕ) : IsDiffsequence D S a :=
  ⟨fun j ↦ j.elim0, Subsingleton.strictMono a, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- A length-`1` tuple `a : Fin 1 → ℕ` is a `D`-diffsequence in `S` iff `a 0 ∈ S`. -/
theorem isDiffsequence_one_iff {D S : Set ℕ} {a : Fin 1 → ℕ} :
    IsDiffsequence D S a ↔ a 0 ∈ S := by
  refine ⟨fun h ↦ h.1 0, fun ha0 ↦ ⟨fun j ↦ ?_, Subsingleton.strictMono a, fun _ hj ↦ by omega⟩⟩
  rw [Subsingleton.elim j 0]
  exact ha0

/-- Membership of every term of a `D`-diffsequence in the ambient set `S`. -/
theorem IsDiffsequence.mem {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (h : IsDiffsequence D S a) (j : Fin k) : a j ∈ S := h.1 j

/-- Strict monotonicity of a `D`-diffsequence. -/
theorem IsDiffsequence.strictMono {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (h : IsDiffsequence D S a) : StrictMono a := h.2.1

/-- Membership of consecutive gaps of a `D`-diffsequence in the difference set `D`. -/
theorem IsDiffsequence.sub_mem {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (h : IsDiffsequence D S a) {j : ℕ} (hj : j + 1 < k) :
    a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ ∈ D := h.2.2 j hj

/-- Positivity of every consecutive gap in a `D`-diffsequence. -/
theorem IsDiffsequence.sub_pos {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (h : IsDiffsequence D S a) {j : ℕ} (hj : j + 1 < k) :
    0 < a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  have hlt : a ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ :=
    h.strictMono (by simp [Fin.lt_def])
  omega

/-- Enlarging the difference set `D` preserves `PaperLib.Combinatorics.IsDiffsequence`. -/
theorem IsDiffsequence.mono_diff {D₁ D₂ S : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (hD : D₁ ⊆ D₂) (h : IsDiffsequence D₁ S a) : IsDiffsequence D₂ S a :=
  ⟨h.1, h.2.1, fun j hj ↦ hD (h.2.2 j hj)⟩

/-- Enlarging the ambient set `S` preserves `PaperLib.Combinatorics.IsDiffsequence`. -/
theorem IsDiffsequence.mono_set {D S₁ S₂ : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (hS : S₁ ⊆ S₂) (h : IsDiffsequence D S₁ a) : IsDiffsequence D S₂ a :=
  ⟨fun j ↦ hS (h.1 j), h.2.1, h.2.2⟩

/-- Truncating a `D`-diffsequence to a shorter prefix `k₁ ≤ k₂` yields a `D`-diffsequence. -/
theorem IsDiffsequence.take {D S : Set ℕ} {k₁ k₂ : ℕ} {a : Fin k₂ → ℕ} (hk : k₁ ≤ k₂)
    (h : IsDiffsequence D S a) : IsDiffsequence D S (a ∘ Fin.castLE hk) :=
  ⟨fun j ↦ h.mem (Fin.castLE hk j), h.strictMono.comp fun _ _ hij ↦ hij,
   fun _ hj ↦ h.sub_mem (lt_of_lt_of_le hj hk)⟩

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.IsDiffsequence`. -/
theorem isDiffsequence_inter_Ioi_iff {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ} :
    IsDiffsequence (D ∩ Set.Ioi 0) S a ↔ IsDiffsequence D S a :=
  ⟨fun h ↦ h.mono_diff Set.inter_subset_left,
   fun h ↦ ⟨h.1, h.2.1, fun _ hj ↦ ⟨h.sub_mem hj, h.sub_pos hj⟩⟩⟩

/-- Left-translation characterization of `PaperLib.Combinatorics.IsDiffsequence`. -/
theorem isDiffsequence_add_left_iff {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ} (t : ℕ) :
    IsDiffsequence D S (fun j ↦ t + a j) ↔ IsDiffsequence D ((t + ·) ⁻¹' S) a := by
  refine ⟨fun h ↦ ⟨fun j ↦ h.mem j, fun _ _ hij ↦ ?_, fun j hj ↦ ?_⟩,
    fun h ↦ ⟨fun j ↦ h.mem j, fun _ _ hij ↦ Nat.add_lt_add_left (h.strictMono hij) t,
      fun j hj ↦ ?_⟩⟩
  · have hlt := h.strictMono hij
    omega
  · simpa [Nat.add_sub_add_left] using h.sub_mem hj
  · simpa [Nat.add_sub_add_left] using h.sub_mem hj

/-- Translating a `D`-diffsequence on the left by `t` into a target set `T`. -/
theorem IsDiffsequence.add_left {D S T : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (h : IsDiffsequence D S a) (t : ℕ) (hST : ∀ x ∈ S, t + x ∈ T) :
    IsDiffsequence D T (fun j ↦ t + a j) :=
  (isDiffsequence_add_left_iff t).mpr (h.mono_set hST)

/-- Right-translation characterization of `PaperLib.Combinatorics.IsDiffsequence`. -/
theorem isDiffsequence_add_right_iff {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ} (t : ℕ) :
    IsDiffsequence D S (fun j ↦ a j + t) ↔ IsDiffsequence D ((· + t) ⁻¹' S) a := by
  simpa [Nat.add_comm] using isDiffsequence_add_left_iff (D := D) (S := S) (a := a) t

/-- Translating a `D`-diffsequence on the right by `t` into a target set `T`. -/
theorem IsDiffsequence.add_right {D S T : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (h : IsDiffsequence D S a) (t : ℕ) (hST : ∀ x ∈ S, x + t ∈ T) :
    IsDiffsequence D T (fun j ↦ a j + t) :=
  (isDiffsequence_add_right_iff t).mpr (h.mono_set hST)

/-- Leftward subtraction characterization of `PaperLib.Combinatorics.IsDiffsequence` for sequences
bounded
below by `t`. -/
theorem isDiffsequence_sub_left_iff {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ} (t : ℕ)
    (ht : ∀ j : Fin k, t ≤ a j) :
    IsDiffsequence D S (fun j ↦ a j - t) ↔ IsDiffsequence D ((· - t) ⁻¹' S) a := by
  refine ⟨fun h ↦ ⟨fun j ↦ h.mem j, fun i j hij ↦ ?_, fun j hj ↦ ?_⟩,
    fun h ↦ ⟨fun j ↦ h.mem j, fun i j hij ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have hlt : a i - t < a j - t := h.strictMono hij
    have hti := ht i
    have htj := ht j
    omega
  · have hmem := h.sub_mem hj
    have h0 := ht ⟨j, Nat.lt_of_succ_lt hj⟩
    have h1 := ht ⟨j + 1, hj⟩
    have hle : a ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ a ⟨j + 1, hj⟩ := by
      have := h.strictMono (show (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin k) < ⟨j + 1, hj⟩ by
        simp [Fin.lt_def])
      omega
    have heq : a ⟨j + 1, hj⟩ - t - (a ⟨j, Nat.lt_of_succ_lt hj⟩ - t) =
        a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ := by omega
    rwa [heq] at hmem
  · have hlt := h.strictMono hij
    have hti := ht i
    dsimp only
    omega
  · have hmem := h.sub_mem hj
    have h0 := ht ⟨j, Nat.lt_of_succ_lt hj⟩
    have heq : a ⟨j + 1, hj⟩ - t - (a ⟨j, Nat.lt_of_succ_lt hj⟩ - t) =
        a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ := by omega
    rwa [heq]

/-- Shifting a `D`-diffsequence down by `t` into `T` when all terms satisfy `t ≤ a j`. -/
theorem IsDiffsequence.sub_left {D S T : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (h : IsDiffsequence D S a) (t : ℕ) (ht : ∀ j : Fin k, t ≤ a j)
    (hST : ∀ x ∈ S, t ≤ x → x - t ∈ T) :
    IsDiffsequence D T (fun j ↦ a j - t) :=
  (isDiffsequence_sub_left_iff t ht).mpr ⟨fun j ↦ hST _ (h.mem j) (ht j), h.strictMono, h.2.2⟩

/-- Unit-shift equivalence between `D`-diffsequences in `Set.Ici 1` and `0`-indexed
`D`-diffsequences in `Set.univ`. -/
theorem isDiffsequence_add_one_Ici_iff {D : Set ℕ} {k : ℕ} {a : Fin k → ℕ} :
    IsDiffsequence D (Set.Ici 1) (fun j ↦ a j + 1) ↔ IsDiffsequence D Set.univ a := by
  have hpre : (· + 1) ⁻¹' Set.Ici (1 : ℕ) = Set.univ := by ext x; simp
  rw [isDiffsequence_add_right_iff, hpre]

/-- Unit-shift equivalence between `D`-diffsequences in `Set.Icc 1 N` and `0`-indexed
`D`-diffsequences in `Set.Iio N`. -/
theorem isDiffsequence_add_one_Icc_iff {D : Set ℕ} {N k : ℕ} {a : Fin k → ℕ} :
    IsDiffsequence D (Set.Icc 1 N) (fun j ↦ a j + 1) ↔ IsDiffsequence D (Set.Iio N) a := by
  have hpre : (· + 1) ⁻¹' Set.Icc (1 : ℕ) N = Set.Iio N := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_Iio]; omega
  rw [isDiffsequence_add_right_iff, hpre]

/-- Downward unit-shift characterization from `Set.Ici 1` to `Set.univ` for sequences bounded
below by `1`. -/
theorem isDiffsequence_sub_one_univ_iff {D : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (ha : ∀ j : Fin k, 1 ≤ a j) :
    IsDiffsequence D Set.univ (fun j ↦ a j - 1) ↔ IsDiffsequence D (Set.Ici 1) a := by
  rw [isDiffsequence_sub_left_iff 1 ha]
  refine ⟨fun h ↦ ⟨fun j ↦ ha j, h.strictMono, h.2.2⟩,
    fun h ↦ ⟨fun j ↦ Set.mem_univ _, h.strictMono, h.2.2⟩⟩

/-- Downward unit-shift characterization from `Set.Icc 1 N` to `Set.Iio N` for sequences bounded
below by `1`. -/
theorem isDiffsequence_sub_one_Iio_iff {D : Set ℕ} {N k : ℕ} {a : Fin k → ℕ}
    (ha : ∀ j : Fin k, 1 ≤ a j) :
    IsDiffsequence D (Set.Iio N) (fun j ↦ a j - 1) ↔ IsDiffsequence D (Set.Icc 1 N) a := by
  rw [isDiffsequence_sub_left_iff 1 ha]
  refine ⟨fun h ↦ ⟨fun j ↦ ⟨ha j, ?_⟩, h.strictMono, h.2.2⟩,
    fun h ↦ ⟨fun j ↦ ?_, h.strictMono, h.2.2⟩⟩
  · have hj := h.mem j
    have haj := ha j
    simp only [Set.mem_preimage, Set.mem_Iio] at hj
    omega
  · have hj := h.mem j
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Icc] at hj ⊢
    omega

end IsDiffsequence

/-! ### 2. Monochromatic Diffsequences -/

section MonoDiffsequence

/-- A sequence `a : Fin k → ℕ` is an `i`-monochromatic `D`-diffsequence in `S` under `c : S → κ`
if `IsDiffsequence D S a` holds and `c ⟨a j, _⟩ = i` for every `j : Fin k`. -/
def IsMonoDiffsequence (D S : Set ℕ) {κ : Type*} (c : S → κ) (i : κ) {k : ℕ}
    (a : Fin k → ℕ) : Prop :=
  ∃ h : IsDiffsequence D S a, ∀ j : Fin k, c ⟨a j, h.mem j⟩ = i

/-- Definitional equality for `PaperLib.Combinatorics.IsMonoDiffsequence`. -/
theorem isMonoDiffsequence_def (D S : Set ℕ) {κ : Type*} (c : S → κ) (i : κ) {k : ℕ}
    (a : Fin k → ℕ) :
    IsMonoDiffsequence D S c i a =
      (∃ h : IsDiffsequence D S a, ∀ j : Fin k, c ⟨a j, h.mem j⟩ = i) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsMonoDiffsequence`. -/
@[grind =] theorem isMonoDiffsequence_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ}
    {k : ℕ} {a : Fin k → ℕ} :
    IsMonoDiffsequence D S c i a ↔
      ∃ h : IsDiffsequence D S a, ∀ j : Fin k, c ⟨a j, h.mem j⟩ = i := by exact Iff.rfl

/-- Underlying `PaperLib.Combinatorics.IsDiffsequence` proof from
`PaperLib.Combinatorics.IsMonoDiffsequence`. -/
theorem IsMonoDiffsequence.isDiffsequence {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ} {k : ℕ}
    {a : Fin k → ℕ} (h : IsMonoDiffsequence D S c i a) : IsDiffsequence D S a := h.1

/-- Constant color value of terms in an `i`-monochromatic `D`-diffsequence. -/
theorem IsMonoDiffsequence.color_eq {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ} {k : ℕ}
    {a : Fin k → ℕ} (h : IsMonoDiffsequence D S c i a) (j : Fin k) :
    c ⟨a j, h.isDiffsequence.mem j⟩ = i := h.2 j

/-- Enlarging `D` preserves `PaperLib.Combinatorics.IsMonoDiffsequence`. -/
theorem IsMonoDiffsequence.mono_diff {D₁ D₂ S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ} {k : ℕ}
    {a : Fin k → ℕ} (hD : D₁ ⊆ D₂) (h : IsMonoDiffsequence D₁ S c i a) :
    IsMonoDiffsequence D₂ S c i a :=
  ⟨h.isDiffsequence.mono_diff hD, h.2⟩

/-- Truncating to a shorter prefix `k₁ ≤ k₂` preserves `PaperLib.Combinatorics.IsMonoDiffsequence`.
-/
theorem IsMonoDiffsequence.take {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ} {k₁ k₂ : ℕ}
    {a : Fin k₂ → ℕ} (hk : k₁ ≤ k₂) (h : IsMonoDiffsequence D S c i a) :
    IsMonoDiffsequence D S c i (a ∘ Fin.castLE hk) :=
  ⟨h.isDiffsequence.take hk, fun j ↦ h.color_eq (Fin.castLE hk j)⟩

/-- Pushing forward a coloring along `f : κ → κ'` preserves
`PaperLib.Combinatorics.IsMonoDiffsequence`. -/
theorem IsMonoDiffsequence.map_color {D S : Set ℕ} {κ κ' : Type*} {c : S → κ} {i : κ} {k : ℕ}
    {a : Fin k → ℕ} (f : κ → κ') (h : IsMonoDiffsequence D S c i a) :
    IsMonoDiffsequence D S (f ∘ c) (f i) a :=
  ⟨h.isDiffsequence, fun j ↦ congrArg f (h.color_eq j)⟩

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.IsMonoDiffsequence`. -/
theorem isMonoDiffsequence_inter_Ioi_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {i : κ} {k : ℕ}
    {a : Fin k → ℕ} :
    IsMonoDiffsequence (D ∩ Set.Ioi 0) S c i a ↔ IsMonoDiffsequence D S c i a :=
  ⟨fun ⟨h, hc⟩ ↦ ⟨isDiffsequence_inter_Ioi_iff.mp h, hc⟩,
   fun ⟨h, hc⟩ ↦ ⟨isDiffsequence_inter_Ioi_iff.mpr h, hc⟩⟩

/-- A coloring `c : S → κ` admits a monochromatic `D`-diffsequence of length `k` in `S` if there
exist a color `i : κ` and a sequence `a : Fin k → ℕ` satisfying
`IsMonoDiffsequence D S c i a`. -/
def HasMonoDiffsequence (D S : Set ℕ) {κ : Type*} (c : S → κ) (k : ℕ) : Prop :=
  ∃ (i : κ) (a : Fin k → ℕ), IsMonoDiffsequence D S c i a

/-- Definitional equality for `PaperLib.Combinatorics.HasMonoDiffsequence`. -/
theorem hasMonoDiffsequence_def (D S : Set ℕ) {κ : Type*} (c : S → κ) (k : ℕ) :
    HasMonoDiffsequence D S c k = ∃ (i : κ) (a : Fin k → ℕ), IsMonoDiffsequence D S c i a := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.HasMonoDiffsequence`. -/
@[grind =] theorem hasMonoDiffsequence_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {k : ℕ} :
    HasMonoDiffsequence D S c k ↔ ∃ (i : κ) (a : Fin k → ℕ), IsMonoDiffsequence D S c i a :=
  by exact Iff.rfl

/-- Length-`0` monochromatic `D`-diffsequences exist iff the color palette `κ` is nonempty. -/
theorem hasMonoDiffsequence_zero_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} :
    HasMonoDiffsequence D S c 0 ↔ Nonempty κ :=
  ⟨fun ⟨i, _⟩ ↦ ⟨i⟩,
   fun ⟨i⟩ ↦ ⟨i, Fin.elim0, isDiffsequence_zero D S Fin.elim0, fun j ↦ j.elim0⟩⟩

/-- Length-`1` monochromatic `D`-diffsequences exist in `S` iff `S` is nonempty. -/
theorem hasMonoDiffsequence_one_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} :
    HasMonoDiffsequence D S c 1 ↔ S.Nonempty := by
  refine ⟨fun ⟨_, a, h, _⟩ ↦ ⟨a 0, h.mem 0⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  refine ⟨c ⟨x, hx⟩, fun _ ↦ x, isDiffsequence_one_iff.mpr hx, fun j ↦ ?_⟩
  simp

/-- Characterization of `PaperLib.Combinatorics.HasMonoDiffsequence` for restrictions of global
colorings
`c : ℕ → κ`. -/
theorem hasMonoDiffsequence_nat_iff {D S : Set ℕ} {κ : Type*} {c : ℕ → κ} {k : ℕ} :
    HasMonoDiffsequence D S (fun x : S ↦ c x.1) k ↔
      ∃ (i : κ) (a : Fin k → ℕ), IsDiffsequence D S a ∧ ∀ j : Fin k, c (a j) = i :=
  ⟨fun ⟨i, a, h, hc⟩ ↦ ⟨i, a, h, hc⟩, fun ⟨i, a, h, hc⟩ ↦ ⟨i, a, h, hc⟩⟩

/-- Negation characterization of `PaperLib.Combinatorics.HasMonoDiffsequence` for restrictions of
global
colorings `c : ℕ → κ`. -/
theorem not_hasMonoDiffsequence_nat_iff {D S : Set ℕ} {κ : Type*} {c : ℕ → κ} {k : ℕ} :
    ¬ HasMonoDiffsequence D S (fun x : S ↦ c x.1) k ↔
      ∀ (i : κ) (a : Fin k → ℕ), IsDiffsequence D S a → ∃ j : Fin k, c (a j) ≠ i := by
  rw [hasMonoDiffsequence_nat_iff]
  push Not
  rfl

/-- Enlarging the difference set `D` preserves `PaperLib.Combinatorics.HasMonoDiffsequence`. -/
theorem HasMonoDiffsequence.mono_diff {D₁ D₂ S : Set ℕ} {κ : Type*} {c : S → κ} {k : ℕ}
    (hD : D₁ ⊆ D₂) (h : HasMonoDiffsequence D₁ S c k) : HasMonoDiffsequence D₂ S c k :=
  let ⟨i, a, ha⟩ := h
  ⟨i, a, ha.mono_diff hD⟩

/-- Pushing forward a monochromatic `D`-diffsequence along a subset inclusion `S₁ ⊆ S₂`. -/
theorem HasMonoDiffsequence.mono_set {D S₁ S₂ : Set ℕ} {κ : Type*} {c : S₂ → κ} {k : ℕ}
    (hS : S₁ ⊆ S₂) (h : HasMonoDiffsequence D S₁ (fun x : S₁ ↦ c ⟨x.1, hS x.2⟩) k) :
    HasMonoDiffsequence D S₂ c k := by
  rcases h with ⟨i, a, ha, hca⟩
  exact ⟨i, a, ha.mono_set hS, fun j ↦ hca j⟩

/-- Truncating length preserves `PaperLib.Combinatorics.HasMonoDiffsequence`. -/
theorem HasMonoDiffsequence.mono_length {D S : Set ℕ} {κ : Type*} {c : S → κ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : HasMonoDiffsequence D S c k₂) : HasMonoDiffsequence D S c k₁ :=
  let ⟨i, a, ha⟩ := h
  ⟨i, a ∘ Fin.castLE hk, ha.take hk⟩

/-- Reindexing colors along a map `f : κ → κ'` preserves
`PaperLib.Combinatorics.HasMonoDiffsequence`. -/
theorem HasMonoDiffsequence.map_color {D S : Set ℕ} {κ κ' : Type*} {c : S → κ} {k : ℕ}
    (f : κ → κ') (h : HasMonoDiffsequence D S c k) : HasMonoDiffsequence D S (f ∘ c) k :=
  let ⟨i, a, ha⟩ := h
  ⟨f i, a, ha.map_color f⟩

/-- Equivalence invariance of `PaperLib.Combinatorics.HasMonoDiffsequence` under color-palette
bijections. -/
theorem hasMonoDiffsequence_comp_equiv {D S : Set ℕ} {κ κ' : Type*} (e : κ ≃ κ')
    {c : S → κ} {k : ℕ} :
    HasMonoDiffsequence D S (e ∘ c) k ↔ HasMonoDiffsequence D S c k :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_color e.symm, fun h ↦ h.map_color e⟩

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.HasMonoDiffsequence`. -/
theorem hasMonoDiffsequence_inter_Ioi_iff {D S : Set ℕ} {κ : Type*} {c : S → κ} {k : ℕ} :
    HasMonoDiffsequence (D ∩ Set.Ioi 0) S c k ↔ HasMonoDiffsequence D S c k := by
  simp only [hasMonoDiffsequence_iff, isMonoDiffsequence_inter_Ioi_iff]

private lemma hasMonoDiffsequence_of_castLE {D S : Set ℕ} {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hkr : 1 ≤ r₁ ∨ 1 ≤ k) {c : S → Fin r₁}
    (h : HasMonoDiffsequence D S (Fin.castLE hr ∘ c) k) : HasMonoDiffsequence D S c k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hkr with hr₁ | hk'
    · exact hasMonoDiffsequence_zero_iff.mpr ⟨⟨0, hr₁⟩⟩
    · exact absurd hk' (by omega)
  · rcases h with ⟨i₂, a, ha, hca⟩
    let j₀ : Fin k := ⟨0, hk⟩
    refine ⟨c ⟨a j₀, ha.1 j₀⟩, a, ha, fun j ↦ ?_⟩
    exact Fin.castLE_injective hr ((hca j).trans (hca j₀).symm)

private lemma hasMonoDiffsequence_Ici_one_iff_univ {D : Set ℕ} {κ : Type*} {c : ℕ → κ}
    {k : ℕ} :
    HasMonoDiffsequence D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k ↔
      HasMonoDiffsequence D Set.univ (fun x : Set.univ ↦ c (x.1 + 1)) k := by
  simp only [hasMonoDiffsequence_nat_iff]
  refine ⟨fun ⟨i, a, ha, hca⟩ ↦ ?_, fun ⟨i, b, hb, hcb⟩ ↦ ?_⟩
  · have h1 : ∀ j : Fin k, 1 ≤ a j := fun j ↦ ha.mem j
    refine ⟨i, fun j ↦ a j - 1, (isDiffsequence_sub_one_univ_iff h1).mpr ha, fun j ↦ ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel (h1 j)]
    exact hca j
  · exact ⟨i, fun j ↦ b j + 1, isDiffsequence_add_one_Ici_iff.mpr hb, hcb⟩

private lemma hasMonoDiffsequence_Icc_one_iff_Iio {D : Set ℕ} {N k : ℕ} {κ : Type*}
    (c : Set.Icc (1 : ℕ) N → κ) :
    HasMonoDiffsequence D (Set.Icc 1 N) c k ↔
      HasMonoDiffsequence D (Set.Iio N)
        (fun x : Set.Iio N ↦ c ⟨x.1 + 1, Nat.succ_le_succ (Nat.zero_le x.1),
          Nat.succ_le_of_lt x.2⟩) k := by
  refine ⟨fun ⟨i, a, ha, hca⟩ ↦ ?_, fun ⟨i, b, hb, hcb⟩ ↦ ?_⟩
  · have h1 : ∀ j : Fin k, 1 ≤ a j := fun j ↦ (ha.mem j).1
    refine ⟨i, fun j ↦ a j - 1, (isDiffsequence_sub_one_Iio_iff h1).mpr ha, fun j ↦ ?_⟩
    have hmem : a j - 1 ∈ Set.Iio N := by
      have hm := ha.mem j
      simp only [Set.mem_Icc, Set.mem_Iio] at hm ⊢
      omega
    have hsub : (⟨a j - 1 + 1, Nat.succ_le_succ (Nat.zero_le _),
        Nat.succ_le_of_lt hmem⟩ : Set.Icc (1 : ℕ) N) = ⟨a j, ha.1 j⟩ := by
      ext; exact Nat.sub_add_cancel (h1 j)
    simpa [hsub] using hca j
  · refine ⟨i, fun j ↦ b j + 1, isDiffsequence_add_one_Icc_iff.mpr hb, fun j ↦ ?_⟩
    exact hcb j

end MonoDiffsequence

/-! ### 3. Accessibility -/

section IsAccessible

/-- A difference set `D : Set ℕ` is `r`-accessible if every `r`-coloring `c : Set.Ici 1 → Fin r`
admits monochromatic `D`-diffsequences of every finite length `k : ℕ`. -/
def IsAccessible (D : Set ℕ) (r : ℕ) : Prop :=
  ∀ (c : Set.Ici (1 : ℕ) → Fin r) (k : ℕ), HasMonoDiffsequence D (Set.Ici 1) c k

/-- Definitional equality for `PaperLib.Combinatorics.IsAccessible`. -/
theorem isAccessible_def (D : Set ℕ) (r : ℕ) :
    IsAccessible D r =
      (∀ (c : Set.Ici (1 : ℕ) → Fin r) (k : ℕ), HasMonoDiffsequence D (Set.Ici 1) c k) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsAccessible`. -/
@[grind =] theorem isAccessible_iff {D : Set ℕ} {r : ℕ} :
    IsAccessible D r ↔
      ∀ (c : Set.Ici (1 : ℕ) → Fin r) (k : ℕ), HasMonoDiffsequence D (Set.Ici 1) c k := by exact
      Iff.rfl

/-- Removing `0` from `D` does not affect `r`-accessibility. -/
theorem isAccessible_inter_Ioi_iff {D : Set ℕ} {r : ℕ} :
    IsAccessible (D ∩ Set.Ioi 0) r ↔ IsAccessible D r := by
  simp only [isAccessible_iff, hasMonoDiffsequence_inter_Ioi_iff]

/-- Restriction of an `r`-accessible set `D` to any global coloring `c : ℕ → Fin r`. -/
theorem IsAccessible.hasMonoDiffsequence_nat {D : Set ℕ} {r : ℕ} (h : IsAccessible D r)
    (c : ℕ → Fin r) (k : ℕ) :
    HasMonoDiffsequence D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k :=
  h (fun x ↦ c x.1) k

/-- Equivalence between `r`-accessibility on `Set.Ici 1` and on all global `ℕ`-colorings
`c : ℕ → Fin r`. -/
theorem isAccessible_iff_forall_nat {D : Set ℕ} {r : ℕ} :
    IsAccessible D r ↔
      ∀ (c : ℕ → Fin r) (k : ℕ), HasMonoDiffsequence D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k :=
  by
  refine ⟨fun h c k ↦ h.hasMonoDiffsequence_nat c k, fun h c k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (c ⟨1, by simp⟩).elim0
  · let c' : ℕ → Fin r := fun n ↦ if hn : 1 ≤ n then c ⟨n, hn⟩ else ⟨0, hr⟩
    have hc : (fun x : Set.Ici (1 : ℕ) ↦ c' x.1) = c := by
      funext x
      dsimp only [c']
      split_ifs with hx
      · rfl
      · exact absurd x.2 hx
    simpa [hc] using h c' k

/-- Unit-shift equivalence between `r`-accessibility on `Set.Ici 1` and `0`-indexed accessibility
on `Set.univ`. -/
theorem isAccessible_iff_forall_zeroIndexed {D : Set ℕ} {r : ℕ} :
    IsAccessible D r ↔
      ∀ (c : ℕ → Fin r) (k : ℕ), HasMonoDiffsequence D Set.univ (fun x : Set.univ ↦ c x.1) k := by
  rw [isAccessible_iff_forall_nat]
  refine ⟨fun h c k ↦ ?_, fun h c k ↦ ?_⟩
  · have h' := (hasMonoDiffsequence_Ici_one_iff_univ (c := fun n ↦ c (n - 1))).mp
      (h (fun n ↦ c (n - 1)) k)
    simpa using h'
  · exact hasMonoDiffsequence_Ici_one_iff_univ.mpr (h (fun n ↦ c (n + 1)) k)

/-- Palette-invariance characterization of `r`-accessibility over any finite color type `κ` with
`Fintype.card κ = r`. -/
theorem isAccessible_iff_of_card_eq {D : Set ℕ} {r : ℕ} {κ : Type*} [Fintype κ]
    (hκ : Fintype.card κ = r) :
    IsAccessible D r ↔
      ∀ (c : Set.Ici (1 : ℕ) → κ) (k : ℕ), HasMonoDiffsequence D (Set.Ici 1) c k := by
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq hκ
  refine ⟨fun h c k ↦ (hasMonoDiffsequence_comp_equiv e).mp (h (e ∘ c) k), fun h c k ↦ ?_⟩
  have h' := (hasMonoDiffsequence_comp_equiv e).mpr (h (e.symm ∘ c) k)
  have hcomp : e ∘ (e.symm ∘ c) = c := by ext x; simp
  rwa [hcomp] at h'

/-- Enlarging `D` preserves `r`-accessibility. -/
theorem IsAccessible.mono_diff {D₁ D₂ : Set ℕ} {r : ℕ} (hD : D₁ ⊆ D₂)
    (h : IsAccessible D₁ r) : IsAccessible D₂ r :=
  fun c k ↦ (h c k).mono_diff hD

/-- Decreasing the number of colors preserves accessibility. -/
theorem IsAccessible.mono_colors {D : Set ℕ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : IsAccessible D r₂) : IsAccessible D r₁ := by
  intro c k
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · exact (c ⟨1, by simp⟩).elim0
  · exact hasMonoDiffsequence_of_castLE hr (Or.inl hr₁) (h (Fin.castLE hr ∘ c) k)

/-- Refuting `r`-accessibility of `D` from a single coloring `c : ℕ → Fin r` avoiding
monochromatic `D`-diffsequences of length `k` in `Set.Ici 1`. -/
theorem not_isAccessible_of_coloring {D : Set ℕ} {r : ℕ} (c : ℕ → Fin r) (k : ℕ)
    (hc : ¬ HasMonoDiffsequence D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k) :
    ¬ IsAccessible D r :=
  fun h ↦ hc (h.hasMonoDiffsequence_nat c k)

end IsAccessible

/-! ### 4. Finitary Arrow Relation and Diffsequence Ramsey Numbers -/

section ArrowAndNumbers

/-- The finitary diffsequence arrow relation `DiffseqArrow D N k r` holds if every `r`-coloring
`c : Set.Icc 1 N → Fin r` admits a monochromatic `D`-diffsequence of length `k` in
`Set.Icc 1 N`. -/
def DiffseqArrow (D : Set ℕ) (N k r : ℕ) : Prop :=
  ∀ c : Set.Icc (1 : ℕ) N → Fin r, HasMonoDiffsequence D (Set.Icc 1 N) c k

/-- Definitional equality for `PaperLib.Combinatorics.DiffseqArrow`. -/
theorem diffseqArrow_def (D : Set ℕ) (N k r : ℕ) :
    DiffseqArrow D N k r =
      (∀ c : Set.Icc (1 : ℕ) N → Fin r, HasMonoDiffsequence D (Set.Icc 1 N) c k) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.DiffseqArrow`. -/
@[grind =] theorem diffseqArrow_iff {D : Set ℕ} {N k r : ℕ} :
    DiffseqArrow D N k r ↔
      ∀ c : Set.Icc (1 : ℕ) N → Fin r, HasMonoDiffsequence D (Set.Icc 1 N) c k := by exact Iff.rfl

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.DiffseqArrow`. -/
theorem diffseqArrow_inter_Ioi_iff {D : Set ℕ} {N k r : ℕ} :
    DiffseqArrow (D ∩ Set.Ioi 0) N k r ↔ DiffseqArrow D N k r := by
  simp only [diffseqArrow_iff, hasMonoDiffsequence_inter_Ioi_iff]

/-- Unit-shift equivalence between `PaperLib.Combinatorics.DiffseqArrow D N k r` and `0`-indexed
colorings
`c : Fin N → Fin r` with diffsequences in `Set.Iio N`. -/
theorem diffseqArrow_iff_fin {D : Set ℕ} {N k r : ℕ} :
    DiffseqArrow D N k r ↔
      ∀ c : Fin N → Fin r,
        HasMonoDiffsequence D (Set.Iio N) (fun x : Set.Iio N ↦ c ⟨x.1, x.2⟩) k := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · let c₁ : Set.Icc (1 : ℕ) N → Fin r := fun x ↦
      c ⟨x.1 - 1, by have hx := x.2; simp only [Set.mem_Icc] at hx; omega⟩
    have hc : (fun x : Set.Iio N ↦ c₁ ⟨x.1 + 1, Nat.succ_le_succ (Nat.zero_le x.1),
        Nat.succ_le_of_lt x.2⟩) = fun x : Set.Iio N ↦ c ⟨x.1, x.2⟩ := by
      ext x; rfl
    exact hc ▸ (hasMonoDiffsequence_Icc_one_iff_Iio c₁).mp (h c₁)
  · exact (hasMonoDiffsequence_Icc_one_iff_Iio c).mpr
      (h fun x ↦ c ⟨x.1 + 1, Nat.succ_le_succ (Nat.zero_le x.1), Nat.succ_le_of_lt x.2⟩)

/-- Palette-invariance characterization of `PaperLib.Combinatorics.DiffseqArrow` over any finite
color type
`κ` with `Fintype.card κ = r`. -/
theorem diffseqArrow_iff_of_card_eq {D : Set ℕ} {N k r : ℕ} {κ : Type*} [Fintype κ]
    (hκ : Fintype.card κ = r) :
    DiffseqArrow D N k r ↔
      ∀ c : Set.Icc (1 : ℕ) N → κ, HasMonoDiffsequence D (Set.Icc 1 N) c k := by
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq hκ
  refine ⟨fun h c ↦ (hasMonoDiffsequence_comp_equiv e).mp (h (e ∘ c)), fun h c ↦ ?_⟩
  have h' := (hasMonoDiffsequence_comp_equiv e).mpr (h (e.symm ∘ c))
  have hcomp : e ∘ (e.symm ∘ c) = c := by ext x; simp
  rwa [hcomp] at h'

/-- Restricting a global coloring `c : ℕ → Fin r` to `Set.Icc 1 N` under
`PaperLib.Combinatorics.DiffseqArrow D N k r`. -/
theorem DiffseqArrow.hasMonoDiffsequence_nat {D : Set ℕ} {N k r : ℕ}
    (h : DiffseqArrow D N k r) (c : ℕ → Fin r) :
    HasMonoDiffsequence D (Set.Icc 1 N) (fun x : Set.Icc 1 N ↦ c x.1) k :=
  h (fun x ↦ c x.1)

/-- Characterization of `PaperLib.Combinatorics.DiffseqArrow D N k r` by global colorings `c : ℕ →
Fin r`,
valid whenever `1 ≤ N ∨ 1 ≤ r` (excluding only `N = 0, r = 0`, where `Set.Icc 1 0 → Fin 0` is
inhabited while `ℕ → Fin 0` is empty). -/
theorem diffseqArrow_iff_forall_nat {D : Set ℕ} {N k r : ℕ} (hNr : 1 ≤ N ∨ 1 ≤ r) :
    DiffseqArrow D N k r ↔
      ∀ c : ℕ → Fin r, HasMonoDiffsequence D (Set.Icc 1 N) (fun x : Set.Icc 1 N ↦ c x.1) k := by
  refine ⟨fun h c ↦ h.hasMonoDiffsequence_nat c, fun h c ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases hNr with hN | h0
    · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
    · exact absurd h0 (by omega)
  · let c' : ℕ → Fin r := fun n ↦ if hn : 1 ≤ n ∧ n ≤ N then c ⟨n, hn⟩ else ⟨0, hr⟩
    have hc : (fun x : Set.Icc (1 : ℕ) N ↦ c' x.1) = c := by
      funext x
      dsimp only [c']
      split_ifs with hx
      · rfl
      · exact absurd x.2 hx
    simpa [hc] using h c'

/-- Refuting `PaperLib.Combinatorics.DiffseqArrow D N k r` from a global coloring `c : ℕ → Fin r`
avoiding
monochromatic `D`-diffsequences of length `k` in `Set.Icc 1 N`. -/
theorem not_diffseqArrow_of_coloring {D : Set ℕ} {N k r : ℕ} (c : ℕ → Fin r)
    (hc : ¬ HasMonoDiffsequence D (Set.Icc 1 N) (fun x : Set.Icc 1 N ↦ c x.1) k) :
    ¬ DiffseqArrow D N k r :=
  fun h ↦ hc (h.hasMonoDiffsequence_nat c)

/-- Enlarging `D` preserves `PaperLib.Combinatorics.DiffseqArrow`. -/
theorem DiffseqArrow.mono_diff {D₁ D₂ : Set ℕ} {N k r : ℕ} (hD : D₁ ⊆ D₂)
    (h : DiffseqArrow D₁ N k r) : DiffseqArrow D₂ N k r :=
  fun c ↦ (h c).mono_diff hD

/-- Enlarging the ambient interval `M ≤ N` preserves `PaperLib.Combinatorics.DiffseqArrow`. -/
theorem DiffseqArrow.mono_domain {D : Set ℕ} {M N k r : ℕ} (hMN : M ≤ N)
    (h : DiffseqArrow D M k r) : DiffseqArrow D N k r := by
  intro c
  have hsub : Set.Icc (1 : ℕ) M ⊆ Set.Icc (1 : ℕ) N := Set.Icc_subset_Icc_right hMN
  exact (h (fun x ↦ c ⟨x.1, hsub x.2⟩)).mono_set hsub

/-- Shortening the target length `k₁ ≤ k₂` preserves `PaperLib.Combinatorics.DiffseqArrow`. -/
theorem DiffseqArrow.mono_length {D : Set ℕ} {N k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂)
    (h : DiffseqArrow D N k₂ r) : DiffseqArrow D N k₁ r :=
  fun c ↦ (h c).mono_length hk

/-- Decreasing the number of colors `r₁ ≤ r₂` preserves `PaperLib.Combinatorics.DiffseqArrow`
whenever
`1 ≤ N ∨ 1 ≤ r₁ ∨ 1 ≤ k`. -/
theorem DiffseqArrow.mono_colors {D : Set ℕ} {N k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hNrk : 1 ≤ N ∨ 1 ≤ r₁ ∨ 1 ≤ k) (h : DiffseqArrow D N k r₂) : DiffseqArrow D N k r₁ := by
  intro c
  rcases hNrk with hN | hr₁ | hk
  · rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
    · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
    · exact hasMonoDiffsequence_of_castLE hr (Or.inl hr₁) (h (Fin.castLE hr ∘ c))
  · exact hasMonoDiffsequence_of_castLE hr (Or.inl hr₁) (h (Fin.castLE hr ∘ c))
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂
      · exact False.elim (by
          obtain ⟨i, _⟩ := h fun x ↦ absurd x.2 (by simp)
          exact Fin.elim0 i)
      · obtain ⟨_, a, ha, _⟩ := h (fun _ ↦ ⟨0, hr₂⟩)
        have ha0 := ha.mem ⟨0, hk⟩
        simp only [Set.mem_Icc] at ha0
        omega
    · rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
      · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
      · exact hasMonoDiffsequence_of_castLE hr (Or.inl hr₁) (h (Fin.castLE hr ∘ c))

/-- The set of positive thresholds `N ≥ 1` satisfying `DiffseqArrow D N k r`. -/
def diffseqRamseySet (D : Set ℕ) (k r : ℕ) : Set ℕ :=
  {N : ℕ | 1 ≤ N ∧ DiffseqArrow D N k r}

/-- Definitional equality for `PaperLib.Combinatorics.diffseqRamseySet`. -/
theorem diffseqRamseySet_def (D : Set ℕ) (k r : ℕ) :
    diffseqRamseySet D k r = {N : ℕ | 1 ≤ N ∧ DiffseqArrow D N k r} := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.diffseqRamseySet`. -/
@[simp, grind =] theorem mem_diffseqRamseySet_iff {D : Set ℕ} {k r N : ℕ} :
    N ∈ diffseqRamseySet D k r ↔ 1 ≤ N ∧ DiffseqArrow D N k r := by exact Iff.rfl

/-- The diffsequence Ramsey number `Δ(D, k; r)`, defined as `sInf (diffseqRamseySet D k r)`.
When `diffseqRamseySet D k r` is empty, `sInf` defaults to `0` in `ℕ`. -/
noncomputable def diffseqRamseyNumber (D : Set ℕ) (k r : ℕ) : ℕ :=
  sInf (diffseqRamseySet D k r)

/-- Definitional equality for `PaperLib.Combinatorics.diffseqRamseyNumber`. -/
theorem diffseqRamseyNumber_def (D : Set ℕ) (k r : ℕ) :
    diffseqRamseyNumber D k r = sInf (diffseqRamseySet D k r) := by rfl

/-- The two-color diffsequence Ramsey number `Δ(D, k) = Δ(D, k; 2)`. -/
noncomputable def diffseqRamseyNumber₂ (D : Set ℕ) (k : ℕ) : ℕ :=
  diffseqRamseyNumber D k 2

/-- Definitional equality for `PaperLib.Combinatorics.diffseqRamseyNumber₂`. -/
theorem diffseqRamseyNumber₂_def (D : Set ℕ) (k : ℕ) :
    diffseqRamseyNumber₂ D k = diffseqRamseyNumber D k 2 := by rfl

/-- Attainment of `PaperLib.Combinatorics.diffseqRamseyNumber` inside
`PaperLib.Combinatorics.diffseqRamseySet`
when nonempty. -/
theorem diffseqRamseyNumber_mem {D : Set ℕ} {k r : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) :
    diffseqRamseyNumber D k r ∈ diffseqRamseySet D k r :=
  Nat.sInf_mem hne

/-- Positivity `1 ≤ Δ(D, k; r)` whenever `diffseqRamseySet D k r` is nonempty. -/
theorem one_le_diffseqRamseyNumber {D : Set ℕ} {k r : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) :
    1 ≤ diffseqRamseyNumber D k r :=
  (diffseqRamseyNumber_mem hne).1

/-- Attainment of `PaperLib.Combinatorics.DiffseqArrow` at `Δ(D, k; r)` whenever `diffseqRamseySet D
k r`
is nonempty. -/
theorem diffseqArrow_diffseqRamseyNumber {D : Set ℕ} {k r : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) :
    DiffseqArrow D (diffseqRamseyNumber D k r) k r :=
  (diffseqRamseyNumber_mem hne).2

/-- Upward persistence of `PaperLib.Combinatorics.DiffseqArrow` above `Δ(D, k; r)` for all `N : ℕ`
whenever `diffseqRamseySet D k r` is nonempty. -/
theorem diffseqArrow_of_diffseqRamseyNumber_le {D : Set ℕ} {k r N : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) (h : diffseqRamseyNumber D k r ≤ N) :
    DiffseqArrow D N k r :=
  (diffseqArrow_diffseqRamseyNumber hne).mono_domain h

/-- Every positive arrow witness `1 ≤ N` with `DiffseqArrow D N k r` upper-bounds `Δ(D, k; r)`. -/
theorem diffseqRamseyNumber_le {D : Set ℕ} {k r N : ℕ} (hN : 1 ≤ N)
    (h : DiffseqArrow D N k r) : diffseqRamseyNumber D k r ≤ N :=
  Nat.sInf_le ⟨hN, h⟩

/-- Threshold characterization `Δ(D, k; r) ≤ N ↔ DiffseqArrow D N k r` for `N ≥ 1` whenever
`diffseqRamseySet D k r` is nonempty. -/
theorem diffseqRamseyNumber_le_iff {D : Set ℕ} {k r N : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) (hN : 1 ≤ N) :
    diffseqRamseyNumber D k r ≤ N ↔ DiffseqArrow D N k r :=
  ⟨diffseqArrow_of_diffseqRamseyNumber_le hne, diffseqRamseyNumber_le hN⟩

/-- Strict lower-bound witness from `¬ DiffseqArrow D N k r` whenever `diffseqRamseySet D k r`
is nonempty. -/
theorem lt_diffseqRamseyNumber {D : Set ℕ} {k r N : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) (h : ¬ DiffseqArrow D N k r) :
    N < diffseqRamseyNumber D k r := by
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact one_le_diffseqRamseyNumber hne
  · exact lt_of_not_ge fun hle ↦ h (diffseqArrow_of_diffseqRamseyNumber_le hne hle)

/-- Strict lower-bound characterization `N < Δ(D, k; r) ↔ ¬ DiffseqArrow D N k r` for `N ≥ 1`
whenever `diffseqRamseySet D k r` is nonempty. -/
theorem lt_diffseqRamseyNumber_iff {D : Set ℕ} {k r N : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) (hN : 1 ≤ N) :
    N < diffseqRamseyNumber D k r ↔ ¬ DiffseqArrow D N k r := by
  rw [← not_le, diffseqRamseyNumber_le_iff hne hN]

/-- Lower bound `N + 1 ≤ Δ(D, k; r)` from `¬ DiffseqArrow D N k r` whenever
`diffseqRamseySet D k r` is nonempty. -/
theorem succ_le_diffseqRamseyNumber {D : Set ℕ} {k r N : ℕ}
    (hne : (diffseqRamseySet D k r).Nonempty) (h : ¬ DiffseqArrow D N k r) :
    N + 1 ≤ diffseqRamseyNumber D k r :=
  lt_diffseqRamseyNumber hne h

/-- Removing `0` from `D` leaves `PaperLib.Combinatorics.diffseqRamseySet` unchanged. -/
theorem diffseqRamseySet_inter_Ioi (D : Set ℕ) (k r : ℕ) :
    diffseqRamseySet (D ∩ Set.Ioi 0) k r = diffseqRamseySet D k r := by
  ext N
  simp only [mem_diffseqRamseySet_iff, diffseqArrow_inter_Ioi_iff]

/-- Removing `0` from `D` leaves `PaperLib.Combinatorics.diffseqRamseyNumber` unchanged. -/
theorem diffseqRamseyNumber_inter_Ioi (D : Set ℕ) (k r : ℕ) :
    diffseqRamseyNumber (D ∩ Set.Ioi 0) k r = diffseqRamseyNumber D k r := by
  rw [diffseqRamseyNumber_def, diffseqRamseyNumber_def, diffseqRamseySet_inter_Ioi]

/-- Upward inclusion of `PaperLib.Combinatorics.diffseqRamseySet` under enlarging `D`. -/
theorem diffseqRamseySet_mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂) (k r : ℕ) :
    diffseqRamseySet D₁ k r ⊆ diffseqRamseySet D₂ k r :=
  fun _ hN ↦ ⟨hN.1, hN.2.mono_diff hD⟩

/-- Antitonicity `Δ(D₂, k; r) ≤ Δ(D₁, k; r)` under `D₁ ⊆ D₂` when `diffseqRamseySet D₁ k r` is
nonempty. -/
theorem diffseqRamseyNumber_mono_diff {D₁ D₂ : Set ℕ} {k r : ℕ} (hD : D₁ ⊆ D₂)
    (hne : (diffseqRamseySet D₁ k r).Nonempty) :
    diffseqRamseyNumber D₂ k r ≤ diffseqRamseyNumber D₁ k r :=
  let ⟨h1, harrow⟩ := diffseqRamseyNumber_mem hne
  diffseqRamseyNumber_le h1 (harrow.mono_diff hD)

/-- Upward inclusion of `PaperLib.Combinatorics.diffseqRamseySet` under shortening `k₁ ≤ k₂`. -/
theorem diffseqRamseySet_mono_length (D : Set ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : ℕ) :
    diffseqRamseySet D k₂ r ⊆ diffseqRamseySet D k₁ r :=
  fun _ hN ↦ ⟨hN.1, hN.2.mono_length hk⟩

/-- Monotonicity `Δ(D, k₁; r) ≤ Δ(D, k₂; r)` under `k₁ ≤ k₂` when `diffseqRamseySet D k₂ r` is
nonempty. -/
theorem diffseqRamseyNumber_mono_length {D : Set ℕ} {k₁ k₂ r : ℕ} (hk : k₁ ≤ k₂)
    (hne : (diffseqRamseySet D k₂ r).Nonempty) :
    diffseqRamseyNumber D k₁ r ≤ diffseqRamseyNumber D k₂ r :=
  let ⟨h1, harrow⟩ := diffseqRamseyNumber_mem hne
  diffseqRamseyNumber_le h1 (harrow.mono_length hk)

/-- Upward inclusion of `PaperLib.Combinatorics.diffseqRamseySet` under decreasing `r₁ ≤ r₂`. -/
theorem diffseqRamseySet_mono_colors (D : Set ℕ) (k : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    diffseqRamseySet D k r₂ ⊆ diffseqRamseySet D k r₁ :=
  fun _ hN ↦ ⟨hN.1, hN.2.mono_colors hr (Or.inl hN.1)⟩

/-- Monotonicity `Δ(D, k; r₁) ≤ Δ(D, k; r₂)` under `r₁ ≤ r₂` when `diffseqRamseySet D k r₂` is
nonempty. -/
theorem diffseqRamseyNumber_mono_colors {D : Set ℕ} {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hne : (diffseqRamseySet D k r₂).Nonempty) :
    diffseqRamseyNumber D k r₁ ≤ diffseqRamseyNumber D k r₂ :=
  let ⟨h1, harrow⟩ := diffseqRamseyNumber_mem hne
  diffseqRamseyNumber_le h1 (harrow.mono_colors hr (Or.inl h1))

/-- Attainment of `PaperLib.Combinatorics.DiffseqArrow` at `Δ(D, k)` whenever `diffseqRamseySet D k
2` is
nonempty. -/
theorem diffseqArrow_diffseqRamseyNumber₂ {D : Set ℕ} {k : ℕ}
    (hne : (diffseqRamseySet D k 2).Nonempty) :
    DiffseqArrow D (diffseqRamseyNumber₂ D k) k 2 :=
  diffseqArrow_diffseqRamseyNumber hne

/-- Every positive arrow witness `1 ≤ N` with `DiffseqArrow D N k 2` upper-bounds `Δ(D, k)`. -/
theorem diffseqRamseyNumber₂_le {D : Set ℕ} {k N : ℕ} (hN : 1 ≤ N)
    (h : DiffseqArrow D N k 2) : diffseqRamseyNumber₂ D k ≤ N :=
  diffseqRamseyNumber_le hN h

/-- Threshold characterization `Δ(D, k) ≤ N ↔ DiffseqArrow D N k 2` for `N ≥ 1` whenever
`diffseqRamseySet D k 2` is nonempty. -/
theorem diffseqRamseyNumber₂_le_iff {D : Set ℕ} {k N : ℕ}
    (hne : (diffseqRamseySet D k 2).Nonempty) (hN : 1 ≤ N) :
    diffseqRamseyNumber₂ D k ≤ N ↔ DiffseqArrow D N k 2 :=
  diffseqRamseyNumber_le_iff hne hN

/-- Strict lower-bound witness from `¬ DiffseqArrow D N k 2` whenever `diffseqRamseySet D k 2`
is nonempty. -/
theorem lt_diffseqRamseyNumber₂ {D : Set ℕ} {k N : ℕ}
    (hne : (diffseqRamseySet D k 2).Nonempty) (h : ¬ DiffseqArrow D N k 2) :
    N < diffseqRamseyNumber₂ D k :=
  lt_diffseqRamseyNumber hne h

/-- Antitonicity `Δ(D₂, k) ≤ Δ(D₁, k)` under `D₁ ⊆ D₂` when `diffseqRamseySet D₁ k 2` is
nonempty. -/
theorem diffseqRamseyNumber₂_mono_diff {D₁ D₂ : Set ℕ} {k : ℕ} (hD : D₁ ⊆ D₂)
    (hne : (diffseqRamseySet D₁ k 2).Nonempty) :
    diffseqRamseyNumber₂ D₂ k ≤ diffseqRamseyNumber₂ D₁ k :=
  diffseqRamseyNumber_mono_diff hD hne

/-- Monotonicity `Δ(D, k₁) ≤ Δ(D, k₂)` under `k₁ ≤ k₂` when `diffseqRamseySet D k₂ 2` is
nonempty. -/
theorem diffseqRamseyNumber₂_mono_length {D : Set ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hne : (diffseqRamseySet D k₂ 2).Nonempty) :
    diffseqRamseyNumber₂ D k₁ ≤ diffseqRamseyNumber₂ D k₂ :=
  diffseqRamseyNumber_mono_length hk hne

end ArrowAndNumbers

/-! ### 5. Degenerate Regimes, One-Color Formula, Lower Bounds, and Witnesses -/

section DegenerateAndLowerBounds

/-- Every difference set `D : Set ℕ` is vacuously `0`-accessible. -/
theorem isAccessible_zero (D : Set ℕ) : IsAccessible D 0 :=
  fun c _ ↦ (c ⟨1, by simp⟩).elim0

/-- With `0` colors and empty domain `N = 0`, `DiffseqArrow D 0 k 0` always fails. -/
theorem not_diffseqArrow_zero_zero (D : Set ℕ) (k : ℕ) : ¬ DiffseqArrow D 0 k 0 := by
  intro h
  obtain ⟨i, _⟩ := h fun x ↦ absurd x.2 (by simp)
  exact Fin.elim0 i

/-- With `0` colors, `DiffseqArrow D N k 0` holds whenever `1 ≤ N`. -/
theorem diffseqArrow_zero_colors_of_one_le {D : Set ℕ} {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    DiffseqArrow D N k 0 :=
  fun c ↦ (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0

/-- Characterization of `0`-color arrows: `DiffseqArrow D N k 0 ↔ 1 ≤ N`. -/
theorem diffseqArrow_zero_colors_iff {D : Set ℕ} {N k : ℕ} :
    DiffseqArrow D N k 0 ↔ 1 ≤ N :=
  ⟨fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ not_diffseqArrow_zero_zero D k (h0 ▸ h),
   fun hN ↦ diffseqArrow_zero_colors_of_one_le hN k⟩

/-- Exact Ramsey threshold set for `0` colors: `diffseqRamseySet D k 0 = Set.Ici 1`. -/
theorem diffseqRamseySet_zero_colors (D : Set ℕ) (k : ℕ) :
    diffseqRamseySet D k 0 = Set.Ici 1 := by
  ext N
  simp only [mem_diffseqRamseySet_iff, diffseqArrow_zero_colors_iff, Set.mem_Ici, and_self]

/-- Nonemptiness of `diffseqRamseySet D k 0`. -/
theorem nonempty_diffseqRamseySet_zero_colors (D : Set ℕ) (k : ℕ) :
    (diffseqRamseySet D k 0).Nonempty :=
  ⟨1, le_rfl, diffseqArrow_zero_colors_of_one_le le_rfl k⟩

/-- Exact evaluation `Δ(D, k; 0) = 1` for every `D` and `k`. -/
@[simp] theorem diffseqRamseyNumber_zero_colors (D : Set ℕ) (k : ℕ) :
    diffseqRamseyNumber D k 0 = 1 :=
  le_antisymm (diffseqRamseyNumber_le le_rfl (diffseqArrow_zero_colors_of_one_le le_rfl k))
    (one_le_diffseqRamseyNumber (nonempty_diffseqRamseySet_zero_colors D k))

/-- For length `k = 0`, `DiffseqArrow D N 0 r` holds for all `N` whenever `1 ≤ r`. -/
theorem diffseqArrow_zero_length_of_one_le {D : Set ℕ} (N : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    DiffseqArrow D N 0 r :=
  fun _ ↦ hasMonoDiffsequence_zero_iff.mpr ⟨⟨0, hr⟩⟩

/-- Characterization of length-`0` arrows: `DiffseqArrow D N 0 r ↔ 1 ≤ N ∨ 1 ≤ r`. -/
theorem diffseqArrow_zero_length_iff {D : Set ℕ} {N r : ℕ} :
    DiffseqArrow D N 0 r ↔ 1 ≤ N ∨ 1 ≤ r := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    have hN : N = 0 := by omega
    have hr : r = 0 := by omega
    subst hN; subst hr
    exact not_diffseqArrow_zero_zero D 0 h
  · rintro (hN | hr)
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact diffseqArrow_zero_colors_of_one_le hN 0
      · exact diffseqArrow_zero_length_of_one_le N hr
    · exact diffseqArrow_zero_length_of_one_le N hr

/-- Exact Ramsey threshold set for length `0`: `diffseqRamseySet D 0 r = Set.Ici 1`. -/
theorem diffseqRamseySet_zero_length (D : Set ℕ) (r : ℕ) :
    diffseqRamseySet D 0 r = Set.Ici 1 := by
  ext N
  simp only [mem_diffseqRamseySet_iff, diffseqArrow_zero_length_iff, Set.mem_Ici]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩

/-- Nonemptiness of `diffseqRamseySet D 0 r`. -/
theorem nonempty_diffseqRamseySet_zero_length (D : Set ℕ) (r : ℕ) :
    (diffseqRamseySet D 0 r).Nonempty :=
  ⟨1, le_rfl, diffseqArrow_zero_length_iff.mpr (Or.inl le_rfl)⟩

/-- Exact evaluation `Δ(D, 0; r) = 1` for every `D` and `r`. -/
@[simp] theorem diffseqRamseyNumber_zero_length (D : Set ℕ) (r : ℕ) :
    diffseqRamseyNumber D 0 r = 1 :=
  le_antisymm
    (diffseqRamseyNumber_le le_rfl (diffseqArrow_zero_length_iff.mpr (Or.inl le_rfl)))
    (one_le_diffseqRamseyNumber (nonempty_diffseqRamseySet_zero_length D r))

/-- Exact evaluation `Δ(D, 0) = 1` for every `D`. -/
@[simp] theorem diffseqRamseyNumber₂_zero_length (D : Set ℕ) :
    diffseqRamseyNumber₂ D 0 = 1 :=
  diffseqRamseyNumber_zero_length D 2

/-- With empty domain `N = 0` and length `k = 1`, `DiffseqArrow D 0 1 r` always fails. -/
theorem not_diffseqArrow_zero_one (D : Set ℕ) (r : ℕ) : ¬ DiffseqArrow D 0 1 r := by
  intro h
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact not_diffseqArrow_zero_zero D 1 h
  · have hne : (Set.Icc (1 : ℕ) 0).Nonempty :=
      hasMonoDiffsequence_one_iff.mp (h fun _ ↦ ⟨0, hr⟩)
    simp at hne

/-- For length `k = 1`, `DiffseqArrow D N 1 r` holds whenever `1 ≤ N`. -/
theorem diffseqArrow_one_length_of_one_le {D : Set ℕ} {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    DiffseqArrow D N 1 r := by
  intro c
  rcases Nat.eq_zero_or_pos r with rfl | _
  · exact (c ⟨1, ⟨le_rfl, hN⟩⟩).elim0
  · exact hasMonoDiffsequence_one_iff.mpr ⟨1, le_rfl, hN⟩

/-- Characterization of length-`1` arrows: `DiffseqArrow D N 1 r ↔ 1 ≤ N`. -/
theorem diffseqArrow_one_length_iff {D : Set ℕ} {N r : ℕ} :
    DiffseqArrow D N 1 r ↔ 1 ≤ N :=
  ⟨fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ not_diffseqArrow_zero_one D r (h0 ▸ h),
   fun hN ↦ diffseqArrow_one_length_of_one_le hN r⟩

/-- Exact Ramsey threshold set for length `1`: `diffseqRamseySet D 1 r = Set.Ici 1`. -/
theorem diffseqRamseySet_one_length (D : Set ℕ) (r : ℕ) :
    diffseqRamseySet D 1 r = Set.Ici 1 := by
  ext N
  simp only [mem_diffseqRamseySet_iff, diffseqArrow_one_length_iff, Set.mem_Ici, and_self]

/-- Nonemptiness of `diffseqRamseySet D 1 r`. -/
theorem nonempty_diffseqRamseySet_one_length (D : Set ℕ) (r : ℕ) :
    (diffseqRamseySet D 1 r).Nonempty :=
  ⟨1, le_rfl, diffseqArrow_one_length_of_one_le le_rfl r⟩

/-- Exact evaluation `Δ(D, 1; r) = 1` for every `D` and `r`. -/
@[simp] theorem diffseqRamseyNumber_one_length (D : Set ℕ) (r : ℕ) :
    diffseqRamseyNumber D 1 r = 1 :=
  le_antisymm (diffseqRamseyNumber_le le_rfl (diffseqArrow_one_length_of_one_le le_rfl r))
    (one_le_diffseqRamseyNumber (nonempty_diffseqRamseySet_one_length D r))

/-- Exact evaluation `Δ(D, 1) = 1` for every `D`. -/
@[simp] theorem diffseqRamseyNumber₂_one_length (D : Set ℕ) :
    diffseqRamseyNumber₂ D 1 = 1 :=
  diffseqRamseyNumber_one_length D 2

/-- If `D` contains no positive integer (`Disjoint D (Set.Ioi 0)`), then `DiffseqArrow D N k r`
fails for all `k ≥ 2`, `r ≥ 1`, and `N : ℕ`. -/
theorem not_diffseqArrow_of_disjoint_Ioi {D : Set ℕ} {N k r : ℕ}
    (hD : Disjoint D (Set.Ioi 0)) (hk : 2 ≤ k) (hr : 1 ≤ r) : ¬ DiffseqArrow D N k r := by
  refine not_diffseqArrow_of_coloring (fun _ ↦ ⟨0, hr⟩) ?_
  rintro ⟨_, a, ha, _⟩
  exact Set.disjoint_left.mp hD (ha.sub_mem (by omega : 0 + 1 < k)) (ha.sub_pos (by omega))

/-- If `Disjoint D (Set.Ioi 0)`, `2 ≤ k`, and `1 ≤ r`, then `diffseqRamseySet D k r = ∅`. -/
theorem diffseqRamseySet_eq_empty_of_disjoint_Ioi {D : Set ℕ} {k r : ℕ}
    (hD : Disjoint D (Set.Ioi 0)) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    diffseqRamseySet D k r = ∅ := by
  ext N
  simp only [mem_diffseqRamseySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_diffseqArrow_of_disjoint_Ioi hD hk hr

private lemma isDiffsequence_one_add_mul {D : Set ℕ} {d : ℕ} (hdD : d ∈ D) (hd0 : 0 < d)
    (k : ℕ) : IsDiffsequence D (Set.Ici 1) (fun j : Fin k ↦ 1 + j.1 * d) := by
  refine ⟨fun j ↦ by simp, fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
  · have hlt : i.1 < j.1 := hij
    have hmul : i.1 * d < j.1 * d := Nat.mul_lt_mul_of_pos_right hlt hd0
    dsimp only
    omega
  · have heq : 1 + (j + 1) * d - (1 + j * d) = d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    simpa [heq] using hdD

private lemma one_add_mul_le_of_isDiffsequence {D S : Set ℕ} {k : ℕ} {a : Fin k → ℕ}
    (ha : IsDiffsequence D S a) (hS : ∀ x ∈ S, 1 ≤ x) {d : ℕ}
    (hd : ∀ x ∈ D, 0 < x → d ≤ x) : ∀ (j : ℕ) (hj : j < k), 1 + j * d ≤ a ⟨j, hj⟩
  | 0, hj => by simpa using hS _ (ha.mem ⟨0, hj⟩)
  | j + 1, hj => by
    have hprev := one_add_mul_le_of_isDiffsequence ha hS hd j (Nat.lt_of_succ_lt hj)
    have hgap : d ≤ a ⟨j + 1, hj⟩ - a ⟨j, Nat.lt_of_succ_lt hj⟩ :=
      hd _ (ha.sub_mem hj) (ha.sub_pos hj)
    have hlt : a ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ :=
      ha.strictMono (by simp [Fin.lt_def])
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Characterization of `1`-accessibility: `IsAccessible D 1 ↔ (D ∩ Set.Ioi 0).Nonempty`. -/
theorem isAccessible_one_iff {D : Set ℕ} :
    IsAccessible D 1 ↔ (D ∩ Set.Ioi 0).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hdD, hd0⟩ c k ↦ ?_⟩
  · obtain ⟨_, a, ha, _⟩ := h (fun _ ↦ 0) 2
    exact ⟨a ⟨1, by omega⟩ - a ⟨0, by omega⟩, ha.sub_mem (by omega), ha.sub_pos (by omega)⟩
  · refine ⟨0, fun j ↦ 1 + j.1 * d, isDiffsequence_one_add_mul hdD hd0 k, fun j ↦ ?_⟩
    exact Subsingleton.elim _ _

/-- Sufficient arithmetic-progression threshold for `1`-color arrows when
`(D ∩ Set.Ioi 0).Nonempty`. -/
theorem diffseqArrow_one_color_of_le {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty) {k N : ℕ}
    (hN : 1 + (k - 1) * sInf (D ∩ Set.Ioi 0) ≤ N) :
    DiffseqArrow D N k 1 := by
  intro _
  obtain ⟨hdD, hd0⟩ := Nat.sInf_mem hD
  let d := sInf (D ∩ Set.Ioi 0)
  have hseq : IsDiffsequence D (Set.Icc 1 N) (fun j : Fin k ↦ 1 + j.1 * d) := by
    refine ⟨fun j ↦ ⟨Nat.le_add_right 1 _, ?_⟩, (isDiffsequence_one_add_mul hdD hd0 k).strictMono,
      (isDiffsequence_one_add_mul hdD hd0 k).2.2⟩
    have hjle : j.1 ≤ k - 1 := Nat.le_sub_one_of_lt j.2
    have hmul : j.1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hjle
    exact le_trans (Nat.add_le_add_left hmul 1) hN
  exact ⟨0, fun j ↦ 1 + j.1 * d, hseq, fun _ ↦ Subsingleton.elim _ _⟩

/-- Nonemptiness of `diffseqRamseySet D k 1` whenever `(D ∩ Set.Ioi 0).Nonempty`. -/
theorem nonempty_diffseqRamseySet_one_color {D : Set ℕ} (hD : (D ∩ Set.Ioi 0).Nonempty) (k : ℕ) :
    (diffseqRamseySet D k 1).Nonempty :=
  ⟨1 + (k - 1) * sInf (D ∩ Set.Ioi 0), Nat.le_add_right 1 _,
    diffseqArrow_one_color_of_le hD le_rfl⟩

/-- Exact one-color diffsequence Ramsey number formula
`Δ(D, k; 1) = 1 + (k - 1) * min(D ∩ Set.Ioi 0)` for `k ≥ 1` and `(D ∩ Set.Ioi 0).Nonempty`. -/
theorem diffseqRamseyNumber_one_color {D : Set ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hD : (D ∩ Set.Ioi 0).Nonempty) :
    diffseqRamseyNumber D k 1 = 1 + (k - 1) * sInf (D ∩ Set.Ioi 0) := by
  apply le_antisymm
  · exact diffseqRamseyNumber_le (Nat.le_add_right 1 _)
      (diffseqArrow_one_color_of_le hD le_rfl)
  · have hne := nonempty_diffseqRamseySet_one_color hD k
    obtain ⟨_, a, ha, _⟩ := diffseqArrow_diffseqRamseyNumber hne (fun _ ↦ 0)
    have hbound := one_add_mul_le_of_isDiffsequence ha (fun _ hx ↦ hx.1)
      (d := sInf (D ∩ Set.Ioi 0)) (fun _ hxD hx0 ↦ Nat.sInf_le ⟨hxD, hx0⟩) (k - 1) (by omega)
    exact le_trans hbound (ha.mem ⟨k - 1, by omega⟩).2

/-- Universal length lower bound `k ≤ Δ(D, k; r)` whenever `1 ≤ k`, `1 ≤ r`, and
`diffseqRamseySet D k r` is nonempty. -/
theorem le_diffseqRamseyNumber {D : Set ℕ} {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hne : (diffseqRamseySet D k r).Nonempty) :
    k ≤ diffseqRamseyNumber D k r := by
  obtain ⟨_, a, ha, _⟩ := diffseqArrow_diffseqRamseyNumber hne (fun _ ↦ ⟨0, hr⟩)
  have hbound := one_add_mul_le_of_isDiffsequence ha (fun _ hx ↦ hx.1)
    (fun _ _ hx0 ↦ hx0) (k - 1) (by omega)
  have hlast := (ha.mem ⟨k - 1, by omega⟩).2
  rw [Nat.mul_one] at hbound
  omega

/-- Nonemptiness of `diffseqRamseySet D k r` for `k ≥ 2` and `r ≥ 1` forces
`(D ∩ Set.Ioi 0).Nonempty`. -/
theorem nonempty_inter_Ioi_of_nonempty_diffseqRamseySet {D : Set ℕ} {k r : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hne : (diffseqRamseySet D k r).Nonempty) :
    (D ∩ Set.Ioi 0).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : Disjoint D (Set.Ioi 0) := Set.disjoint_iff_inter_eq_empty.mpr hemp
  obtain ⟨N, _, harrow⟩ := hne
  exact not_diffseqArrow_of_disjoint_Ioi hdisj hk hr harrow

/-- Minimum-gap lower bound `1 + (k - 1) * min(D ∩ Set.Ioi 0) ≤ Δ(D, k; r)` whenever `k ≥ 2`,
`r ≥ 1`, and `diffseqRamseySet D k r` is nonempty. -/
theorem one_add_mul_sInf_le_diffseqRamseyNumber {D : Set ℕ} {k r : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hne : (diffseqRamseySet D k r).Nonempty) :
    1 + (k - 1) * sInf (D ∩ Set.Ioi 0) ≤ diffseqRamseyNumber D k r := by
  have hD := nonempty_inter_Ioi_of_nonempty_diffseqRamseySet hk hr hne
  calc
    1 + (k - 1) * sInf (D ∩ Set.Ioi 0) = diffseqRamseyNumber D k 1 :=
      (diffseqRamseyNumber_one_color (by omega) hD).symm
    _ ≤ diffseqRamseyNumber D k r := diffseqRamseyNumber_mono_colors hr hne

/-- Concrete negative accessibility witness: the empty difference set is not `1`-accessible. -/
theorem not_isAccessible_empty_one : ¬ IsAccessible (∅ : Set ℕ) 1 := by
  rw [isAccessible_one_iff]
  simp

/-- Concrete positive finitary arrow witness: `DiffseqArrow {2} 5 3 1`. -/
theorem diffseqArrow_singleton_two_five_three_one : DiffseqArrow {2} 5 3 1 := by
  have hD : ({2} ∩ Set.Ioi 0 : Set ℕ).Nonempty := ⟨2, by simp⟩
  refine diffseqArrow_one_color_of_le hD ?_
  have hsInf : sInf ({2} ∩ Set.Ioi 0 : Set ℕ) = 2 := by
    have heq : ({2} ∩ Set.Ioi 0 : Set ℕ) = {2} := by ext x; simp
    rw [heq]
    exact csInf_singleton 2
  rw [hsInf]

/-- Concrete negative finitary arrow witness: `¬ DiffseqArrow {2} 4 3 1`. -/
theorem not_diffseqArrow_singleton_two_four_three_one : ¬ DiffseqArrow {2} 4 3 1 := by
  refine not_diffseqArrow_of_coloring (fun _ ↦ 0) ?_
  rw [hasMonoDiffsequence_nat_iff (c := fun _ ↦ (0 : Fin 1))]
  rintro ⟨_, a, ha, _⟩
  have hd : ∀ x ∈ ({2} : Set ℕ), 0 < x → 2 ≤ x := by
    intro x hx _; rw [Set.mem_singleton_iff] at hx; omega
  have hbound := one_add_mul_le_of_isDiffsequence ha (fun _ hx ↦ hx.1) hd 2 (by omega)
  have hlast := (ha.mem ⟨2, by omega⟩).2
  omega

/-- Concrete exact diffsequence Ramsey number witness: `Δ({2}, 3; 1) = 5`. -/
theorem diffseqRamseyNumber_singleton_two_three_one : diffseqRamseyNumber {2} 3 1 = 5 := by
  have hD : ({2} ∩ Set.Ioi 0 : Set ℕ).Nonempty := ⟨2, by simp⟩
  rw [diffseqRamseyNumber_one_color (by omega) hD]
  have heq : ({2} ∩ Set.Ioi 0 : Set ℕ) = {2} := by ext x; simp
  rw [heq, csInf_singleton 2]

end DegenerateAndLowerBounds

end PaperLib.Combinatorics
