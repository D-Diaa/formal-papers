module

public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.ArchimedeanDigammaPositivity
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.ZeroFreeWidth
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.QuadraticSubfieldDescent
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.StarkResidueTower
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.EffectiveBrauerLower

/-!
# Stark's Exceptional Zero Theorem, Unconditional Quadratic Descent, and Effective Brauer–Siegel

For an algebraic number field `L` of degree `[L : ℚ]` and discriminant `d_L = NumberField.discr L`,
this headline module unifies the five Stage-1 Stark components—archimedean digamma negativity,
single-point Hadamard positivity up to `6 - 4 * √2`, Aramata–Brauer–Heilbronn–Stark quadratic
subfield descent, degree-scaled quadratic zero-gap tower bounds, and effective Siegel–Lang residue
envelopes—into the complete unconditional synthesis of H. M. Stark (1974), *Some effective cases of
the Brauer–Siegel theorem*, Invent. Math. 23, 135–152, proved under standard Lean axioms:

1. **Stark thresholds, canonical exceptional real-zero finsets, and complex Stark box**
   (`\label{subsec:sez-thresholds-zeros}`):
   - Defines `starkExceptionalThreshold L = 1 - 1 / (4 * log |d_L|)`,
     `starkExceptionalOptimalThreshold L = 1 - (6 - 4 * √2) / log |d_L|`, the canonical finite
     exceptional real-zero sets `starkExceptionalZeros L : Finset ℝ` and
     `starkExceptionalOptimalZeros L : Finset ℝ` (via subsingleton finiteness), and the complex
     Stark box `starkExceptionalBox L : Set ℂ`.
   - Proves the strict Minkowski window chain
     `0 < 1 - 1 / [L : ℚ] < starkExceptionalOptimalThreshold L < starkExceptionalThreshold L < 1`,
     exact membership equivalences, `starkExceptionalZeros L ⊆ starkExceptionalOptimalZeros L`, and
     `(starkExceptionalZeros L).card ≤ 1`, `(starkExceptionalOptimalZeros L).card ≤ 1` for all `L`.
2. **Stark's Theorem 1: unconditional simplicity, uniqueness, box zero-freeness, and repulsion**
   (`\label{subsec:sez-theorem-one}`):
   - For every number field `L` with `1 < [L : ℚ]` (no Galois assumption!), proves that any real
     zero `β` of `dedekindZetaCont L` in `[starkExceptionalOptimalThreshold L, 1)` (hence in
     `[starkExceptionalThreshold L, 1)`) is unique and automatically simple across all three
     analytic formulations (`heckeZeroMult 1 β = 1`,
     `meromorphicOrderAt (dedekindZetaMulSubOne L) β = 1`,
     `meromorphicOrderAt (dedekindZetaCont L) β = 1`, and `deriv (dedekindZetaCont L) β ≠ 0`),
     that `dedekindZetaCont L` has zero non-real zeros in `starkExceptionalBox L`, and that any real
     zero `β₀ = 1 - δ / log |d_L|` repels every other real zero `β' ∈ [1 / 2, 1)` both
     algebraically (`(1 - δ) / (1 + 3 * δ) / log |d_L| < 1 - β'`) and logarithmically.
3. **Unconditional Galois quadratic subfield induction and Stark's Lemma 8**
   (`\label{subsec:sez-quadratic-descent}`):
   - Closes the simplicity loop: combining automatic Hadamard simplicity on
     `[starkExceptionalOptimalThreshold L, 1)` with Heilbronn–Stark character induction proves
     unconditionally for Galois `L / ℚ` (with zero simplicity hypotheses!) that any real zero `β`
     of `dedekindZetaCont L` in `[starkExceptionalOptimalThreshold L, 1)` forces `Even [L : ℚ]`,
     descends to a **unique** quadratic intermediate field `F : IntermediateField ℚ L` satisfying
     `∀ K, dedekindZetaCont K β = 0 ↔ F ≤ K` and `|d_F|^([L : ℚ] / 2) ∣ |d_L|`, and obeys both
     `(1 / 5600000) * |d_L|^(-2 / [L : ℚ]) ≤ 1 - β` and
     `exp(-840000350 * log |d_L| / [L : ℚ]) ≤ 1 - β`.
   - Proves Stark's Lemma 8 unconditionally for arbitrary subfields `K ≤ L`, algebra embeddings
     `K → L`, and normal closures `N` of arbitrary non-Galois number fields `K`.
4. **Sharpened odd-degree / quadratic-free zero-free regions and effective Brauer–Siegel bounds**
   (`\label{subsec:sez-effective-brauer-siegel}`):
   - Proves that every quadratic-free (in particular, odd-degree) Galois extension `L / ℚ` has
     **zero** real zeros of `dedekindZetaCont L` in the full `[starkExceptionalOptimalThreshold L,
     1)` and `[starkExceptionalThreshold L, 1)` windows, `starkExceptionalZeros L = ∅`, and
     `starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L`.
   - Defines `starkExceptionalGaloisLower L` and proves unconditional residue lower bounds and
     effective `|starkBrauerClassRegRatio L - 1| ≤ 3 * ε` theorems across Galois extensions,
     odd-degree Galois extensions, and Galois towers with bounded quadratic subfield discriminants.
5. **Concrete arithmetic witnesses, biquadratic zero disjointness, and sharpness**
   (`\label{subsec:sez-witnesses-sharpness}`):
   - Concrete witnesses on `ℚ`, `CyclotomicField 4 ℚ` (`ℚ(i)`), and `QuadraticAlgebra ℚ (-5) 0`
     (`ℚ(√-5)`), pairwise zero disjointness among the three quadratic subfields of a biquadratic
     field on `[starkExceptionalOptimalThreshold L, 1)`, unramified tower window escape, and exact
     `6 - 4 * √2` positivity threshold sharpness.

## References

* H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152, Lemmas 3, 4, 8 and Theorems 1, 2.
* J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*,
  Algebraic Number Fields (Durham Symp.), Academic Press (1977), 409–464.
-/

open Complex Filter Metric NumberField NumberField.BrauerSiegel NumberField.Hecke
open NumberField.InfinitePlace Set TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions Topology
open scoped ComplexConjugate NumberField

namespace NumberField.StarkLagarias

@[expose] public section

noncomputable section

universe u v

/-! ### Part 1: Stark Thresholds, Canonical Exceptional Zero Finsets, and Complex Stark Box -/

/-- Stark's standard logarithmic real zero-free threshold `1 - 1 / (4 * log |d_L|)`. -/
def starkExceptionalThreshold (L : Type u) [Field L] [NumberField L] : ℝ :=
  1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))

/-- Definitional formula for `starkExceptionalThreshold`. -/
theorem starkExceptional_threshold_def (L : Type u) [Field L] [NumberField L] :
    starkExceptionalThreshold L =
      1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) :=
  rfl

/-- Over `ℚ`, `|d_ℚ| = 1` and `log |d_ℚ| = 0`, so `starkExceptionalThreshold ℚ = 1`. -/
@[simp]
theorem starkExceptional_threshold_rat : starkExceptionalThreshold ℚ = 1 := by
  simp [starkExceptionalThreshold]

/-- Stark's optimal single-point Hadamard real zero-free threshold
`1 - (6 - 4 * √2) / log |d_L|`. -/
def starkExceptionalOptimalThreshold (L : Type u) [Field L] [NumberField L] : ℝ :=
  1 - (6 - 4 * Real.sqrt 2) / Real.log ((NumberField.discr L).natAbs : ℝ)

/-- Definitional formula for `starkExceptionalOptimalThreshold`. -/
theorem starkExceptional_optimalThreshold_def (L : Type u) [Field L] [NumberField L] :
    starkExceptionalOptimalThreshold L =
      1 - (6 - 4 * Real.sqrt 2) / Real.log ((NumberField.discr L).natAbs : ℝ) :=
  rfl

/-- Over `ℚ`, `|d_ℚ| = 1` and `log |d_ℚ| = 0`, so `starkExceptionalOptimalThreshold ℚ = 1`. -/
@[simp]
theorem starkExceptional_optimalThreshold_rat : starkExceptionalOptimalThreshold ℚ = 1 := by
  simp [starkExceptionalOptimalThreshold]

/-- `starkExceptionalThreshold L` agrees identically with `1 - starkBrauerRadius L`. -/
theorem starkExceptional_threshold_eq_sub_radius (L : Type u) [Field L] [NumberField L] :
    starkExceptionalThreshold L = 1 - starkBrauerRadius L := by
  rw [starkExceptional_threshold_def, starkBrauer_radius_def]

/-- `starkExceptionalOptimalThreshold L` agrees with `1 - starkWidthThresh / log |d_L|`. -/
theorem starkExceptional_optimalThreshold_eq_sub_thresh (L : Type u) [Field L] [NumberField L] :
    starkExceptionalOptimalThreshold L =
      1 - starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ) := by
  rw [starkExceptional_optimalThreshold_def, starkWidth_thresh_def]

private theorem discr_eq_one_of_finrank_le_one {L : Type u} [Field L] [NumberField L]
    (hle : Module.finrank ℚ L ≤ 1) :
    NumberField.discr L = 1 := by
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hn1 : Module.finrank ℚ L = 1 := by omega
  have hinj : Function.Injective (algebraMap ℚ L) := (algebraMap ℚ L).injective
  have hbij : Function.Bijective (algebraMap ℚ L) := by
    refine ⟨hinj, ?_⟩
    change Function.Surjective (Algebra.linearMap ℚ L)
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      ((LinearMap.finrank_range_of_inj hinj).trans (by rw [Module.finrank_self, hn1]))
  let e : ℚ ≃ₐ[ℚ] L := AlgEquiv.ofBijective (Algebra.ofId ℚ L) hbij
  rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e, NumberField.discr_rat]

/-- **Strict Minkowski window ordering**: for every number field `L` with `1 < [L : ℚ]`,
`0 < 1 - 1 / [L : ℚ] < starkExceptionalOptimalThreshold L < starkExceptionalThreshold L < 1`
and `3 / 4 < starkExceptionalThreshold L`. -/
theorem starkExceptional_window_strict_chain (L : Type u) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) :
    0 < 1 - 1 / (Module.finrank ℚ L : ℝ) ∧
      1 - 1 / (Module.finrank ℚ L : ℝ) < starkExceptionalOptimalThreshold L ∧
      starkExceptionalOptimalThreshold L < starkExceptionalThreshold L ∧
      starkExceptionalThreshold L < 1 ∧
      3 / 4 < starkExceptionalThreshold L := by
  have hlog1 : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) := zero_lt_one.trans hlog1
  have hn_gt1 : (1 : ℝ) < (Module.finrank ℚ L : ℝ) := by exact_mod_cast hL
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := zero_lt_one.trans hn_gt1
  have hinv_lt1 : 1 / (Module.finrank ℚ L : ℝ) < 1 := (div_lt_one hn_pos).mpr hn_gt1
  have hopt_gt : 1 - 1 / (Module.finrank ℚ L : ℝ) < starkExceptionalOptimalThreshold L := by
    rw [starkExceptional_optimalThreshold_eq_sub_thresh]
    exact starkWidth_one_sub_inv_finrank_lt_thresh_log_discr L hL
  have htb := starkWidth_thresh_bounds
  have hquarter_lt_thresh : (1 / 4 : ℝ) < 6 - 4 * Real.sqrt 2 := by
    rw [← starkWidth_thresh_def]
    linarith [htb.1, htb.2.1]
  have hdiv_lt :
      1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) <
        (6 - 4 * Real.sqrt 2) / Real.log ((NumberField.discr L).natAbs : ℝ) := by
    have hrew : 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) =
        (1 / 4 : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) := by ring
    rw [hrew]
    exact div_lt_div_of_pos_right hquarter_lt_thresh hlog_pos
  have hrad_pos := starkBrauer_radius_pos L hL
  have hrad_lt := starkBrauer_radius_lt_quarter L hL
  rw [starkExceptional_threshold_eq_sub_radius]
  refine ⟨by linarith, hopt_gt, ?_, by linarith, by linarith⟩
  rw [starkExceptional_optimalThreshold_def, starkBrauer_radius_def]
  linarith

private theorem one_lt_finrank_and_Ioo_of_mem_optimal {L : Type u} [Field L] [NumberField L]
    {β : ℝ} (hβ : β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1) :
    1 < Module.finrank ℚ L ∧ 0 < β ∧ β < 1 := by
  have hL : 1 < Module.finrank ℚ L := by
    by_contra hle
    have hdiscr := discr_eq_one_of_finrank_le_one (Nat.le_of_not_lt hle)
    have hlo := hβ.1
    rw [starkExceptional_optimalThreshold_def, hdiscr] at hlo
    norm_num at hlo
    linarith [hβ.2]
  obtain ⟨h0, h1, _, _, _⟩ := starkExceptional_window_strict_chain L hL
  exact ⟨hL, (h0.trans h1).trans_le hβ.1, hβ.2⟩

private theorem one_lt_finrank_and_mem_optimal_of_mem_threshold
    {L : Type u} [Field L] [NumberField L]
    {β : ℝ} (hβ : β ∈ Set.Ico (starkExceptionalThreshold L) 1) :
    1 < Module.finrank ℚ L ∧ β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1 ∧
      0 < β ∧ β < 1 := by
  have hL : 1 < Module.finrank ℚ L := by
    by_contra hle
    have hdiscr := discr_eq_one_of_finrank_le_one (Nat.le_of_not_lt hle)
    have hlo := hβ.1
    rw [starkExceptional_threshold_def, hdiscr] at hlo
    norm_num at hlo
    linarith [hβ.2]
  obtain ⟨h0, h1, h2, _, _⟩ := starkExceptional_window_strict_chain L hL
  have hmem_opt : β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1 :=
    ⟨h2.le.trans hβ.1, hβ.2⟩
  exact ⟨hL, hmem_opt, ((h0.trans h1).trans h2).trans_le hβ.1, hβ.2⟩

/-- Subsingleton property of real zeros of `dedekindZetaCont L` in the optimal Hadamard window
`[starkExceptionalOptimalThreshold L, 1)`. -/
theorem starkExceptional_subsingleton_optimalZeroSet (L : Type u) [Field L] [NumberField L] :
    ({β : ℝ | β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1 ∧
      dedekindZetaCont L (β : ℂ) = 0}).Subsingleton := by
  intro β₁ h₁ β₂ h₂
  obtain ⟨hL, hβ₁0, hβ₁1⟩ := one_lt_finrank_and_Ioo_of_mem_optimal h₁.1
  obtain ⟨_, hβ₂0, hβ₂1⟩ := one_lt_finrank_and_Ioo_of_mem_optimal h₂.1
  have hm₁ : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) ≠ 0 :=
    (starkBrauer_real_zero_iff_heckeZeroMult L hβ₁0 hβ₁1).mp h₁.2
  have hm₂ : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₂ : ℂ) ≠ 0 :=
    (starkBrauer_real_zero_iff_heckeZeroMult L hβ₂0 hβ₂1).mp h₂.2
  have hmem₁ : β₁ ∈ Set.Ico
      (1 - starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ)) 1 := by
    rw [← starkExceptional_optimalThreshold_eq_sub_thresh]
    exact h₁.1
  have hmem₂ : β₂ ∈ Set.Ico
      (1 - starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ)) 1 := by
    rw [← starkExceptional_optimalThreshold_eq_sub_thresh]
    exact h₂.1
  exact starkWidth_real_zero_unique (starkWidth_hadamardBound_heckeZeroMult_one L hL)
    starkWidth_thresh_pos.le le_rfl hmem₁ hm₁ hmem₂ hm₂

/-- Subsingleton property of real zeros of `dedekindZetaCont L` in the Stark window
`[starkExceptionalThreshold L, 1)`. -/
theorem starkExceptional_subsingleton_thresholdZeroSet (L : Type u) [Field L] [NumberField L] :
    ({β : ℝ | β ∈ Set.Ico (starkExceptionalThreshold L) 1 ∧
      dedekindZetaCont L (β : ℂ) = 0}).Subsingleton := by
  intro β₁ h₁ β₂ h₂
  obtain ⟨_, hopt₁, _, _⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold h₁.1
  obtain ⟨_, hopt₂, _, _⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold h₂.1
  exact starkExceptional_subsingleton_optimalZeroSet L ⟨hopt₁, h₁.2⟩ ⟨hopt₂, h₂.2⟩

/-- Canonical finite set of Stark exceptional real zeros of `dedekindZetaCont L` in
`[starkExceptionalThreshold L, 1) = [1 - 1 / (4 * log |d_L|), 1)`. -/
def starkExceptionalZeros (L : Type u) [Field L] [NumberField L] : Finset ℝ :=
  (starkExceptional_subsingleton_thresholdZeroSet L).finite.toFinset

/-- Canonical finite set of real zeros of `dedekindZetaCont L` in the optimal single-point Hadamard
window `[starkExceptionalOptimalThreshold L, 1) = [1 - (6 - 4 * √2) / log |d_L|, 1)`. -/
def starkExceptionalOptimalZeros (L : Type u) [Field L] [NumberField L] : Finset ℝ :=
  (starkExceptional_subsingleton_optimalZeroSet L).finite.toFinset

/-- Exact membership characterization of `starkExceptionalZeros L`. -/
theorem starkExceptional_mem_zeros_iff {L : Type u} [Field L] [NumberField L] {β : ℝ} :
    β ∈ starkExceptionalZeros L ↔
      β ∈ Set.Ico (starkExceptionalThreshold L) 1 ∧ dedekindZetaCont L (β : ℂ) = 0 := by
  simp [starkExceptionalZeros]

/-- Exact membership characterization of `starkExceptionalOptimalZeros L`. -/
theorem starkExceptional_mem_optimalZeros_iff {L : Type u} [Field L] [NumberField L] {β : ℝ} :
    β ∈ starkExceptionalOptimalZeros L ↔
      β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1 ∧ dedekindZetaCont L (β : ℂ) = 0 := by
  simp [starkExceptionalOptimalZeros]

/-- Over `ℚ`, `starkExceptionalZeros ℚ = ∅`. -/
@[simp]
theorem starkExceptional_zeros_rat : starkExceptionalZeros ℚ = ∅ := by
  ext β
  simp [starkExceptional_mem_zeros_iff]

/-- Over `ℚ`, `starkExceptionalOptimalZeros ℚ = ∅`. -/
@[simp]
theorem starkExceptional_optimalZeros_rat : starkExceptionalOptimalZeros ℚ = ∅ := by
  ext β
  simp [starkExceptional_mem_optimalZeros_iff]

/-- Every Stark exceptional zero in `[1 - 1 / (4 * log |d_L|), 1)` lies in the optimal Hadamard
exceptional zero set `[1 - (6 - 4 * √2) / log |d_L|, 1)`. -/
theorem starkExceptional_zeros_subset_optimalZeros (L : Type u) [Field L] [NumberField L] :
    starkExceptionalZeros L ⊆ starkExceptionalOptimalZeros L := by
  intro β hβ
  rw [starkExceptional_mem_zeros_iff] at hβ
  obtain ⟨_, hopt, _, _⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold hβ.1
  exact starkExceptional_mem_optimalZeros_iff.mpr ⟨hopt, hβ.2⟩

/-- For every number field `L`, `(starkExceptionalZeros L).card ≤ 1`. -/
theorem starkExceptional_card_zeros_le_one (L : Type u) [Field L] [NumberField L] :
    (starkExceptionalZeros L).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun β₁ h₁ β₂ h₂ ↦ ?_
  exact starkExceptional_subsingleton_thresholdZeroSet L
    (starkExceptional_mem_zeros_iff.mp h₁) (starkExceptional_mem_zeros_iff.mp h₂)

/-- For every number field `L`, `(starkExceptionalOptimalZeros L).card ≤ 1`. -/
theorem starkExceptional_card_optimalZeros_le_one (L : Type u) [Field L] [NumberField L] :
    (starkExceptionalOptimalZeros L).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun β₁ h₁ β₂ h₂ ↦ ?_
  exact starkExceptional_subsingleton_optimalZeroSet L
    (starkExceptional_mem_optimalZeros_iff.mp h₁) (starkExceptional_mem_optimalZeros_iff.mp h₂)

/-- `starkExceptionalZeros L` is empty if and only if `dedekindZetaCont L` has no real zero in
`Set.Ico (starkExceptionalThreshold L) 1`. -/
theorem starkExceptional_zeros_eq_empty_iff (L : Type u) [Field L] [NumberField L] :
    starkExceptionalZeros L = ∅ ↔
      ∀ β ∈ Set.Ico (starkExceptionalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h β hβ hζ
    exact h β (starkExceptional_mem_zeros_iff.mpr ⟨hβ, hζ⟩)
  · intro h β hmem
    obtain ⟨hβ, hζ⟩ := starkExceptional_mem_zeros_iff.mp hmem
    exact h β hβ hζ

/-- `starkExceptionalOptimalZeros L` is empty if and only if `dedekindZetaCont L` has no real zero
in `Set.Ico (starkExceptionalOptimalThreshold L) 1`. -/
theorem starkExceptional_optimalZeros_eq_empty_iff (L : Type u) [Field L] [NumberField L] :
    starkExceptionalOptimalZeros L = ∅ ↔
      ∀ β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h β hβ hζ
    exact h β (starkExceptional_mem_optimalZeros_iff.mpr ⟨hβ, hζ⟩)
  · intro h β hmem
    obtain ⟨hβ, hζ⟩ := starkExceptional_mem_optimalZeros_iff.mp hmem
    exact h β hβ hζ

/-- Stark's complex zero-exclusion box near `s = 1`:
`{s : ℂ | 1 - s.re ≤ 1 / (8 * log |d_L|) ∧ |s.im| ≤ 1 / (4 * log |d_L|)}`. -/
def starkExceptionalBox (L : Type u) [Field L] [NumberField L] : Set ℂ :=
  {s : ℂ | 1 - s.re ≤ 1 / (8 * Real.log ((NumberField.discr L).natAbs : ℝ)) ∧
    |s.im| ≤ 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))}

/-! ### Part 2: Stark's Theorem 1 — Simplicity, Uniqueness, Box Zero-Freeness, and Repulsion -/

/-- On `{s : ℂ | 0 < s.re ∧ s ≠ 1}`, `dedekindZetaCont L s = 0` is equivalent to
`heckeZeroMult (1 : PrimitiveRayClassCharacter L) s ≠ 0`. -/
theorem starkExceptional_zeta_zero_iff_heckeZeroMult (L : Type u) [Field L] [NumberField L]
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaCont L s = 0 ↔
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) s ≠ 0 :=
  (starkBrauer_heckeZeroMult_one_ne_zero_iff_dedekindZetaCont L hs hs1).symm

/-- In the open critical strip `0 < ρ.re < 1`, meromorphic order `1` of `dedekindZetaMulSubOne L`,
meromorphic order `1` of `dedekindZetaCont L`, and `heckeZeroMult 1 ρ = 1` all coincide. -/
theorem starkExceptional_meromorphicOrder_eq_one_iff_heckeZeroMult
    (L : Type u) [Field L] [NumberField L] {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    (meromorphicOrderAt (dedekindZetaMulSubOne L) ρ = 1 ↔
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 1) ∧
    (meromorphicOrderAt (dedekindZetaCont L) ρ = 1 ↔
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 1) := by
  refine ⟨starkDigamma_meromorphicOrderAt_dedekindZetaMulSubOne_eq_one_iff hρ0 hρ1, ?_⟩
  rw [starkDigamma_meromorphicOrderAt_dedekindZetaCont hρ0 hρ1]
  norm_cast

/-- In the open critical strip `0 < ρ.re < 1`, if `meromorphicOrderAt (dedekindZetaMulSubOne L) ρ
= 1`, then `dedekindZetaCont L ρ = 0` and `deriv (dedekindZetaCont L) ρ ≠ 0`. -/
theorem starkExceptional_deriv_ne_zero_of_meromorphicOrder_eq_one
    (L : Type u) [Field L] [NumberField L] {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hord : meromorphicOrderAt (dedekindZetaMulSubOne L) ρ = 1) :
    dedekindZetaCont L ρ = 0 ∧ deriv (dedekindZetaCont L) ρ ≠ 0 := by
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hρ1
    exact lt_irrefl 1 hρ1
  have hm1 : heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 1 :=
    (starkDigamma_meromorphicOrderAt_dedekindZetaMulSubOne_eq_one_iff hρ0 hρ1).mp hord
  have hz0 : dedekindZetaCont L ρ = 0 :=
    (starkExceptional_zeta_zero_iff_heckeZeroMult L hρ0 hne1).mpr (by omega)
  have hana : AnalyticAt ℂ (dedekindZetaCont L) ρ :=
    analyticOnNhd_dedekindZetaCont_re_pos_ne_one (K := L) ρ ⟨hρ0, hne1⟩
  have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z ≠ 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : dedekindZetaCont L =ᶠ[𝓝 ρ] heckeL (1 : PrimitiveRayClassCharacter L) := by
    filter_upwards [hopen.mem_nhds ⟨hρ0, hne1⟩] with z hz
    exact starkDigamma_dedekindZetaCont_eq_heckeL_one hz.1 hz.2
  have ha1 : analyticOrderAt (dedekindZetaCont L) ρ = 1 := by
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_heckeL_eq_heckeZeroMult (1 : PrimitiveRayClassCharacter L) hρ0 hρ1,
      hm1, Nat.cast_one]
  have hd_add : analyticOrderAt (deriv (dedekindZetaCont L)) ρ + 1 = 1 := by
    simpa [hz0, sub_zero, ha1] using hana.analyticOrderAt_deriv_add_one
  have hd0 : analyticOrderAt (deriv (dedekindZetaCont L)) ρ = 0 := by
    simpa using hd_add
  exact ⟨hz0, hana.deriv.analyticOrderAt_eq_zero.mp hd0⟩

/-- **Stark's Theorem 1a (Unconditional Simplicity up to `6 - 4 * √2`)**: for EVERY number field
`L` (no Galois assumption!), any real zero `β ∈ [starkExceptionalOptimalThreshold L, 1)` of
`dedekindZetaCont L` is automatically simple across all analytic formulations. -/
theorem starkExceptional_optimal_zero_simple (L : Type u) [Field L] [NumberField L] {β : ℝ}
    (hβ : β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1)
    (hζ : dedekindZetaCont L (β : ℂ) = 0) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) = 1 ∧
      meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 ∧
      meromorphicOrderAt (dedekindZetaCont L) (β : ℂ) = 1 ∧
      deriv (dedekindZetaCont L) (β : ℂ) ≠ 0 := by
  obtain ⟨hL, hβ0, hβ1⟩ := one_lt_finrank_and_Ioo_of_mem_optimal hβ
  have hρ0 : 0 < (β : ℂ).re := by simpa using hβ0
  have hρ1 : (β : ℂ).re < 1 := by simpa using hβ1
  have hm_ne : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) ≠ 0 :=
    (starkBrauer_real_zero_iff_heckeZeroMult L hβ0 hβ1).mp hζ
  have hmem : β ∈ Set.Ico
      (1 - starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ)) 1 := by
    rwa [← starkExceptional_optimalThreshold_eq_sub_thresh]
  have hm1 : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) = 1 :=
    starkWidth_real_zero_simple (starkWidth_hadamardBound_heckeZeroMult_one L hL)
      starkWidth_thresh_pos.le le_rfl hmem hm_ne
  obtain ⟨hiff_mul, hiff_cont⟩ :=
    starkExceptional_meromorphicOrder_eq_one_iff_heckeZeroMult L hρ0 hρ1
  have hord_mul : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 := hiff_mul.mpr hm1
  have hord_cont : meromorphicOrderAt (dedekindZetaCont L) (β : ℂ) = 1 := hiff_cont.mpr hm1
  have hderiv := (starkExceptional_deriv_ne_zero_of_meromorphicOrder_eq_one L hρ0 hρ1 hord_mul).2
  exact ⟨hm1, hord_mul, hord_cont, hderiv⟩

/-- **Stark's Theorem 1b (Unconditional Uniqueness up to `6 - 4 * √2`)**: for EVERY number field
`L`, `dedekindZetaCont L` has at most one real zero in `[starkExceptionalOptimalThreshold L, 1)`. -/
theorem starkExceptional_optimal_zero_unique (L : Type u) [Field L] [NumberField L] {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1)
    (hζ₁ : dedekindZetaCont L (β₁ : ℂ) = 0)
    (hβ₂ : β₂ ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1)
    (hζ₂ : dedekindZetaCont L (β₂ : ℂ) = 0) :
    β₁ = β₂ :=
  starkExceptional_subsingleton_optimalZeroSet L ⟨hβ₁, hζ₁⟩ ⟨hβ₂, hζ₂⟩

/-- **Stark's Theorem 1c (Unconditional Simplicity on `[1 - 1 / (4 * log |d_L|), 1)`)**: every
real zero `β ∈ [starkExceptionalThreshold L, 1)` of `dedekindZetaCont L` is simple. -/
theorem starkExceptional_zero_simple (L : Type u) [Field L] [NumberField L] {β : ℝ}
    (hβ : β ∈ Set.Ico (starkExceptionalThreshold L) 1)
    (hζ : dedekindZetaCont L (β : ℂ) = 0) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) = 1 ∧
      meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 ∧
      meromorphicOrderAt (dedekindZetaCont L) (β : ℂ) = 1 ∧
      deriv (dedekindZetaCont L) (β : ℂ) ≠ 0 := by
  obtain ⟨_, hopt, _, _⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold hβ
  exact starkExceptional_optimal_zero_simple L hopt hζ

/-- **Stark's Theorem 1d (Unconditional Uniqueness on `[1 - 1 / (4 * log |d_L|), 1)`)**: any two
real zeros of `dedekindZetaCont L` in `[starkExceptionalThreshold L, 1)` coincide. -/
theorem starkExceptional_zero_unique (L : Type u) [Field L] [NumberField L] {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Set.Ico (starkExceptionalThreshold L) 1)
    (hζ₁ : dedekindZetaCont L (β₁ : ℂ) = 0)
    (hβ₂ : β₂ ∈ Set.Ico (starkExceptionalThreshold L) 1)
    (hζ₂ : dedekindZetaCont L (β₂ : ℂ) = 0) :
    β₁ = β₂ :=
  starkExceptional_subsingleton_thresholdZeroSet L ⟨hβ₁, hζ₁⟩ ⟨hβ₂, hζ₂⟩

/-- **Stark's Complex-Box Non-Real Zero Exclusion**: for every number field `L` with
`1 < [L : ℚ]`, no non-real `s ∈ starkExceptionalBox L` (`s.im ≠ 0`) satisfies
`dedekindZetaCont L s = 0`. -/
theorem starkExceptional_box_nonreal_ne_zero (L : Type u) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {s : ℂ} (hs : s ∈ starkExceptionalBox L) (him : s.im ≠ 0) :
    dedekindZetaCont L s ≠ 0 := by
  intro hζ
  have hlog1 : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hdiv_lt : 1 / (8 * Real.log ((NumberField.discr L).natAbs : ℝ)) < 1 / 8 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hre_pos : 0 < s.re := by
    linarith [hs.1]
  have hs_ne1 : s ≠ 1 := by
    intro h1
    rw [h1, Complex.one_im] at him
    exact him rfl
  have hm : heckeZeroMult (1 : PrimitiveRayClassCharacter L) s ≠ 0 :=
    (starkExceptional_zeta_zero_iff_heckeZeroMult L hre_pos hs_ne1).mp hζ
  exact starkWidth_heckeZeroMult_not_mem_complex_box L hL hm him hs

/-- **Complete Zero Characterization in `starkExceptionalBox L`**: for `1 < [L : ℚ]` and any
`s ∈ starkExceptionalBox L` with `s ≠ 1`, `dedekindZetaCont L s = 0` holds if and only if
`s.im = 0` and `s.re ∈ starkExceptionalZeros L`. -/
theorem starkExceptional_box_zero_iff_mem_zeros (L : Type u) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {s : ℂ} (hs : s ∈ starkExceptionalBox L) (hs1 : s ≠ 1) :
    dedekindZetaCont L s = 0 ↔ s.im = 0 ∧ s.re ∈ starkExceptionalZeros L := by
  constructor
  · intro hζ
    have him0 : s.im = 0 := by
      by_contra him
      exact starkExceptional_box_nonreal_ne_zero L hL hs him hζ
    have hs_eq : (s.re : ℂ) = s := Complex.ext (by simp) (by simpa using him0.symm)
    have hlog1 : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
      one_lt_log_natAbs_discr_of_one_lt_finrank hL
    have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) := zero_lt_one.trans hlog1
    have hdiv_lt : 1 / (8 * Real.log ((NumberField.discr L).natAbs : ℝ)) < 1 / 8 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hre_pos : 0 < s.re := by linarith [hs.1]
    have hm : heckeZeroMult (1 : PrimitiveRayClassCharacter L) s ≠ 0 :=
      (starkExceptional_zeta_zero_iff_heckeZeroMult L hre_pos hs1).mp hζ
    have hstrip := re_mem_Ioo_of_heckeZeroMult_ne_zero (1 : PrimitiveRayClassCharacter L) hm
    have hhalf_le :
        1 / (8 * Real.log ((NumberField.discr L).natAbs : ℝ)) ≤
          1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmem_Ico : s.re ∈ Set.Ico (starkExceptionalThreshold L) 1 := by
      rw [starkExceptional_threshold_def]
      exact ⟨by linarith [hs.1], hstrip.2⟩
    refine ⟨him0, starkExceptional_mem_zeros_iff.mpr ⟨hmem_Ico, ?_⟩⟩
    rwa [hs_eq]
  · rintro ⟨him0, hmem⟩
    have hs_eq : (s.re : ℂ) = s := Complex.ext (by simp) (by simpa using him0.symm)
    rw [← hs_eq]
    exact (starkExceptional_mem_zeros_iff.mp hmem).2

/-- **Quantitative Algebraic and Logarithmic Real-Zero Repulsion on `dedekindZetaCont L`**: for
every number field `L` with `1 < [L : ℚ]`, if `β₀ = 1 - δ / log |d_L|` (`0 < δ < 1`) satisfies
`dedekindZetaCont L β₀ = 0`, then every other real zero `β' ∈ [1 / 2, 1)` (`β' ≠ β₀`) of
`dedekindZetaCont L` obeys both `((1 - δ) / (1 + 3 * δ)) / log |d_L| < 1 - β'` and
`starkWidthLogRepulsion δ / log |d_L| ≤ 1 - β'`. -/
theorem starkExceptional_real_zero_repulsion (L : Type u) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) {δ β' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hζ₀ : dedekindZetaCont L
      ((1 - δ / Real.log ((NumberField.discr L).natAbs : ℝ) : ℝ) : ℂ) = 0)
    (hβ' : β' ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hne : β' ≠ 1 - δ / Real.log ((NumberField.discr L).natAbs : ℝ))
    (hζ' : dedekindZetaCont L (β' : ℂ) = 0) :
    ((1 - δ) / (1 + 3 * δ)) / Real.log ((NumberField.discr L).natAbs : ℝ) < 1 - β' ∧
      starkWidthLogRepulsion δ / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ 1 - β' := by
  set logD : ℝ := Real.log ((NumberField.discr L).natAbs : ℝ)
  have hD1 : 1 < logD := one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hD_pos : 0 < logD := zero_lt_one.trans hD1
  have hdiv_pos : 0 < δ / logD := div_pos hδ0 hD_pos
  have hdiv_lt1 : δ / logD < 1 := (div_lt_one hD_pos).mpr (hδ1.trans hD1)
  have hm₀ : heckeZeroMult (1 : PrimitiveRayClassCharacter L)
      ((1 - δ / logD : ℝ) : ℂ) ≠ 0 :=
    (starkBrauer_real_zero_iff_heckeZeroMult L (by linarith) (by linarith)).mp hζ₀
  have hm' : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β' : ℂ) ≠ 0 :=
    (starkBrauer_real_zero_iff_heckeZeroMult L (by linarith [hβ'.1]) hβ'.2).mp hζ'
  have halg := starkWidth_heckeZeroMult_real_repulsion L hL hδ0 hδ1 hm₀ hβ'.2 hne hm'
  have hdh := starkWidth_deuringHeilbronn_real_repulsion L hL hδ0 hm₀ hβ' hne hm'
  exact ⟨halg, hdh⟩

/-! ### Part 3: Unconditional Galois Quadratic Subfield Induction and Stark's Lemma 8 -/

/-- **Unconditional Galois Quadratic Subfield Descent across `[1 - (6 - 4 * √2) / log |d_L|, 1)`**
(closing the simplicity loop!): if `L / ℚ` is Galois and `β ∈ [starkExceptionalOptimalThreshold L,
1)` satisfies `dedekindZetaCont L β = 0` (with zero external simplicity assumptions!), then `β` is
simple, `[L : ℚ]` is even, and there exists a quadratic intermediate field `F : IntermediateField
ℚ L` (`[F : ℚ] = 2`) with `dedekindZetaCont F β = 0`, `|d_F|^([L : ℚ] / 2) ∣ |d_L|`, and
`∀ K, dedekindZetaCont K β = 0 ↔ F ≤ K`. -/
theorem starkExceptional_galois_optimal_descent (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] {β : ℝ} (hβ : β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1)
    (hζ : dedekindZetaCont L (β : ℂ) = 0) :
    meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 ∧
      Even (Module.finrank ℚ L) ∧
      ∃ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
        ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ∣
          (NumberField.discr L).natAbs ∧
        ((NumberField.discr F).natAbs : ℝ) ≤
          ((NumberField.discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)) ∧
        Real.log ((NumberField.discr F).natAbs : ℝ) ≤
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) ∧
        (∀ K : IntermediateField ℚ L, dedekindZetaCont K (β : ℂ) = 0 ↔ F ≤ K) := by
  obtain ⟨_, hβ0, hβ1⟩ := one_lt_finrank_and_Ioo_of_mem_optimal hβ
  have hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 :=
    (starkExceptional_optimal_zero_simple L hβ hζ).2.1
  obtain ⟨F, hF2, hζF, heven, hdvd, hlog, hiff⟩ :=
    starkQuad_exists_subfield_of_simple_zero_Ioo L hβ0 hβ1 hord
  exact ⟨hord, heven, F, hF2, hζF, hdvd, starkQuad_discr_rpow_le F hF2, hlog, hiff⟩

/-- **Stark's Galois Unique Quadratic Subfield Theorem** (`[IsGalois ℚ L]`, zero simplicity
hypothesis!): if `β ∈ [starkExceptionalThreshold L, 1)` satisfies `dedekindZetaCont L β = 0`, then
`meromorphicOrderAt (dedekindZetaMulSubOne L) β = 1`, `Even [L : ℚ]`, and there exists a **unique**
quadratic intermediate field `F : IntermediateField ℚ L` (`[F : ℚ] = 2`) with
`dedekindZetaCont F β = 0`. -/
theorem starkExceptional_galois_unique_quadratic_subfield (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] {β : ℝ} (hβ : β ∈ Set.Ico (starkExceptionalThreshold L) 1)
    (hζ : dedekindZetaCont L (β : ℂ) = 0) :
    meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 ∧
      Even (Module.finrank ℚ L) ∧
      ∃! F : IntermediateField ℚ L,
        Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 := by
  obtain ⟨_, hopt, hβ0, hβ1⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold hβ
  obtain ⟨hord, heven, F, hF2, hζF, _, _, _, _⟩ :=
    starkExceptional_galois_optimal_descent L hopt hζ
  refine ⟨hord, heven, F, ⟨hF2, hζF⟩, fun F' ⟨hF'2, hζF'⟩ ↦ ?_⟩
  exact starkQuad_unique_subfield_of_simple_zero hβ0 hβ1 hord hF'2 hF2 hζF' hζF

/-- **Full Discriminant-Tower and Subfield-Lattice Characterization** of the exceptional quadratic
subfield on `[starkExceptionalThreshold L, 1)` (with zero simplicity hypotheses!). -/
theorem starkExceptional_galois_subfield_characterization (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] {β : ℝ} (hβ : β ∈ Set.Ico (starkExceptionalThreshold L) 1)
    (hζ : dedekindZetaCont L (β : ℂ) = 0) :
    ∃ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
      ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ∣
        (NumberField.discr L).natAbs ∧
      ((NumberField.discr F).natAbs : ℝ) ≤
        ((NumberField.discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)) ∧
      Real.log ((NumberField.discr F).natAbs : ℝ) ≤
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) ∧
      (∀ K : IntermediateField ℚ L, dedekindZetaCont K (β : ℂ) = 0 ↔ F ≤ K) := by
  obtain ⟨_, hopt, _, _⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold hβ
  exact (starkExceptional_galois_optimal_descent L hopt hζ).2.2

/-- **Unconditional Degree-Sharpened Effective Zero-Gap Bounds for Galois Extensions**: if `L / ℚ`
is Galois and `β ∈ [starkExceptionalOptimalThreshold L, 1)` (in particular,
`β ∈ [starkExceptionalThreshold L, 1)`) satisfies `dedekindZetaCont L β = 0`, then `1 - β` obeys
both `starkBrauerQuadTowerGap [L : ℚ] |d_L| = (1 / 5600000) * |d_L|^(-2 / [L : ℚ]) ≤ 1 - β` and
`exp(-840000350 * log |d_L| / [L : ℚ]) ≤ 1 - β`. -/
theorem starkExceptional_galois_zero_gap_bounds (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] {β : ℝ} (hβ : β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1)
    (hζ : dedekindZetaCont L (β : ℂ) = 0) :
    starkBrauerQuadTowerGap (Module.finrank ℚ L) ((NumberField.discr L).natAbs : ℝ) ≤ 1 - β ∧
      Real.exp (-840000350 * Real.log ((NumberField.discr L).natAbs : ℝ) /
        (Module.finrank ℚ L : ℝ)) ≤ 1 - β := by
  obtain ⟨_, hβ0, hβ1⟩ := one_lt_finrank_and_Ioo_of_mem_optimal hβ
  obtain ⟨_, _, F, hF2, hζF, _, _, _, _⟩ := starkExceptional_galois_optimal_descent L hβ hζ
  exact ⟨starkBrauer_tower_zero_gap_rpow F L hF2 hβ0 hβ1 hζF,
    starkBrauer_tower_zero_gap_hecke_exp F L hF2 hβ0 hβ1 hζF⟩

/-- **Unconditional Stark's Lemma 8 for Non-Galois Intermediate Fields `K ≤ L`**: if `L / ℚ` is
Galois, `K : IntermediateField ℚ L`, and `β ∈ [starkExceptionalThreshold L, 1)` satisfies
`dedekindZetaCont K β = 0` (no simplicity hypothesis needed!), then `dedekindZetaCont L β = 0`,
`meromorphicOrderAt (dedekindZetaMulSubOne L) β = 1`, there exists a quadratic subfield `F ≤ K`
with `dedekindZetaCont F β = 0` and `|d_F|^([L : ℚ] / 2) ∣ |d_L|`, and
`starkBrauerQuadTowerGap [L : ℚ] |d_L| ≤ 1 - β`. -/
theorem starkExceptional_lemma8_intermediateField {L : Type u} [Field L] [NumberField L]
    [IsGalois ℚ L] (K : IntermediateField ℚ L) {β : ℝ}
    (hβ : β ∈ Set.Ico (starkExceptionalThreshold L) 1)
    (hζK : dedekindZetaCont K (β : ℂ) = 0) :
    dedekindZetaCont L (β : ℂ) = 0 ∧
      meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 ∧
      starkBrauerQuadTowerGap (Module.finrank ℚ L) ((NumberField.discr L).natAbs : ℝ) ≤ 1 - β ∧
      ∃ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 ∧ F ≤ K ∧
        dedekindZetaCont F (β : ℂ) = 0 ∧
        ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ∣
          (NumberField.discr L).natAbs ∧
        Real.log ((NumberField.discr F).natAbs : ℝ) ≤
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  obtain ⟨_, hopt, hβ0, hβ1⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold hβ
  have hζL : dedekindZetaCont L (β : ℂ) = 0 := starkQuad_aramataBrauer_zero_imp K hβ0 hβ1 hζK
  have hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 :=
    (starkExceptional_zero_simple L hβ hζL).2.1
  have hgap := (starkExceptional_galois_zero_gap_bounds L hopt hζL).1
  obtain ⟨_, F, hF2, hFK, hζF, hdvd, hlog⟩ :=
    starkQuad_lemma8_intermediateField K hβ.1 hβ.2 hζK hord.le
  exact ⟨hζL, hord, hgap, F, hF2, hFK, hζF, hdvd, hlog⟩

/-- **Unconditional Stark's Lemma 8 for Arbitrary `ℚ`-Algebra Subfields `K → L`** inside a Galois
container `L / ℚ` (with zero simplicity hypotheses!). -/
theorem starkExceptional_lemma8_galois_container (K : Type v) (L : Type u)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L] {β : ℝ}
    (hβ : β ∈ Set.Ico (starkExceptionalThreshold L) 1)
    (hζK : dedekindZetaCont K (β : ℂ) = 0) :
    dedekindZetaCont L (β : ℂ) = 0 ∧
      meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 ∧
      starkBrauerQuadTowerGap (Module.finrank ℚ L) ((NumberField.discr L).natAbs : ℝ) ≤ 1 - β ∧
      ∃ F : StarkQuadSubfield L, dedekindZetaCont F.subfield (β : ℂ) = 0 ∧
        ((NumberField.discr F.subfield).natAbs) ^ (Module.finrank ℚ L / 2) ≤
          (NumberField.discr L).natAbs ∧
        Real.log ((NumberField.discr F.subfield).natAbs : ℝ) ≤
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  obtain ⟨_, hopt, hβ0, hβ1⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold hβ
  have hζL : dedekindZetaCont L (β : ℂ) = 0 :=
    (starkQuad_aramataBrauer_algebra_zero_imp K L hβ0 hβ1).2 hζK
  have hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 :=
    (starkExceptional_zero_simple L hβ hζL).2.1
  have hgap := (starkExceptional_galois_zero_gap_bounds L hopt hζL).1
  obtain ⟨F, hζF, hpow, hlog⟩ :=
    starkQuad_lemma8_galois_container K L hβ.1 hβ.2 hζK hord.le
  exact ⟨hζL, hord, hgap, F, hζF, hpow, hlog⟩

/-- **Unconditional Normal-Closure Quadratic Descent for Arbitrary Non-Galois Number Fields `K`**:
every number field `K` embeds into a Galois normal closure `N / ℚ` (`[N : ℚ] ≤ [K : ℚ]!`,
`|d_N| ≤ |d_K|^[N : ℚ]`) such that **every** real zero `β ∈ [starkExceptionalThreshold N, 1)` of
`dedekindZetaCont K` (without any simplicity assumption!) descends to a quadratic subfield
`F : StarkQuadSubfield N` and satisfies `starkBrauerQuadTowerGap [N : ℚ] |d_N| ≤ 1 - β`. -/
theorem starkExceptional_lemma8_normalClosure (K : Type u) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois ℚ N),
      Module.finrank ℚ N ≤ (Module.finrank ℚ K).factorial ∧
      (NumberField.discr N).natAbs ≤ (NumberField.discr K).natAbs ^ Module.finrank ℚ N ∧
      (∀ β ∈ Set.Ico (starkExceptionalThreshold N) 1,
        dedekindZetaCont K (β : ℂ) = 0 →
        starkBrauerQuadTowerGap (Module.finrank ℚ N) ((NumberField.discr N).natAbs : ℝ) ≤
            1 - β ∧
          ∃ F : StarkQuadSubfield N, dedekindZetaCont F.subfield (β : ℂ) = 0 ∧
            ((NumberField.discr F.subfield).natAbs) ^ (Module.finrank ℚ N / 2) ≤
              (NumberField.discr N).natAbs) := by
  obtain ⟨N, iF, iNF, iAlg, iGal, hdeg, hdiscr, _⟩ := starkQuad_lemma8_normalClosure K
  refine ⟨N, iF, iNF, iAlg, iGal, hdeg, hdiscr, fun β hβ hζK ↦ ?_⟩
  obtain ⟨_, _, hgap, F, hζF, hpow, _⟩ :=
    starkExceptional_lemma8_galois_container K N hβ hζK
  exact ⟨hgap, F, hζF, hpow⟩

/-! ### Part 4: Sharpened Odd-Degree Zero-Free Regions and Effective Brauer–Siegel Bounds -/

/-- Stark's unified unconditional Galois residue lower envelope
`(1 / (11200000 * e^4)) * min (1 / log |d_L|) (|d_L|^(-2 / [L : ℚ])) *
exp(-464 * ([L : ℚ] / log |d_L|))`. -/
def starkExceptionalGaloisLower (L : Type u) [Field L] [NumberField L] : ℝ :=
  (1 / (11200000 * Real.exp 4)) *
    min (1 / Real.log ((NumberField.discr L).natAbs : ℝ))
      (((NumberField.discr L).natAbs : ℝ) ^ (-(2 / (Module.finrank ℚ L : ℝ)))) *
    Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ)))

/-- Definitional formula for `starkExceptionalGaloisLower`. -/
theorem starkExceptional_galoisLower_def (L : Type u) [Field L] [NumberField L] :
    starkExceptionalGaloisLower L =
      (1 / (11200000 * Real.exp 4)) *
        min (1 / Real.log ((NumberField.discr L).natAbs : ℝ))
          (((NumberField.discr L).natAbs : ℝ) ^ (-(2 / (Module.finrank ℚ L : ℝ)))) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) /
          Real.log ((NumberField.discr L).natAbs : ℝ))) :=
  rfl

/-- Over `ℚ`, `|d_ℚ| = 1` and `log |d_ℚ| = 0`, so `starkExceptionalGaloisLower ℚ = 0`. -/
@[simp]
theorem starkExceptional_galoisLower_rat : starkExceptionalGaloisLower ℚ = 0 := by
  simp [starkExceptionalGaloisLower]

/-- Strict positivity of `starkExceptionalGaloisLower L` whenever `1 < [L : ℚ]`. -/
theorem starkExceptional_galoisLower_pos (L : Type u) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) :
    0 < starkExceptionalGaloisLower L := by
  rw [starkExceptional_galoisLower_def]
  have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hL)
  have hD_pos : (0 : ℝ) < ((NumberField.discr L).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
  have hmin_pos :
      0 < min (1 / Real.log ((NumberField.discr L).natAbs : ℝ))
        (((NumberField.discr L).natAbs : ℝ) ^ (-(2 / (Module.finrank ℚ L : ℝ)))) :=
    lt_min (by positivity) (Real.rpow_pos_of_pos hD_pos _)
  positivity

/-- For `1 < [L : ℚ]`, `starkExceptionalGaloisLower L ≤ starkBrauerZeroFreeLower L`. -/
theorem starkExceptional_galoisLower_le_zeroFreeLower (L : Type u) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) :
    starkExceptionalGaloisLower L ≤ starkBrauerZeroFreeLower L := by
  rw [starkExceptional_galoisLower_def, starkBrauer_zeroFreeLower_def]
  have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hL)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (1 / (11200000 * Real.exp 4)) *
          min (1 / Real.log ((NumberField.discr L).natAbs : ℝ))
            (((NumberField.discr L).natAbs : ℝ) ^ (-(2 / (Module.finrank ℚ L : ℝ))))
      ≤ (1 / (11200000 * Real.exp 4)) *
          (1 / Real.log ((NumberField.discr L).natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ ≤ (1 / (8 * Real.exp 4)) * (1 / Real.log ((NumberField.discr L).natAbs : ℝ)) := by
        gcongr
        norm_num
    _ = 1 / (8 * Real.exp 4 * Real.log ((NumberField.discr L).natAbs : ℝ)) := by ring

/-- **Full Stark Zero-Free Region for Quadratic-Free Galois Extensions**: if `L / ℚ` is Galois and
contains no quadratic intermediate field, then `dedekindZetaCont L` has **zero** real zeros in
`[starkExceptionalOptimalThreshold L, 1)` (hence in `[starkExceptionalThreshold L, 1)`), and
`starkExceptionalOptimalZeros L = starkExceptionalZeros L = ∅`. -/
theorem starkExceptional_quadraticFree_galois_zero_free (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (hno : ∀ F : IntermediateField ℚ L, Module.finrank ℚ F ≠ 2) :
    (∀ β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0) ∧
      (∀ β ∈ Set.Ico (starkExceptionalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0) ∧
      starkExceptionalOptimalZeros L = ∅ ∧
      starkExceptionalZeros L = ∅ := by
  have hopt_zf :
      ∀ β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0 := by
    intro β hβ hζ
    obtain ⟨_, _, F, hF2, _, _, _, _, _⟩ := starkExceptional_galois_optimal_descent L hβ hζ
    exact hno F hF2
  have hstd_zf :
      ∀ β ∈ Set.Ico (starkExceptionalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0 := by
    intro β hβ
    obtain ⟨_, hopt, _, _⟩ := one_lt_finrank_and_mem_optimal_of_mem_threshold hβ
    exact hopt_zf β hopt
  exact ⟨hopt_zf, hstd_zf,
    (starkExceptional_optimalZeros_eq_empty_iff L).mpr hopt_zf,
    (starkExceptional_zeros_eq_empty_iff L).mpr hstd_zf⟩

/-- **Full Stark Zero-Free Region for Odd-Degree Galois Extensions** (`1 / 4` and `6 - 4 * √2`
widths instead of `1 / 1223000`!): for EVERY Galois number field `L / ℚ` with `Odd [L : ℚ]`,
`dedekindZetaCont L` has zero real zeros in `[starkExceptionalOptimalThreshold L, 1)` and
`[starkExceptionalThreshold L, 1)`, and `starkExceptionalZeros L = ∅`. -/
theorem starkExceptional_odd_galois_zero_free (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (hodd : Odd (Module.finrank ℚ L)) :
    (∀ β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0) ∧
      (∀ β ∈ Set.Ico (starkExceptionalThreshold L) 1, dedekindZetaCont L (β : ℂ) ≠ 0) ∧
      starkExceptionalOptimalZeros L = ∅ ∧
      starkExceptionalZeros L = ∅ :=
  starkExceptional_quadraticFree_galois_zero_free L
    (starkQuad_no_quadratic_subfield_of_odd_finrank hodd)

/-- **Effective Residue Lower Bound for Quadratic-Free Galois Extensions**: for every Galois
`L / ℚ` with `1 < [L : ℚ]` containing no quadratic subfield,
`exp(-1863) / log |d_L| ≤ starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L`. -/
theorem starkExceptional_quadraticFree_galois_residue_lower (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : 1 < Module.finrank ℚ L)
    (hno : ∀ F : IntermediateField ℚ L, Module.finrank ℚ F ≠ 2) :
    Real.exp (-1863) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤
        starkBrauerZeroFreeLower L ∧
      starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L := by
  have hzf := (starkExceptional_quadraticFree_galois_zero_free L hno).2.1
  rw [starkExceptional_threshold_eq_sub_radius] at hzf
  exact ⟨starkBrauer_zeroFreeLower_ge_minkowski L hL,
    starkBrauer_residue_lower_stark_interval L hL hzf⟩

/-- **Sharpened Effective Residue Lower Bound for Odd-Degree Galois Extensions**: for every Galois
`L / ℚ` with `1 < [L : ℚ]` and `Odd [L : ℚ]`,
`exp(-1863) / log |d_L| ≤ starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L`. -/
theorem starkExceptional_odd_galois_residue_lower (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : 1 < Module.finrank ℚ L) (hodd : Odd (Module.finrank ℚ L)) :
    Real.exp (-1863) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤
        starkBrauerZeroFreeLower L ∧
      starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L :=
  starkExceptional_quadraticFree_galois_residue_lower L hL
    (starkQuad_no_quadratic_subfield_of_odd_finrank hodd)

/-- **Unconditional Stark Residue Lower Bound for Arbitrary Galois Extensions**: for every Galois
number field `L / ℚ` with `1 < [L : ℚ]` (of arbitrary degree parity),
`starkExceptionalGaloisLower L ≤ dedekindZeta_residue L`. -/
theorem starkExceptional_galois_residue_lower (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : 1 < Module.finrank ℚ L) :
    starkExceptionalGaloisLower L ≤ dedekindZeta_residue L := by
  rw [starkExceptional_galoisLower_def]
  refine starkBrauer_residue_lower_quad_induced L hL fun β hβ hζ ↦ ?_
  rw [← starkExceptional_threshold_eq_sub_radius] at hβ
  obtain ⟨F, hF2, hζF, _, _, _, _⟩ := starkExceptional_galois_subfield_characterization L hβ hζ
  exact ⟨F, hF2, hζF⟩

/-- **Unconditional Stark Residue Lower Bound for Galois Extensions with Bounded Quadratic
Subfield Discriminants**: if `L / ℚ` is Galois, `1 < [L : ℚ]`, `1 ≤ B₀`, and every quadratic
subfield `F : IntermediateField ℚ L` satisfies `|d_F| ≤ B₀`, then
`(1 / (11200000 * e^4)) * min (1 / log |d_L|) (1 / B₀) * exp(-464 * [L : ℚ] / log |d_L|) ≤ κ_L`. -/
theorem starkExceptional_galois_bounded_quad_residue_lower (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (B₀ : ℝ) (hB₀ : 1 ≤ B₀) (hL : 1 < Module.finrank ℚ L)
    (hB : ∀ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 →
      ((NumberField.discr F).natAbs : ℝ) ≤ B₀) :
    (1 / (11200000 * Real.exp 4)) *
        min (1 / Real.log ((NumberField.discr L).natAbs : ℝ)) (1 / B₀) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ))) ≤
      dedekindZeta_residue L := by
  refine starkBrauer_residue_lower_bounded_quad_discr L B₀ hB₀ hL fun β hβ hζ ↦ ?_
  rw [← starkExceptional_threshold_eq_sub_radius] at hβ
  obtain ⟨F, hF2, hζF, _, _, _, _⟩ := starkExceptional_galois_subfield_characterization L hβ hζ
  exact ⟨F, hF2, hζF, hB F hF2⟩

private theorem one_lt_finrank_of_one_lt_natAbs_discr {L : Type u} [Field L] [NumberField L]
    (hD : (1 : ℝ) < ((NumberField.discr L).natAbs : ℝ)) :
    1 < Module.finrank ℚ L := by
  by_contra hle
  have hdiscr := discr_eq_one_of_finrank_le_one (Nat.le_of_not_lt hle)
  rw [hdiscr] at hD
  norm_num at hD

private theorem abs_classRegRatio_sub_one_le_of_log_residue {L : Type u} [Field L] [NumberField L]
    {ε : ℝ} (hD_gt1 : (1 : ℝ) < ((NumberField.discr L).natAbs : ℝ))
    (hres : |Real.log (dedekindZeta_residue L) /
      Real.log ((NumberField.discr L).natAbs : ℝ)| ≤ ε)
    (hd20 : (Module.finrank ℚ L : ℝ) /
      Real.log ((NumberField.discr L).natAbs : ℝ) ≤ ε / 20) :
    |starkBrauerClassRegRatio L - 1| ≤ 3 * ε := by
  have hD_nat : 1 < (NumberField.discr L).natAbs := by exact_mod_cast hD_gt1
  set D : ℝ := ((NumberField.discr L).natAbs : ℝ)
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  rw [starkBrauer_classRegRatio_sub_one_eq L hD_nat]
  have hsplit :
      2 * (Real.log (dedekindZeta_residue L) + Real.log (Units.torsionOrder L : ℝ) -
        (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D =
      2 * (Real.log (dedekindZeta_residue L) / Real.log D) +
      2 * ((Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D) := by ring
  rw [hsplit]
  have hsig_le :
      |(Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hlogD_pos]
    have h2 : |Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)| / Real.log D ≤
        10 * ((Module.finrank ℚ L : ℝ) / Real.log D) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (starkBrauer_abs_torsion_sig_le L) hlogD_pos.le
    linarith
  have htri := abs_add_le
    (2 * (Real.log (dedekindZeta_residue L) / Real.log D))
    (2 * ((Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
      (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith

/-- **Effective Brauer–Siegel Bound for Quadratic-Free Galois Extensions** (using the full `1 / 4`
Stark zero-free region): for every `ε > 0`, explicit closed-form constants `δ₀ > 0` and `D₀ > 1`
guarantee both `|log κ_L / log |d_L|| ≤ ε` and `|starkBrauerClassRegRatio L - 1| ≤ 3 * ε`. -/
theorem starkExceptional_quadraticFree_galois_effective_brauerSiegel (ε : ℝ) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 1856)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (7 + |Real.log (ε / 4)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
        (∀ F : IntermediateField ℚ L, Module.finrank ℚ F ≠ 2) →
        D₀ ≤ ((NumberField.discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ δ₀ →
        |Real.log (dedekindZeta_residue L) / Real.log ((NumberField.discr L).natAbs : ℝ)| ≤ ε ∧
          |starkBrauerClassRegRatio L - 1| ≤ 3 * ε := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀_pos, hD₀_gt1, hzf_bound⟩ := starkBrauer_zeroFree_two_sided_log_residue ε hε
  refine ⟨hδ₀_pos, hD₀_gt1, fun L _ _ _ hno hD_ge hd_le ↦ ?_⟩
  have hD_gt1 : (1 : ℝ) < ((NumberField.discr L).natAbs : ℝ) := lt_of_lt_of_le hD₀_gt1 hD_ge
  have hL_gt1 := one_lt_finrank_of_one_lt_natAbs_discr hD_gt1
  have hzf := (starkExceptional_quadraticFree_galois_zero_free L hno).2.1
  rw [starkExceptional_threshold_eq_sub_radius] at hzf
  have hres := hzf_bound L hL_gt1 hD_ge hd_le hzf
  have hd20 : (Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ ε / 20 := by
    have h1856 : (Module.finrank ℚ L : ℝ) /
        Real.log ((NumberField.discr L).natAbs : ℝ) ≤ ε / 1856 :=
      hd_le.trans (min_le_right _ _)
    linarith
  exact ⟨hres, abs_classRegRatio_sub_one_le_of_log_residue hD_gt1 hres hd20⟩

/-- **Effective Brauer–Siegel Bound for Odd-Degree Galois Extensions** (derived directly from the
full `1 / 4` Stark zero-free region!). -/
theorem starkExceptional_odd_galois_effective_brauerSiegel (ε : ℝ) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 1856)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (7 + |Real.log (ε / 4)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
        Odd (Module.finrank ℚ L) →
        D₀ ≤ ((NumberField.discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ δ₀ →
        |Real.log (dedekindZeta_residue L) / Real.log ((NumberField.discr L).natAbs : ℝ)| ≤ ε ∧
          |starkBrauerClassRegRatio L - 1| ≤ 3 * ε := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀, hD₀, hqf⟩ := starkExceptional_quadraticFree_galois_effective_brauerSiegel.{u} ε hε
  exact ⟨hδ₀, hD₀, fun L _ _ _ hodd hD hd ↦
    hqf L (starkQuad_no_quadratic_subfield_of_odd_finrank hodd) hD hd⟩

/-- **Effective Brauer–Siegel Bound for Galois Towers with Bounded Quadratic Subfield Discriminant
`B₀`**: purely algebraic hypothesis `∀ F, [F : ℚ] = 2 → |d_F| ≤ B₀` (no analytical zero
assumption!). -/
theorem starkExceptional_galois_bounded_quad_effective_brauerSiegel
    (B₀ ε : ℝ) (hB₀ : 1 ≤ B₀) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 1856)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (21 + Real.log B₀ + |Real.log (ε / 4)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
        (∀ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 →
          ((NumberField.discr F).natAbs : ℝ) ≤ B₀) →
        D₀ ≤ ((NumberField.discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ δ₀ →
        |Real.log (dedekindZeta_residue L) / Real.log ((NumberField.discr L).natAbs : ℝ)| ≤ ε ∧
          |starkBrauerClassRegRatio L - 1| ≤ 3 * ε := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀_pos, hD₀_gt1, hbq⟩ :=
    starkBrauer_bounded_quad_two_sided_log_residue B₀ ε hB₀ hε
  refine ⟨hδ₀_pos, hD₀_gt1, fun L _ _ _ hB hD_ge hd_le ↦ ?_⟩
  have hD_gt1 : (1 : ℝ) < ((NumberField.discr L).natAbs : ℝ) := lt_of_lt_of_le hD₀_gt1 hD_ge
  have hL_gt1 := one_lt_finrank_of_one_lt_natAbs_discr hD_gt1
  have hquad : ∀ β ∈ Set.Ico (1 - starkBrauerRadius L) 1,
      dedekindZetaCont L (β : ℂ) = 0 →
      ∃ F : IntermediateField ℚ L,
        Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
        ((NumberField.discr F).natAbs : ℝ) ≤ B₀ := by
    intro β hβ hζ
    rw [← starkExceptional_threshold_eq_sub_radius] at hβ
    obtain ⟨F, hF2, hζF, _, _, _, _⟩ := starkExceptional_galois_subfield_characterization L hβ hζ
    exact ⟨F, hF2, hζF, hB F hF2⟩
  have hres := hbq L hL_gt1 hD_ge hd_le hquad
  have hd20 : (Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ ε / 20 := by
    have h1856 : (Module.finrank ℚ L : ℝ) /
        Real.log ((NumberField.discr L).natAbs : ℝ) ≤ ε / 1856 :=
      hd_le.trans (min_le_right _ _)
    linarith
  exact ⟨hres, abs_classRegRatio_sub_one_le_of_log_residue hD_gt1 hres hd20⟩

/-- **Stark's Theorem 2 (Unified High-Degree Galois Effective Brauer–Siegel and Power Sandwich)**:
for every `ε > 0`, explicit closed-form thresholds `δ₀ > 0` and `D₀ > 1` guarantee both
`|starkBrauerClassRegRatio L - 1| ≤ 3 * ε` and the algebraic class-number–regulator sandwich
`|d_L|^(1 / 2 - 3 * ε / 2) ≤ h_L * R_L ≤ |d_L|^(1 / 2 + 3 * ε / 2)` for every Galois `L / ℚ`
with `8 / ε ≤ [L : ℚ]`, `|d_L| ≥ D₀`, and `[L : ℚ] / log |d_L| ≤ δ₀`. -/
theorem starkExceptional_high_degree_galois_effective_brauerSiegel (ε : ℝ) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 20)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (19 + |Real.log (ε / 4)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
        8 / ε ≤ (Module.finrank ℚ L : ℝ) →
        D₀ ≤ ((NumberField.discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ δ₀ →
        |starkBrauerClassRegRatio L - 1| ≤ 3 * ε ∧
          ((NumberField.discr L).natAbs : ℝ) ^ (1 / 2 - 3 * ε / 2) ≤
            (classNumber L : ℝ) * Units.regulator L ∧
          (classNumber L : ℝ) * Units.regulator L ≤
            ((NumberField.discr L).natAbs : ℝ) ^ (1 / 2 + 3 * ε / 2) := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀_pos, hD₀_gt1, hmain⟩ := starkBrauer_high_degree_galois_effective_bound.{u} ε hε
  have hsand := starkBrauer_high_degree_galois_rpow_sandwich.{u} ε hε
  refine ⟨hδ₀_pos, hD₀_gt1, fun L _ _ _ hn_large hD_ge hd_le ↦ ?_⟩
  have hD_gt1 : (1 : ℝ) < ((NumberField.discr L).natAbs : ℝ) := lt_of_lt_of_le hD₀_gt1 hD_ge
  have hL_gt1 := one_lt_finrank_of_one_lt_natAbs_discr hD_gt1
  obtain ⟨_, hBS⟩ := hmain L hL_gt1 hn_large hD_ge hd_le
  obtain ⟨hlo, hhi⟩ := hsand L hL_gt1 hn_large hD_ge hd_le
  exact ⟨hBS, hlo, hhi⟩

/-- **Unconditional Sequence Brauer–Siegel Convergence for Odd-Degree Galois Extensions**: along
any sequence `(L k)` of Galois extensions with `|d_{L k}| → ∞`, `[L k : ℚ] / log |d_{L k}| → 0`,
and eventually `Odd [L k : ℚ]`, `starkBrauerClassRegRatio (L k) → 1`. -/
theorem starkExceptional_odd_galois_brauerSiegel_tendsto {L : ℕ → Type u}
    [∀ k, Field (L k)] [∀ k, NumberField (L k)] [∀ k, IsGalois ℚ (L k)]
    (hD : Tendsto (fun k ↦ ((NumberField.discr (L k)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun k ↦ (Module.finrank ℚ (L k) : ℝ) /
      Real.log ((NumberField.discr (L k)).natAbs : ℝ)) atTop (𝓝 0))
    (hodd : ∀ᶠ k in atTop, Odd (Module.finrank ℚ (L k))) :
    Tendsto (fun k ↦ starkBrauerClassRegRatio (L k)) atTop (𝓝 1) := by
  refine starkBrauer_zeroFree_brauerSiegel_effective hD hd ?_
  filter_upwards [hodd] with k hk β hβ
  rw [← starkExceptional_threshold_eq_sub_radius] at hβ
  exact (starkExceptional_odd_galois_zero_free (L k) hk).2.1 β hβ

/-- **Unconditional Sequence Brauer–Siegel Convergence for Galois Towers with Bounded Quadratic
Subfield Discriminants**: along any sequence `(L k)` of Galois extensions with `|d_{L k}| → ∞`,
`[L k : ℚ] / log |d_{L k}| → 0`, and eventually every quadratic subfield of `L k` having
`|d_F| ≤ B₀` (`1 ≤ B₀`), `starkBrauerClassRegRatio (L k) → 1`. -/
theorem starkExceptional_galois_bounded_quad_brauerSiegel_tendsto {L : ℕ → Type u}
    [∀ k, Field (L k)] [∀ k, NumberField (L k)] [∀ k, IsGalois ℚ (L k)]
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (hD : Tendsto (fun k ↦ ((NumberField.discr (L k)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun k ↦ (Module.finrank ℚ (L k) : ℝ) /
      Real.log ((NumberField.discr (L k)).natAbs : ℝ)) atTop (𝓝 0))
    (hB : ∀ᶠ k in atTop, ∀ F : IntermediateField ℚ (L k), Module.finrank ℚ F = 2 →
      ((NumberField.discr F).natAbs : ℝ) ≤ B₀) :
    Tendsto (fun k ↦ starkBrauerClassRegRatio (L k)) atTop (𝓝 1) := by
  refine starkBrauer_bounded_quad_brauerSiegel_effective B₀ hB₀ hD hd ?_
  filter_upwards [hB] with k hk β hβ hζ
  rw [← starkExceptional_threshold_eq_sub_radius] at hβ
  obtain ⟨F, hF2, hζF, _, _, _, _⟩ :=
    starkExceptional_galois_subfield_characterization (L k) hβ hζ
  exact ⟨F, hF2, hζF, hk F hF2⟩

/-! ### Part 5: Concrete Arithmetic Witnesses, Biquadratic Zero Disjointness, and Sharpness -/

private theorem isGalois_of_finrank_eq_two_local {L : Type u} [Field L] [Algebra ℚ L]
    (h2 : Module.finrank ℚ L = 2) : IsGalois ℚ L := by
  have : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
  have : Algebra.IsQuadraticExtension ℚ L := { finrank_eq_two' := h2 }
  infer_instance

/-- **Concrete Base-Case Witness on `ℚ`**: evaluations of all chapter definitions at `L = ℚ`,
residue `κ_ℚ = 1`, and Stark-box membership `(1 : ℂ) ∈ starkExceptionalBox ℚ`. -/
theorem starkExceptional_witness_rat :
    starkExceptionalThreshold ℚ = 1 ∧
      starkExceptionalOptimalThreshold ℚ = 1 ∧
      starkExceptionalZeros ℚ = ∅ ∧
      starkExceptionalOptimalZeros ℚ = ∅ ∧
      starkExceptionalGaloisLower ℚ = 0 ∧
      dedekindZeta_residue ℚ = 1 ∧
      (1 : ℂ) ∈ starkExceptionalBox ℚ := by
  refine ⟨starkExceptional_threshold_rat, starkExceptional_optimalThreshold_rat,
    starkExceptional_zeros_rat, starkExceptional_optimalZeros_rat,
    starkExceptional_galoisLower_rat, starkBrauer_witness_rat.1, ?_⟩
  simp [starkExceptionalBox]

/-- **Concrete Galois Witness on `CyclotomicField 4 ℚ` (`ℚ(i)`, `[L : ℚ] = 2`, `|d| = 4`)**:
exact Stark threshold `1 - 1 / (4 * log 4)`, at-most-one exceptional zero, strict positivity and
residue domination of `starkExceptionalGaloisLower`, and non-real zero-freeness on
`starkExceptionalBox (CyclotomicField 4 ℚ)`. -/
theorem starkExceptional_witness_cyclotomicFour :
    Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 ∧
      (NumberField.discr (CyclotomicField 4 ℚ)).natAbs = 4 ∧
      starkExceptionalThreshold (CyclotomicField 4 ℚ) = 1 - 1 / (4 * Real.log 4) ∧
      (starkExceptionalZeros (CyclotomicField 4 ℚ)).card ≤ 1 ∧
      0 < starkExceptionalGaloisLower (CyclotomicField 4 ℚ) ∧
      starkExceptionalGaloisLower (CyclotomicField 4 ℚ) ≤
        dedekindZeta_residue (CyclotomicField 4 ℚ) ∧
      (∀ s ∈ starkExceptionalBox (CyclotomicField 4 ℚ),
        s.im ≠ 0 → dedekindZetaCont (CyclotomicField 4 ℚ) s ≠ 0) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hfin2 : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by norm_num))]
    decide
  have hgt1 : 1 < Module.finrank ℚ (CyclotomicField 4 ℚ) := by omega
  have _ : IsGalois ℚ (CyclotomicField 4 ℚ) := isGalois_of_finrank_eq_two_local hfin2
  have hd4 : (NumberField.discr (CyclotomicField 4 ℚ)).natAbs = 4 := by
    have hrad := starkBrauer_radius_cyclotomicFour
    rw [starkBrauer_radius_def] at hrad
    have hlogD_pos : 0 < Real.log ((NumberField.discr (CyclotomicField 4 ℚ)).natAbs : ℝ) :=
      zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hgt1)
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hden_eq :
        4 * Real.log ((NumberField.discr (CyclotomicField 4 ℚ)).natAbs : ℝ) = 4 * Real.log 4 := by
      rw [one_div, one_div] at hrad
      exact inv_injective hrad
    have hlog_eq :
        Real.log ((NumberField.discr (CyclotomicField 4 ℚ)).natAbs : ℝ) =
          Real.log ((4 : ℕ) : ℝ) := by
      norm_num at hden_eq ⊢
      linarith
    have hD_pos : (0 : ℝ) < ((NumberField.discr (CyclotomicField 4 ℚ)).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero (CyclotomicField 4 ℚ)))
    have hreal_eq : ((NumberField.discr (CyclotomicField 4 ℚ)).natAbs : ℝ) = ((4 : ℕ) : ℝ) :=
      Real.log_injOn_pos hD_pos (by norm_num) hlog_eq
    exact Nat.cast_injective hreal_eq
  have hthresh : starkExceptionalThreshold (CyclotomicField 4 ℚ) = 1 - 1 / (4 * Real.log 4) := by
    rw [starkExceptional_threshold_eq_sub_radius, starkBrauer_radius_cyclotomicFour]
  refine ⟨hfin2, hd4, hthresh, starkExceptional_card_zeros_le_one (CyclotomicField 4 ℚ),
    starkExceptional_galoisLower_pos (CyclotomicField 4 ℚ) hgt1,
    starkExceptional_galois_residue_lower (CyclotomicField 4 ℚ) hgt1,
    fun s hs him ↦ starkExceptional_box_nonreal_ne_zero (CyclotomicField 4 ℚ) hgt1 hs him⟩

/-- **Concrete Imaginary Quadratic Class-Number-`2` Witness on
`QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0` (`ℚ(√-5)`, `[F : ℚ] = 2`, `|d_F| = 20`)**: exact Stark
threshold `1 - 1 / (4 * log 20)`, at-most-one exceptional zero,
`0 < starkExceptionalGaloisLower F ≤ dedekindZeta_residue F`, and
`starkBrauerClassRegRatio F = log 2 / log √20 > 0`. -/
theorem starkExceptional_witness_sqrtNegFive :
    let F := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    Module.finrank ℚ F = 2 ∧
      (NumberField.discr F).natAbs = 20 ∧
      starkExceptionalThreshold F = 1 - 1 / (4 * Real.log 20) ∧
      (starkExceptionalZeros F).card ≤ 1 ∧
      0 < starkExceptionalGaloisLower F ∧
      starkExceptionalGaloisLower F ≤ dedekindZeta_residue F ∧
      starkBrauerClassRegRatio F = Real.log 2 / Real.log (Real.sqrt 20) := by
  intro F
  have hfin2 : Module.finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two ((-5 : ℤ) : ℚ) 0
  have hgt1 : 1 < Module.finrank ℚ F := by omega
  have _ : IsGalois ℚ F := isGalois_of_finrank_eq_two_local hfin2
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  have hd20 : (NumberField.discr F).natAbs = 20 := by
    have hdiscr : NumberField.discr F = -20 := by
      rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf (by decide)]
      norm_num
    rw [hdiscr]
    decide
  have hthresh : starkExceptionalThreshold F = 1 - 1 / (4 * Real.log 20) := by
    rw [starkExceptional_threshold_def, hd20]
    norm_num
  exact ⟨hfin2, hd20, hthresh, starkExceptional_card_zeros_le_one F,
    starkExceptional_galoisLower_pos F hgt1,
    starkExceptional_galois_residue_lower F hgt1,
    starkBrauer_classRegRatio_sqrt_neg_five_pos.1⟩

/-- **Biquadratic Three-Subfield Witness and Pairwise Zero Disjointness on
`[starkExceptionalOptimalThreshold L, 1)`**: there exists a Galois biquadratic field `L / ℚ` of
degree `4` with three distinct quadratic subfields `E₁, E₂, E₃ : StarkQuadSubfield L` satisfying
vanishing-order additivity across `(0, 1)` and **pairwise disjointness of real zeros** on
`[starkExceptionalOptimalThreshold L, 1)` (uniting biquadratic additivity with Stark's
unconditional simplicity!). -/
theorem starkExceptional_biquadratic_zero_disjointness :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
      Module.finrank ℚ L = 4 ∧
      ∃ E₁ E₂ E₃ : StarkQuadSubfield L, E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
        (∀ β : ℝ, 0 < β → β < 1 →
          meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) =
            meromorphicOrderAt (dedekindZetaMulSubOne E₁.subfield) (β : ℂ) +
              meromorphicOrderAt (dedekindZetaMulSubOne E₂.subfield) (β : ℂ) +
              meromorphicOrderAt (dedekindZetaMulSubOne E₃.subfield) (β : ℂ)) ∧
        (∀ β ∈ Set.Ico (starkExceptionalOptimalThreshold L) 1,
          (dedekindZetaCont E₁.subfield (β : ℂ) = 0 →
            dedekindZetaCont E₂.subfield (β : ℂ) ≠ 0 ∧
              dedekindZetaCont E₃.subfield (β : ℂ) ≠ 0) ∧
          (dedekindZetaCont E₂.subfield (β : ℂ) = 0 →
            dedekindZetaCont E₃.subfield (β : ℂ) ≠ 0)) := by
  obtain ⟨L, iF, iNF, iGal, hfin4, E₁, E₂, E₃, h12, h13, h23, hadd, _⟩ :=
    starkQuad_biquadratic_order_additivity
  refine ⟨L, iF, iNF, iGal, hfin4, E₁, E₂, E₃, h12, h13, h23, hadd, fun β hβ ↦ ?_⟩
  obtain ⟨_, hβ0, hβ1⟩ := one_lt_finrank_and_Ioo_of_mem_optimal hβ
  have hnot_both :
      ∀ {A B : StarkQuadSubfield L}, A ≠ B →
        dedekindZetaCont A.subfield (β : ℂ) = 0 →
        dedekindZetaCont B.subfield (β : ℂ) ≠ 0 := by
    intro A B hAB hzA hzB
    have hzL : dedekindZetaCont L (β : ℂ) = 0 :=
      starkQuad_aramataBrauer_zero_imp A.subfield hβ0 hβ1 hzA
    have hordL : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 :=
      (starkExceptional_optimal_zero_simple L hβ hzL).2.1
    have heq_sub : A.subfield = B.subfield :=
      starkQuad_unique_subfield_of_simple_zero hβ0 hβ1 hordL
        A.finrank_eq_two B.finrank_eq_two hzA hzB
    exact hAB (StarkQuadSubfield.ext heq_sub)
  exact ⟨fun hz1 ↦ ⟨hnot_both h12 hz1, hnot_both h13 hz1⟩, fun hz2 ↦ hnot_both h23 hz2⟩

/-- **Unramified Class-Field Tower Escape Sharpness**: along any sequence `(L k)` of extensions of
`K₀` (`1 < [K₀ : ℚ]`) with unramified discriminant scaling `|d_{L k}| = |d_{K₀}|^[L k : K₀]` and
`[L k : K₀] → ∞`, the ratio `[L k : ℚ] / log |d_{L k}|` fails to tend to `0`, and every fixed
`β₀ < 1` eventually lies strictly below `starkExceptionalThreshold (L k)` (hence
`β₀ ∉ starkExceptionalZeros (L k)`). -/
theorem starkExceptional_unramified_tower_sharpness
    (K₀ : Type u) [Field K₀] [NumberField K₀] (hK₀ : 1 < Module.finrank ℚ K₀)
    (L : ℕ → Type v) [∀ k, Field (L k)] [∀ k, NumberField (L k)] [∀ k, Algebra K₀ (L k)]
    (hunram : ∀ k, (NumberField.discr (L k)).natAbs =
      (NumberField.discr K₀).natAbs ^ Module.finrank K₀ (L k))
    (htower : Tendsto (fun k ↦ Module.finrank K₀ (L k)) atTop atTop)
    {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ¬ Tendsto (fun k ↦ (Module.finrank ℚ (L k) : ℝ) /
        Real.log ((NumberField.discr (L k)).natAbs : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, β₀ < starkExceptionalThreshold (L k) ∧
        β₀ ∉ starkExceptionalZeros (L k)) := by
  obtain ⟨_, hnot_zero, hev⟩ :=
    starkBrauer_sharpness_unramified_tower_window K₀ hK₀ L hunram htower hβ₀
  refine ⟨hnot_zero, ?_⟩
  filter_upwards [hev] with k hk
  rw [← starkExceptional_threshold_eq_sub_radius] at hk
  have hlt : β₀ < starkExceptionalThreshold (L k) := by
    by_contra hge
    exact hk ⟨not_lt.mp hge, hβ₀⟩
  refine ⟨hlt, fun hmem ↦ ?_⟩
  have hIco := (starkExceptional_mem_zeros_iff.mp hmem).1
  linarith [hIco.1]

/-- **Exact Sharpness of `starkExceptionalOptimalThreshold` (`6 - 4 * √2`)**: for every
`1 < logD` and every `c ∈ (6 - 4 * √2, 6 + 4 * √2)`, the double-zero multiplicity function
`m = 2 * 1_{1 - c / logD}` satisfies `StarkWidthHadamardBound m logD` while having multiplicity
`2 > 1` at `1 - c / logD`, showing that single-point Hadamard positivity cannot force simplicity
or uniqueness past `6 - 4 * √2`. -/
theorem starkExceptional_optimalThreshold_sharpness {logD c : ℝ}
    (hD : 1 < logD) (hc_lo : 6 - 4 * Real.sqrt 2 < c) (hc_hi : c < 6 + 4 * Real.sqrt 2) :
    let m : ℂ → ℕ := fun ρ ↦ if ρ = ((1 - c / logD : ℝ) : ℂ) then 2 else 0
    StarkWidthHadamardBound m logD ∧ m ((1 - c / logD : ℝ) : ℂ) = 2 := by
  intro m
  have hc_lo' : starkWidthThresh < c := by
    rw [starkWidth_thresh_def]
    exact hc_lo
  refine ⟨starkWidth_hadamardBound_double_pole_of_gt_thresh hD hc_lo' hc_hi, ?_⟩
  simp [m]

end

end

end NumberField.StarkLagarias
