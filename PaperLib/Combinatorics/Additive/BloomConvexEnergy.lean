/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.ConvexFinset

/-!
# Bloom's Convex Additive Energy Bound, Geometric Base Cases, and Convexity Sharpness

This module establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
unconditional base cases and convexity-sharpness counterexamples for additive energy bounds on
finite subsets `A : Finset ℝ`, together with standard asymptotic and absorbed-constant consequences
of Bloom's `123 / 50` convex additive energy bound (`Finset.BloomConvexEnergyBound`):

1. **Geometric-progression base cases**: exact quadratic additive energy upper bound
   `Finset.addEnergy_geomTwoFinset_le` (`E[geomTwoFinset n] ≤ 2 * n ^ 2`) on the powers-of-two
   Sidon family `Finset.geomTwoFinset n`, yielding the unconditional verification
   `Finset.isAddConvex_and_addEnergy_geomTwoFinset_le_bloom`.
2. **Non-convex discrete intervals and sharpness**: the real discrete interval
   `Finset.natInterval m = {0, 1, ..., 3m - 1} ⊆ ℝ` with membership, cardinality, emptiness, and
   monotonicity API; failure of additive convexity for `m ≥ 1`
   (`Finset.not_isAddConvex_natInterval`); the cubic additive energy lower bound
   `Finset.addEnergy_natInterval_ge` (`m ^ 3 ≤ E[natInterval m]`); and refutation of any subcubic
   energy bound `η < 3` (in particular exponent `123 / 50`) when additive convexity is omitted
   (`Finset.not_exists_addEnergy_le_of_lt_three`, `Finset.not_forall_addEnergy_le_bloomExponent`).
3. **Deductions from `Finset.BloomConvexEnergyBound`**: explicit `ε`–`C` formulation
   (`Finset.bloom_convex_addEnergy_le`), admissible-exponent specializations
   (`Finset.hasConvexAddEnergyBound_bloom`, `Finset.hasConvexAddEnergyBound_of_bloom_le`), and the
   absorbed-constant large-cardinality form `Finset.exists_card_le_addEnergy_le_bloom`.

## Main definitions

* `Finset.natInterval`: the discrete real interval `{0, 1, ..., 3m - 1} ⊆ ℝ` of cardinality
  `3 * m`.

## Main results

* `Finset.addEnergy_geomTwoFinset_le`, `Finset.isAddConvex_and_addEnergy_geomTwoFinset_le_bloom`:
  quadratic Sidon energy upper bound and unconditional `123 / 50 + ε` verification on
  `Finset.geomTwoFinset n`.
* `Finset.natInterval_def`, `Finset.natInterval_zero`, `Finset.mem_natInterval_iff`,
  `PaperLib.Finset.natCast_mem_natInterval_iff`, `PaperLib.Finset.natCast_mem_natInterval`,
  `Finset.card_natInterval`, `PaperLib.Finset.natInterval_eq_empty_iff`,
  `PaperLib.Finset.natInterval_nonempty_iff`, `PaperLib.Finset.natInterval_mono`:
  structural API for `Finset.natInterval`.
* `Finset.not_isAddConvex_natInterval`, `Finset.addEnergy_natInterval_ge`,
  `Finset.not_exists_addEnergy_le_of_lt_three`, `Finset.not_forall_addEnergy_le_bloomExponent`:
  failure of additive convexity on `natInterval m`, cubic energy lower bound, and sharpness of
  convexity for subcubic bounds.
* `Finset.bloom_convex_addEnergy_le`, `Finset.hasConvexAddEnergyBound_bloom`,
  `Finset.hasConvexAddEnergyBound_of_bloom_le`, `Finset.exists_card_le_addEnergy_le_bloom`:
  consequences of `Finset.BloomConvexEnergyBound`.

## References

* T. F. Bloom, *Control and its applications in additive combinatorics* (2025), arXiv:2501.09470.
* [T. Tao and V. H. Vu, *Additive combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Chapter 2, ISBN 0-521-85386-9, Zbl 1127.11002.

## Tags

additive combinatorics, convex sets, additive energy, Sidon sets
-/

public section

open scoped Combinatorics.Additive

namespace Finset

/-! ### Base Cases (under standard Lean axioms) and Convexity-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Quadratic upper bound (under standard Lean axioms) on the additive energy of the powers-of-two
Sidon set `Finset.geomTwoFinset n = {1, 2, ..., 2^{n-1}} ⊆ ℝ`: `E[geomTwoFinset n] ≤ 2 * n ^ 2`. -/
theorem addEnergy_geomTwoFinset_le (n : ℕ) : E[geomTwoFinset n] ≤ 2 * n ^ 2 := by
  classical
  rw [addEnergy_eq_card_filter]
  let G := geomTwoFinset n
  let Q : Finset ((ℝ × ℝ) × ℝ × ℝ) :=
    {x ∈ (G ×ˢ G) ×ˢ G ×ˢ G | x.1.1 + x.1.2 = x.2.1 + x.2.2}
  let T : Finset (ℝ × ℝ × Bool) := G ×ˢ G ×ˢ (Finset.univ : Finset Bool)
  let f : ((ℝ × ℝ) × ℝ × ℝ) → ℝ × ℝ × Bool :=
    fun x ↦ (x.1.1, x.1.2, decide (x.1.1 = x.2.1))
  have hmaps : Set.MapsTo f (Q : Set _) (T : Set _) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
    simp only [Q, mem_coe, mem_filter, mem_product] at hx
    exact mem_coe.mpr (mem_product.mpr ⟨hx.1.1.1, mem_product.mpr ⟨hx.1.1.2, mem_univ _⟩⟩)
  have hinj : Set.InjOn f (Q : Set _) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ h₁ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ h₂ hfeq
    simp only [Q, G, mem_coe, mem_filter, mem_product] at h₁ h₂
    simp only [f, Prod.mk.injEq] at hfeq
    rcases hfeq with ⟨rfl, rfl, hbool⟩
    have hsid₁ := (geomTwoFinset_add_eq_iff h₁.1.1.1 h₁.1.1.2 h₁.1.2.1 h₁.1.2.2).mp h₁.2
    have hsid₂ := (geomTwoFinset_add_eq_iff h₂.1.1.1 h₂.1.1.2 h₂.1.2.1 h₂.1.2.2).mp h₂.2
    by_cases heq : a₁ = b₁
    · simp only [heq, decide_true, true_eq_decide_iff] at hbool
      subst heq hbool
      have hb₂ : b₂ = a₂ := by linarith [h₁.2]
      have hb₂' : b₂' = a₂ := by linarith [h₂.2]
      subst hb₂ hb₂'
      rfl
    · simp only [heq, decide_false, false_eq_decide_iff] at hbool
      rcases hsid₁ with ⟨hab, -⟩ | ⟨rfl, rfl⟩
      · exact (heq hab).elim
      · rcases hsid₂ with ⟨hab', -⟩ | ⟨hb₂', hb₁'⟩
        · exact (hbool hab').elim
        · subst hb₂' hb₁'
          rfl
  calc
    #Q ≤ #T := card_le_card_of_injOn f hmaps hinj
    _ = 2 * n ^ 2 := by
      simp only [T, G, card_product, card_geomTwoFinset, card_univ, Fintype.card_bool]
      ring

/-- Unconditional base case (under standard Lean axioms) of Bloom's convex additive energy bound on
the powers-of-two convex family `Finset.geomTwoFinset n`: for every `n : ℕ` and `ε > 0`,
`geomTwoFinset n` is additively convex and satisfies
`E[geomTwoFinset n] ≤ 2 * #(geomTwoFinset n) ^ (123 / 50 + ε)`. -/
theorem isAddConvex_and_addEnergy_geomTwoFinset_le_bloom (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (geomTwoFinset n).IsAddConvex ∧
      (E[geomTwoFinset n] : ℝ) ≤ 2 * (#(geomTwoFinset n) : ℝ) ^ ((123 / 50 : ℝ) + ε) := by
  refine ⟨isAddConvex_geomTwoFinset n, ?_⟩
  rw [card_geomTwoFinset]
  cases n with
  | zero =>
    rw [geomTwoFinset_zero, addEnergy_empty_left, Nat.cast_zero,
      Real.zero_rpow (by linarith : (123 / 50 : ℝ) + ε ≠ 0), mul_zero]
  | succ m =>
    have hn1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hquad : (E[geomTwoFinset (m + 1)] : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast addEnergy_geomTwoFinset_le (m + 1)
    rw [← Real.rpow_natCast] at hquad
    exact hquad.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)) (by norm_num))

/-- The discrete real interval `{0, 1, ..., 3m - 1} ⊆ ℝ` of cardinality `3m`, serving as the
canonical non-convex arithmetic-progression witness with maximal cubic additive energy. -/
@[expose] noncomputable def natInterval (m : ℕ) : Finset ℝ :=
  (Finset.range (3 * m)).image ((↑) : ℕ → ℝ)

/-- Definitional equality unfolding `Finset.natInterval`. -/
theorem natInterval_def (m : ℕ) :
    natInterval m = (Finset.range (3 * m)).image ((↑) : ℕ → ℝ) :=
  rfl

/-- `Finset.natInterval 0` is empty. -/
@[simp]
theorem natInterval_zero : natInterval 0 = ∅ := by
  simp [natInterval]

/-- Membership characterization for `Finset.natInterval`. -/
theorem mem_natInterval_iff {m : ℕ} {x : ℝ} :
    x ∈ natInterval m ↔ ∃ k < 3 * m, (k : ℝ) = x := by
  simp [natInterval]

/-- Cardinality of `Finset.natInterval m` is `3 * m`. -/
@[simp]
theorem card_natInterval (m : ℕ) : #(natInterval m) = 3 * m := by
  rw [natInterval, card_image_of_injective _ Nat.cast_injective, card_range]

end BaseCasesAndSharpness

end Finset

namespace PaperLib.Finset

/-- Natural-number membership characterization for `Finset.natInterval`. -/
@[simp]
theorem natCast_mem_natInterval_iff {m k : ℕ} : (k : ℝ) ∈ Finset.natInterval m ↔ k < 3 * m := by
  simp [Finset.natInterval, Nat.cast_inj]

/-- Every natural number strictly below `3 * m` lies in `Finset.natInterval m`. -/
theorem natCast_mem_natInterval {m k : ℕ} (hk : k < 3 * m) : (k : ℝ) ∈ Finset.natInterval m :=
  natCast_mem_natInterval_iff.mpr hk

/-- `Finset.natInterval m` is empty if and only if `m = 0`. -/
@[simp]
theorem natInterval_eq_empty_iff {m : ℕ} : Finset.natInterval m = ∅ ↔ m = 0 := by
  rw [← Finset.card_eq_zero, Finset.card_natInterval, mul_eq_zero]
  simp

/-- `Finset.natInterval m` is nonempty if and only if `0 < m`. -/
@[simp]
theorem natInterval_nonempty_iff {m : ℕ} : (Finset.natInterval m).Nonempty ↔ 0 < m := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, natInterval_eq_empty_iff, Nat.pos_iff_ne_zero]

/-- `Finset.natInterval` is monotone in `m`. -/
@[gcongr]
theorem natInterval_mono {m n : ℕ} (hmn : m ≤ n) :
    Finset.natInterval m ⊆ Finset.natInterval n := by
  rw [Finset.natInterval_def, Finset.natInterval_def]
  exact Finset.image_subset_image (Finset.range_mono (Nat.mul_le_mul_left 3 hmn))

end PaperLib.Finset

namespace Finset

section BaseCasesAndSharpness

/-- For every `m ≥ 1`, `Finset.natInterval m` has constant consecutive gaps `1` and is therefore
not additively convex. -/
theorem not_isAddConvex_natInterval {m : ℕ} (hm : 1 ≤ m) : ¬ (natInterval m).IsAddConvex := by
  rw [natInterval_def, isAddConvex_image_range_iff (fun _ _ hij _ ↦ Nat.cast_lt.mpr hij)]
  intro hgap
  have h0 := hgap 0 (by omega)
  push_cast at h0
  linarith

/-- Cubic additive energy lower bound on the non-convex interval `Finset.natInterval m`:
`m ^ 3 ≤ E[natInterval m]` for every `m : ℕ`. -/
theorem addEnergy_natInterval_ge (m : ℕ) : m ^ 3 ≤ E[natInterval m] := by
  classical
  rw [addEnergy_eq_card_filter]
  let I := natInterval m
  let S : Finset (ℕ × ℕ × ℕ) := Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m
  let Q : Finset ((ℝ × ℝ) × ℝ × ℝ) :=
    {x ∈ (I ×ˢ I) ×ˢ I ×ˢ I | x.1.1 + x.1.2 = x.2.1 + x.2.2}
  let g : ℕ × ℕ × ℕ → (ℝ × ℝ) × ℝ × ℝ :=
    fun t ↦ ((((t.1 + m : ℕ) : ℝ), (t.2.1 : ℝ)),
      ((t.2.2 : ℝ), ((t.1 + m + t.2.1 - t.2.2 : ℕ) : ℝ)))
  have hmaps : Set.MapsTo g (S : Set _) (Q : Set _) := by
    rintro ⟨i, j, k⟩ ht
    simp only [S, mem_coe, mem_product, mem_range] at ht
    rcases ht with ⟨hi, hj, hk⟩
    have hmem1 : ((i + m : ℕ) : ℝ) ∈ I := PaperLib.Finset.natCast_mem_natInterval (by omega)
    have hmem2 : (j : ℝ) ∈ I := PaperLib.Finset.natCast_mem_natInterval (by omega)
    have hmem3 : (k : ℝ) ∈ I := PaperLib.Finset.natCast_mem_natInterval (by omega)
    have hmem4 : ((i + m + j - k : ℕ) : ℝ) ∈ I :=
      PaperLib.Finset.natCast_mem_natInterval (by omega)
    have hsum_nat : (i + m) + j = k + (i + m + j - k) := by omega
    have hsum : ((i + m : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) + ((i + m + j - k : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    exact mem_coe.mpr (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨hmem1, hmem2⟩, mem_product.mpr ⟨hmem3, hmem4⟩⟩, hsum⟩)
  have hinj : Set.InjOn g (S : Set _) := by
    rintro ⟨i₁, j₁, k₁⟩ - ⟨i₂, j₂, k₂⟩ - hgeq
    simp only [g, Prod.mk.injEq, Nat.cast_inj] at hgeq
    rcases hgeq with ⟨⟨hi, rfl⟩, ⟨rfl, -⟩⟩
    have hi' : i₁ = i₂ := by omega
    subst hi'
    rfl
  calc
    m ^ 3 = #S := by
      simp only [S, card_product, card_range]
      ring
    _ ≤ #Q := card_le_card_of_injOn g hmaps hinj

/-- Necessity of additive convexity for any subcubic additive energy bound: if `η < 3`, there is no
constant `C > 0` such that `E[A] ≤ C * #A ^ η` holds for all finite sets `A ⊆ ℝ`. -/
theorem not_exists_addEnergy_le_of_lt_three {η : ℝ} (hη : η < 3) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, (E[A] : ℝ) ≤ C * (#A : ℝ) ^ η := by
  rintro ⟨C, hC, hbound⟩
  let δ : ℝ := 3 - η
  have hδ : 0 < δ := sub_pos.mpr hη
  have hK_pos : 0 < 3 ^ η * C := mul_pos (Real.rpow_pos_of_pos (by norm_num) η) hC
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((3 ^ η * C) ^ (1 / δ)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [(le_max_left 1 _).trans_lt hm]
  have hm_gt : (3 ^ η * C) ^ (1 / δ) < (m : ℝ) := (le_max_right 1 _).trans_lt hm
  have hI := hbound (natInterval m)
  rw [card_natInterval, Nat.cast_mul, Nat.cast_ofNat] at hI
  have hlow : (m : ℝ) ^ (3 : ℝ) ≤ (E[natInterval m] : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast addEnergy_natInterval_ge m
  have hmul : (3 * (m : ℝ)) ^ η = (3 : ℝ) ^ η * (m : ℝ) ^ η :=
    Real.mul_rpow (by norm_num) hm_pos.le
  have hcmp : (m : ℝ) ^ (3 : ℝ) ≤ ((3 : ℝ) ^ η * C) * (m : ℝ) ^ η := by
    rw [hmul] at hI
    linarith
  have hsplit : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ δ * (m : ℝ) ^ η := by
    rw [← Real.rpow_add hm_pos]
    congr 1
    dsimp only [δ]
    ring
  rw [hsplit] at hcmp
  have hle : (m : ℝ) ^ δ ≤ (3 : ℝ) ^ η * C :=
    le_of_mul_le_mul_right hcmp (Real.rpow_pos_of_pos hm_pos η)
  have hlt : (3 : ℝ) ^ η * C < (m : ℝ) ^ δ := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hK_pos.le _) hm_gt hδ
    rwa [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  exact hlt.not_ge hle

/-- Sharpness of the `Finset.IsAddConvex` hypothesis in Bloom's theorem: dropping additive
convexity makes `∀ ε > 0, ∃ C > 0, ∀ A : Finset ℝ, E[A] ≤ C * #A ^ (123 / 50 + ε)` false. -/
theorem not_forall_addEnergy_le_bloomExponent :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ A : Finset ℝ, (E[A] : ℝ) ≤ C * (#A : ℝ) ^ ((123 / 50 : ℝ) + ε) := by
  intro hall
  exact not_exists_addEnergy_le_of_lt_three (η := (123 / 50 : ℝ) + 1 / 50) (by norm_num)
    (hall (1 / 50) (by norm_num))

end BaseCasesAndSharpness

/-! ### Bloom's Convex Additive Energy Bound (under `BloomConvexEnergyBound`) and Corollaries -/

section BloomPillar

/-- **Bloom's Convex Additive Energy bound** (T. F. Bloom, 2025), deduced from the explicit
hypothesis `Finset.BloomConvexEnergyBound`: for every `ε > 0`, there exists `C > 0` such that
every additively convex finite set `A ⊆ ℝ` satisfies `E[A] ≤ C * #A ^ (123 / 50 + ε)`. -/
theorem bloom_convex_addEnergy_le (hBloom : BloomConvexEnergyBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ A : Finset ℝ, A.IsAddConvex → (E[A] : ℝ) ≤ C * (#A : ℝ) ^ ((123 / 50 : ℝ) + ε) :=
  hasConvexAddEnergyBound_iff.mp (bloomConvexEnergyBound_iff.mp hBloom)

/-- `HasConvexAddEnergyBound (123 / 50)` from the explicit hypothesis `BloomConvexEnergyBound`. -/
theorem hasConvexAddEnergyBound_bloom (hBloom : BloomConvexEnergyBound) :
    HasConvexAddEnergyBound (123 / 50 : ℝ) :=
  bloomConvexEnergyBound_iff.mp hBloom

/-- Monotonicity specialization of `BloomConvexEnergyBound` to any exponent `θ ≥ 123 / 50`. -/
theorem hasConvexAddEnergyBound_of_bloom_le (hBloom : BloomConvexEnergyBound) {θ : ℝ}
    (hθ : (123 / 50 : ℝ) ≤ θ) : HasConvexAddEnergyBound θ :=
  (hasConvexAddEnergyBound_bloom hBloom).mono hθ

/-- Absorbed-constant large-cardinality form of `BloomConvexEnergyBound`: for every `ε > 0`, every
sufficiently large additively convex finite set `A ⊆ ℝ` satisfies `E[A] ≤ #A ^ (123 / 50 + ε)`. -/
theorem exists_card_le_addEnergy_le_bloom (hBloom : BloomConvexEnergyBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ A : Finset ℝ, A.IsAddConvex → N₀ ≤ #A →
      (E[A] : ℝ) ≤ (#A : ℝ) ^ ((123 / 50 : ℝ) + ε) := by
  obtain ⟨C, hC, hbound⟩ := bloom_convex_addEnergy_le hBloom (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (C ^ (2 / ε)))
  have hN₀1 : 1 ≤ N₀ := by
    have : (1 : ℝ) < (N₀ : ℝ) := (le_max_left 1 _).trans_lt hN₀
    exact_mod_cast this.le
  refine ⟨N₀, hN₀1, fun A hA hcard ↦ ?_⟩
  have hA_gt : C ^ (2 / ε) < (#A : ℝ) :=
    ((le_max_right 1 _).trans_lt hN₀).trans_le (Nat.cast_le.mpr hcard)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    have : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hN₀1.trans hcard
    linarith
  have hC_le : C ≤ (#A : ℝ) ^ (ε / 2) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hA_gt (by linarith : 0 < ε / 2)
    rw [← Real.rpow_mul hC.le, show (2 / ε) * (ε / 2) = 1 by field_simp, Real.rpow_one] at hpow
    exact hpow.le
  calc
    (E[A] : ℝ) ≤ C * (#A : ℝ) ^ ((123 / 50 : ℝ) + ε / 2) := hbound A hA
    _ ≤ (#A : ℝ) ^ (ε / 2) * (#A : ℝ) ^ ((123 / 50 : ℝ) + ε / 2) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hA_pos.le _)
    _ = (#A : ℝ) ^ ((123 / 50 : ℝ) + ε) := by
      rw [← Real.rpow_add hA_pos]
      congr 1
      ring

end BloomPillar

end Finset
