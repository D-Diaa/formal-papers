/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Set.Finite.Lemmas

/-!
# Discrete Length Spectra and $k$-Systole Self-Intersection Framework

General metric-independent $k$-systole framework over an arbitrary index type `Γ : Type*` with
length function `len : Γ → ℝ` (or combinatorial length `len : Γ → ℕ`) and self-intersection count
`selfInt : Γ → ℕ`. For `k : ℕ`, we define
$\mathcal{G}_{\ge k} = \{\gamma : k \le \mathrm{selfInt}(\gamma)\}$, the $k$-systole length
$s_k = \inf(\mathrm{len}''\mathcal{G}_{\ge k})$, the $k$-systole predicate and set `kSystoles`,
and the maximal self-intersection number $I_k$ of $k$-systoles.

Under `IsDiscreteLengthSpectrum len` (every sublevel set `{γ | len γ ≤ B}` is finite), whenever
$\mathcal{G}_{\ge k}$ is nonempty: $s_k$ is attained, `kSystoles` is finite and nonempty, $I_k$ is
attained by a $k$-systole, and both $s_k$ and $I_k$ satisfy the plateau identity on
$[k_1, I_{k_1}]$. We also specialize to `ℕ`-valued lengths (`natKSystoleLength`,
`IsDiscreteNatLength`), prove transfer theorems along length- and self-intersection-preserving
surjections and subtype restrictions, and include positive, negative, and hypothesis-sharpness
witnesses guarding Mathlib's totalized `sInf`/`sSup` defaults.

## Main declarations

- `SystoleSpectrum.curvesWithSelfIntGe`, `SystoleSpectrum.IsDiscreteLengthSpectrum`
- `SystoleSpectrum.kSystoleLength`, `SystoleSpectrum.IsKSystole`, `SystoleSpectrum.kSystoles`
- `SystoleSpectrum.maxKSystoleSelfIntersection`
- `SystoleSpectrum.exists_isKSystole_of_isDiscrete`,
  `SystoleSpectrum.isKSystole_iff_len_eq_kSystoleLength`
- `SystoleSpectrum.kSystoleLength_le_of_le_selfInt`, `SystoleSpectrum.kSystoleLength_mono`
- `SystoleSpectrum.kSystoles_finite`, `SystoleSpectrum.kSystoles_nonempty`,
  `SystoleSpectrum.bddAbove_selfInt_kSystoles`
- `SystoleSpectrum.exists_isKSystole_selfInt_eq_max`,
  `SystoleSpectrum.le_maxKSystoleSelfIntersection_of_isKSystole`,
  `SystoleSpectrum.le_maxKSystoleSelfIntersection`,
  `SystoleSpectrum.maxKSystoleSelfIntersection_le_of_forall`,
  `SystoleSpectrum.maxKSystoleSelfIntersection_eq_of_isKSystole`
- `SystoleSpectrum.kSystoleLength_eq_of_le_max`,
  `SystoleSpectrum.maxKSystoleSelfIntersection_eq_of_le_max`
- `SystoleSpectrum.IsDiscreteNatLength`, `SystoleSpectrum.natKSystoleLength`,
  `SystoleSpectrum.natKSystoleLength_cast_eq`, `SystoleSpectrum.isKSystole_nat_iff`
- `SystoleSpectrum.kSystoleLength_congr_of_surjective`,
  `SystoleSpectrum.maxKSystoleSelfIntersection_congr_of_surjective`,
  `SystoleSpectrum.kSystoleLength_subtype_eq`,
  `SystoleSpectrum.maxKSystoleSelfIntersection_subtype_eq`
-/

public section

open Set

namespace SystoleSpectrum

/-! ### Section 1: Definitions and basic API -/

section Definitions

variable {Γ : Type*}

/-- The set of curves whose self-intersection number is at least `k` ($\mathcal{G}_{\ge k}$). -/
def curvesWithSelfIntGe (selfInt : Γ → ℕ) (k : ℕ) : Set Γ := {γ | k ≤ selfInt γ}

theorem curvesWithSelfIntGe_def (selfInt : Γ → ℕ) (k : ℕ) :
    curvesWithSelfIntGe selfInt k = {γ | k ≤ selfInt γ} := by rfl

@[simp, grind =]
theorem mem_curvesWithSelfIntGe {selfInt : Γ → ℕ} {k : ℕ} {γ : Γ} :
    γ ∈ curvesWithSelfIntGe selfInt k ↔ k ≤ selfInt γ := by rfl

@[simp]
theorem curvesWithSelfIntGe_zero (selfInt : Γ → ℕ) :
    curvesWithSelfIntGe selfInt 0 = Set.univ := by ext γ; simp

/-- Antitonicity of `curvesWithSelfIntGe` with respect to `k`. -/
theorem curvesWithSelfIntGe_antitone (selfInt : Γ → ℕ) :
    Antitone (curvesWithSelfIntGe selfInt) := fun _ _ hk _ hγ ↦ hk.trans hγ

/-- Inclusion of `curvesWithSelfIntGe` sets for `k₁ ≤ k₂`. -/
theorem curvesWithSelfIntGe_subset_of_le {selfInt : Γ → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    curvesWithSelfIntGe selfInt k₂ ⊆ curvesWithSelfIntGe selfInt k₁ :=
  curvesWithSelfIntGe_antitone selfInt hk

/-- A real-valued length function has discrete length spectrum if every closed sublevel set
`{γ | len γ ≤ B}` is finite. -/
def IsDiscreteLengthSpectrum (len : Γ → ℝ) : Prop := ∀ B : ℝ, {γ | len γ ≤ B}.Finite

theorem isDiscreteLengthSpectrum_def (len : Γ → ℝ) :
    IsDiscreteLengthSpectrum len ↔ ∀ B : ℝ, {γ | len γ ≤ B}.Finite := Iff.rfl

/-- Every closed sublevel set of a discrete length spectrum is finite. -/
theorem IsDiscreteLengthSpectrum.finite_le {len : Γ → ℝ} (h : IsDiscreteLengthSpectrum len)
    (B : ℝ) : {γ | len γ ≤ B}.Finite := h B

/-- The $k$-systole length $s_k = \inf \{ \mathrm{len}(\gamma) : k \le \mathrm{selfInt}(\gamma) \}$.
Totalized `sInf` on `ℝ` defaults to `0` on empty or unbounded-below sets; guard with `Nonempty` and
`BddBelow` (or `IsDiscreteLengthSpectrum`). -/
noncomputable def kSystoleLength (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) : ℝ :=
  sInf (len '' curvesWithSelfIntGe selfInt k)

theorem kSystoleLength_def (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) :
    kSystoleLength len selfInt k = sInf (len '' curvesWithSelfIntGe selfInt k) := by rfl

/-- Totalized-default value of `kSystoleLength` when no curve has self-intersection at least `k`. -/
theorem kSystoleLength_eq_zero_of_empty {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ}
    (hempty : curvesWithSelfIntGe selfInt k = ∅) : kSystoleLength len selfInt k = 0 := by
  rw [kSystoleLength_def, hempty, Set.image_empty, Real.sInf_empty]

/-- A curve `γ` is a $k$-systole if `k ≤ selfInt γ` and `γ` minimizes `len` on
`curvesWithSelfIntGe selfInt k`. -/
def IsKSystole (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) (γ : Γ) : Prop :=
  k ≤ selfInt γ ∧ ∀ γ', k ≤ selfInt γ' → len γ ≤ len γ'

theorem isKSystole_def (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) (γ : Γ) :
    IsKSystole len selfInt k γ ↔ k ≤ selfInt γ ∧ ∀ γ', k ≤ selfInt γ' → len γ ≤ len γ' := Iff.rfl

/-- A $k$-systole has self-intersection number at least `k`. -/
theorem IsKSystole.le_selfInt {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {γ : Γ}
    (h : IsKSystole len selfInt k γ) : k ≤ selfInt γ := h.1

/-- A $k$-systole has length at most that of any curve with self-intersection at least `k`. -/
theorem IsKSystole.len_le {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {γ γ' : Γ}
    (h : IsKSystole len selfInt k γ) (hγ' : k ≤ selfInt γ') : len γ ≤ len γ' := h.2 γ' hγ'

/-- Any two $k$-systoles have equal length. -/
theorem IsKSystole.len_eq {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {γ₁ γ₂ : Γ}
    (h₁ : IsKSystole len selfInt k γ₁) (h₂ : IsKSystole len selfInt k γ₂) : len γ₁ = len γ₂ :=
  le_antisymm (h₁.len_le h₂.le_selfInt) (h₂.len_le h₁.le_selfInt)

/-- Every $k$-systole witnesses `BddBelow (len '' curvesWithSelfIntGe selfInt k)`. -/
theorem IsKSystole.bddBelow_len_image {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {γ : Γ}
    (h : IsKSystole len selfInt k γ) : BddBelow (len '' curvesWithSelfIntGe selfInt k) :=
  ⟨len γ, by rintro x ⟨γ', hγ', rfl⟩; exact h.len_le hγ'⟩

/-- Every $k$-systole attains `kSystoleLength` unconditionally. -/
theorem IsKSystole.len_eq_kSystoleLength {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {γ : Γ}
    (h : IsKSystole len selfInt k γ) : len γ = kSystoleLength len selfInt k := by
  rw [kSystoleLength_def]
  have hleast : IsLeast (len '' curvesWithSelfIntGe selfInt k) (len γ) :=
    ⟨⟨γ, h.le_selfInt, rfl⟩, by rintro x ⟨γ', hγ', rfl⟩; exact h.len_le hγ'⟩
  exact hleast.csInf_eq.symm

/-- A curve in $\mathcal{G}_{\ge k}$ with length at most that of a $k$-systole is a $k$-systole. -/
theorem isKSystole_of_le_of_isKSystole {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {γ₀ γ : Γ}
    (h₀ : IsKSystole len selfInt k γ₀) (hγ : k ≤ selfInt γ) (hle : len γ ≤ len γ₀) :
    IsKSystole len selfInt k γ := ⟨hγ, fun _ hγ' ↦ hle.trans (h₀.len_le hγ')⟩

/-- If `γ` is a $k_1$-systole and `k₁ ≤ k₂ ≤ selfInt γ`, then `γ` is also a $k_2$-systole. -/
theorem IsKSystole.mono_of_le {len : Γ → ℝ} {selfInt : Γ → ℕ} {k₁ k₂ : ℕ} {γ : Γ}
    (h : IsKSystole len selfInt k₁ γ) (hk : k₁ ≤ k₂) (hγ : k₂ ≤ selfInt γ) :
    IsKSystole len selfInt k₂ γ := ⟨hγ, fun _ hγ' ↦ h.len_le (hk.trans hγ')⟩

/-- The set of all $k$-systoles. -/
def kSystoles (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) : Set Γ := {γ | IsKSystole len selfInt k γ}

theorem kSystoles_def (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) :
    kSystoles len selfInt k = {γ | IsKSystole len selfInt k γ} := by rfl

@[simp, grind =]
theorem mem_kSystoles {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {γ : Γ} :
    γ ∈ kSystoles len selfInt k ↔ IsKSystole len selfInt k γ := by rfl

/-- Every $k$-systole belongs to `curvesWithSelfIntGe selfInt k`. -/
theorem kSystoles_subset_curvesWithSelfIntGe (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) :
    kSystoles len selfInt k ⊆ curvesWithSelfIntGe selfInt k := fun _ hγ ↦ hγ.le_selfInt

/-- The maximal self-intersection number $I_k$ of $k$-systoles.
Totalized `sSup` on `ℕ` defaults to `0` on empty or unbounded-above sets; guard with
`IsDiscreteLengthSpectrum` and `Nonempty`. -/
noncomputable def maxKSystoleSelfIntersection (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) : ℕ :=
  sSup (selfInt '' kSystoles len selfInt k)

theorem maxKSystoleSelfIntersection_def (len : Γ → ℝ) (selfInt : Γ → ℕ) (k : ℕ) :
    maxKSystoleSelfIntersection len selfInt k = sSup (selfInt '' kSystoles len selfInt k) := by rfl

/-- Totalized-default value of `maxKSystoleSelfIntersection` when no $k$-systole exists. -/
theorem maxKSystoleSelfIntersection_eq_zero_of_empty {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ}
    (hempty : kSystoles len selfInt k = ∅) :
    maxKSystoleSelfIntersection len selfInt k = 0 := by
  rw [maxKSystoleSelfIntersection_def, hempty, Set.image_empty, csSup_empty]; rfl

end Definitions

/-! ### Section 2: Core theorems for discrete real-valued length spectra -/

section DiscreteReal

variable {Γ : Type*} {len : Γ → ℝ} {selfInt : Γ → ℕ}

/-- Under a discrete length spectrum, every nonempty `curvesWithSelfIntGe selfInt k` admits a
$k$-systole. -/
theorem exists_isKSystole_of_isDiscrete {k : ℕ} (hDisc : IsDiscreteLengthSpectrum len)
    (hne : (curvesWithSelfIntGe selfInt k).Nonempty) : ∃ γ, IsKSystole len selfInt k γ := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  let S : Set Γ := {γ | len γ ≤ len γ₀} ∩ curvesWithSelfIntGe selfInt k
  have hSfin : S.Finite := (hDisc (len γ₀)).inter_of_left _
  have hSne : S.Nonempty := ⟨γ₀, le_refl (len γ₀), hγ₀⟩
  obtain ⟨γ, hγS, hγmin⟩ := Set.exists_min_image S len hSfin hSne
  refine ⟨γ, hγS.2, fun γ' hγ' ↦ ?_⟩
  by_cases hle : len γ' ≤ len γ₀
  · exact hγmin γ' ⟨hle, hγ'⟩
  · exact hγS.1.trans (le_of_not_ge hle)

/-- Under a discrete length spectrum, `len '' curvesWithSelfIntGe selfInt k` is bounded below. -/
theorem bddBelow_len_image_of_isDiscrete {k : ℕ} (hDisc : IsDiscreteLengthSpectrum len) :
    BddBelow (len '' curvesWithSelfIntGe selfInt k) := by
  rcases (curvesWithSelfIntGe selfInt k).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · obtain ⟨γ, hγ⟩ := exists_isKSystole_of_isDiscrete hDisc hne
    exact hγ.bddBelow_len_image

/-- Characterization of $k$-systoles via `kSystoleLength` under `BddBelow`. -/
theorem isKSystole_iff_len_eq_kSystoleLength_of_bddBelow {k : ℕ} {γ : Γ}
    (hBdd : BddBelow (len '' curvesWithSelfIntGe selfInt k)) :
    IsKSystole len selfInt k γ ↔ k ≤ selfInt γ ∧ len γ = kSystoleLength len selfInt k :=
  ⟨fun h ↦ ⟨h.le_selfInt, h.len_eq_kSystoleLength⟩, fun ⟨hγ, hlen⟩ ↦
    ⟨hγ, fun γ' hγ' ↦ by rw [hlen, kSystoleLength_def]; exact csInf_le hBdd ⟨γ', hγ', rfl⟩⟩⟩

/-- Under a discrete length spectrum, `γ` is a $k$-systole iff `k ≤ selfInt γ` and
`len γ = kSystoleLength len selfInt k`. -/
theorem isKSystole_iff_len_eq_kSystoleLength {k : ℕ} {γ : Γ}
    (hDisc : IsDiscreteLengthSpectrum len) :
    IsKSystole len selfInt k γ ↔ k ≤ selfInt γ ∧ len γ = kSystoleLength len selfInt k :=
  isKSystole_iff_len_eq_kSystoleLength_of_bddBelow (bddBelow_len_image_of_isDiscrete hDisc)

/-- Lower bound: `kSystoleLength` is at most `len γ` for every curve with `k ≤ selfInt γ`. -/
theorem kSystoleLength_le_of_le_selfInt {k : ℕ} {γ : Γ}
    (hDisc : IsDiscreteLengthSpectrum len) (hγ : k ≤ selfInt γ) :
    kSystoleLength len selfInt k ≤ len γ :=
  csInf_le (bddBelow_len_image_of_isDiscrete hDisc) ⟨γ, hγ, rfl⟩

/-- Lower bound characterization for `kSystoleLength` on a nonempty family. -/
theorem le_kSystoleLength_of_forall {k : ℕ} {c : ℝ}
    (hne : (curvesWithSelfIntGe selfInt k).Nonempty)
    (hc : ∀ γ, k ≤ selfInt γ → c ≤ len γ) : c ≤ kSystoleLength len selfInt k := by
  rw [kSystoleLength_def]
  exact le_csInf (hne.image len) (by rintro x ⟨γ, hγ, rfl⟩; exact hc γ hγ)

/-- Monotonicity of $k$-systole length: $s_{k_1} \le s_{k_2}$ for $k_1 \le k_2$ when
$\mathcal{G}_{\ge k_2}$ is nonempty. -/
theorem kSystoleLength_mono {k₁ k₂ : ℕ} (hDisc : IsDiscreteLengthSpectrum len)
    (hk : k₁ ≤ k₂) (hne : (curvesWithSelfIntGe selfInt k₂).Nonempty) :
    kSystoleLength len selfInt k₁ ≤ kSystoleLength len selfInt k₂ :=
  csInf_le_csInf (bddBelow_len_image_of_isDiscrete hDisc) (hne.image len)
    (Set.image_mono (curvesWithSelfIntGe_subset_of_le hk))

/-- Under a discrete length spectrum, there are finitely many $k$-systoles. -/
theorem kSystoles_finite {k : ℕ} (hDisc : IsDiscreteLengthSpectrum len) :
    (kSystoles len selfInt k).Finite :=
  (hDisc (kSystoleLength len selfInt k)).subset fun _ hγ ↦ hγ.len_eq_kSystoleLength.le

/-- Under a discrete length spectrum, `kSystoles` is nonempty whenever $\mathcal{G}_{\ge k}$ is. -/
theorem kSystoles_nonempty {k : ℕ} (hDisc : IsDiscreteLengthSpectrum len)
    (hne : (curvesWithSelfIntGe selfInt k).Nonempty) : (kSystoles len selfInt k).Nonempty :=
  exists_isKSystole_of_isDiscrete hDisc hne

/-- Under a discrete length spectrum, `selfInt '' kSystoles` is bounded above. -/
theorem bddAbove_selfInt_kSystoles {k : ℕ} (hDisc : IsDiscreteLengthSpectrum len) :
    BddAbove (selfInt '' kSystoles len selfInt k) :=
  ((kSystoles_finite hDisc).image selfInt).bddAbove

/-- Exact value of `maxKSystoleSelfIntersection` witnessed by a maximal $k$-systole. -/
theorem maxKSystoleSelfIntersection_eq_of_isKSystole {k : ℕ} {γ₀ : Γ}
    (hγ₀ : IsKSystole len selfInt k γ₀)
    (hmax : ∀ γ, IsKSystole len selfInt k γ → selfInt γ ≤ selfInt γ₀) :
    maxKSystoleSelfIntersection len selfInt k = selfInt γ₀ := by
  rw [maxKSystoleSelfIntersection_def]
  exact IsGreatest.csSup_eq ⟨⟨γ₀, hγ₀, rfl⟩, by rintro m ⟨γ, hγ, rfl⟩; exact hmax γ hγ⟩

/-- Under a discrete length spectrum, a $k$-systole attains `maxKSystoleSelfIntersection`. -/
theorem exists_isKSystole_selfInt_eq_max {k : ℕ} (hDisc : IsDiscreteLengthSpectrum len)
    (hne : (curvesWithSelfIntGe selfInt k).Nonempty) :
    ∃ γ, IsKSystole len selfInt k γ ∧
      selfInt γ = maxKSystoleSelfIntersection len selfInt k := by
  obtain ⟨γ, hγ, hmax⟩ := Set.exists_max_image (kSystoles len selfInt k) selfInt
    (kSystoles_finite hDisc) (kSystoles_nonempty hDisc hne)
  exact ⟨γ, hγ, (maxKSystoleSelfIntersection_eq_of_isKSystole hγ hmax).symm⟩

/-- Every $k$-systole has self-intersection number at most `maxKSystoleSelfIntersection`. -/
theorem le_maxKSystoleSelfIntersection_of_isKSystole {k : ℕ} {γ : Γ}
    (hDisc : IsDiscreteLengthSpectrum len) (hγ : IsKSystole len selfInt k γ) :
    selfInt γ ≤ maxKSystoleSelfIntersection len selfInt k :=
  le_csSup (bddAbove_selfInt_kSystoles hDisc) ⟨γ, hγ, rfl⟩

/-- When $\mathcal{G}_{\ge k}$ is nonempty and the length spectrum is discrete, $k \le I_k$. -/
theorem le_maxKSystoleSelfIntersection {k : ℕ} (hDisc : IsDiscreteLengthSpectrum len)
    (hne : (curvesWithSelfIntGe selfInt k).Nonempty) :
    k ≤ maxKSystoleSelfIntersection len selfInt k := by
  obtain ⟨γ, hγ⟩ := exists_isKSystole_of_isDiscrete hDisc hne
  exact hγ.le_selfInt.trans (le_maxKSystoleSelfIntersection_of_isKSystole hDisc hγ)

/-- Upper bound on `maxKSystoleSelfIntersection` from a uniform upper bound on all $k$-systoles. -/
theorem maxKSystoleSelfIntersection_le_of_forall {k m : ℕ}
    (hm : ∀ γ, IsKSystole len selfInt k γ → selfInt γ ≤ m) :
    maxKSystoleSelfIntersection len selfInt k ≤ m := by
  rw [maxKSystoleSelfIntersection_def]
  exact csSup_le' (by rintro n ⟨γ, hγ, rfl⟩; exact hm γ hγ)

/-! ### Section 3: Plateau invariance between $k_1$ and $I_{k_1}$ -/

/-- Plateau invariance of $k$-systole length: $s_{k_2} = s_{k_1}$ for $k_1 \le k_2 \le I_{k_1}$. -/
theorem kSystoleLength_eq_of_le_max {k₁ k₂ : ℕ} (hDisc : IsDiscreteLengthSpectrum len)
    (hne₁ : (curvesWithSelfIntGe selfInt k₁).Nonempty)
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ maxKSystoleSelfIntersection len selfInt k₁) :
    kSystoleLength len selfInt k₂ = kSystoleLength len selfInt k₁ := by
  obtain ⟨γ, hγ₁, hmax⟩ := exists_isKSystole_selfInt_eq_max hDisc hne₁
  have hγ₂ : IsKSystole len selfInt k₂ γ := hγ₁.mono_of_le hk₁₂ (hmax ▸ hk₂)
  rw [← hγ₂.len_eq_kSystoleLength, hγ₁.len_eq_kSystoleLength]

/-- Plateau invariance of maximal self-intersection: $I_{k_2} = I_{k_1}$ for
$k_1 \le k_2 \le I_{k_1}$. -/
theorem maxKSystoleSelfIntersection_eq_of_le_max {k₁ k₂ : ℕ}
    (hDisc : IsDiscreteLengthSpectrum len)
    (hne₁ : (curvesWithSelfIntGe selfInt k₁).Nonempty)
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ maxKSystoleSelfIntersection len selfInt k₁) :
    maxKSystoleSelfIntersection len selfInt k₂ =
      maxKSystoleSelfIntersection len selfInt k₁ := by
  obtain ⟨γ, hγ₁, hmax⟩ := exists_isKSystole_selfInt_eq_max hDisc hne₁
  have hγ₂ : IsKSystole len selfInt k₂ γ := hγ₁.mono_of_le hk₁₂ (hmax ▸ hk₂)
  rw [← hmax]
  refine maxKSystoleSelfIntersection_eq_of_isKSystole hγ₂ fun γ' hγ' ↦ ?_
  have hγ'₁ : IsKSystole len selfInt k₁ γ' :=
    isKSystole_of_le_of_isKSystole hγ₁ (hk₁₂.trans hγ'.le_selfInt) (hγ'.len_le hγ₂.le_selfInt)
  rw [hmax]
  exact le_maxKSystoleSelfIntersection_of_isKSystole hDisc hγ'₁

end DiscreteReal

/-! ### Section 4: Natural-number length specialization -/

section NatLength

variable {Γ : Type*} {len : Γ → ℕ} {selfInt : Γ → ℕ}

/-- A natural-number length function is discrete if every sublevel set `{γ | len γ ≤ B}` is
finite. -/
def IsDiscreteNatLength (len : Γ → ℕ) : Prop := ∀ B : ℕ, {γ | len γ ≤ B}.Finite

theorem isDiscreteNatLength_def (len : Γ → ℕ) :
    IsDiscreteNatLength len ↔ ∀ B : ℕ, {γ | len γ ≤ B}.Finite := Iff.rfl

/-- Every closed sublevel set of a discrete `ℕ`-valued length function is finite. -/
theorem IsDiscreteNatLength.finite_le (h : IsDiscreteNatLength len) (B : ℕ) :
    {γ | len γ ≤ B}.Finite := h B

/-- A discrete `ℕ`-valued length yields a discrete `ℝ`-valued length spectrum after casting. -/
theorem IsDiscreteNatLength.isDiscreteLengthSpectrum (h : IsDiscreteNatLength len) :
    IsDiscreteLengthSpectrum (fun γ ↦ (len γ : ℝ)) := by
  intro B
  obtain ⟨N, hBN⟩ := exists_nat_ge B
  exact (h N).subset fun _ hγ ↦ Nat.cast_le.mp (le_trans hγ hBN)

/-- Casting a natural-number length to `ℝ` preserves discreteness in both directions. -/
theorem isDiscreteLengthSpectrum_natCast_iff :
    IsDiscreteLengthSpectrum (fun γ ↦ (len γ : ℝ)) ↔ IsDiscreteNatLength len := by
  refine ⟨fun h B ↦ ?_, fun h ↦ h.isDiscreteLengthSpectrum⟩
  have hsub : {γ | len γ ≤ B} = {γ | (len γ : ℝ) ≤ (B : ℝ)} := by
    ext γ; exact (Nat.cast_le (α := ℝ)).symm
  rw [hsub]; exact h B

/-- The `ℕ`-valued $k$-systole length `sInf (len '' curvesWithSelfIntGe selfInt k)`.
Totalized `Nat.sInf` defaults to `0` on empty sets. -/
noncomputable def natKSystoleLength (len : Γ → ℕ) (selfInt : Γ → ℕ) (k : ℕ) : ℕ :=
  sInf (len '' curvesWithSelfIntGe selfInt k)

theorem natKSystoleLength_def (len : Γ → ℕ) (selfInt : Γ → ℕ) (k : ℕ) :
    natKSystoleLength len selfInt k = sInf (len '' curvesWithSelfIntGe selfInt k) := by rfl

/-- Totalized-default value of `natKSystoleLength` when `curvesWithSelfIntGe selfInt k = ∅`. -/
theorem natKSystoleLength_eq_zero_of_empty {k : ℕ}
    (hempty : curvesWithSelfIntGe selfInt k = ∅) : natKSystoleLength len selfInt k = 0 := by
  rw [natKSystoleLength_def, hempty, Set.image_empty, Nat.sInf_empty]

/-- Unconditional lower bound: `natKSystoleLength ≤ len γ` whenever `k ≤ selfInt γ`. -/
theorem natKSystoleLength_le_of_le_selfInt {k : ℕ} {γ : Γ} (hγ : k ≤ selfInt γ) :
    natKSystoleLength len selfInt k ≤ len γ := Nat.sInf_le ⟨γ, hγ, rfl⟩

/-- Lower bound characterization for `natKSystoleLength` on a nonempty family. -/
theorem le_natKSystoleLength_of_forall {k m : ℕ}
    (hne : (curvesWithSelfIntGe selfInt k).Nonempty)
    (hm : ∀ γ, k ≤ selfInt γ → m ≤ len γ) : m ≤ natKSystoleLength len selfInt k := by
  rw [natKSystoleLength_def]
  exact le_csInf (hne.image len) (by rintro n ⟨γ, hγ, rfl⟩; exact hm γ hγ)

/-- Monotonicity of `natKSystoleLength` in `k` (no discreteness hypothesis needed). -/
theorem natKSystoleLength_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hne : (curvesWithSelfIntGe selfInt k₂).Nonempty) :
    natKSystoleLength len selfInt k₁ ≤ natKSystoleLength len selfInt k₂ :=
  csInf_le_csInf (OrderBot.bddBelow _) (hne.image len)
    (Set.image_mono (curvesWithSelfIntGe_subset_of_le hk))

/-- By well-ordering of `ℕ`, `natKSystoleLength` is attained whenever $\mathcal{G}_{\ge k}$ is
nonempty, without any discreteness assumption. -/
theorem exists_len_eq_natKSystoleLength {k : ℕ}
    (hne : (curvesWithSelfIntGe selfInt k).Nonempty) :
    ∃ γ, k ≤ selfInt γ ∧ len γ = natKSystoleLength len selfInt k := by
  obtain ⟨γ, hγ, hlen⟩ := Nat.sInf_mem (hne.image len)
  exact ⟨γ, hγ, hlen⟩

/-- Every nonempty `curvesWithSelfIntGe selfInt k` admits a combinatorial $k$-systole for
`ℕ`-valued length, without any discreteness assumption. -/
theorem exists_isKSystole_nat {k : ℕ} (hne : (curvesWithSelfIntGe selfInt k).Nonempty) :
    ∃ γ, IsKSystole (fun γ ↦ (len γ : ℝ)) selfInt k γ := by
  obtain ⟨γ, hγ, hlen⟩ := exists_len_eq_natKSystoleLength (len := len) hne
  exact ⟨γ, hγ, fun _ hγ' ↦ Nat.cast_le.mpr (hlen ▸ natKSystoleLength_le_of_le_selfInt hγ')⟩

/-- Agreement between `natKSystoleLength` cast to `ℝ` and `kSystoleLength` on nonempty families. -/
theorem natKSystoleLength_cast_eq {k : ℕ} (hne : (curvesWithSelfIntGe selfInt k).Nonempty) :
    (natKSystoleLength len selfInt k : ℝ) =
      kSystoleLength (fun γ ↦ (len γ : ℝ)) selfInt k := by
  obtain ⟨γ, hγ, hlen⟩ := exists_len_eq_natKSystoleLength (len := len) hne
  have hsys : IsKSystole (fun γ ↦ (len γ : ℝ)) selfInt k γ :=
    ⟨hγ, fun _ hγ' ↦ Nat.cast_le.mpr (hlen ▸ natKSystoleLength_le_of_le_selfInt hγ')⟩
  rw [← hlen, hsys.len_eq_kSystoleLength]

/-- Characterization of `IsKSystole` for `ℕ`-valued length without real casts. -/
theorem isKSystole_nat_iff_forall {k : ℕ} {γ : Γ} :
    IsKSystole (fun γ ↦ (len γ : ℝ)) selfInt k γ ↔
      k ≤ selfInt γ ∧ ∀ γ', k ≤ selfInt γ' → len γ ≤ len γ' :=
  ⟨fun ⟨hγ, hmin⟩ ↦ ⟨hγ, fun γ' hγ' ↦ Nat.cast_le.mp (hmin γ' hγ')⟩,
   fun ⟨hγ, hmin⟩ ↦ ⟨hγ, fun γ' hγ' ↦ Nat.cast_le.mpr (hmin γ' hγ')⟩⟩

/-- Characterization of `IsKSystole` for `ℕ`-valued length via `natKSystoleLength`. -/
theorem isKSystole_nat_iff {k : ℕ} {γ : Γ} :
    IsKSystole (fun γ ↦ (len γ : ℝ)) selfInt k γ ↔
      k ≤ selfInt γ ∧ len γ = natKSystoleLength len selfInt k := by
  rw [isKSystole_nat_iff_forall]
  refine ⟨fun ⟨hγ, hmin⟩ ↦ ?_, fun ⟨hγ, hlen⟩ ↦
    ⟨hγ, fun _ hγ' ↦ hlen ▸ natKSystoleLength_le_of_le_selfInt hγ'⟩⟩
  obtain ⟨γ', hγ', hlen⟩ := exists_len_eq_natKSystoleLength (len := len) ⟨γ, hγ⟩
  exact ⟨hγ, le_antisymm (hlen ▸ hmin γ' hγ') (natKSystoleLength_le_of_le_selfInt hγ)⟩

end NatLength

/-! ### Section 5: Metric-independence transfer and subtype restriction -/

section Transfer

private theorem image_set_of_surjective {Γ₁ Γ₂ : Type*} {f : Γ₁ → Γ₂}
    (hf : Function.Surjective f) {s₁ : Set Γ₁} {s₂ : Set Γ₂}
    (hs : ∀ x, f x ∈ s₂ ↔ x ∈ s₁) : f '' s₁ = s₂ := by
  ext y
  refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (hs x).mpr hx, fun hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, (hs x).mp hy, rfl⟩

private theorem image_eq_of_surjective {Γ₁ Γ₂ α : Type*} {f : Γ₁ → Γ₂}
    (hf : Function.Surjective f) {g₁ : Γ₁ → α} {g₂ : Γ₂ → α} (hg : ∀ x, g₂ (f x) = g₁ x)
    {s₁ : Set Γ₁} {s₂ : Set Γ₂} (hs : ∀ x, f x ∈ s₂ ↔ x ∈ s₁) : g₁ '' s₁ = g₂ '' s₂ := by
  ext y
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨f x, (hs x).mpr hx, (hg x).trans hy⟩, fun ⟨z, hz, hy⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf z
  exact ⟨x, (hs x).mp hz, (hg x).symm.trans hy⟩

private theorem finite_sublevel_of_surjective {Γ₁ Γ₂ α : Type*} [LE α] {f : Γ₁ → Γ₂}
    (hf : Function.Surjective f) {g₁ : Γ₁ → α} {g₂ : Γ₂ → α} (hg : ∀ x, g₂ (f x) = g₁ x)
    (B : α) (hfin : {x | g₁ x ≤ B}.Finite) : {y | g₂ y ≤ B}.Finite := by
  rw [← image_set_of_surjective hf (s₁ := {x | g₁ x ≤ B}) (s₂ := {y | g₂ y ≤ B})
    fun x ↦ by simp [hg x]]
  exact hfin.image f

variable {Γ₁ Γ₂ : Type*}

/-- A surjective map preserving `selfInt` maps `curvesWithSelfIntGe` onto `curvesWithSelfIntGe`. -/
theorem image_curvesWithSelfIntGe_of_surjective {f : Γ₁ → Γ₂} (hf : Function.Surjective f)
    {selfInt₁ : Γ₁ → ℕ} {selfInt₂ : Γ₂ → ℕ} (hint : ∀ γ, selfInt₂ (f γ) = selfInt₁ γ) (k : ℕ) :
    f '' curvesWithSelfIntGe selfInt₁ k = curvesWithSelfIntGe selfInt₂ k :=
  image_set_of_surjective hf fun γ ↦ by simp [hint γ]

/-- Discreteness of a real-valued length spectrum transfers along a length-preserving surjection. -/
theorem IsDiscreteLengthSpectrum.of_surjective {f : Γ₁ → Γ₂} (hf : Function.Surjective f)
    {len₁ : Γ₁ → ℝ} {len₂ : Γ₂ → ℝ} (hlen : ∀ γ, len₂ (f γ) = len₁ γ)
    (hDisc : IsDiscreteLengthSpectrum len₁) : IsDiscreteLengthSpectrum len₂ :=
  fun B ↦ finite_sublevel_of_surjective hf hlen B (hDisc B)

/-- Discreteness of a `ℕ`-valued length function transfers along a length-preserving surjection. -/
theorem IsDiscreteNatLength.of_surjective {f : Γ₁ → Γ₂} (hf : Function.Surjective f)
    {len₁ : Γ₁ → ℕ} {len₂ : Γ₂ → ℕ} (hlen : ∀ γ, len₂ (f γ) = len₁ γ)
    (hDisc : IsDiscreteNatLength len₁) : IsDiscreteNatLength len₂ :=
  fun B ↦ finite_sublevel_of_surjective hf hlen B (hDisc B)

/-- `kSystoleLength` is invariant under surjections preserving length and self-intersection. -/
theorem kSystoleLength_congr_of_surjective {f : Γ₁ → Γ₂} (hf : Function.Surjective f)
    {len₁ : Γ₁ → ℝ} {len₂ : Γ₂ → ℝ} (hlen : ∀ γ, len₂ (f γ) = len₁ γ)
    {selfInt₁ : Γ₁ → ℕ} {selfInt₂ : Γ₂ → ℕ} (hint : ∀ γ, selfInt₂ (f γ) = selfInt₁ γ) (k : ℕ) :
    kSystoleLength len₁ selfInt₁ k = kSystoleLength len₂ selfInt₂ k := by
  rw [kSystoleLength_def, kSystoleLength_def]
  exact congrArg sInf (image_eq_of_surjective hf hlen fun γ ↦ by
    simp [mem_curvesWithSelfIntGe, hint γ])

/-- `natKSystoleLength` is invariant under surjections preserving length and self-intersection. -/
theorem natKSystoleLength_congr_of_surjective {f : Γ₁ → Γ₂} (hf : Function.Surjective f)
    {len₁ : Γ₁ → ℕ} {len₂ : Γ₂ → ℕ} (hlen : ∀ γ, len₂ (f γ) = len₁ γ)
    {selfInt₁ : Γ₁ → ℕ} {selfInt₂ : Γ₂ → ℕ} (hint : ∀ γ, selfInt₂ (f γ) = selfInt₁ γ) (k : ℕ) :
    natKSystoleLength len₁ selfInt₁ k = natKSystoleLength len₂ selfInt₂ k := by
  rw [natKSystoleLength_def, natKSystoleLength_def]
  exact congrArg sInf (image_eq_of_surjective hf hlen fun γ ↦ by
    simp [mem_curvesWithSelfIntGe, hint γ])

/-- A curve is a $k$-systole iff its image under a length- and self-intersection-preserving
surjection is a $k$-systole. -/
theorem isKSystole_iff_of_surjective {f : Γ₁ → Γ₂} (hf : Function.Surjective f)
    {len₁ : Γ₁ → ℝ} {len₂ : Γ₂ → ℝ} (hlen : ∀ γ, len₂ (f γ) = len₁ γ)
    {selfInt₁ : Γ₁ → ℕ} {selfInt₂ : Γ₂ → ℕ} (hint : ∀ γ, selfInt₂ (f γ) = selfInt₁ γ)
    (k : ℕ) (γ : Γ₁) :
    IsKSystole len₂ selfInt₂ k (f γ) ↔ IsKSystole len₁ selfInt₁ k γ := by
  constructor
  · rintro ⟨hγ, hmin⟩
    refine ⟨hint γ ▸ hγ, fun γ' hγ' ↦ ?_⟩
    simpa [hlen γ, hlen γ'] using hmin (f γ') (by rw [hint]; exact hγ')
  · rintro ⟨hγ, hmin⟩
    refine ⟨by rw [hint]; exact hγ, fun γ₂ hγ₂ ↦ ?_⟩
    obtain ⟨γ', rfl⟩ := hf γ₂
    simpa [hlen γ, hlen γ'] using hmin γ' (hint γ' ▸ hγ₂)

/-- A length- and self-intersection-preserving surjection maps `kSystoles` onto `kSystoles`. -/
theorem image_kSystoles_of_surjective {f : Γ₁ → Γ₂} (hf : Function.Surjective f)
    {len₁ : Γ₁ → ℝ} {len₂ : Γ₂ → ℝ} (hlen : ∀ γ, len₂ (f γ) = len₁ γ)
    {selfInt₁ : Γ₁ → ℕ} {selfInt₂ : Γ₂ → ℕ} (hint : ∀ γ, selfInt₂ (f γ) = selfInt₁ γ) (k : ℕ) :
    f '' kSystoles len₁ selfInt₁ k = kSystoles len₂ selfInt₂ k :=
  image_set_of_surjective hf (isKSystole_iff_of_surjective hf hlen hint k)

/-- `maxKSystoleSelfIntersection` is invariant under surjections preserving length and
self-intersection. -/
theorem maxKSystoleSelfIntersection_congr_of_surjective {f : Γ₁ → Γ₂}
    (hf : Function.Surjective f)
    {len₁ : Γ₁ → ℝ} {len₂ : Γ₂ → ℝ} (hlen : ∀ γ, len₂ (f γ) = len₁ γ)
    {selfInt₁ : Γ₁ → ℕ} {selfInt₂ : Γ₂ → ℕ} (hint : ∀ γ, selfInt₂ (f γ) = selfInt₁ γ) (k : ℕ) :
    maxKSystoleSelfIntersection len₁ selfInt₁ k =
      maxKSystoleSelfIntersection len₂ selfInt₂ k := by
  rw [maxKSystoleSelfIntersection_def, maxKSystoleSelfIntersection_def]
  exact congrArg sSup (image_eq_of_surjective hf hint fun γ ↦
    isKSystole_iff_of_surjective hf hlen hint k γ)

section SubtypeRestriction

variable {Γ : Type*}

private theorem image_subtype_eq {α : Type*} {P : Γ → Prop} {g : Γ → α}
    {s₁ : Set (Subtype P)} {s₂ : Set Γ} (hP : ∀ x ∈ s₂, P x)
    (hs : ∀ x : Subtype P, x ∈ s₁ ↔ x.val ∈ s₂) :
    (fun x : Subtype P ↦ g x.val) '' s₁ = g '' s₂ := by
  ext y
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x.val, (hs x).mp hx, hy⟩,
    fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hP x hx⟩, (hs ⟨x, hP x hx⟩).mpr hx, hy⟩⟩

/-- Restricting a discrete real-valued length spectrum to any subtype preserves discreteness. -/
theorem IsDiscreteLengthSpectrum.subtype {len : Γ → ℝ} (hDisc : IsDiscreteLengthSpectrum len)
    (P : Γ → Prop) : IsDiscreteLengthSpectrum (fun γ : Subtype P ↦ len γ.val) :=
  fun B ↦ (hDisc B).preimage Subtype.val_injective.injOn

/-- Restricting a discrete `ℕ`-valued length function to any subtype preserves discreteness. -/
theorem IsDiscreteNatLength.subtype {len : Γ → ℕ} (hDisc : IsDiscreteNatLength len)
    (P : Γ → Prop) : IsDiscreteNatLength (fun γ : Subtype P ↦ len γ.val) :=
  fun B ↦ (hDisc B).preimage Subtype.val_injective.injOn

/-- Restricting to a subtype `P` containing `curvesWithSelfIntGe selfInt k` preserves
`kSystoleLength`. -/
theorem kSystoleLength_subtype_eq {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {P : Γ → Prop}
    (hP : ∀ γ, k ≤ selfInt γ → P γ) :
    kSystoleLength (fun γ : Subtype P ↦ len γ.val) (fun γ : Subtype P ↦ selfInt γ.val) k =
      kSystoleLength len selfInt k := by
  rw [kSystoleLength_def, kSystoleLength_def]
  exact congrArg sInf (image_subtype_eq hP fun _ ↦ Iff.rfl)

/-- Restricting to a subtype `P` containing `curvesWithSelfIntGe selfInt k` preserves
`natKSystoleLength`. -/
theorem natKSystoleLength_subtype_eq {len : Γ → ℕ} {selfInt : Γ → ℕ} {k : ℕ} {P : Γ → Prop}
    (hP : ∀ γ, k ≤ selfInt γ → P γ) :
    natKSystoleLength (fun γ : Subtype P ↦ len γ.val) (fun γ : Subtype P ↦ selfInt γ.val) k =
      natKSystoleLength len selfInt k := by
  rw [natKSystoleLength_def, natKSystoleLength_def]
  exact congrArg sInf (image_subtype_eq hP fun _ ↦ Iff.rfl)

/-- Restricting to a subtype `P` containing `curvesWithSelfIntGe selfInt k` preserves
`IsKSystole`. -/
theorem isKSystole_subtype_iff {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ} {P : Γ → Prop}
    (hP : ∀ γ, k ≤ selfInt γ → P γ) (γ : Subtype P) :
    IsKSystole (fun x : Subtype P ↦ len x.val) (fun x : Subtype P ↦ selfInt x.val) k γ ↔
      IsKSystole len selfInt k γ.val :=
  ⟨fun ⟨hγ, hmin⟩ ↦ ⟨hγ, fun γ' hγ' ↦ hmin ⟨γ', hP γ' hγ'⟩ hγ'⟩,
   fun ⟨hγ, hmin⟩ ↦ ⟨hγ, fun γ' hγ' ↦ hmin γ'.val hγ'⟩⟩

/-- Restricting to a subtype `P` containing `curvesWithSelfIntGe selfInt k` preserves
`maxKSystoleSelfIntersection`. -/
theorem maxKSystoleSelfIntersection_subtype_eq {len : Γ → ℝ} {selfInt : Γ → ℕ} {k : ℕ}
    {P : Γ → Prop} (hP : ∀ γ, k ≤ selfInt γ → P γ) :
    maxKSystoleSelfIntersection (fun γ : Subtype P ↦ len γ.val)
        (fun γ : Subtype P ↦ selfInt γ.val) k =
      maxKSystoleSelfIntersection len selfInt k := by
  rw [maxKSystoleSelfIntersection_def, maxKSystoleSelfIntersection_def]
  exact congrArg sSup (image_subtype_eq (fun _ hγ ↦ hP _ hγ.le_selfInt)
    (isKSystole_subtype_iff hP))

end SubtypeRestriction

end Transfer

/-! ### Section 6: Positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive witness: `id : ℕ → ℕ` is a discrete natural-number length function. -/
theorem isDiscreteNatLength_id : IsDiscreteNatLength (id : ℕ → ℕ) := fun B ↦ Set.finite_le_nat B

/-- Positive witness: `Nat.cast : ℕ → ℝ` has discrete length spectrum. -/
theorem isDiscreteLengthSpectrum_natCast : IsDiscreteLengthSpectrum (fun n : ℕ ↦ (n : ℝ)) :=
  isDiscreteNatLength_id.isDiscreteLengthSpectrum

/-- Negative witness: constant zero `ℕ → ℝ` does not have discrete length spectrum. -/
theorem not_isDiscreteLengthSpectrum_const : ¬ IsDiscreteLengthSpectrum (fun _ : ℕ ↦ (0 : ℝ)) :=
  fun h ↦ Set.infinite_univ (by simpa using h 0)

/-- Negative witness: constant zero `ℕ → ℕ` is not a discrete natural-number length. -/
theorem not_isDiscreteNatLength_zero : ¬ IsDiscreteNatLength (fun _ : ℕ ↦ (0 : ℕ)) :=
  fun h ↦ Set.infinite_univ (by simpa using h 0)

/-- Exact-value witness on `ℕ` with `len n = n` and `selfInt n = n`: `kSystoleLength = k`. -/
theorem kSystoleLength_natCast_id (k : ℕ) :
    kSystoleLength (fun n : ℕ ↦ (n : ℝ)) id k = (k : ℝ) :=
  (show IsKSystole (fun n : ℕ ↦ (n : ℝ)) id k k from
    ⟨le_rfl, fun _ hγ ↦ Nat.cast_le.mpr hγ⟩).len_eq_kSystoleLength.symm

/-- Exact-value witness on `ℕ` with `len n = n` and `selfInt n = n`:
`maxKSystoleSelfIntersection = k`. -/
theorem maxKSystoleSelfIntersection_natCast_id (k : ℕ) :
    maxKSystoleSelfIntersection (fun n : ℕ ↦ (n : ℝ)) id k = k := by
  have hsys : IsKSystole (fun n : ℕ ↦ (n : ℝ)) id k k :=
    ⟨le_rfl, fun _ hγ ↦ Nat.cast_le.mpr hγ⟩
  exact maxKSystoleSelfIntersection_eq_of_isKSystole hsys fun n hn ↦
    Nat.cast_le.mp (hn.len_le le_rfl)

/-- Sharpness witness for `kSystoles_finite`: dropping discreteness with `len _ = 0` yields
infinitely many $k$-systoles. -/
theorem kSystoles_const_zero_infinite (k : ℕ) :
    (kSystoles (fun _ : ℕ ↦ (0 : ℝ)) id k).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n + k)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n ↦ ?_
  rw [mem_kSystoles, isKSystole_def]
  exact ⟨Nat.le_add_left k n, fun _ _ ↦ le_rfl⟩

/-- Sharpness witness for Mathlib's totalized `Nat.sSup`: with `len _ = 0` and `selfInt = id`,
`maxKSystoleSelfIntersection = 0` for every `k` (violating `k ≤ I_k` when `1 ≤ k`). -/
theorem maxKSystoleSelfIntersection_const_zero (k : ℕ) :
    maxKSystoleSelfIntersection (fun _ : ℕ ↦ (0 : ℝ)) id k = 0 := by
  rw [maxKSystoleSelfIntersection_def]
  exact Set.Infinite.Nat.sSup_eq_zero (by simpa using kSystoles_const_zero_infinite k)

/-- Sharpness witness for `exists_isKSystole_of_isDiscrete`: dropping discreteness with
`len n = -(n : ℝ)` gives a nonempty family with no $k$-systole. -/
theorem not_exists_isKSystole_neg_natCast (k : ℕ) :
    ¬ ∃ n : ℕ, IsKSystole (fun m : ℕ ↦ -(m : ℝ)) id k n := by
  rintro ⟨n, hn⟩
  have hle : -(n : ℝ) ≤ -((n + 1 : ℕ) : ℝ) := hn.len_le (hn.le_selfInt.trans (Nat.le_succ n))
  exact (Nat.lt_succ_self n).not_ge (Nat.cast_le.mp (neg_le_neg_iff.mp hle))

end Witnesses

end SystoleSpectrum
