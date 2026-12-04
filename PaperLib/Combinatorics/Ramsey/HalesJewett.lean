module

public import PaperLib.Combinatorics.Ramsey.CombinatorialSubspace
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Hales--Jewett Theorem and Exact Small-Alphabet Thresholds

This module develops universe-polymorphic and cardinal-indexed Hales--Jewett predicates,
finiteness of Hales--Jewett numbers `Combinatorics.halesJewettNumber`, threshold monotonicity and
boundary evaluations, and the exact evaluation `HJ(2, ℓ) = ℓ`:

1. **Hales--Jewett predicate (`Combinatorics.IsHalesJewettOn`, `Combinatorics.IsHalesJewett`)**:
   the threshold predicate on arbitrary types `Λ : Type u` and `C : Type v`, invariance under
   equivalences, dimension monotonicity, and cardinal equivalence via `Fin n` and `Fin ℓ`.
2. **Hales--Jewett numbers (`Combinatorics.halesJewettNumber`)**: finiteness via Mathlib's
   `Combinatorics.Line.exists_mono_in_high_dimension`, attainment, threshold equivalence,
   positivity for `1 ≤ ℓ`, coordinate/palette monotonicity, degenerate values ($HJ(n, 0) = 0$,
   $HJ(0, \ell) = HJ(1, \ell) = HJ(n, 1) = 1$), and the exact two-letter evaluation
   `Combinatorics.halesJewettNumber_two_right` ($HJ(2, \ell) = \ell$).

## Main declarations

- `Combinatorics.IsHalesJewettOn`, `Combinatorics.IsHalesJewettOn.of_equiv`,
  `Combinatorics.IsHalesJewettOn.mono_dim`, `Combinatorics.isHalesJewettOn_iff_exists_color`
- `Combinatorics.IsHalesJewett`, `Combinatorics.isHalesJewett_iff_fin`,
  `Combinatorics.isHalesJewett_iff_forall_card`,
  `Combinatorics.IsHalesJewett.exists_mono_line_of_card`,
  `Combinatorics.isHalesJewett_iff_exists_color`, `Combinatorics.IsHalesJewett.mono_dim`
- `Combinatorics.exists_isHalesJewett`, `Combinatorics.halesJewettNumber`,
  `Combinatorics.isHalesJewett_halesJewettNumber`, `Combinatorics.halesJewettNumber_le`,
  `Combinatorics.halesJewettNumber_le_iff`, `Combinatorics.halesJewettNumber_pos`
- `Combinatorics.halesJewettNumber_zero_right`, `Combinatorics.halesJewettNumber_zero_left`,
  `Combinatorics.halesJewettNumber_one_left`, `Combinatorics.halesJewettNumber_one_right`,
  `Combinatorics.halesJewettNumber_mono_right`, `Combinatorics.halesJewettNumber_mono_left`,
  `Combinatorics.halesJewettNumber_two_right`
-/

public section

namespace Combinatorics

section HalesJewettNumbers

universe u v

/-- `IsHalesJewettOn k Λ C` holds when every `C`-coloring of `Fin k → Λ` admits a combinatorial
line on which the coloring takes at most one value. -/
def IsHalesJewettOn (k : ℕ) (Λ : Type u) (C : Type v) : Prop :=
  ∀ c : (Fin k → Λ) → C,
    ∃ L : Set (Fin k → Λ), IsCombinatorialLine L ∧
      ∀ ⦃ρ₁ : Fin k → Λ⦄, ρ₁ ∈ L → ∀ ⦃ρ₂ : Fin k → Λ⦄, ρ₂ ∈ L → c ρ₁ = c ρ₂

/-- Definitional equality for `Combinatorics.IsHalesJewettOn`. -/
theorem isHalesJewettOn_def (k : ℕ) (Λ : Type u) (C : Type v) :
    IsHalesJewettOn k Λ C =
      (∀ c : (Fin k → Λ) → C,
        ∃ L : Set (Fin k → Λ), IsCombinatorialLine L ∧
          ∀ ⦃ρ₁ : Fin k → Λ⦄, ρ₁ ∈ L → ∀ ⦃ρ₂ : Fin k → Λ⦄, ρ₂ ∈ L → c ρ₁ = c ρ₂) := by
  rfl

/-- Characterization of `Combinatorics.IsHalesJewettOn`. -/
theorem isHalesJewettOn_iff {k : ℕ} {Λ : Type u} {C : Type v} :
    IsHalesJewettOn k Λ C ↔
      ∀ c : (Fin k → Λ) → C,
        ∃ L : Set (Fin k → Λ), IsCombinatorialLine L ∧
          ∀ ⦃ρ₁ : Fin k → Λ⦄, ρ₁ ∈ L → ∀ ⦃ρ₂ : Fin k → Λ⦄, ρ₂ ∈ L → c ρ₁ = c ρ₂ := by
  rfl

/-- Transport of `Combinatorics.IsHalesJewettOn` along equivalences on the alphabet and
color palette. -/
theorem IsHalesJewettOn.of_equiv {k : ℕ} {Λ : Type*} {Λ' : Type*} {C : Type*} {C' : Type*}
    (eΛ : Λ ≃ Λ') (eC : C ≃ C') (h : IsHalesJewettOn k Λ C) :
    IsHalesJewettOn k Λ' C' := by
  intro c
  obtain ⟨L₀, hL₀, hmono⟩ := h fun v ↦ eC.symm (c (eΛ ∘ v))
  obtain ⟨u, hu, η, rfl⟩ := isCombinatorialLine_iff.mp hL₀
  refine ⟨combLineSet u (eΛ ∘ η),
    isCombinatorialLine_iff.mpr ⟨u, hu, eΛ ∘ η, rfl⟩, ?_⟩
  intro ρ₁ h₁ ρ₂ h₂
  obtain ⟨h1f, h1c⟩ := mem_combLineSet_iff.mp h₁
  obtain ⟨h2f, h2c⟩ := mem_combLineSet_iff.mp h₂
  have h1mem : (eΛ.symm ∘ ρ₁) ∈ combLineSet u η :=
    mem_combLineSet_iff.mpr ⟨fun i hi ↦ by simp [h1f i hi], fun i hi j hj ↦ by simp [h1c i hi j hj]⟩
  have h2mem : (eΛ.symm ∘ ρ₂) ∈ combLineSet u η :=
    mem_combLineSet_iff.mpr ⟨fun i hi ↦ by simp [h2f i hi], fun i hi j hj ↦ by simp [h2c i hi j hj]⟩
  have hcomp₁ : eΛ ∘ (eΛ.symm ∘ ρ₁) = ρ₁ := by ext i; simp
  have hcomp₂ : eΛ ∘ (eΛ.symm ∘ ρ₂) = ρ₂ := by ext i; simp
  have heq := hmono h1mem h2mem
  change eC.symm (c (eΛ ∘ (eΛ.symm ∘ ρ₁))) = eC.symm (c (eΛ ∘ (eΛ.symm ∘ ρ₂))) at heq
  rw [hcomp₁, hcomp₂] at heq
  exact eC.symm.injective heq

/-- Upward persistence of `Combinatorics.IsHalesJewettOn` in the dimension `k`. -/
theorem IsHalesJewettOn.mono_dim {k₁ k₂ : ℕ} {Λ : Type u} {C : Type v} (hk : k₁ ≤ k₂)
    (h : IsHalesJewettOn k₁ Λ C) : IsHalesJewettOn k₂ Λ C := by
  by_cases hΛ : Nonempty Λ
  · obtain ⟨a₀⟩ := hΛ
    intro c
    let lift : (Fin k₁ → Λ) → (Fin k₂ → Λ) := fun v j ↦
      if hj : j.1 < k₁ then v ⟨j.1, hj⟩ else a₀
    obtain ⟨L₀, hL₀, hmono⟩ := h (c ∘ lift)
    obtain ⟨u₀, ⟨i₀, hi₀⟩, η₀, rfl⟩ := isCombinatorialLine_iff.mp hL₀
    let u : Set (Fin k₂) := {j | ∃ hlt : j.1 < k₁, (⟨j.1, hlt⟩ : Fin k₁) ∈ u₀}
    let η : {j : Fin k₂ // j ∉ u} → Λ := fun ⟨j, hj⟩ ↦
      if hlt : j.1 < k₁ then η₀ ⟨⟨j.1, hlt⟩, fun hmem ↦ hj ⟨hlt, hmem⟩⟩ else a₀
    refine ⟨combLineSet u η,
      isCombinatorialLine_iff.mpr ⟨u, ⟨Fin.castLE hk i₀, ⟨i₀.2, hi₀⟩⟩, η, rfl⟩, ?_⟩
    intro ρ₁ h₁ ρ₂ h₂
    obtain ⟨h1f, h1c⟩ := mem_combLineSet_iff.mp h₁
    obtain ⟨h2f, h2c⟩ := mem_combLineSet_iff.mp h₂
    have hρ₁ : lift (fun i ↦ ρ₁ (Fin.castLE hk i)) = ρ₁ := by
      funext j
      by_cases hj : j.1 < k₁
      · simp [lift, hj]
      · have hj_not : j ∉ u := fun ⟨hlt, _⟩ ↦ hj hlt
        simp only [lift, hj, dite_false]
        simpa [η, hj] using (h1f j hj_not).symm
    have hρ₂ : lift (fun i ↦ ρ₂ (Fin.castLE hk i)) = ρ₂ := by
      funext j
      by_cases hj : j.1 < k₁
      · simp [lift, hj]
      · have hj_not : j ∉ u := fun ⟨hlt, _⟩ ↦ hj hlt
        simp only [lift, hj, dite_false]
        simpa [η, hj] using (h2f j hj_not).symm
    have hmem₁ : (fun i : Fin k₁ ↦ ρ₁ (Fin.castLE hk i)) ∈ combLineSet u₀ η₀ := by
      refine mem_combLineSet_iff.mpr ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · have hi' : Fin.castLE hk i ∉ u := fun ⟨_, hm⟩ ↦ hi hm
        simpa [η, i.2] using h1f (Fin.castLE hk i) hi'
      · exact h1c _ ⟨i.2, hi⟩ _ ⟨j.2, hj⟩
    have hmem₂ : (fun i : Fin k₁ ↦ ρ₂ (Fin.castLE hk i)) ∈ combLineSet u₀ η₀ := by
      refine mem_combLineSet_iff.mpr ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · have hi' : Fin.castLE hk i ∉ u := fun ⟨_, hm⟩ ↦ hi hm
        simpa [η, i.2] using h2f (Fin.castLE hk i) hi'
      · exact h2c _ ⟨i.2, hi⟩ _ ⟨j.2, hj⟩
    have heq := hmono hmem₁ hmem₂
    change c (lift (fun i ↦ ρ₁ (Fin.castLE hk i))) =
      c (lift (fun i ↦ ρ₂ (Fin.castLE hk i))) at heq
    rwa [hρ₁, hρ₂] at heq
  · intro c
    by_cases hk₂ : k₂ = 0
    · subst hk₂
      obtain rfl : k₁ = 0 := by omega
      exact h c
    · have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero hk₂
      refine ⟨combLineSet Set.univ (fun ⟨i, hi⟩ ↦ False.elim (hi (Set.mem_univ i))),
        isCombinatorialLine_iff.mpr ⟨Set.univ, ⟨⟨0, hk₂_pos⟩, Set.mem_univ _⟩, _, rfl⟩,
        fun ρ₁ _ ↦ ?_⟩
      exact False.elim (hΛ ⟨ρ₁ ⟨0, hk₂_pos⟩⟩)

/-- Whenever `Nonempty Λ ∨ Nonempty C`, constancy on a combinatorial line `L` is equivalent to
the existence of a common color `col : C` on `L`. -/
theorem isHalesJewettOn_iff_exists_color {k : ℕ} {Λ : Type u} {C : Type v}
    (hne : Nonempty Λ ∨ Nonempty C) :
    IsHalesJewettOn k Λ C ↔
      ∀ c : (Fin k → Λ) → C,
        ∃ L : Set (Fin k → Λ), IsCombinatorialLine L ∧ ∃ col : C, ∀ ρ ∈ L, c ρ = col := by
  constructor
  · intro h c
    obtain ⟨L, hL, hmono⟩ := h c
    refine ⟨L, hL, ?_⟩
    rcases hne with _ | hC
    · obtain ⟨ρ₀, hρ₀⟩ := hL.nonempty_of_nonempty
      exact ⟨c ρ₀, fun ρ hρ ↦ hmono hρ hρ₀⟩
    · classical
      by_cases hLne : L.Nonempty
      · obtain ⟨ρ₀, hρ₀⟩ := hLne
        exact ⟨c ρ₀, fun ρ hρ ↦ hmono hρ hρ₀⟩
      · exact ⟨Classical.arbitrary C, fun ρ hρ ↦ absurd ⟨ρ, hρ⟩ hLne⟩
  · intro h c
    obtain ⟨L, hL, col, hcol⟩ := h c
    exact ⟨L, hL, fun ρ₁ h₁ ρ₂ h₂ ↦ (hcol ρ₁ h₁).trans (hcol ρ₂ h₂).symm⟩

/-- `IsHalesJewett n ℓ k` holds when every `Fin ℓ`-coloring (equivalently, every `C`-coloring
for `|Λ| = n` and `|C| = ℓ`) of `Fin k → Λ` admits a combinatorial line on which the coloring
takes at most one value. -/
def IsHalesJewett (n ℓ k : ℕ) : Prop :=
  IsHalesJewettOn k (Fin n) (Fin ℓ)

/-- Definitional equality for `Combinatorics.IsHalesJewett`. -/
theorem isHalesJewett_def (n ℓ k : ℕ) :
    IsHalesJewett n ℓ k = IsHalesJewettOn k (Fin n) (Fin ℓ) := by
  rfl

/-- Characterization of `Combinatorics.IsHalesJewett` on the canonical finite types `Fin n` and
`Fin ℓ`. -/
theorem isHalesJewett_iff_fin {n ℓ k : ℕ} :
    IsHalesJewett n ℓ k ↔
      ∀ c : (Fin k → Fin n) → Fin ℓ,
        ∃ L : Set (Fin k → Fin n), IsCombinatorialLine L ∧
          ∀ ⦃ρ₁ : Fin k → Fin n⦄, ρ₁ ∈ L → ∀ ⦃ρ₂ : Fin k → Fin n⦄, ρ₂ ∈ L → c ρ₁ = c ρ₂ := by
  rfl

/-- Universe-polymorphic elimination of `Combinatorics.IsHalesJewett` onto arbitrary finite
types `Λ : Type*` and `C : Type*`. -/
theorem IsHalesJewett.exists_mono_line_of_card {Λ : Type*} {C : Type*} [Fintype Λ] [Fintype C]
    {n ℓ k : ℕ} (h : IsHalesJewett n ℓ k) (hΛ : Fintype.card Λ = n) (hC : Fintype.card C = ℓ)
    (c : (Fin k → Λ) → C) :
    ∃ L : Set (Fin k → Λ), IsCombinatorialLine L ∧
      ∀ ⦃ρ₁ : Fin k → Λ⦄, ρ₁ ∈ L → ∀ ⦃ρ₂ : Fin k → Λ⦄, ρ₂ ∈ L → c ρ₁ = c ρ₂ :=
  (IsHalesJewettOn.of_equiv (Fintype.equivFinOfCardEq hΛ).symm
    (Fintype.equivFinOfCardEq hC).symm h) c

/-- Universe-polymorphic characterization of `Combinatorics.IsHalesJewett` across all finite
alphabets `Λ : Type u` of cardinality `n` and finite palettes `C : Type v` of cardinality `ℓ`. -/
theorem isHalesJewett_iff_forall_card {n ℓ k : ℕ} :
    IsHalesJewett n ℓ k ↔
      ∀ (Λ : Type u) [Fintype Λ], Fintype.card Λ = n →
      ∀ (C : Type v) [Fintype C], Fintype.card C = ℓ → IsHalesJewettOn k Λ C := by
  constructor
  · intro h Λ _ hΛ C _ hC
    exact fun c ↦ h.exists_mono_line_of_card hΛ hC c
  · intro h
    have hcardΛ : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hcardC : Fintype.card (ULift.{v} (Fin ℓ)) = ℓ := by simp
    exact IsHalesJewettOn.of_equiv Equiv.ulift Equiv.ulift
      (h (ULift.{u} (Fin n)) hcardΛ (ULift.{v} (Fin ℓ)) hcardC)

/-- Whenever `1 ≤ n ∨ 1 ≤ ℓ`, constancy on a combinatorial line `L` is equivalent to the
existence of a common color `col : C` on `L`. -/
theorem isHalesJewett_iff_exists_color {n ℓ k : ℕ} (hne : 1 ≤ n ∨ 1 ≤ ℓ) :
    IsHalesJewett n ℓ k ↔
      ∀ (Λ : Type u) [Fintype Λ], Fintype.card Λ = n →
      ∀ (C : Type v) [Fintype C], Fintype.card C = ℓ →
      ∀ c : (Fin k → Λ) → C,
      ∃ L : Set (Fin k → Λ), IsCombinatorialLine L ∧ ∃ col : C, ∀ ρ ∈ L, c ρ = col := by
  rw [isHalesJewett_iff_forall_card.{u, v}]
  refine ⟨fun h Λ _ hΛ C _ hC ↦ ?_, fun h Λ _ hΛ C _ hC ↦ ?_⟩
  · have hne' : Nonempty Λ ∨ Nonempty C := by
      rcases hne with hn | hℓ
      · exact Or.inl (Fintype.card_pos_iff.mp (hΛ.symm ▸ hn))
      · exact Or.inr (Fintype.card_pos_iff.mp (hC.symm ▸ hℓ))
    exact (isHalesJewettOn_iff_exists_color hne').mp (h Λ hΛ C hC)
  · have hne' : Nonempty Λ ∨ Nonempty C := by
      rcases hne with hn | hℓ
      · exact Or.inl (Fintype.card_pos_iff.mp (hΛ.symm ▸ hn))
      · exact Or.inr (Fintype.card_pos_iff.mp (hC.symm ▸ hℓ))
    exact (isHalesJewettOn_iff_exists_color hne').mpr (h Λ hΛ C hC)

/-- Upward persistence of `Combinatorics.IsHalesJewett` in the dimension `k`. -/
theorem IsHalesJewett.mono_dim {n ℓ k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : IsHalesJewett n ℓ k₁) :
    IsHalesJewett n ℓ k₂ :=
  IsHalesJewettOn.mono_dim hk h

/-- The **Hales--Jewett theorem**: for all `n, ℓ : ℕ`, there exists `k : ℕ` satisfying
`IsHalesJewett n ℓ k`. -/
theorem exists_isHalesJewett (n ℓ : ℕ) : ∃ k : ℕ, IsHalesJewett n ℓ k := by
  obtain ⟨ι, hfin, hι⟩ := Line.exists_mono_in_high_dimension (Fin n) (Fin ℓ)
  refine ⟨@Fintype.card ι hfin, isHalesJewett_iff_fin.mpr fun c ↦ ?_⟩
  let e : ι ≃ Fin (@Fintype.card ι hfin) := @Fintype.equivFin ι hfin
  obtain ⟨l, col, hcol⟩ := hι fun v ↦ c (v ∘ e.symm)
  let l' : Line (Fin n) (Fin (@Fintype.card ι hfin)) :=
    ⟨l.idxFun ∘ e.symm, let ⟨j, hj⟩ := l.proper; ⟨e j, by simp [hj]⟩⟩
  refine ⟨Set.range l', isCombinatorialLine_iff_exists_range_line.mpr ⟨l', rfl⟩, ?_⟩
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  exact (hcol x₁).trans (hcol x₂).symm

/-- The **Hales--Jewett number** `HJ(n, ℓ)`: the minimum dimension `k` such that every
`ℓ`-coloring of `(Fin n)^k` contains a monochromatic combinatorial line. -/
noncomputable def halesJewettNumber (n ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | IsHalesJewett n ℓ k}

/-- Definitional equality for `Combinatorics.halesJewettNumber`. -/
theorem halesJewettNumber_def (n ℓ : ℕ) :
    halesJewettNumber n ℓ = sInf {k : ℕ | IsHalesJewett n ℓ k} := by
  rfl

/-- Attainment of the Hales--Jewett threshold. -/
theorem isHalesJewett_halesJewettNumber (n ℓ : ℕ) :
    IsHalesJewett n ℓ (halesJewettNumber n ℓ) := by
  have hne : {k : ℕ | IsHalesJewett n ℓ k}.Nonempty := exists_isHalesJewett n ℓ
  exact Nat.sInf_mem hne

/-- Every threshold `k` with `IsHalesJewett n ℓ k` upper-bounds `halesJewettNumber n ℓ`. -/
theorem halesJewettNumber_le {n ℓ k : ℕ} (h : IsHalesJewett n ℓ k) :
    halesJewettNumber n ℓ ≤ k :=
  Nat.sInf_le h

/-- Threshold equivalence for `Combinatorics.halesJewettNumber`. -/
@[simp, grind =] theorem halesJewettNumber_le_iff {n ℓ k : ℕ} :
    halesJewettNumber n ℓ ≤ k ↔ IsHalesJewett n ℓ k :=
  ⟨fun h ↦ (isHalesJewett_halesJewettNumber n ℓ).mono_dim h, halesJewettNumber_le⟩

/-- Positivity of `Combinatorics.halesJewettNumber` whenever `1 ≤ ℓ`. -/
theorem halesJewettNumber_pos (n : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 ≤ halesJewettNumber n ℓ := by
  by_contra! hlt
  have hzero : halesJewettNumber n ℓ = 0 := by omega
  have hj := hzero ▸ isHalesJewett_halesJewettNumber n ℓ
  obtain ⟨_, hL, _⟩ := isHalesJewett_iff_fin.mp hj (fun _ ↦ ⟨0, hℓ⟩)
  obtain ⟨_, ⟨i, _⟩, _⟩ := isCombinatorialLine_iff.mp hL
  exact Fin.elim0 i

/-- Zero-color boundary: `halesJewettNumber n 0 = 0` for all `n : ℕ`. -/
@[simp] theorem halesJewettNumber_zero_right (n : ℕ) : halesJewettNumber n 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (halesJewettNumber_le (isHalesJewett_iff_fin.mpr fun c ↦ ?_))
  exact Fin.elim0 (c Fin.elim0)

/-- Empty-alphabet evaluation: `halesJewettNumber 0 ℓ = 1` whenever `1 ≤ ℓ`. -/
theorem halesJewettNumber_zero_left {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : halesJewettNumber 0 ℓ = 1 := by
  refine le_antisymm ?_ (halesJewettNumber_pos 0 hℓ)
  refine halesJewettNumber_le (isHalesJewett_iff_fin.mpr fun c ↦ ?_)
  refine ⟨combLineSet Set.univ (fun ⟨i, hi⟩ ↦ False.elim (hi (Set.mem_univ i))),
    isCombinatorialLine_iff.mpr ⟨Set.univ, ⟨0, Set.mem_univ _⟩, _, rfl⟩, fun ρ₁ ↦ ?_⟩
  exact Fin.elim0 (ρ₁ 0)

/-- Singleton-alphabet evaluation: `halesJewettNumber 1 ℓ = 1` whenever `1 ≤ ℓ`. -/
theorem halesJewettNumber_one_left {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : halesJewettNumber 1 ℓ = 1 := by
  refine le_antisymm ?_ (halesJewettNumber_pos 1 hℓ)
  refine halesJewettNumber_le (isHalesJewett_iff_fin.mpr fun c ↦ ?_)
  refine ⟨combLineSet Set.univ (fun ⟨i, hi⟩ ↦ False.elim (hi (Set.mem_univ i))),
    isCombinatorialLine_iff.mpr ⟨Set.univ, ⟨0, Set.mem_univ _⟩, _, rfl⟩, fun ρ₁ _ ρ₂ _ ↦ ?_⟩
  have hρ : ρ₁ = ρ₂ := funext fun i ↦ Subsingleton.elim _ _
  rw [hρ]

/-- One-color evaluation: `halesJewettNumber n 1 = 1` for all `n : ℕ`. -/
theorem halesJewettNumber_one_right (n : ℕ) : halesJewettNumber n 1 = 1 := by
  refine le_antisymm ?_ (halesJewettNumber_pos n le_rfl)
  refine halesJewettNumber_le (isHalesJewett_iff_fin.mpr fun c ↦ ?_)
  refine ⟨combLineSet Set.univ (fun ⟨i, hi⟩ ↦ False.elim (hi (Set.mem_univ i))),
    isCombinatorialLine_iff.mpr ⟨Set.univ, ⟨0, Set.mem_univ _⟩, _, rfl⟩,
    fun ρ₁ _ ρ₂ _ ↦ Subsingleton.elim _ _⟩

/-- Monotonicity of `Combinatorics.halesJewettNumber` in the number of colors `ℓ`. -/
theorem halesJewettNumber_mono_right (n : ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    halesJewettNumber n ℓ₁ ≤ halesJewettNumber n ℓ₂ := by
  rw [halesJewettNumber_le_iff, isHalesJewett_iff_fin]
  intro c
  obtain ⟨L, hL, hmono⟩ :=
    isHalesJewett_iff_fin.mp (isHalesJewett_halesJewettNumber n ℓ₂) (fun v ↦ Fin.castLE hℓ (c v))
  exact ⟨L, hL, fun ρ₁ h₁ ρ₂ h₂ ↦ Fin.castLE_injective hℓ (hmono h₁ h₂)⟩

/-- Monotonicity of `Combinatorics.halesJewettNumber` in the alphabet size for `1 ≤ ℓ`. -/
theorem halesJewettNumber_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    halesJewettNumber n₁ ℓ ≤ halesJewettNumber n₂ ℓ := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rw [halesJewettNumber_zero_left hℓ]
    exact halesJewettNumber_pos n₂ hℓ
  · rw [halesJewettNumber_le_iff, isHalesJewett_iff_fin]
    classical
    intro c
    let π : Fin n₂ → Fin n₁ := fun a ↦ ⟨min a.1 (n₁ - 1), by omega⟩
    obtain ⟨L₂, hL₂, hmono⟩ :=
      isHalesJewett_iff_fin.mp (isHalesJewett_halesJewettNumber n₂ ℓ) (fun v ↦ c (π ∘ v))
    obtain ⟨u, hu, η, rfl⟩ := isCombinatorialLine_iff.mp hL₂
    refine ⟨combLineSet u (π ∘ η),
      isCombinatorialLine_iff.mpr ⟨u, hu, π ∘ η, rfl⟩, fun ρ₁ h₁ ρ₂ h₂ ↦ ?_⟩
    let σ : Fin n₁ → Fin n₂ := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hn⟩
    have hπσ : ∀ a : Fin n₁, π (σ a) = a := fun a ↦ by ext; simp [π, σ]; omega
    let liftρ : (Fin (halesJewettNumber n₂ ℓ) → Fin n₁) →
        (Fin (halesJewettNumber n₂ ℓ) → Fin n₂) := fun ρ i ↦
      if hi : i ∈ u then σ (ρ i) else η ⟨i, hi⟩
    have hlift_mem : ∀ {ρ}, ρ ∈ combLineSet u (π ∘ η) → liftρ ρ ∈ combLineSet u η := by
      intro ρ hρ
      obtain ⟨_, hc⟩ := mem_combLineSet_iff.mp hρ
      refine mem_combLineSet_iff.mpr ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · simp [liftρ, hi]
      · simp [liftρ, hi, hj, hc i hi j hj]
    have hπ_lift : ∀ {ρ}, ρ ∈ combLineSet u (π ∘ η) → π ∘ liftρ ρ = ρ := by
      intro ρ hρ
      obtain ⟨hf, _⟩ := mem_combLineSet_iff.mp hρ
      funext i
      by_cases hi : i ∈ u
      · simp [liftρ, hi, hπσ]
      · simp only [Function.comp_apply, liftρ, hi, dite_false]
        exact (hf i hi).symm
    have heq := hmono (hlift_mem h₁) (hlift_mem h₂)
    change c (π ∘ liftρ ρ₁) = c (π ∘ liftρ ρ₂) at heq
    rwa [hπ_lift h₁, hπ_lift h₂] at heq

/-- Exact two-letter Hales--Jewett evaluation: `halesJewettNumber 2 ℓ = ℓ`. -/
theorem halesJewettNumber_two_right (ℓ : ℕ) : halesJewettNumber 2 ℓ = ℓ := by
  refine le_antisymm ?_ ?_
  · refine halesJewettNumber_le (isHalesJewett_iff_fin.mpr fun c ↦ ?_)
    let w : Fin (ℓ + 1) → Fin ℓ → Fin 2 := fun j q ↦ if q.1 < j.1 then 1 else 0
    have hcard : Fintype.card (Fin ℓ) < Fintype.card (Fin (ℓ + 1)) := by simp
    obtain ⟨j₁, j₂, hjne, hjeq⟩ := Fintype.exists_ne_map_eq_of_card_lt (c ∘ w) hcard
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ j₁ hjne.symm hjeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hjne.symm)
    let u : Set (Fin ℓ) := {q | j₁.1 ≤ q.1 ∧ q.1 < j₂.1}
    have hu : u.Nonempty := ⟨⟨j₁.1, by omega⟩, by simp [u, Fin.lt_def.mp hlt]⟩
    let η : {q : Fin ℓ // q ∉ u} → Fin 2 := fun ⟨q, _⟩ ↦ if q.1 < j₁.1 then 1 else 0
    refine ⟨combLineSet u η, isCombinatorialLine_iff.mpr ⟨u, hu, η, rfl⟩, ?_⟩
    have hmem_eq : ∀ ρ ∈ combLineSet u η, ρ = w j₁ ∨ ρ = w j₂ := by
      intro ρ hρ
      obtain ⟨hf, hc⟩ := mem_combLineSet_iff.mp hρ
      let q₀ : Fin ℓ := ⟨j₁.1, by omega⟩
      have hq₀ : q₀ ∈ u := by simp [u, q₀, Fin.lt_def.mp hlt]
      have h01 : ρ q₀ = 0 ∨ ρ q₀ = 1 := by
        by_cases h0 : (ρ q₀).1 = 0
        · exact Or.inl (Fin.ext h0)
        · have := (ρ q₀).2; exact Or.inr (Fin.ext (by omega))
      rcases h01 with h0 | h1
      · left; funext q
        by_cases hqu : q ∈ u
        · have hnot : ¬ q.1 < j₁.1 := not_lt.mpr hqu.1
          simp [w, hc q hqu q₀ hq₀, h0, hnot]
        · have hnot : ¬ (j₁.1 ≤ q.1 ∧ q.1 < j₂.1) := by simpa [u] using hqu
          simpa [η, w] using hf q hqu
      · right; funext q
        by_cases hqu : q ∈ u
        · simp [w, hc q hqu q₀ hq₀, h1, hqu.2]
        · have hnot : ¬ (j₁.1 ≤ q.1 ∧ q.1 < j₂.1) := by simpa [u] using hqu
          have hiff : q.1 < j₁.1 ↔ q.1 < j₂.1 := by omega
          simpa [η, w, hiff] using hf q hqu
    intro ρ₁ h₁ ρ₂ h₂
    rcases hmem_eq ρ₁ h₁ with rfl | rfl <;> rcases hmem_eq ρ₂ h₂ with rfl | rfl
    · rfl
    · exact hjeq
    · exact hjeq.symm
    · rfl
  · by_contra! hlt
    set k := halesJewettNumber 2 ℓ
    let c : (Fin k → Fin 2) → Fin ℓ := fun ρ ↦
      ⟨∑ q : Fin k, (ρ q).1, by
        have hle : ∑ q : Fin k, (ρ q).1 ≤ ∑ _ : Fin k, 1 :=
          Finset.sum_le_sum fun q _ ↦ Nat.le_of_lt_succ (ρ q).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hle
        omega⟩
    obtain ⟨L, hL, hmono⟩ :=
      isHalesJewett_iff_fin.mp (isHalesJewett_halesJewettNumber 2 ℓ) c
    obtain ⟨u, ⟨q₀, hq₀⟩, η, rfl⟩ := isCombinatorialLine_iff.mp hL
    classical
    let ρ₀ : Fin k → Fin 2 := fun q ↦ if hq : q ∈ u then 0 else η ⟨q, hq⟩
    let ρ₁ : Fin k → Fin 2 := fun q ↦ if hq : q ∈ u then 1 else η ⟨q, hq⟩
    have h0 : ρ₀ ∈ combLineSet u η := mem_combLineSet_iff.mpr
      ⟨fun q hq ↦ by simp [ρ₀, hq], fun q₁ hq₁ q₂ hq₂ ↦ by simp [ρ₀, hq₁, hq₂]⟩
    have h1 : ρ₁ ∈ combLineSet u η := mem_combLineSet_iff.mpr
      ⟨fun q hq ↦ by simp [ρ₁, hq], fun q₁ hq₁ q₂ hq₂ ↦ by simp [ρ₁, hq₁, hq₂]⟩
    have hdiff := congrArg Fin.val (hmono h0 h1)
    simp only [c] at hdiff
    have hlt_sum : ∑ q : Fin k, (ρ₀ q).1 < ∑ q : Fin k, (ρ₁ q).1 := by
      refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨q₀, Finset.mem_univ q₀, ?_⟩
      · by_cases hq : q ∈ u <;> simp [ρ₀, ρ₁, hq]
      · simp [ρ₀, ρ₁, hq₀]
    omega

end HalesJewettNumbers

end Combinatorics
