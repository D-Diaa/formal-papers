module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.GroupTheory.TriangleGroup.Signatures

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Seifert Orbifold Euler Characteristic, Sign-Conjugated Elements, and Seifert Groups

This module develops the group-theoretic and 2-orbifold invariants associated with Seifert-fibered
3-manifolds:

1. **Base 2-orbifold Euler characteristic (`TauCeti.seifertOrbifoldEulerChar`)**: rational Euler
   characteristic `χ - ∑ j, (1 - (α j)⁻¹)`, compatibility with `TauCeti.orbifoldEulerChar` on
   `(2; a, b, c)`, cone-multiplicity bounds, and monotonicity.
2. **Sign-conjugated group elements (`TauCeti.IsSignConjugated`)**: isomorphism invariance
   (`MulEquiv.isSignConjugated_iff`), normality of `Subgroup.zpowers h`, normality and index `≤ 2`
   of `Subgroup.centralizer {h}`, and nontrivial witnesses on `DihedralGroup n` and `Perm (Fin 3)`.
3. **Orientable and non-orientable Seifert presentations (`TauCeti.OrientableSeifertGroup`,
   `TauCeti.NonorientableSeifertGroup`)**: generators, defining relations, universal properties,
   sign-conjugation and centrality of `h`, representations into `HeisenbergGroup ℚ` and
   `Multiplicative ℚ` proving infinite order of `h`, and normal cyclic subgroup obstructions.

## Main declarations

- `TauCeti.seifertOrbifoldEulerChar`, `TauCeti.seifertOrbifoldEulerChar_two_finThree`
- `TauCeti.IsSignConjugated`, `MulEquiv.isSignConjugated_iff`,
  `TauCeti.IsSignConjugated.normal_zpowers`, `TauCeti.IsSignConjugated.normal_centralizer`,
  `TauCeti.IsSignConjugated.index_centralizer_le_two`, `TauCeti.isSignConjugated_dihedral_r`,
  `TauCeti.not_isSignConjugated_perm_swap`
- `TauCeti.OrientableSeifertGroup`, `TauCeti.NonorientableSeifertGroup`
- `OrientableSeifertGroup.toHeisenberg`, `OrientableSeifertGroup.toMultiplicativeRat`,
  `TauCeti.OrientableSeifertGroup.not_isOfFinOrder_h_succ`,
  `TauCeti.OrientableSeifertGroup.not_isOfFinOrder_h_of_euler_eq_zero`,
  `TauCeti.isEmpty_mulEquiv_of_forall_zpowers_normal_eq_one`,
  `TauCeti.alternatingGroup_fin5_zpowers_normal_eq_one`
-/

@[expose] public section

open FreeGroup (of)
open scoped commutatorElement

namespace TauCeti

/-! ### 1. Base 2-orbifold Euler characteristic and sign-conjugated fiber elements -/

/-- Base 2-orbifold Euler characteristic `χ - ∑ j, (1 - (α j)⁻¹) ∈ ℚ` for surface Euler
characteristic `χ : ℤ` and `r` cone multiplicities `α : Fin r → ℕ`. -/
def seifertOrbifoldEulerChar (χ : ℤ) {r : ℕ} (α : Fin r → ℕ) : ℚ :=
  (χ : ℚ) - ∑ j, (1 - (α j : ℚ)⁻¹)

/-- Explicit formula for `seifertOrbifoldEulerChar`. -/
theorem seifertOrbifoldEulerChar_def (χ : ℤ) {r : ℕ} (α : Fin r → ℕ) :
    seifertOrbifoldEulerChar χ α = (χ : ℚ) - ∑ j, (1 - (α j : ℚ)⁻¹) := rfl

/-- Without cone points (`r = 0`), `seifertOrbifoldEulerChar` equals `(χ : ℚ)`. -/
@[simp, grind =]
theorem seifertOrbifoldEulerChar_zero_cone (χ : ℤ) (α : Fin 0 → ℕ) :
    seifertOrbifoldEulerChar χ α = (χ : ℚ) := by simp [seifertOrbifoldEulerChar_def]

/-- Reciprocal-sum expansion `seifertOrbifoldEulerChar χ α = χ - r + ∑ j, (α j)⁻¹`. -/
theorem seifertOrbifoldEulerChar_eq_add_sum_inv (χ : ℤ) {r : ℕ} (α : Fin r → ℕ) :
    seifertOrbifoldEulerChar χ α = (χ : ℚ) - (r : ℚ) + ∑ j, (α j : ℚ)⁻¹ := by
  rw [seifertOrbifoldEulerChar_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_sub_eq_add_sub, add_sub_right_comm]

/-- Compatibility with `TauCeti.orbifoldEulerChar` when `χ = 2, r = 3`. -/
theorem seifertOrbifoldEulerChar_two_finThree (a b c : ℕ) :
    seifertOrbifoldEulerChar 2 ![a, b, c] = orbifoldEulerChar a b c := by
  rw [seifertOrbifoldEulerChar_eq_add_sum_inv, orbifoldEulerChar_def, Fin.sum_univ_three]
  norm_num; ring

/-- For positive cone multiplicities (`0 < α j`), `seifertOrbifoldEulerChar χ α ≤ χ`. -/
theorem seifertOrbifoldEulerChar_le_cast (χ : ℤ) {r : ℕ} {α : Fin r → ℕ}
    (hα : ∀ j, 0 < α j) : seifertOrbifoldEulerChar χ α ≤ (χ : ℚ) := by
  rw [seifertOrbifoldEulerChar_def, sub_le_self_iff]
  exact Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hα j))

/-- For exceptional cone multiplicities (`2 ≤ α j`), `seifertOrbifoldEulerChar χ α ≤ χ - r / 2`. -/
theorem seifertOrbifoldEulerChar_le_sub_half (χ : ℤ) {r : ℕ} {α : Fin r → ℕ}
    (hα : ∀ j, 2 ≤ α j) : seifertOrbifoldEulerChar χ α ≤ (χ : ℚ) - (r : ℚ) / 2 := by
  rw [seifertOrbifoldEulerChar_def]
  have hsum : (r : ℚ) / 2 ≤ ∑ j : Fin r, (1 - (α j : ℚ)⁻¹) := by
    calc
      (r : ℚ) / 2 = ∑ _j : Fin r, ((1 : ℚ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin r, (1 - (α j : ℚ)⁻¹) := Finset.sum_le_sum fun j _ ↦ by
        have hinv : (α j : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hα j)
        linarith
  linarith

/-- If `χ ≤ 0` and `0 < α j` for all `j`, then `seifertOrbifoldEulerChar χ α ≤ 0`. -/
theorem seifertOrbifoldEulerChar_nonpos_of_nonpos {χ : ℤ} (hχ : χ ≤ 0) {r : ℕ}
    {α : Fin r → ℕ} (hα : ∀ j, 0 < α j) : seifertOrbifoldEulerChar χ α ≤ 0 :=
  (seifertOrbifoldEulerChar_le_cast χ hα).trans (by exact_mod_cast hχ)

/-- If `χ < 0` and `0 < α j` for all `j`, then `seifertOrbifoldEulerChar χ α < 0`. -/
theorem seifertOrbifoldEulerChar_neg_of_neg {χ : ℤ} (hχ : χ < 0) {r : ℕ}
    {α : Fin r → ℕ} (hα : ∀ j, 0 < α j) : seifertOrbifoldEulerChar χ α < 0 :=
  (seifertOrbifoldEulerChar_le_cast χ hα).trans_lt (by exact_mod_cast hχ)

/-- On an Euler-characteristic-zero surface (`χ = 0`) with `0 < r` cone points of multiplicities
`2 ≤ α j`, `seifertOrbifoldEulerChar 0 α < 0`. -/
theorem seifertOrbifoldEulerChar_zero_neg_of_pos {r : ℕ} (hr : 0 < r)
    {α : Fin r → ℕ} (hα : ∀ j, 2 ≤ α j) : seifertOrbifoldEulerChar 0 α < 0 := by
  have hle := seifertOrbifoldEulerChar_le_sub_half 0 hα
  have hr' : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  linarith

/-- Monotonicity of `seifertOrbifoldEulerChar` under `χ₁ ≤ χ₂` and `0 < β j ≤ α j`. -/
theorem seifertOrbifoldEulerChar_mono {χ₁ χ₂ : ℤ} (hχ : χ₁ ≤ χ₂) {r : ℕ}
    {α β : Fin r → ℕ} (hβ : ∀ j, 0 < β j) (hβα : ∀ j, β j ≤ α j) :
    seifertOrbifoldEulerChar χ₁ α ≤ seifertOrbifoldEulerChar χ₂ β := by
  rw [seifertOrbifoldEulerChar_eq_add_sum_inv, seifertOrbifoldEulerChar_eq_add_sum_inv]
  have hχ' : (χ₁ : ℚ) ≤ (χ₂ : ℚ) := by exact_mod_cast hχ
  have hsum : ∑ j, (α j : ℚ)⁻¹ ≤ ∑ j, (β j : ℚ)⁻¹ := Finset.sum_le_sum fun j _ ↦
    inv_anti₀ (by exact_mod_cast hβ j) (by exact_mod_cast hβα j)
  linarith

/-- An element `h` of a group `G` is **sign-conjugated** if every conjugate `g * h * g⁻¹` equals
`h` or `h⁻¹`. -/
def IsSignConjugated {G : Type*} [Group G] (h : G) : Prop :=
  ∀ g : G, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹

/-- Definitional formula for `IsSignConjugated`. -/
theorem isSignConjugated_def {G : Type*} [Group G] (h : G) :
    IsSignConjugated h = (∀ g : G, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹) := rfl

/-- Characterization of `IsSignConjugated` via conjugation into `{h, h⁻¹}`. -/
theorem isSignConjugated_iff {G : Type*} [Group G] {h : G} :
    IsSignConjugated h ↔ ∀ g : G, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹ := Iff.rfl

/-- The identity element of any group is sign-conjugated. -/
@[simp]
theorem isSignConjugated_one (G : Type*) [Group G] : IsSignConjugated (1 : G) :=
  fun _ ↦ Or.inl (by simp)

/-- Every central element of a group is sign-conjugated. -/
theorem isSignConjugated_of_mem_center {G : Type*} [Group G] {h : G}
    (hh : h ∈ Subgroup.center G) : IsSignConjugated h :=
  fun g ↦ Or.inl (by rw [Subgroup.mem_center_iff.mp hh g, mul_inv_cancel_right])

/-- Being sign-conjugated is preserved and reflected by group isomorphisms. -/
@[simp, grind =]
theorem _root_.MulEquiv.isSignConjugated_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {x : G} : IsSignConjugated (e x) ↔ IsSignConjugated x := by
  refine ⟨fun hx g ↦ ?_, fun hx k ↦ ?_⟩
  · rcases hx (e g) with h1 | h2
    · exact Or.inl (e.injective (by simpa only [map_mul, map_inv] using h1))
    · exact Or.inr (e.injective (by simpa only [map_mul, map_inv] using h2))
  · rcases hx (e.symm k) with h1 | h2
    · exact Or.inl (by simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e h1)
    · exact Or.inr (by simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e h2)

private lemma mem_centralizer_singleton_iff {G : Type*} [Group G] {h g : G} :
    g ∈ Subgroup.centralizer {h} ↔ g * h * g⁻¹ = h := by
  rw [Subgroup.mem_centralizer_iff]
  exact ⟨fun hg ↦ mul_inv_eq_iff_eq_mul.mpr (hg h rfl).symm,
    fun hg x hx ↦ Set.mem_singleton_iff.mp hx ▸ (mul_inv_eq_iff_eq_mul.mp hg).symm⟩

/-- If `h : G` is sign-conjugated, `Subgroup.zpowers h` is normal in `G`. -/
theorem IsSignConjugated.normal_zpowers {G : Type*} [Group G] {h : G}
    (hh : IsSignConjugated h) : (Subgroup.zpowers h).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [show g * h ^ n * g⁻¹ = (g * h * g⁻¹) ^ n from map_zpow (MulAut.conj g) h n]
  rcases hh g with hg | hg
  · rw [hg]; exact Subgroup.zpow_mem_zpowers h n
  · rw [hg, inv_zpow, ← zpow_neg]; exact Subgroup.zpow_mem_zpowers h (-n)

/-- If `h : G` is sign-conjugated, every square `g ^ 2` centralizes `h`. -/
theorem IsSignConjugated.sq_mem_centralizer {G : Type*} [Group G] {h : G}
    (hh : IsSignConjugated h) (g : G) : g ^ 2 ∈ Subgroup.centralizer {h} := by
  rw [mem_centralizer_singleton_iff, show g ^ 2 * h * (g ^ 2)⁻¹ = g * (g * h * g⁻¹) * g⁻¹ by
    simp only [sq]; group]
  rcases hh g with hg | hg
  · rw [hg, hg]
  · rw [hg, show g * h⁻¹ * g⁻¹ = (g * h * g⁻¹)⁻¹ by group, hg, inv_inv]

/-- If `h : G` is sign-conjugated, `Subgroup.centralizer {h}` is normal in `G`. -/
theorem IsSignConjugated.normal_centralizer {G : Type*} [Group G] {h : G}
    (hh : IsSignConjugated h) : (Subgroup.centralizer {h}).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  rw [mem_centralizer_singleton_iff] at hx ⊢
  calc
    (g * x * g⁻¹) * h * (g * x * g⁻¹)⁻¹ = g * (x * (g⁻¹ * h * g) * x⁻¹) * g⁻¹ := by group
    _ = g * (g⁻¹ * h * g) * g⁻¹ := by
      rcases hh g⁻¹ with hg | hg
      · rw [inv_inv] at hg; rw [hg, hx]
      · rw [inv_inv] at hg
        rw [hg, show x * h⁻¹ * x⁻¹ = (x * h * x⁻¹)⁻¹ by group, hx]
    _ = h := by group

/-- If `h : G` is sign-conjugated, `(Subgroup.centralizer {h}).index ∣ 2`. -/
theorem IsSignConjugated.index_centralizer_dvd_two {G : Type*} [Group G] {h : G}
    (hh : IsSignConjugated h) : (Subgroup.centralizer {h}).index ∣ 2 := by
  rw [Subgroup.index_dvd_two_iff]
  by_cases htop : ∀ b : G, b ∈ Subgroup.centralizer {h}
  · exact ⟨1, fun b ↦ Or.inr (htop b)⟩
  · push Not at htop
    obtain ⟨a, ha⟩ := htop
    refine ⟨a, fun b ↦ ?_⟩
    by_cases hb : b ∈ Subgroup.centralizer {h}
    · exact Or.inr hb
    · left
      have ha_inv := (hh a).resolve_left (mt mem_centralizer_singleton_iff.mpr ha)
      have hb_inv := (hh b).resolve_left (mt mem_centralizer_singleton_iff.mpr hb)
      rw [mem_centralizer_singleton_iff, show (b * a) * h * (b * a)⁻¹ = b * (a * h * a⁻¹) * b⁻¹ by
        group, ha_inv, show b * h⁻¹ * b⁻¹ = (b * h * b⁻¹)⁻¹ by group, hb_inv, inv_inv]

/-- If `h : G` is sign-conjugated, `(Subgroup.centralizer {h}).index ≤ 2`. -/
theorem IsSignConjugated.index_centralizer_le_two {G : Type*} [Group G] {h : G}
    (hh : IsSignConjugated h) : (Subgroup.centralizer {h}).index ≤ 2 :=
  Nat.le_of_dvd (by decide) hh.index_centralizer_dvd_two

/-- Positive witness: every rotation `DihedralGroup.r i` in `DihedralGroup n` is sign-conjugated. -/
theorem isSignConjugated_dihedral_r (n : ℕ) (i : ZMod n) :
    IsSignConjugated (DihedralGroup.r i) := by
  rintro (j | j)
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- Negative witness on `Equiv.Perm (Fin 3)`: `Equiv.swap 0 1` is not sign-conjugated. -/
theorem not_isSignConjugated_perm_swap : ¬ IsSignConjugated (Equiv.swap (0 : Fin 3) 1) := by
  intro h
  rcases h (Equiv.swap (1 : Fin 3) 2) with h1 | h2
  · exact absurd (Equiv.Perm.ext_iff.mp h1 2) (by decide)
  · exact absurd (Equiv.Perm.ext_iff.mp h2 2) (by decide)

private def signConjSubgroup {G : Type*} [Group G] (h : G) : Subgroup G where
  carrier := {g : G | (g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹) ∧
    (g⁻¹ * h * (g⁻¹)⁻¹ = h ∨ g⁻¹ * h * (g⁻¹)⁻¹ = h⁻¹)}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have step {u v : G} (hu : u * h * u⁻¹ = h ∨ u * h * u⁻¹ = h⁻¹)
        (hv : v * h * v⁻¹ = h ∨ v * h * v⁻¹ = h⁻¹) :
        (u * v) * h * (u * v)⁻¹ = h ∨ (u * v) * h * (u * v)⁻¹ = h⁻¹ := by
      rw [show (u * v) * h * (u * v)⁻¹ = u * (v * h * v⁻¹) * u⁻¹ by group]
      rcases hv with hv1 | hv2
      · rw [hv1]; exact hu
      · rw [hv2, show u * h⁻¹ * u⁻¹ = (u * h * u⁻¹)⁻¹ by group]
        rcases hu with hu1 | hu2
        · exact Or.inr (by rw [hu1])
        · exact Or.inl (by rw [hu2, inv_inv])
    exact ⟨step hx.1 hy.1, by rw [mul_inv_rev]; exact step hy.2 hx.2⟩
  inv_mem' {x} hx := ⟨hx.2, by simpa only [inv_inv] using hx.1⟩

private lemma isSignConjugated_presentedGroup_of_forall {α : Type*} {rels : Set (FreeGroup α)}
    {h : PresentedGroup rels}
    (hgen : ∀ a : α, PresentedGroup.of a * h * (PresentedGroup.of a)⁻¹ = h ∨
      PresentedGroup.of a * h * (PresentedGroup.of a)⁻¹ = h⁻¹) :
    IsSignConjugated h := by
  have hmem_of (a : α) : PresentedGroup.of a ∈ signConjSubgroup h := by
    refine ⟨hgen a, ?_⟩
    rw [inv_inv]
    rcases hgen a with h1 | h2
    · exact Or.inl (by
        calc (PresentedGroup.of a)⁻¹ * h * PresentedGroup.of a =
              (PresentedGroup.of a)⁻¹ * (PresentedGroup.of a * h * (PresentedGroup.of a)⁻¹) *
                PresentedGroup.of a := by rw [h1]
          _ = h := by group)
    · exact Or.inr (by
        calc (PresentedGroup.of a)⁻¹ * h * PresentedGroup.of a =
              ((PresentedGroup.of a)⁻¹ * h⁻¹ * PresentedGroup.of a)⁻¹ := by group
          _ = ((PresentedGroup.of a)⁻¹ * (PresentedGroup.of a * h * (PresentedGroup.of a)⁻¹) *
                PresentedGroup.of a)⁻¹ := by rw [← h2]
          _ = h⁻¹ := by group)
  exact fun g ↦ (PresentedGroup.generated_by rels (signConjSubgroup h) hmem_of g).1

private lemma mem_center_presentedGroup_of_forall {α : Type*} {rels : Set (FreeGroup α)}
    {h : PresentedGroup rels}
    (hgen : ∀ a : α, PresentedGroup.of a * h * (PresentedGroup.of a)⁻¹ = h) :
    h ∈ Subgroup.center (PresentedGroup rels) :=
  Subgroup.mem_center_iff.mpr fun g ↦ mul_inv_eq_iff_eq_mul.mp <|
    mem_centralizer_singleton_iff.mp <|
      PresentedGroup.generated_by rels (Subgroup.centralizer {h})
        (fun a ↦ mem_centralizer_singleton_iff.mpr (hgen a)) g

private lemma mk_of_eq {α : Type*} {rels : Set (FreeGroup α)} (y : α) :
    PresentedGroup.mk rels (of y) = PresentedGroup.of y := rfl

/-! ### 2. Orientable and non-orientable Seifert fundamental-group presentations -/

/-- Generators `a_i`, `b_i`, `x_j`, and `h` of the orientable-base Seifert group presentation. -/
inductive OrientableSeifertGen (g r : ℕ) : Type
  /-- First handle curve `a_i` (`i : Fin g`). -/
  | a (i : Fin g) : OrientableSeifertGen g r
  /-- Second handle curve `b_i` (`i : Fin g`). -/
  | bGen (i : Fin g) : OrientableSeifertGen g r
  /-- Meridian loop `x_j` around the `j`-th exceptional fiber (`j : Fin r`). -/
  | x (j : Fin r) : OrientableSeifertGen g r
  /-- Regular fiber generator `h`. -/
  | h : OrientableSeifertGen g r
  deriving DecidableEq

/-- Index type for the defining relators of `OrientableSeifertGroup`. -/
inductive OrientableSeifertRelIdx (g r : ℕ) : Type
  /-- Handle conjugation relation `a_i h a_i⁻¹ = h^(ε_i)`. -/
  | conjA (i : Fin g) : OrientableSeifertRelIdx g r
  /-- Handle conjugation relation `b_i h b_i⁻¹ = h^(δ_i)`. -/
  | conjB (i : Fin g) : OrientableSeifertRelIdx g r
  /-- Exceptional meridian commutation relation `[x_j, h] = 1`. -/
  | commX (j : Fin r) : OrientableSeifertRelIdx g r
  /-- Seifert fiber relation `x_j^(α_j) * h^(β_j) = 1`. -/
  | seifert (j : Fin r) : OrientableSeifertRelIdx g r
  /-- Global base surface relation `(∏_i [a_i, b_i]) * (∏_j x_j) = h^b`. -/
  | surface : OrientableSeifertRelIdx g r

/-- Defining relator words of `OrientableSeifertGroup g r b ε δ α β`. -/
def orientableSeifertRelWord (g r : ℕ) (b : ℤ) (ε δ : Fin g → ℤ)
    (α : Fin r → ℕ) (β : Fin r → ℤ) :
    OrientableSeifertRelIdx g r → FreeGroup (OrientableSeifertGen g r) :=
  let ga (i : Fin g) : FreeGroup (OrientableSeifertGen g r) := of (.a i)
  let gb (i : Fin g) : FreeGroup (OrientableSeifertGen g r) := of (.bGen i)
  let gx (j : Fin r) : FreeGroup (OrientableSeifertGen g r) := of (.x j)
  let gh : FreeGroup (OrientableSeifertGen g r) := of .h
  fun
  | .conjA i => ga i * gh * (ga i)⁻¹ * (gh ^ (ε i))⁻¹
  | .conjB i => gb i * gh * (gb i)⁻¹ * (gh ^ (δ i))⁻¹
  | .commX j => ⁅gx j, gh⁆
  | .seifert j => gx j ^ (α j) * gh ^ (β j)
  | .surface =>
      ((List.ofFn fun i : Fin g ↦ ⁅ga i, gb i⁆).prod *
        (List.ofFn fun j : Fin r ↦ gx j).prod) * (gh ^ b)⁻¹

/-- The orientable-base Seifert group `Γ_or(g, r, b, ε, δ, α, β)` defined via `PresentedGroup`. -/
abbrev OrientableSeifertGroup (g r : ℕ) (b : ℤ) (ε δ : Fin g → ℤ)
    (α : Fin r → ℕ) (β : Fin r → ℤ) : Type :=
  PresentedGroup (Set.range (orientableSeifertRelWord g r b ε δ α β))

namespace OrientableSeifertGroup

section Presentation

variable {g r : ℕ} {b : ℤ} {ε δ : Fin g → ℤ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- First handle generator `a_i` of `OrientableSeifertGroup`. -/
def a (i : Fin g) : OrientableSeifertGroup g r b ε δ α β := PresentedGroup.of (.a i)

/-- Second handle generator `b_i` of `OrientableSeifertGroup`. -/
def bGen (i : Fin g) : OrientableSeifertGroup g r b ε δ α β := PresentedGroup.of (.bGen i)

/-- Exceptional meridian generator `x_j` of `OrientableSeifertGroup`. -/
def x (j : Fin r) : OrientableSeifertGroup g r b ε δ α β := PresentedGroup.of (.x j)

/-- Regular fiber generator `h` of `OrientableSeifertGroup`. -/
def h : OrientableSeifertGroup g r b ε δ α β := PresentedGroup.of .h

/-- Definitional formula for `OrientableSeifertGroup.a`. -/
theorem a_def (i : Fin g) :
    (a i : OrientableSeifertGroup g r b ε δ α β) = PresentedGroup.of (.a i) := rfl

/-- Definitional formula for `OrientableSeifertGroup.bGen`. -/
theorem bGen_def (i : Fin g) :
    (bGen i : OrientableSeifertGroup g r b ε δ α β) = PresentedGroup.of (.bGen i) := rfl

/-- Definitional formula for `OrientableSeifertGroup.x`. -/
theorem x_def (j : Fin r) :
    (x j : OrientableSeifertGroup g r b ε δ α β) = PresentedGroup.of (.x j) := rfl

/-- Definitional formula for `OrientableSeifertGroup.h`. -/
theorem h_def : (h : OrientableSeifertGroup g r b ε δ α β) = PresentedGroup.of .h := rfl

/-- Defining conjugation relation `a_i * h * a_i⁻¹ = h ^ (ε i)`. -/
theorem conj_a_h (i : Fin g) :
    (a i : OrientableSeifertGroup g r b ε δ α β) * h * (a i)⁻¹ = h ^ (ε i) := by
  simp only [a_def, h_def, PresentedGroup.of, ← _root_.map_inv, ← _root_.map_zpow, ← _root_.map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨.conjA i, rfl⟩

/-- Defining conjugation relation `bGen_i * h * bGen_i⁻¹ = h ^ (δ i)`. -/
theorem conj_bGen_h (i : Fin g) :
    (bGen i : OrientableSeifertGroup g r b ε δ α β) * h * (bGen i)⁻¹ = h ^ (δ i) := by
  simp only [bGen_def, h_def, PresentedGroup.of, ← _root_.map_inv, ← _root_.map_zpow,
    ← _root_.map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨.conjB i, rfl⟩

/-- Defining commutation relation `⁅x j, h⁆ = 1`. -/
theorem comm_x_h (j : Fin r) :
    ⁅(x j : OrientableSeifertGroup g r b ε δ α β),
      (h : OrientableSeifertGroup g r b ε δ α β)⁆ = 1 := by
  simp only [x_def, h_def, PresentedGroup.of, commutatorElement_def, ← _root_.map_inv,
    ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.commX j, rfl⟩

/-- Defining Seifert cone relation `x_j ^ (α j) * h ^ (β j) = 1`. -/
theorem seifert_rel (j : Fin r) :
    (x j : OrientableSeifertGroup g r b ε δ α β) ^ (α j) * h ^ (β j) = 1 := by
  simp only [x_def, h_def, PresentedGroup.of, ← _root_.map_pow, ← _root_.map_zpow, ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.seifert j, rfl⟩

/-- Defining base surface relation `(∏_i ⁅a_i, bGen_i⁆) * (∏_j x_j) = h ^ b`. -/
theorem surface_rel :
    (List.ofFn fun i : Fin g ↦
        ⁅(a i : OrientableSeifertGroup g r b ε δ α β), bGen i⁆).prod *
      (List.ofFn fun j : Fin r ↦
        (x j : OrientableSeifertGroup g r b ε δ α β)).prod = h ^ b := by
  refine eq_of_mul_inv_eq_one ?_
  have h1 : PresentedGroup.mk (Set.range (orientableSeifertRelWord g r b ε δ α β))
      (((List.ofFn fun i : Fin g ↦
          ⁅of (OrientableSeifertGen.a i), of (OrientableSeifertGen.bGen i)⁆).prod *
        (List.ofFn fun j : Fin r ↦ of (OrientableSeifertGen.x j)).prod) *
        (of OrientableSeifertGen.h ^ b)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨.surface, rfl⟩
  simp only [commutatorElement_def]
  simpa only [commutatorElement_def, _root_.map_mul, _root_.map_inv, _root_.map_zpow,
    map_list_prod, List.map_ofFn, Function.comp_def, mk_of_eq, ← a_def, ← bGen_def, ← x_def,
    ← h_def] using h1

section Lift

variable {G : Type*} [Group G] (fa fb : Fin g → G) (fx : Fin r → G) (fh : G)
  (ha : ∀ i, fa i * fh * (fa i)⁻¹ = fh ^ (ε i))
  (hb : ∀ i, fb i * fh * (fb i)⁻¹ = fh ^ (δ i))
  (hx_comm : ∀ j, ⁅fx j, fh⁆ = 1) (hx_rel : ∀ j, fx j ^ (α j) * fh ^ (β j) = 1)
  (hsurf : (List.ofFn fun i ↦ ⁅fa i, fb i⁆).prod * (List.ofFn fx).prod = fh ^ b)

/-- Universal property of `OrientableSeifertGroup`. -/
def lift : OrientableSeifertGroup g r b ε δ α β →* G :=
  PresentedGroup.toGroup
    (f := fun | .a i => fa i | .bGen i => fb i | .x j => fx j | .h => fh) <| by
    rintro _ ⟨idx, rfl⟩
    cases idx with
    | conjA i => simp [orientableSeifertRelWord, ha i]
    | conjB i => simp [orientableSeifertRelWord, hb i]
    | commX j => simpa [orientableSeifertRelWord, commutatorElement_def] using hx_comm j
    | seifert j => simp [orientableSeifertRelWord, hx_rel j]
    | surface =>
      simpa [orientableSeifertRelWord, commutatorElement_def, map_list_prod, List.map_ofFn,
        Function.comp_def] using mul_inv_eq_one.mpr hsurf

/-- Explicit word-lift formula for `OrientableSeifertGroup.lift`. -/
theorem lift_def (w : FreeGroup (OrientableSeifertGen g r)) :
    lift fa fb fx fh ha hb hx_comm hx_rel hsurf (PresentedGroup.mk _ w) =
      FreeGroup.lift (fun | .a i => fa i | .bGen i => fb i | .x j => fx j | .h => fh) w := rfl

@[simp, grind =]
theorem lift_a (i : Fin g) : lift fa fb fx fh ha hb hx_comm hx_rel hsurf (a i) = fa i :=
  PresentedGroup.toGroup.of _

@[simp, grind =]
theorem lift_bGen (i : Fin g) : lift fa fb fx fh ha hb hx_comm hx_rel hsurf (bGen i) = fb i :=
  PresentedGroup.toGroup.of _

@[simp, grind =]
theorem lift_x (j : Fin r) : lift fa fb fx fh ha hb hx_comm hx_rel hsurf (x j) = fx j :=
  PresentedGroup.toGroup.of _

@[simp, grind =]
theorem lift_h : lift fa fb fx fh ha hb hx_comm hx_rel hsurf h = fh := PresentedGroup.toGroup.of _

end Lift

/-- Extensionality of homomorphisms out of `OrientableSeifertGroup`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {φ ψ : OrientableSeifertGroup g r b ε δ α β →* G}
    (ha : ∀ i, φ (a i) = ψ (a i)) (hb : ∀ i, φ (bGen i) = ψ (bGen i))
    (hx : ∀ j, φ (x j) = ψ (x j)) (hh : φ h = ψ h) : φ = ψ :=
  PresentedGroup.ext fun | .a i => ha i | .bGen i => hb i | .x j => hx j | .h => hh

/-- When all handle signs `ε i, δ i ∈ {1, -1}`, `h` in `OrientableSeifertGroup` is
sign-conjugated. -/
theorem isSignConjugated_h (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    IsSignConjugated (h : OrientableSeifertGroup g r b ε δ α β) := by
  refine isSignConjugated_presentedGroup_of_forall fun gen ↦ ?_
  cases gen with
  | a i => rw [← a_def, conj_a_h]; rcases hε i with hi | hi <;> simp [hi]
  | bGen i => rw [← bGen_def, conj_bGen_h]; rcases hδ i with hi | hi <;> simp [hi]
  | x j =>
    left; rw [← x_def]
    exact mul_inv_eq_iff_eq_mul.mpr (commutatorElement_eq_one_iff_mul_comm.mp
      (comm_x_h (b := b) (ε := ε) (δ := δ) (α := α) (β := β) j))
  | h => left; rw [← h_def]; group

/-- When `ε i, δ i ∈ {1, -1}`, `Subgroup.zpowers h` is normal in `OrientableSeifertGroup`. -/
theorem normal_zpowers_h (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    (Subgroup.zpowers (h : OrientableSeifertGroup g r b ε δ α β)).Normal :=
  (isSignConjugated_h hε hδ).normal_zpowers

/-- When `ε i, δ i ∈ {1, -1}`, `(Subgroup.centralizer {h}).index ≤ 2` in
`OrientableSeifertGroup`. -/
theorem index_centralizer_h_le_two (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    (Subgroup.centralizer ({(h : OrientableSeifertGroup g r b ε δ α β)} : Set _)).index ≤ 2 :=
  (isSignConjugated_h hε hδ).index_centralizer_le_two

/-- When `ε i = 1` and `δ i = 1` for all `i`, `h` lies in `Subgroup.center` of
`OrientableSeifertGroup`. -/
theorem h_mem_center (hε : ∀ i, ε i = 1) (hδ : ∀ i, δ i = 1) :
    (h : OrientableSeifertGroup g r b ε δ α β) ∈
      Subgroup.center (OrientableSeifertGroup g r b ε δ α β) := by
  refine mem_center_presentedGroup_of_forall fun gen ↦ ?_
  cases gen with
  | a i => rw [← a_def, conj_a_h, hε i, zpow_one]
  | bGen i => rw [← bGen_def, conj_bGen_h, hδ i, zpow_one]
  | x j =>
    rw [← x_def]
    exact mul_inv_eq_iff_eq_mul.mpr (commutatorElement_eq_one_iff_mul_comm.mp
      (comm_x_h (b := b) (ε := ε) (δ := δ) (α := α) (β := β) j))
  | h => rw [← h_def]; group

end Presentation

end OrientableSeifertGroup

/-- Generators `v_i`, `x_j`, and `h` of the non-orientable-base Seifert group presentation. -/
inductive NonorientableSeifertGen (k r : ℕ) : Type
  /-- Crosscap core generator `v_i` (`i : Fin k`). -/
  | v (i : Fin k) : NonorientableSeifertGen k r
  /-- Meridian loop `x_j` around the `j`-th exceptional fiber (`j : Fin r`). -/
  | x (j : Fin r) : NonorientableSeifertGen k r
  /-- Regular fiber generator `h`. -/
  | h : NonorientableSeifertGen k r
  deriving DecidableEq

/-- Index type for the defining relators of `NonorientableSeifertGroup`. -/
inductive NonorientableSeifertRelIdx (k r : ℕ) : Type
  /-- Crosscap conjugation relation `v_i h v_i⁻¹ = h^(η_i)`. -/
  | conjV (i : Fin k) : NonorientableSeifertRelIdx k r
  /-- Exceptional meridian commutation relation `[x_j, h] = 1`. -/
  | commX (j : Fin r) : NonorientableSeifertRelIdx k r
  /-- Seifert fiber relation `x_j^(α_j) * h^(β_j) = 1`. -/
  | seifert (j : Fin r) : NonorientableSeifertRelIdx k r
  /-- Global non-orientable base surface relation `(∏_i v_i^2) * (∏_j x_j) = h^b`. -/
  | surface : NonorientableSeifertRelIdx k r

/-- Defining relator words of `NonorientableSeifertGroup k r b η α β`. -/
def nonorientableSeifertRelWord (k r : ℕ) (b : ℤ) (η : Fin k → ℤ)
    (α : Fin r → ℕ) (β : Fin r → ℤ) :
    NonorientableSeifertRelIdx k r → FreeGroup (NonorientableSeifertGen k r) :=
  let gv (i : Fin k) : FreeGroup (NonorientableSeifertGen k r) := of (.v i)
  let gx (j : Fin r) : FreeGroup (NonorientableSeifertGen k r) := of (.x j)
  let gh : FreeGroup (NonorientableSeifertGen k r) := of .h
  fun
  | .conjV i => gv i * gh * (gv i)⁻¹ * (gh ^ (η i))⁻¹
  | .commX j => ⁅gx j, gh⁆
  | .seifert j => gx j ^ (α j) * gh ^ (β j)
  | .surface =>
      ((List.ofFn fun i : Fin k ↦ gv i ^ 2).prod *
        (List.ofFn fun j : Fin r ↦ gx j).prod) * (gh ^ b)⁻¹

/-- The non-orientable-base Seifert group `Γ_non(k, r, b, η, α, β)` defined via
`PresentedGroup`. -/
abbrev NonorientableSeifertGroup (k r : ℕ) (b : ℤ) (η : Fin k → ℤ)
    (α : Fin r → ℕ) (β : Fin r → ℤ) : Type :=
  PresentedGroup (Set.range (nonorientableSeifertRelWord k r b η α β))

namespace NonorientableSeifertGroup

variable {k r : ℕ} {b : ℤ} {η : Fin k → ℤ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- Crosscap generator `v_i` of `NonorientableSeifertGroup`. -/
def v (i : Fin k) : NonorientableSeifertGroup k r b η α β := PresentedGroup.of (.v i)

/-- Exceptional meridian generator `x_j` of `NonorientableSeifertGroup`. -/
def x (j : Fin r) : NonorientableSeifertGroup k r b η α β := PresentedGroup.of (.x j)

/-- Regular fiber generator `h` of `NonorientableSeifertGroup`. -/
def h : NonorientableSeifertGroup k r b η α β := PresentedGroup.of .h

/-- Definitional formula for `NonorientableSeifertGroup.v`. -/
theorem v_def (i : Fin k) :
    (v i : NonorientableSeifertGroup k r b η α β) = PresentedGroup.of (.v i) := rfl

/-- Definitional formula for `NonorientableSeifertGroup.x`. -/
theorem x_def (j : Fin r) :
    (x j : NonorientableSeifertGroup k r b η α β) = PresentedGroup.of (.x j) := rfl

/-- Definitional formula for `NonorientableSeifertGroup.h`. -/
theorem h_def : (h : NonorientableSeifertGroup k r b η α β) = PresentedGroup.of .h := rfl

/-- Defining conjugation relation `v_i * h * v_i⁻¹ = h ^ (η i)`. -/
theorem conj_v_h (i : Fin k) :
    (v i : NonorientableSeifertGroup k r b η α β) * h * (v i)⁻¹ = h ^ (η i) := by
  simp only [v_def, h_def, PresentedGroup.of, ← _root_.map_inv, ← _root_.map_zpow, ← _root_.map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨.conjV i, rfl⟩

/-- Defining commutation relation `⁅x j, h⁆ = 1`. -/
theorem comm_x_h (j : Fin r) :
    ⁅(x j : NonorientableSeifertGroup k r b η α β),
      (h : NonorientableSeifertGroup k r b η α β)⁆ = 1 := by
  simp only [x_def, h_def, PresentedGroup.of, commutatorElement_def, ← _root_.map_inv,
    ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.commX j, rfl⟩

/-- Defining Seifert cone relation `x_j ^ (α j) * h ^ (β j) = 1`. -/
theorem seifert_rel (j : Fin r) :
    (x j : NonorientableSeifertGroup k r b η α β) ^ (α j) * h ^ (β j) = 1 := by
  simp only [x_def, h_def, PresentedGroup.of, ← _root_.map_pow, ← _root_.map_zpow, ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.seifert j, rfl⟩

/-- Defining non-orientable base surface relation `(∏_i v_i ^ 2) * (∏_j x_j) = h ^ b`. -/
theorem surface_rel :
    (List.ofFn fun i : Fin k ↦
        (v i : NonorientableSeifertGroup k r b η α β) ^ 2).prod *
      (List.ofFn fun j : Fin r ↦
        (x j : NonorientableSeifertGroup k r b η α β)).prod = h ^ b := by
  refine eq_of_mul_inv_eq_one ?_
  have h1 : PresentedGroup.mk (Set.range (nonorientableSeifertRelWord k r b η α β))
      (((List.ofFn fun i : Fin k ↦ of (NonorientableSeifertGen.v i) ^ 2).prod *
        (List.ofFn fun j : Fin r ↦ of (NonorientableSeifertGen.x j)).prod) *
        (of NonorientableSeifertGen.h ^ b)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨.surface, rfl⟩
  simpa only [_root_.map_mul, _root_.map_inv, _root_.map_pow, _root_.map_zpow, map_list_prod,
    List.map_ofFn, Function.comp_def, mk_of_eq, ← v_def, ← x_def, ← h_def] using h1

section Lift

variable {G : Type*} [Group G] (fv : Fin k → G) (fx : Fin r → G) (fh : G)
  (hv : ∀ i, fv i * fh * (fv i)⁻¹ = fh ^ (η i))
  (hx_comm : ∀ j, ⁅fx j, fh⁆ = 1) (hx_rel : ∀ j, fx j ^ (α j) * fh ^ (β j) = 1)
  (hsurf : (List.ofFn fun i ↦ fv i ^ 2).prod * (List.ofFn fx).prod = fh ^ b)

/-- Universal property of `NonorientableSeifertGroup`. -/
def lift : NonorientableSeifertGroup k r b η α β →* G :=
  PresentedGroup.toGroup (f := fun | .v i => fv i | .x j => fx j | .h => fh) <| by
    rintro _ ⟨idx, rfl⟩
    cases idx with
    | conjV i => simp [nonorientableSeifertRelWord, hv i]
    | commX j => simpa [nonorientableSeifertRelWord, commutatorElement_def] using hx_comm j
    | seifert j => simp [nonorientableSeifertRelWord, hx_rel j]
    | surface =>
      simpa [nonorientableSeifertRelWord, map_list_prod, List.map_ofFn, Function.comp_def] using
        mul_inv_eq_one.mpr hsurf

/-- Explicit word-lift formula for `NonorientableSeifertGroup.lift`. -/
theorem lift_def (w : FreeGroup (NonorientableSeifertGen k r)) :
    lift fv fx fh hv hx_comm hx_rel hsurf (PresentedGroup.mk _ w) =
      FreeGroup.lift (fun | .v i => fv i | .x j => fx j | .h => fh) w := rfl

@[simp, grind =]
theorem lift_v (i : Fin k) : lift fv fx fh hv hx_comm hx_rel hsurf (v i) = fv i :=
  PresentedGroup.toGroup.of _

@[simp, grind =]
theorem lift_x (j : Fin r) : lift fv fx fh hv hx_comm hx_rel hsurf (x j) = fx j :=
  PresentedGroup.toGroup.of _

@[simp, grind =]
theorem lift_h : lift fv fx fh hv hx_comm hx_rel hsurf h = fh := PresentedGroup.toGroup.of _

end Lift

/-- Extensionality of homomorphisms out of `NonorientableSeifertGroup`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {φ ψ : NonorientableSeifertGroup k r b η α β →* G}
    (hv : ∀ i, φ (v i) = ψ (v i)) (hx : ∀ j, φ (x j) = ψ (x j)) (hh : φ h = ψ h) : φ = ψ :=
  PresentedGroup.ext fun | .v i => hv i | .x j => hx j | .h => hh

/-- When all crosscap signs `η i ∈ {1, -1}`, `h` in `NonorientableSeifertGroup` is
sign-conjugated. -/
theorem isSignConjugated_h (hη : ∀ i, η i = 1 ∨ η i = -1) :
    IsSignConjugated (h : NonorientableSeifertGroup k r b η α β) := by
  refine isSignConjugated_presentedGroup_of_forall fun gen ↦ ?_
  cases gen with
  | v i => rw [← v_def, conj_v_h]; rcases hη i with hi | hi <;> simp [hi]
  | x j =>
    left; rw [← x_def]
    exact mul_inv_eq_iff_eq_mul.mpr (commutatorElement_eq_one_iff_mul_comm.mp
      (comm_x_h (b := b) (η := η) (α := α) (β := β) j))
  | h => left; rw [← h_def]; group

/-- When `η i ∈ {1, -1}`, `Subgroup.zpowers h` is normal in `NonorientableSeifertGroup`. -/
theorem normal_zpowers_h (hη : ∀ i, η i = 1 ∨ η i = -1) :
    (Subgroup.zpowers (h : NonorientableSeifertGroup k r b η α β)).Normal :=
  (isSignConjugated_h hη).normal_zpowers

/-- When `η i ∈ {1, -1}`, `(Subgroup.centralizer {h}).index ≤ 2` in
`NonorientableSeifertGroup`. -/
theorem index_centralizer_h_le_two (hη : ∀ i, η i = 1 ∨ η i = -1) :
    (Subgroup.centralizer ({(h : NonorientableSeifertGroup k r b η α β)} : Set _)).index ≤ 2 :=
  (isSignConjugated_h hη).index_centralizer_le_two

/-- When `η i = 1` for all `i`, `h` lies in `Subgroup.center` of `NonorientableSeifertGroup`. -/
theorem h_mem_center (hη : ∀ i, η i = 1) :
    (h : NonorientableSeifertGroup k r b η α β) ∈
      Subgroup.center (NonorientableSeifertGroup k r b η α β) := by
  refine mem_center_presentedGroup_of_forall fun gen ↦ ?_
  cases gen with
  | v i => rw [← v_def, conj_v_h, hη i, zpow_one]
  | x j =>
    rw [← x_def]
    exact mul_inv_eq_iff_eq_mul.mpr (commutatorElement_eq_one_iff_mul_comm.mp
      (comm_x_h (b := b) (η := η) (α := α) (β := β) j))
  | h => rw [← h_def]; group

end NonorientableSeifertGroup

/-! ### 3. Infinite order of the regular fiber and normal cyclic subgroup obstruction -/

namespace OrientableSeifertGroup

private lemma list_ofFn_ofAdd_prod : ∀ {r : ℕ} (f : Fin r → ℚ),
    (List.ofFn fun j ↦ Multiplicative.ofAdd (f j)).prod = Multiplicative.ofAdd (∑ j, f j)
  | 0, _ => by simp
  | _ + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, list_ofFn_ofAdd_prod, ofAdd_add]

private def heisenbergZAxisHom : Multiplicative ℚ →* HeisenbergGroup ℚ where
  toFun q := ⟨0, 0, q.toAdd⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp

private lemma heisenberg_zAxis_zpow (c : ℚ) (n : ℤ) :
    (⟨0, 0, c⟩ : HeisenbergGroup ℚ) ^ n = ⟨0, 0, n * c⟩ := by
  simpa [heisenbergZAxisHom, zsmul_eq_mul] using
    (map_zpow heisenbergZAxisHom (Multiplicative.ofAdd c) n).symm

private lemma list_ofFn_zAxis_prod {r : ℕ} (f : Fin r → ℚ) :
    (List.ofFn fun j : Fin r ↦ (⟨0, 0, f j⟩ : HeisenbergGroup ℚ)).prod =
      ⟨0, 0, ∑ j : Fin r, f j⟩ := by
  have h1 := map_list_prod heisenbergZAxisHom (List.ofFn fun j : Fin r ↦ Multiplicative.ofAdd (f j))
  rw [List.map_ofFn, list_ofFn_ofAdd_prod] at h1
  simpa [heisenbergZAxisHom, Function.comp_def] using h1.symm

/-- Explicit homomorphism into `HeisenbergGroup ℚ` for positive-genus orientable Seifert groups
with `∀ j, α j ≠ 0`. -/
def toHeisenberg {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) (β : Fin r → ℤ) :
    OrientableSeifertGroup (g + 1) r b (fun _ ↦ 1) (fun _ ↦ 1) α β →* HeisenbergGroup ℚ :=
  let c : ℚ := (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ)
  let fa : Fin (g + 1) → HeisenbergGroup ℚ := fun i ↦ Fin.cases ⟨c, 0, 0⟩ (fun _ ↦ 1) i
  let fb : Fin (g + 1) → HeisenbergGroup ℚ := fun i ↦ Fin.cases ⟨0, 1, 0⟩ (fun _ ↦ 1) i
  let fx : Fin r → HeisenbergGroup ℚ := fun j ↦ ⟨0, 0, -((β j : ℚ) / (α j : ℚ))⟩
  let fh : HeisenbergGroup ℚ := ⟨0, 0, 1⟩
  have hfh_c : fh ∈ Subgroup.center (HeisenbergGroup ℚ) :=
    HeisenbergGroup.zAxis_le_center (HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩)
  lift fa fb fx fh
    (fun i ↦ by rw [Subgroup.mem_center_iff.mp hfh_c (fa i), mul_inv_cancel_right, zpow_one])
    (fun i ↦ by rw [Subgroup.mem_center_iff.mp hfh_c (fb i), mul_inv_cancel_right, zpow_one])
    (fun _ ↦ HeisenbergGroup.commutatorElement_eq_one_of_mem_zAxis
      (HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩) fh)
    (fun j ↦ by
      have hcast : (α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hα j)
      have hpow : (fx j) ^ (α j) = ⟨0, 0, -(β j : ℚ)⟩ := by
        dsimp only [fx]
        rw [← zpow_natCast, heisenberg_zAxis_zpow]
        ext <;> simp [mul_neg, mul_div_cancel₀ (β j : ℚ) hcast]
      rw [hpow]; dsimp only [fh]; rw [heisenberg_zAxis_zpow]; ext <;> simp)
    (by
      rw [List.ofFn_succ, List.prod_cons]
      have htail : (List.ofFn fun i : Fin g ↦ ⁅fa i.succ, fb i.succ⁆).prod = 1 := by simp [fa, fb]
      rw [htail, mul_one]
      change ⁅(⟨c, 0, 0⟩ : HeisenbergGroup ℚ), ⟨0, 1, 0⟩⁆ *
          (List.ofFn fun j : Fin r ↦
            (⟨0, 0, -((β j : ℚ) / (α j : ℚ))⟩ : HeisenbergGroup ℚ)).prod =
        (⟨0, 0, 1⟩ : HeisenbergGroup ℚ) ^ b
      rw [HeisenbergGroup.commutatorElement_eq, list_ofFn_zAxis_prod, heisenberg_zAxis_zpow]
      ext <;> simp [c, Finset.sum_neg_distrib])

/-- Explicit word-lift formula for `OrientableSeifertGroup.toHeisenberg`. -/
theorem toHeisenberg_def {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) (β : Fin r → ℤ)
    (w : FreeGroup (OrientableSeifertGen (g + 1) r)) :
    toHeisenberg (g := g) b hα β (PresentedGroup.mk _ w) =
      FreeGroup.lift (fun
        | .a i => Fin.cases ⟨(b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ), 0, 0⟩ (fun _ ↦ 1) i
        | .bGen i => Fin.cases ⟨0, 1, 0⟩ (fun _ ↦ 1) i
        | .x j => ⟨0, 0, -((β j : ℚ) / (α j : ℚ))⟩
        | .h => ⟨0, 0, 1⟩) w := by
  dsimp only [toHeisenberg]; rw [lift_def]
  refine DFunLike.congr_fun (congrArg _ (funext fun x ↦ ?_)) w; cases x <;> rfl

@[simp, grind =]
theorem toHeisenberg_a {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) (β : Fin r → ℤ)
    (i : Fin (g + 1)) : toHeisenberg (g := g) b hα β (a i) =
      Fin.cases ⟨(b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ), 0, 0⟩ (fun _ ↦ 1) i := by
  dsimp only [toHeisenberg]; apply lift_a

@[simp, grind =]
theorem toHeisenberg_bGen {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) (β : Fin r → ℤ)
    (i : Fin (g + 1)) :
    toHeisenberg (g := g) b hα β (bGen i) = Fin.cases ⟨0, 1, 0⟩ (fun _ ↦ 1) i := by
  dsimp only [toHeisenberg]; apply lift_bGen

@[simp, grind =]
theorem toHeisenberg_x {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) (β : Fin r → ℤ)
    (j : Fin r) : toHeisenberg (g := g) b hα β (x j) = ⟨0, 0, -((β j : ℚ) / (α j : ℚ))⟩ := by
  dsimp only [toHeisenberg]; apply lift_x

@[simp, grind =]
theorem toHeisenberg_h {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) (β : Fin r → ℤ) :
    toHeisenberg (g := g) b hα β h = ⟨0, 0, 1⟩ := by dsimp only [toHeisenberg]; apply lift_h

/-- In every positive-genus orientable Seifert group (`g + 1 ≥ 1`) with `∀ j, α j ≠ 0`, `h` does
not have finite order. -/
theorem not_isOfFinOrder_h_succ {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    (β : Fin r → ℤ) :
    ¬ IsOfFinOrder (h : OrientableSeifertGroup (g + 1) r b (fun _ ↦ 1) (fun _ ↦ 1) α β) := by
  intro hfin
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have himg := congrArg (toHeisenberg b hα β) hn_eq
  rw [_root_.map_pow, _root_.map_one, toHeisenberg_h, HeisenbergGroup.pow_eq] at himg
  have hz := congrArg HeisenbergGroup.z himg
  simp only [nsmul_eq_mul, mul_one, mul_zero, smul_zero, add_zero, HeisenbergGroup.one_z,
    Nat.cast_eq_zero] at hz
  exact hn_pos.ne' hz

/-- In every positive-genus orientable Seifert group (`g + 1 ≥ 1`) with `∀ j, α j ≠ 0`,
`orderOf h = 0`. -/
@[simp, grind =]
theorem orderOf_h_succ_eq_zero {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    (β : Fin r → ℤ) :
    orderOf (h : OrientableSeifertGroup (g + 1) r b (fun _ ↦ 1) (fun _ ↦ 1) α β) = 0 :=
  orderOf_eq_zero_iff.mpr (not_isOfFinOrder_h_succ b hα β)

/-- Explicit homomorphism into `Multiplicative ℚ` when `∀ j, α j ≠ 0` and
`b + ∑ j, β_j / α_j = 0`. -/
def toMultiplicativeRat {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    {β : Fin r → ℤ} (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) :
    OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β →* Multiplicative ℚ :=
  let fa : Fin g → Multiplicative ℚ := fun _ ↦ 1
  let fb : Fin g → Multiplicative ℚ := fun _ ↦ 1
  let fx : Fin r → Multiplicative ℚ := fun j ↦ Multiplicative.ofAdd (-((β j : ℚ) / (α j : ℚ)))
  let fh : Multiplicative ℚ := Multiplicative.ofAdd (1 : ℚ)
  lift fa fb fx fh (fun _ ↦ by simp [fa, fh]) (fun _ ↦ by simp [fb, fh])
    (fun _ ↦ commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))
    (fun j ↦ by
      have hcast : (α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hα j)
      apply Multiplicative.toAdd.injective
      simp [fx, fh, nsmul_eq_mul, zsmul_eq_mul, mul_div_cancel₀ (β j : ℚ) hcast])
    (by
      have hcomm : (List.ofFn fun i : Fin g ↦ ⁅fa i, fb i⁆).prod = 1 := by simp [fa, fb]
      rw [hcomm, one_mul]; dsimp only [fx, fh]; rw [list_ofFn_ofAdd_prod]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, toAdd_zpow, zsmul_eq_mul, mul_one, Finset.sum_neg_distrib]
      linarith)

/-- Explicit word-lift formula for `OrientableSeifertGroup.toMultiplicativeRat`. -/
theorem toMultiplicativeRat_def {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    {β : Fin r → ℤ} (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0)
    (w : FreeGroup (OrientableSeifertGen g r)) :
    toMultiplicativeRat (g := g) hα heuler (PresentedGroup.mk _ w) =
      FreeGroup.lift (fun
        | .a _ => 1
        | .bGen _ => 1
        | .x j => Multiplicative.ofAdd (-((β j : ℚ) / (α j : ℚ)))
        | .h => Multiplicative.ofAdd (1 : ℚ)) w := rfl

@[simp, grind =]
theorem toMultiplicativeRat_a {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    {β : Fin r → ℤ} (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) (i : Fin g) :
    toMultiplicativeRat (g := g) hα heuler (a i) = 1 := by
  dsimp only [toMultiplicativeRat]; apply lift_a

@[simp, grind =]
theorem toMultiplicativeRat_bGen {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    {β : Fin r → ℤ} (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) (i : Fin g) :
    toMultiplicativeRat (g := g) hα heuler (bGen i) = 1 := by
  dsimp only [toMultiplicativeRat]; apply lift_bGen

@[simp, grind =]
theorem toMultiplicativeRat_x {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    {β : Fin r → ℤ} (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) (j : Fin r) :
    toMultiplicativeRat (g := g) hα heuler (x j) =
      Multiplicative.ofAdd (-((β j : ℚ) / (α j : ℚ))) := by
  dsimp only [toMultiplicativeRat]; apply lift_x

@[simp, grind =]
theorem toMultiplicativeRat_h {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0)
    {β : Fin r → ℤ} (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) :
    toMultiplicativeRat (g := g) hα heuler h = Multiplicative.ofAdd (1 : ℚ) := by
  dsimp only [toMultiplicativeRat]; apply lift_h

/-- When `∀ j, α j ≠ 0` and `b + ∑ j, β_j / α_j = 0`, `h` does not have finite order in
`OrientableSeifertGroup`. -/
theorem not_isOfFinOrder_h_of_euler_eq_zero {g r : ℕ} {b : ℤ} {α : Fin r → ℕ}
    (hα : ∀ j, α j ≠ 0) {β : Fin r → ℤ}
    (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) :
    ¬ IsOfFinOrder (h : OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β) := by
  intro hfin
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have himg := congrArg (toMultiplicativeRat hα heuler) hn_eq
  rw [_root_.map_pow, _root_.map_one, toMultiplicativeRat_h] at himg
  have hadd := congrArg Multiplicative.toAdd himg
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one, Nat.cast_eq_zero] at hadd
  exact hn_pos.ne' hadd

/-- When `∀ j, α j ≠ 0` and `b + ∑ j, β_j / α_j = 0`, `orderOf h = 0` in
`OrientableSeifertGroup`. -/
theorem orderOf_h_eq_zero_of_euler_eq_zero {g r : ℕ} {b : ℤ} {α : Fin r → ℕ}
    (hα : ∀ j, α j ≠ 0) {β : Fin r → ℤ}
    (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) :
    orderOf (h : OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β) = 0 :=
  orderOf_eq_zero_iff.mpr (not_isOfFinOrder_h_of_euler_eq_zero hα heuler)

end OrientableSeifertGroup

/-- **Normal cyclic subgroup obstruction**: if `G` has no nontrivial normal cyclic subgroup, then
`G` cannot be isomorphic to any group `Γ` possessing a sign-conjugated element `h ≠ 1`. -/
theorem isEmpty_mulEquiv_of_forall_zpowers_normal_eq_one {G Γ : Type*} [Group G] [Group Γ]
    (hG : ∀ x : G, (Subgroup.zpowers x).Normal → x = 1)
    {h : Γ} (hh_sign : IsSignConjugated h) (hh_ne : h ≠ 1) :
    IsEmpty (G ≃* Γ) :=
  ⟨fun φ ↦ hh_ne <| φ.symm.injective <|
    (hG (φ.symm h) (φ.symm.isSignConjugated_iff.mpr hh_sign).normal_zpowers).trans
      (map_one φ.symm).symm⟩

/-- If `G` has no nontrivial normal cyclic subgroup, `G` cannot be isomorphic to any group `Γ`
possessing a sign-conjugated element of infinite order. -/
theorem isEmpty_mulEquiv_of_not_isOfFinOrder_signConjugated {G Γ : Type*} [Group G] [Group Γ]
    (hG : ∀ x : G, (Subgroup.zpowers x).Normal → x = 1)
    {h : Γ} (hh_sign : IsSignConjugated h) (hh_inf : ¬ IsOfFinOrder h) :
    IsEmpty (G ≃* Γ) :=
  isEmpty_mulEquiv_of_forall_zpowers_normal_eq_one hG hh_sign fun h1 ↦
    hh_inf (h1 ▸ IsOfFinOrder.one)

namespace OrientableSeifertGroup

/-- A group `G` with no nontrivial normal cyclic subgroup cannot be isomorphic to any
positive-genus orientable Seifert group (`g + 1 ≥ 1`) with `∀ j, α j ≠ 0`. -/
theorem isEmpty_mulEquiv_succ_of_forall_zpowers_normal_eq_one {G : Type*} [Group G]
    (hG : ∀ x : G, (Subgroup.zpowers x).Normal → x = 1)
    {g r : ℕ} (b : ℤ) {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) (β : Fin r → ℤ) :
    IsEmpty (G ≃* OrientableSeifertGroup (g + 1) r b (fun _ ↦ 1) (fun _ ↦ 1) α β) :=
  isEmpty_mulEquiv_of_not_isOfFinOrder_signConjugated hG
    (isSignConjugated_h (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl))
    (not_isOfFinOrder_h_succ b hα β)

/-- A group `G` with no nontrivial normal cyclic subgroup cannot be isomorphic to any orientable
Seifert group with `∀ j, α j ≠ 0` and vanishing rational Euler number `b + ∑ j, β_j / α_j = 0`. -/
theorem isEmpty_mulEquiv_of_euler_eq_zero_of_forall_zpowers_normal_eq_one {G : Type*} [Group G]
    (hG : ∀ x : G, (Subgroup.zpowers x).Normal → x = 1)
    {g r : ℕ} {b : ℤ} {α : Fin r → ℕ} (hα : ∀ j, α j ≠ 0) {β : Fin r → ℤ}
    (heuler : (b : ℚ) + ∑ j : Fin r, (β j : ℚ) / (α j : ℚ) = 0) :
    IsEmpty (G ≃* OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β) :=
  isEmpty_mulEquiv_of_not_isOfFinOrder_signConjugated hG
    (isSignConjugated_h (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl))
    (not_isOfFinOrder_h_of_euler_eq_zero hα heuler)

end OrientableSeifertGroup

/-- Active non-vacuity witness: `alternatingGroup (Fin 5)` has no nontrivial normal cyclic
subgroup. -/
theorem alternatingGroup_fin5_zpowers_normal_eq_one (x : alternatingGroup (Fin 5))
    (hx : (Subgroup.zpowers x).Normal) : x = 1 := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.zpowers x) with hbot | htop
  · exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers x)
  · exfalso
    have hcomm : ∀ a b : alternatingGroup (Fin 5), a * b = b * a := fun a b ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top a)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top b)
      rw [← zpow_add, add_comm, zpow_add]
    let g1 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    let g2 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3
    have hg1 : g1 ∈ alternatingGroup (Fin 5) := by rw [Equiv.Perm.mem_alternatingGroup]; decide
    have hg2 : g2 ∈ alternatingGroup (Fin 5) := by rw [Equiv.Perm.mem_alternatingGroup]; decide
    have heq : (g1 * g2) 0 = (g2 * g1) 0 :=
      Equiv.Perm.ext_iff.mp (congrArg Subtype.val (hcomm ⟨g1, hg1⟩ ⟨g2, hg2⟩)) 0
    exact absurd heq (by decide)

end TauCeti
