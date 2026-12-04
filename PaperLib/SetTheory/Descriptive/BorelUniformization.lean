module

public import PaperLib.SetTheory.Descriptive.SelivanovHierarchy
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Borel $\boldsymbol{\Sigma}^0_\xi$ Reduction, Separation, and Uniformization

This module formalizes generalized reduction, separation, and uniformization theorems for the
Borel hierarchy at levels $\xi \ge 2$ (Moschovakis, *Descriptive Set Theory*, 2nd ed., Section 1D,
Exercise 1D.1; Kechris, *Classical Descriptive Set Theory*, Section 22.A):

1. **Uniformization interface**: `Descriptive.IsUniformization P_star P` states that
   $P^* \subseteq P$ has the same domain projection as $P$ and is single-valued on fibers, with
   equivalence to `∃! y, (x, y) ∈ P_star` (`Descriptive.isUniformization_iff_existsUnique`) and
   projection equality `Prod.fst '' P_star = Prod.fst '' P`
   (`Descriptive.IsUniformization.image_fst_eq`).
2. **Transfinite $\boldsymbol{\Sigma}^0_\xi$ reduction, $\boldsymbol{\Pi}^0_\xi$ separation, and
   uniformization on arbitrary topological spaces**: for every ordinal $\xi \ge 2$
   (`ξ : Ordinal.{0}`) and any topological space `X`:
   - countable sequences of `IsSelivanovSigma0 ξ` sets admit pairwise disjoint
     `IsSelivanovSigma0 ξ` reductions with the same union
     (`Descriptive.exists_isSelivanovSigma0_reduction_nat`);
   - disjoint `IsSelivanovPi0 ξ` sets are separated by an `IsSelivanovDelta0 ξ` set
     (`Descriptive.exists_isSelivanovDelta0_sep_of_isSelivanovPi0`);
   - every `IsSelivanovSigma0 ξ` relation $P \subseteq X \times \mathbb{N}$ (and more generally
     $P \subseteq X \times Y$ for any countable discrete space $Y$) admits an
     `IsSelivanovSigma0 ξ` uniformization
     (`Descriptive.exists_isSelivanovSigma0_uniformization_nat`,
     `Descriptive.exists_isSelivanovSigma0_uniformization_countable`).
3. **Finite boldface $\boldsymbol{\Sigma}^0_n$ reduction, separation, and Moschovakis
   uniformization on pseudometrizable (hence metrizable) spaces**: for every $n \ge 2$ and any
   `[PseudoMetrizableSpace X]`, we establish the corresponding reduction, separation, and
   uniformization theorems directly for `Descriptive.IsBoldfaceSigma0 n`
   (`Descriptive.exists_isBoldfaceSigma0_reduction_nat`,
   `Descriptive.exists_isBoldfaceDelta0_sep_of_isBoldfacePi0`,
   `Descriptive.exists_isBoldfaceSigma0_uniformization_nat`,
   `Descriptive.exists_isBoldfaceSigma0_uniformization_countable`).
4. **Sharpness at level $1$ on $\mathbb{R}$**: connectedness of $\mathbb{R}$ rules out open
   reduction of $(-\infty, 1)$ and $(0, \infty)$ (`Descriptive.not_isOpen_reduction_Iio_Ioi_real`)
   and yields an open ($\boldsymbol{\Sigma}^0_1$) subset of $\mathbb{R} \times \mathbb{N}$ with no
   open uniformization (`Descriptive.exists_isOpen_not_isOpen_uniformization_real_nat`), whereas the
   same set admits a $\boldsymbol{\Sigma}^0_2$ uniformization
   (`Descriptive.exists_isBoldfaceSigma0_two_uniformization_open_real_nat`).

## Main declarations

- `Descriptive.IsUniformization`, `Descriptive.isUniformization_iff_existsUnique`,
  `Descriptive.IsUniformization.image_fst_eq`
- `Descriptive.exists_isSelivanovSigma0_reduction_nat`,
  `Descriptive.exists_isSelivanovSigma0_reduction_pair`,
  `Descriptive.exists_isSelivanovDelta0_sep_of_isSelivanovPi0`,
  `Descriptive.exists_isSelivanovSigma0_uniformization_nat`,
  `Descriptive.exists_isSelivanovSigma0_uniformization_countable`
- `Descriptive.exists_isBoldfaceSigma0_reduction_nat`,
  `Descriptive.exists_isBoldfaceSigma0_reduction_pair`,
  `Descriptive.exists_isBoldfaceDelta0_sep_of_isBoldfacePi0`,
  `Descriptive.exists_isBoldfaceSigma0_uniformization_nat`,
  `Descriptive.exists_isBoldfaceSigma0_uniformization_countable`
- `Descriptive.not_isOpen_reduction_Iio_Ioi_real`,
  `Descriptive.exists_isOpen_not_isOpen_uniformization_real_nat`,
  `Descriptive.exists_isBoldfaceSigma0_two_uniformization_open_real_nat`
-/

@[expose] public section

open Set Function TopologicalSpace

namespace Descriptive

open PaperLib.Descriptive

/-! ### Uniformization of binary relations -/

section UniformizationDef

variable {X Y : Type*}

/-- A subset `P_star ⊆ X × Y` *uniformizes* a relation `P ⊆ X × Y` if `P_star ⊆ P`, `P_star` has
the same first-coordinate domain as `P`, and every vertical section of `P_star` contains at most
one point. -/
def IsUniformization (P_star P : Set (X × Y)) : Prop :=
  P_star ⊆ P ∧
    (∀ x : X, (∃ y : Y, (x, y) ∈ P) → ∃ y : Y, (x, y) ∈ P_star) ∧
    ∀ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, (x, y₁) ∈ P_star → (x, y₂) ∈ P_star → y₁ = y₂

/-- Definitional unfolding of `Descriptive.IsUniformization`. -/
theorem isUniformization_def (P_star P : Set (X × Y)) :
    IsUniformization P_star P =
      (P_star ⊆ P ∧
        (∀ x : X, (∃ y : Y, (x, y) ∈ P) → ∃ y : Y, (x, y) ∈ P_star) ∧
        ∀ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, (x, y₁) ∈ P_star → (x, y₂) ∈ P_star → y₁ = y₂) :=
  rfl

/-- Logical characterization of `Descriptive.IsUniformization`. -/
@[grind =]
theorem isUniformization_iff {P_star P : Set (X × Y)} :
    IsUniformization P_star P ↔
      P_star ⊆ P ∧
        (∀ x : X, (∃ y : Y, (x, y) ∈ P) → ∃ y : Y, (x, y) ∈ P_star) ∧
        ∀ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, (x, y₁) ∈ P_star → (x, y₂) ∈ P_star → y₁ = y₂ :=
  Iff.rfl

theorem IsUniformization.subset {P_star P : Set (X × Y)} (h : IsUniformization P_star P) :
    P_star ⊆ P :=
  h.1

theorem IsUniformization.exists_mem {P_star P : Set (X × Y)} (h : IsUniformization P_star P)
    {x : X} (hx : ∃ y : Y, (x, y) ∈ P) : ∃ y : Y, (x, y) ∈ P_star :=
  h.2.1 x hx

theorem IsUniformization.eq_of_mem {P_star P : Set (X × Y)} (h : IsUniformization P_star P)
    {x : X} {y₁ y₂ : Y} (h1 : (x, y₁) ∈ P_star) (h2 : (x, y₂) ∈ P_star) : y₁ = y₂ :=
  h.2.2 h1 h2

theorem IsUniformization.existsUnique {P_star P : Set (X × Y)} (h : IsUniformization P_star P)
    {x : X} (hx : ∃ y : Y, (x, y) ∈ P) : ∃! y : Y, (x, y) ∈ P_star := by
  obtain ⟨y, hy⟩ := h.exists_mem hx
  exact ⟨y, hy, fun y' hy' ↦ h.eq_of_mem hy' hy⟩

/-- A subset `P_star ⊆ X × Y` uniformizes `P` if and only if `P_star ⊆ P` and every `x` in the
domain of `P` has a unique `y` with `(x, y) ∈ P_star`. -/
theorem isUniformization_iff_existsUnique {P_star P : Set (X × Y)} :
    IsUniformization P_star P ↔
      P_star ⊆ P ∧ ∀ x : X, (∃ y : Y, (x, y) ∈ P) → ∃! y : Y, (x, y) ∈ P_star := by
  refine ⟨fun h ↦ ⟨h.subset, fun _ hx ↦ h.existsUnique hx⟩, fun ⟨hsub, huniq⟩ ↦ ?_⟩
  refine ⟨hsub, fun x hx ↦ let ⟨y, hy, _⟩ := huniq x hx; ⟨y, hy⟩, fun x y₁ y₂ h1 h2 ↦ ?_⟩
  obtain ⟨y, -, hy⟩ := huniq x ⟨y₁, hsub h1⟩
  exact (hy y₁ h1).trans (hy y₂ h2).symm

/-- Every uniformization `P_star` of `P` has the same first-coordinate projection as `P`. -/
theorem IsUniformization.image_fst_eq {P_star P : Set (X × Y)} (h : IsUniformization P_star P) :
    Prod.fst '' P_star = Prod.fst '' P := by
  ext x
  constructor
  · rintro ⟨⟨x', y⟩, hmem, rfl⟩
    exact ⟨(x', y), h.subset hmem, rfl⟩
  · rintro ⟨⟨x', y⟩, hmem, rfl⟩
    obtain ⟨y', hy'⟩ := h.exists_mem ⟨y, hmem⟩
    exact ⟨(x', y'), hy', rfl⟩

@[simp]
theorem isUniformization_empty : IsUniformization (∅ : Set (X × Y)) (∅ : Set (X × Y)) :=
  ⟨Subset.rfl, fun _ ⟨_, h⟩ ↦ h.elim, fun _ _ _ h _ ↦ h.elim⟩

end UniformizationDef

/-! ### Disjointification combinatorics for indexed families -/

section Disjointification

private lemma exists_pairwise_disjoint_reduction {X : Type*} {E : ℕ → Set X} :
    let E_star : ℕ → Set X := fun p ↦ E p ∩ ⋂ q ∈ Finset.range p, (E q)ᶜ
    (∀ p, E_star p ⊆ E p) ∧
    Pairwise (Disjoint on E_star) ∧
    (⋃ p, E_star p) = ⋃ p, E p := by
  intro E_star
  refine ⟨fun p ↦ inter_subset_left, ?_, ?_⟩
  · intro p q hpq
    rw [Function.onFun, disjoint_left]
    intro x hxp hxq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hnot : x ∈ (E p)ᶜ := (mem_iInter₂.mp hxq.2) p (Finset.mem_range.mpr hlt)
      exact hnot hxp.1
    · have hnot : x ∈ (E q)ᶜ := (mem_iInter₂.mp hxp.2) q (Finset.mem_range.mpr hgt)
      exact hnot hxq.1
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, hp.1⟩
    · intro hx
      classical
      let p := Nat.find hx
      refine ⟨p, Nat.find_spec hx, mem_iInter₂.mpr fun q hq ↦ ?_⟩
      exact Nat.find_min hx (Finset.mem_range.mp hq)

end Disjointification

/-! ### Transfinite $\boldsymbol{\Sigma}^0_\xi$ reduction, separation, and uniformization -/

section TransfiniteSelivanov

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- **Transfinite Generalized Reduction for `IsSelivanovSigma0`**: on any topological space `X`,
for every ordinal `ξ ≥ 2` and every countable sequence `C : ℕ → Set X` of `IsSelivanovSigma0 ξ`
sets, there exists a pairwise disjoint sequence `C_star : ℕ → Set X` of `IsSelivanovSigma0 ξ` sets
with `C_star k ⊆ C k` and `⋃ k, C_star k = ⋃ k, C k`. -/
theorem exists_isSelivanovSigma0_reduction_nat {ξ : Ordinal.{0}} (hξ : 2 ≤ ξ) {C : ℕ → Set X}
    (hC : ∀ k : ℕ, IsSelivanovSigma0 ξ (C k)) :
    ∃ C_star : ℕ → Set X,
      (∀ k : ℕ, IsSelivanovSigma0 ξ (C_star k)) ∧
      (∀ k : ℕ, C_star k ⊆ C k) ∧
      Pairwise (Disjoint on C_star) ∧
      (⋃ k : ℕ, C_star k) = ⋃ k : ℕ, C k := by
  have h1ξ : (1 : Ordinal.{0}) ≤ ξ := le_trans (by norm_num) hξ
  choose β A B hβ hA hB hC_eq using fun k ↦ (isSelivanovSigma0_iff_of_two_le hξ).mp (hC k)
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let E : ℕ → Set X := fun p ↦ A (e p).1 (e p).2 \ B (e p).1 (e p).2
  have hE : ∀ p : ℕ, IsSelivanovSigma0 ξ (E p) := fun p ↦
    (hA (e p).1 (e p).2).sdiff_of_lt (hB (e p).1 (e p).2) (hβ (e p).1 (e p).2) (hβ (e p).1 (e p).2)
  have hE_compl : ∀ p : ℕ, IsSelivanovSigma0 ξ (E p)ᶜ := by
    intro p
    have heq : (E p)ᶜ = (A (e p).1 (e p).2)ᶜ ∪ B (e p).1 (e p).2 := by
      ext x
      simp [E, imp_iff_not_or]
    rw [heq]
    have hAc : IsSelivanovSigma0 ξ (A (e p).1 (e p).2)ᶜ :=
      (isSelivanovPi0_compl_iff.mpr (hA (e p).1 (e p).2)).isSelivanovSigma0_of_lt
        (hβ (e p).1 (e p).2)
    have hBs : IsSelivanovSigma0 ξ (B (e p).1 (e p).2) :=
      (hB (e p).1 (e p).2).mono (le_of_lt (hβ (e p).1 (e p).2))
    exact hAc.union hBs
  let E_star : ℕ → Set X := fun p ↦ E p ∩ ⋂ q ∈ Finset.range p, (E q)ᶜ
  obtain ⟨hE_sub, hE_disj, hE_union⟩ := exists_pairwise_disjoint_reduction (E := E)
  have hE_star : ∀ p : ℕ, IsSelivanovSigma0 ξ (E_star p) := fun p ↦
    (hE p).inter (IsSelivanovSigma0.biInter_finset (Finset.range p) h1ξ fun q _ ↦ hE_compl q)
  let C_star : ℕ → Set X := fun k ↦ ⋃ i : ℕ, E_star (e.symm (k, i))
  refine ⟨C_star, fun k ↦ IsSelivanovSigma0.iUnion_nat fun i ↦ hE_star (e.symm (k, i)), ?_, ?_, ?_⟩
  · intro k
    refine iUnion_subset fun i ↦ ?_
    have hsub : E_star (e.symm (k, i)) ⊆ E (e.symm (k, i)) := hE_sub (e.symm (k, i))
    refine hsub.trans ?_
    rw [hC_eq k]
    have heq : E (e.symm (k, i)) = A k i \ B k i := by simp [E]
    rw [heq]
    exact subset_iUnion (fun j ↦ A k j \ B k j) i
  · intro k₁ k₂ hk
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp hx₁
    obtain ⟨i₂, hi₂⟩ := mem_iUnion.mp hx₂
    have hne : e.symm (k₁, i₁) ≠ e.symm (k₂, i₂) := fun h ↦
      hk (congrArg Prod.fst (e.symm.injective h))
    exact disjoint_left.mp (hE_disj hne) hi₁ hi₂
  · ext x
    simp only [C_star, mem_iUnion]
    constructor
    · rintro ⟨k, i, hxi⟩
      have hxE : x ∈ E (e.symm (k, i)) := hE_sub _ hxi
      refine ⟨k, ?_⟩
      rw [hC_eq k]
      have heq : E (e.symm (k, i)) = A k i \ B k i := by simp [E]
      exact mem_iUnion.mpr ⟨i, heq ▸ hxE⟩
    · rintro ⟨k, hxk⟩
      rw [hC_eq k] at hxk
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxk
      have hxE : x ∈ ⋃ p, E p := by
        refine mem_iUnion.mpr ⟨e.symm (k, i), ?_⟩
        simpa [E] using hxi
      rw [← hE_union] at hxE
      obtain ⟨p, hp⟩ := mem_iUnion.mp hxE
      refine ⟨(e p).1, (e p).2, ?_⟩
      simpa [E_star] using hp

/-- Binary reduction for `IsSelivanovSigma0 ξ` (`2 ≤ ξ`) on any topological space. -/
theorem exists_isSelivanovSigma0_reduction_pair {ξ : Ordinal.{0}} (hξ : 2 ≤ ξ) {A B : Set X}
    (hA : IsSelivanovSigma0 ξ A) (hB : IsSelivanovSigma0 ξ B) :
    ∃ A' B' : Set X,
      IsSelivanovSigma0 ξ A' ∧ IsSelivanovSigma0 ξ B' ∧
      A' ⊆ A ∧ B' ⊆ B ∧ Disjoint A' B' ∧ A' ∪ B' = A ∪ B := by
  have h1ξ : (1 : Ordinal.{0}) ≤ ξ := le_trans (by norm_num) hξ
  let C : ℕ → Set X
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hC : ∀ k : ℕ, IsSelivanovSigma0 ξ (C k)
    | 0 => hA
    | 1 => hB
    | _ + 2 => IsSelivanovSigma0.empty h1ξ
  obtain ⟨C_star, hCs, hsub, hdisj, hunion⟩ := exists_isSelivanovSigma0_reduction_nat hξ hC
  refine ⟨C_star 0, C_star 1, hCs 0, hCs 1, hsub 0, hsub 1, hdisj (by decide : (0 : ℕ) ≠ 1), ?_⟩
  ext x
  constructor
  · rintro (hx | hx)
    · exact Or.inl (hsub 0 hx)
    · exact Or.inr (hsub 1 hx)
  · intro hx
    have hxU : x ∈ ⋃ k, C k := by
      rcases hx with hxA | hxB
      · exact mem_iUnion.mpr ⟨0, hxA⟩
      · exact mem_iUnion.mpr ⟨1, hxB⟩
    rw [← hunion] at hxU
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    match k with
    | 0 => exact Or.inl hxk
    | 1 => exact Or.inr hxk
    | m + 2 => exact (hsub (m + 2) hxk).elim

/-- **Transfinite Separation for `IsSelivanovPi0`**: on any topological space `X` and any ordinal
`ξ ≥ 2`, any two disjoint `IsSelivanovPi0 ξ` sets can be separated by an `IsSelivanovDelta0 ξ`
set. -/
theorem exists_isSelivanovDelta0_sep_of_isSelivanovPi0 {ξ : Ordinal.{0}} (hξ : 2 ≤ ξ)
    {A B : Set X} (hA : IsSelivanovPi0 ξ A) (hB : IsSelivanovPi0 ξ B) (hdisj : Disjoint A B) :
    ∃ D : Set X, IsSelivanovDelta0 ξ D ∧ A ⊆ D ∧ Disjoint D B := by
  obtain ⟨U, V, hU, hV, hUsub, hVsub, hUV_disj, hUV_union⟩ :=
    exists_isSelivanovSigma0_reduction_pair hξ hA hB
  have hcov : Aᶜ ∪ Bᶜ = univ := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hdisj, compl_empty]
  have hV_eq_Uc : V = Uᶜ := by
    ext x
    constructor
    · exact fun hxV hxU ↦ disjoint_left.mp hUV_disj hxU hxV
    · intro hxU
      have hx : x ∈ U ∪ V := by rw [hUV_union, hcov]; trivial
      exact hx.resolve_left hxU
  refine ⟨V, ⟨hV, ?_⟩, ?_, ?_⟩
  · rwa [isSelivanovPi0_iff, hV_eq_Uc, compl_compl]
  · intro x hxA
    rw [hV_eq_Uc]
    exact fun hxU ↦ hUsub hxU hxA
  · exact disjoint_left.mpr fun x hxV hxB ↦ hVsub hxV hxB

/-- **Transfinite $\boldsymbol{\Sigma}^0_\xi$ Uniformization on $X \times \mathbb{N}$**: on any
topological space `X` and any ordinal `ξ ≥ 2`, every `IsSelivanovSigma0 ξ` relation
`P ⊆ X × ℕ` admits an `IsSelivanovSigma0 ξ` uniformization `P_star ⊆ P`. -/
theorem exists_isSelivanovSigma0_uniformization_nat {ξ : Ordinal.{0}} (hξ : 2 ≤ ξ)
    {P : Set (X × ℕ)} (hP : IsSelivanovSigma0 ξ P) :
    ∃ P_star : Set (X × ℕ), IsSelivanovSigma0 ξ P_star ∧ IsUniformization P_star P := by
  have h1ξ : (1 : Ordinal.{0}) ≤ ξ := le_trans (by norm_num) hξ
  let C : ℕ → Set X := fun n ↦ (fun x : X ↦ (x, n)) ⁻¹' P
  have hC : ∀ n : ℕ, IsSelivanovSigma0 ξ (C n) := fun n ↦
    hP.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨C_star, hCs, hsub, hdisj, hunion⟩ := exists_isSelivanovSigma0_reduction_nat hξ hC
  let P_star : Set (X × ℕ) := ⋃ n : ℕ, (C_star n ×ˢ ({n} : Set ℕ))
  refine ⟨P_star, ?_, ?_, ?_, ?_⟩
  · refine IsSelivanovSigma0.iUnion_nat fun n ↦ (hCs n).prod ?_
    exact (isOpen_discrete ({n} : Set ℕ)).isSelivanovSigma0_one.mono h1ξ
  · rintro ⟨x, n⟩ hmem
    obtain ⟨m, hxm, hnm⟩ := mem_iUnion.mp hmem
    have hmn : n = m := mem_singleton_iff.mp hnm
    subst hmn
    exact hsub n hxm
  · rintro x ⟨n, hxn⟩
    have hxU : x ∈ ⋃ m : ℕ, C m := mem_iUnion.mpr ⟨n, hxn⟩
    rw [← hunion] at hxU
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hxU
    exact ⟨m, mem_iUnion.mpr ⟨m, hxm, mem_singleton m⟩⟩
  · intro x n₁ n₂ h1 h2
    obtain ⟨m₁, hx₁, hn₁⟩ := mem_iUnion.mp h1
    obtain ⟨m₂, hx₂, hn₂⟩ := mem_iUnion.mp h2
    have hm₁ : n₁ = m₁ := mem_singleton_iff.mp hn₁
    have hm₂ : n₂ = m₂ := mem_singleton_iff.mp hn₂
    subst hm₁; subst hm₂
    by_contra hne
    exact disjoint_left.mp (hdisj hne) hx₁ hx₂

/-- **Transfinite $\boldsymbol{\Sigma}^0_\xi$ Uniformization on $X \times Y$ for Countable
Discrete $Y$**: on any topological space `X`, any countable discrete space `Y`, and any ordinal
`ξ ≥ 2`, every `IsSelivanovSigma0 ξ` relation `P ⊆ X × Y` admits an `IsSelivanovSigma0 ξ`
uniformization. -/
theorem exists_isSelivanovSigma0_uniformization_countable {Y : Type v} [TopologicalSpace Y]
    [DiscreteTopology Y] [Countable Y] {ξ : Ordinal.{0}} (hξ : 2 ≤ ξ)
    {P : Set (X × Y)} (hP : IsSelivanovSigma0 ξ P) :
    ∃ P_star : Set (X × Y), IsSelivanovSigma0 ξ P_star ∧ IsUniformization P_star P := by
  have h1ξ : (1 : Ordinal.{0}) ≤ ξ := le_trans (by norm_num) hξ
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨∅, IsSelivanovSigma0.empty h1ξ, empty_subset P, ?_, fun _ _ _ h _ ↦ h.elim⟩
    rintro _ ⟨y, _⟩
    exact (IsEmpty.false y).elim
  · obtain ⟨e, he⟩ := exists_surjective_nat Y
    let C : ℕ → Set X := fun k ↦ (fun x : X ↦ (x, e k)) ⁻¹' P
    have hC : ∀ k : ℕ, IsSelivanovSigma0 ξ (C k) := fun k ↦
      hP.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨C_star, hCs, hsub, hdisj, hunion⟩ := exists_isSelivanovSigma0_reduction_nat hξ hC
    let P_star : Set (X × Y) := ⋃ k : ℕ, (C_star k ×ˢ ({e k} : Set Y))
    refine ⟨P_star, ?_, ?_, ?_, ?_⟩
    · refine IsSelivanovSigma0.iUnion_nat fun k ↦ (hCs k).prod ?_
      exact (isOpen_discrete ({e k} : Set Y)).isSelivanovSigma0_one.mono h1ξ
    · rintro ⟨x, y⟩ hmem
      obtain ⟨k, hxk, hyk⟩ := mem_iUnion.mp hmem
      have hy : y = e k := mem_singleton_iff.mp hyk
      subst hy
      exact hsub k hxk
    · rintro x ⟨y, hxy⟩
      obtain ⟨k, rfl⟩ := he y
      have hxU : x ∈ ⋃ j : ℕ, C j := mem_iUnion.mpr ⟨k, hxy⟩
      rw [← hunion] at hxU
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
      exact ⟨e j, mem_iUnion.mpr ⟨j, hxj, mem_singleton (e j)⟩⟩
    · intro x y₁ y₂ h1 h2
      obtain ⟨k₁, hx₁, hy₁⟩ := mem_iUnion.mp h1
      obtain ⟨k₂, hx₂, hy₂⟩ := mem_iUnion.mp h2
      have hk : k₁ = k₂ := by
        by_contra hne
        exact disjoint_left.mp (hdisj hne) hx₁ hx₂
      have h1' : y₁ = e k₁ := mem_singleton_iff.mp hy₁
      have h2' : y₂ = e k₂ := mem_singleton_iff.mp hy₂
      rw [h1', h2', hk]

end TransfiniteSelivanov

/-! ### Finite boldface $\boldsymbol{\Sigma}^0_n$ reduction, separation, and uniformization -/

section FiniteBoldface

variable {X : Type*} [TopologicalSpace X]

private theorem isBoldfaceSigma0_biInter_finset {ι : Type*} (I : Finset ι) {n : ℕ}
    {f : ι → Set X} (hf : ∀ i ∈ I, IsBoldfaceSigma0 n (f i)) :
    IsBoldfaceSigma0 n (⋂ i ∈ I, f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Finite Boldface Generalized Reduction**: on any pseudometrizable (in particular, metrizable)
space `X` and any level `n ≥ 2`, every countable sequence of `IsBoldfaceSigma0 n` sets admits a
pairwise disjoint `IsBoldfaceSigma0 n` reduction with the same union. -/
theorem exists_isBoldfaceSigma0_reduction_nat [PseudoMetrizableSpace X] {n : ℕ} (hn : 2 ≤ n)
    {C : ℕ → Set X} (hC : ∀ k : ℕ, IsBoldfaceSigma0 n (C k)) :
    ∃ C_star : ℕ → Set X,
      (∀ k : ℕ, IsBoldfaceSigma0 n (C_star k)) ∧
      (∀ k : ℕ, C_star k ⊆ C k) ∧
      Pairwise (Disjoint on C_star) ∧
      (⋃ k : ℕ, C_star k) = ⋃ k : ℕ, C k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  choose F hF hC_eq using fun k ↦ isBoldfaceSigma0_add_two_iff.mp (hC k)
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let E : ℕ → Set X := fun p ↦ F (e p).1 (e p).2
  have hE : ∀ p : ℕ, IsBoldfaceSigma0 (m + 2) (E p) := fun p ↦
    IsBoldfacePi0.isBoldfaceSigma0_succ (hF (e p).1 (e p).2)
  have hE_compl : ∀ p : ℕ, IsBoldfaceSigma0 (m + 2) (E p)ᶜ := fun p ↦
    (hF (e p).1 (e p).2).succ
  let E_star : ℕ → Set X := fun p ↦ E p ∩ ⋂ q ∈ Finset.range p, (E q)ᶜ
  obtain ⟨hE_sub, hE_disj, hE_union⟩ := exists_pairwise_disjoint_reduction (E := E)
  have hE_star : ∀ p : ℕ, IsBoldfaceSigma0 (m + 2) (E_star p) := fun p ↦
    (hE p).inter (isBoldfaceSigma0_biInter_finset (Finset.range p) fun q _ ↦ hE_compl q)
  let C_star : ℕ → Set X := fun k ↦ ⋃ i : ℕ, E_star (e.symm (k, i))
  refine ⟨C_star, fun k ↦ IsBoldfaceSigma0.iUnion_nat fun i ↦
    hE_star (e.symm (k, i)), ?_, ?_, ?_⟩
  · intro k
    refine iUnion_subset fun i ↦ (hE_sub (e.symm (k, i))).trans ?_
    rw [hC_eq k]
    have heq : E (e.symm (k, i)) = F k i := by simp [E]
    rw [heq]
    exact subset_iUnion (F k) i
  · intro k₁ k₂ hk
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp hx₁
    obtain ⟨i₂, hi₂⟩ := mem_iUnion.mp hx₂
    have hne : e.symm (k₁, i₁) ≠ e.symm (k₂, i₂) := fun h ↦
      hk (congrArg Prod.fst (e.symm.injective h))
    exact disjoint_left.mp (hE_disj hne) hi₁ hi₂
  · ext x
    simp only [C_star, mem_iUnion]
    constructor
    · rintro ⟨k, i, hxi⟩
      have hxE : x ∈ E (e.symm (k, i)) := hE_sub _ hxi
      refine ⟨k, ?_⟩
      rw [hC_eq k]
      have heq : E (e.symm (k, i)) = F k i := by simp [E]
      exact mem_iUnion.mpr ⟨i, heq ▸ hxE⟩
    · rintro ⟨k, hxk⟩
      rw [hC_eq k] at hxk
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxk
      have hxE : x ∈ ⋃ p, E p := by
        refine mem_iUnion.mpr ⟨e.symm (k, i), ?_⟩
        simpa [E] using hxi
      rw [← hE_union] at hxE
      obtain ⟨p, hp⟩ := mem_iUnion.mp hxE
      refine ⟨(e p).1, (e p).2, ?_⟩
      simpa [E_star] using hp

/-- Binary reduction for `IsBoldfaceSigma0 n` (`2 ≤ n`) on pseudometrizable spaces. -/
theorem exists_isBoldfaceSigma0_reduction_pair [PseudoMetrizableSpace X] {n : ℕ} (hn : 2 ≤ n)
    {A B : Set X} (hA : IsBoldfaceSigma0 n A) (hB : IsBoldfaceSigma0 n B) :
    ∃ A' B' : Set X,
      IsBoldfaceSigma0 n A' ∧ IsBoldfaceSigma0 n B' ∧
      A' ⊆ A ∧ B' ⊆ B ∧ Disjoint A' B' ∧ A' ∪ B' = A ∪ B := by
  let C : ℕ → Set X
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hC : ∀ k : ℕ, IsBoldfaceSigma0 n (C k)
    | 0 => hA
    | 1 => hB
    | _ + 2 => IsBoldfaceSigma0.empty
  obtain ⟨C_star, hCs, hsub, hdisj, hunion⟩ := exists_isBoldfaceSigma0_reduction_nat hn hC
  refine ⟨C_star 0, C_star 1, hCs 0, hCs 1, hsub 0, hsub 1, hdisj (by decide : (0 : ℕ) ≠ 1), ?_⟩
  ext x
  constructor
  · rintro (hx | hx)
    · exact Or.inl (hsub 0 hx)
    · exact Or.inr (hsub 1 hx)
  · intro hx
    have hxU : x ∈ ⋃ k, C k := by
      rcases hx with hxA | hxB
      · exact mem_iUnion.mpr ⟨0, hxA⟩
      · exact mem_iUnion.mpr ⟨1, hxB⟩
    rw [← hunion] at hxU
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    match k with
    | 0 => exact Or.inl hxk
    | 1 => exact Or.inr hxk
    | m + 2 => exact (hsub (m + 2) hxk).elim

/-- **Finite Boldface Separation for `IsBoldfacePi0`**: on any pseudometrizable space `X` and any
level `n ≥ 2`, any two disjoint `IsBoldfacePi0 n` sets can be separated by an
`IsBoldfaceDelta0 n` set. -/
theorem exists_isBoldfaceDelta0_sep_of_isBoldfacePi0 [PseudoMetrizableSpace X] {n : ℕ}
    (hn : 2 ≤ n) {A B : Set X} (hA : IsBoldfacePi0 n A) (hB : IsBoldfacePi0 n B)
    (hdisj : Disjoint A B) :
    ∃ D : Set X, IsBoldfaceDelta0 n D ∧ A ⊆ D ∧ Disjoint D B := by
  obtain ⟨U, V, hU, hV, hUsub, hVsub, hUV_disj, hUV_union⟩ :=
    exists_isBoldfaceSigma0_reduction_pair hn hA hB
  have hcov : Aᶜ ∪ Bᶜ = univ := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hdisj, compl_empty]
  have hV_eq_Uc : V = Uᶜ := by
    ext x
    constructor
    · exact fun hxV hxU ↦ disjoint_left.mp hUV_disj hxU hxV
    · intro hxU
      have hx : x ∈ U ∪ V := by rw [hUV_union, hcov]; trivial
      exact hx.resolve_left hxU
  refine ⟨V, ⟨hV, ?_⟩, ?_, ?_⟩
  · rwa [isBoldfacePi0_iff, hV_eq_Uc, compl_compl]
  · intro x hxA
    rw [hV_eq_Uc]
    exact fun hxU ↦ hUsub hxU hxA
  · exact disjoint_left.mpr fun x hxV hxB ↦ hVsub hxV hxB

/-- **Moschovakis $\boldsymbol{\Sigma}^0_n$ Uniformization on $X \times \mathbb{N}$**: on any
pseudometrizable (in particular, metrizable) space `X` and any level `n ≥ 2`, every
`IsBoldfaceSigma0 n` relation `P ⊆ X × ℕ` admits an `IsBoldfaceSigma0 n` uniformization. -/
theorem exists_isBoldfaceSigma0_uniformization_nat [PseudoMetrizableSpace X] {n : ℕ} (hn : 2 ≤ n)
    {P : Set (X × ℕ)} (hP : IsBoldfaceSigma0 n P) :
    ∃ P_star : Set (X × ℕ), IsBoldfaceSigma0 n P_star ∧ IsUniformization P_star P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let C : ℕ → Set X := fun k ↦ (fun x : X ↦ (x, k)) ⁻¹' P
  have hC : ∀ k : ℕ, IsBoldfaceSigma0 (m + 2) (C k) := fun k ↦
    hP.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨C_star, hCs, hsub, hdisj, hunion⟩ :=
    exists_isBoldfaceSigma0_reduction_nat (Nat.le_add_left 2 m) hC
  let P_star : Set (X × ℕ) := ⋃ k : ℕ, (C_star k ×ˢ ({k} : Set ℕ))
  refine ⟨P_star, ?_, ?_, ?_, ?_⟩
  · refine IsBoldfaceSigma0.iUnion_nat fun k ↦ ?_
    rw [Set.prod_eq]
    exact ((hCs k).preimage continuous_fst).inter
      ((isBoldfaceSigma0_of_isClopen (isClopen_discrete ({k} : Set ℕ)) (m + 2)).preimage
        continuous_snd)
  · rintro ⟨x, k⟩ hmem
    obtain ⟨m, hxm, hkm⟩ := mem_iUnion.mp hmem
    have hmk : k = m := mem_singleton_iff.mp hkm
    subst hmk
    exact hsub k hxm
  · rintro x ⟨k, hxk⟩
    have hxU : x ∈ ⋃ m : ℕ, C m := mem_iUnion.mpr ⟨k, hxk⟩
    rw [← hunion] at hxU
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hxU
    exact ⟨m, mem_iUnion.mpr ⟨m, hxm, mem_singleton m⟩⟩
  · intro x k₁ k₂ h1 h2
    obtain ⟨m₁, hx₁, hk₁⟩ := mem_iUnion.mp h1
    obtain ⟨m₂, hx₂, hk₂⟩ := mem_iUnion.mp h2
    have hm₁ : k₁ = m₁ := mem_singleton_iff.mp hk₁
    have hm₂ : k₂ = m₂ := mem_singleton_iff.mp hk₂
    subst hm₁; subst hm₂
    by_contra hne
    exact disjoint_left.mp (hdisj hne) hx₁ hx₂

/-- **Moschovakis $\boldsymbol{\Sigma}^0_n$ Uniformization on $X \times Y$ for Countable Discrete
$Y$**: on any pseudometrizable space `X`, any countable discrete space `Y`, and any level `n ≥ 2`,
every `IsBoldfaceSigma0 n` relation `P ⊆ X × Y` admits an `IsBoldfaceSigma0 n` uniformization. -/
theorem exists_isBoldfaceSigma0_uniformization_countable [PseudoMetrizableSpace X]
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] [Countable Y]
    {n : ℕ} (hn : 2 ≤ n) {P : Set (X × Y)} (hP : IsBoldfaceSigma0 n P) :
    ∃ P_star : Set (X × Y), IsBoldfaceSigma0 n P_star ∧ IsUniformization P_star P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨∅, IsBoldfaceSigma0.empty, empty_subset P, ?_, fun _ _ _ h _ ↦ h.elim⟩
    rintro _ ⟨y, _⟩
    exact (IsEmpty.false y).elim
  · obtain ⟨e, he⟩ := exists_surjective_nat Y
    let C : ℕ → Set X := fun k ↦ (fun x : X ↦ (x, e k)) ⁻¹' P
    have hC : ∀ k : ℕ, IsBoldfaceSigma0 (m + 2) (C k) := fun k ↦
      hP.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨C_star, hCs, hsub, hdisj, hunion⟩ :=
      exists_isBoldfaceSigma0_reduction_nat (Nat.le_add_left 2 m) hC
    let P_star : Set (X × Y) := ⋃ k : ℕ, (C_star k ×ˢ ({e k} : Set Y))
    refine ⟨P_star, ?_, ?_, ?_, ?_⟩
    · refine IsBoldfaceSigma0.iUnion_nat fun k ↦ ?_
      rw [Set.prod_eq]
      exact ((hCs k).preimage continuous_fst).inter
        ((isBoldfaceSigma0_of_isClopen
          (isClopen_discrete ({e k} : Set Y)) (m + 2)).preimage continuous_snd)
    · rintro ⟨x, y⟩ hmem
      obtain ⟨k, hxk, hyk⟩ := mem_iUnion.mp hmem
      have hy : y = e k := mem_singleton_iff.mp hyk
      subst hy
      exact hsub k hxk
    · rintro x ⟨y, hxy⟩
      obtain ⟨k, rfl⟩ := he y
      have hxU : x ∈ ⋃ j : ℕ, C j := mem_iUnion.mpr ⟨k, hxy⟩
      rw [← hunion] at hxU
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
      exact ⟨e j, mem_iUnion.mpr ⟨j, hxj, mem_singleton (e j)⟩⟩
    · intro x y₁ y₂ h1 h2
      obtain ⟨k₁, hx₁, hy₁⟩ := mem_iUnion.mp h1
      obtain ⟨k₂, hx₂, hy₂⟩ := mem_iUnion.mp h2
      have hk : k₁ = k₂ := by
        by_contra hne
        exact disjoint_left.mp (hdisj hne) hx₁ hx₂
      have h1' : y₁ = e k₁ := mem_singleton_iff.mp hy₁
      have h2' : y₂ = e k₂ := mem_singleton_iff.mp hy₂
      rw [h1', h2', hk]

end FiniteBoldface

/-! ### Sharpness at level $1$ on $\mathbb{R}$ -/

section SharpnessWitnesses

/-- Failure of open ($\boldsymbol{\Sigma}^0_1$) reduction on $\mathbb{R}$: the open intervals
$(-\infty, 1)$ and $(0, \infty)$ cover $\mathbb{R}$ but admit no disjoint open reduction covering
$\mathbb{R}$. -/
theorem not_isOpen_reduction_Iio_Ioi_real :
    ¬ ∃ A' B' : Set ℝ,
      IsOpen A' ∧ IsOpen B' ∧
      A' ⊆ Iio (1 : ℝ) ∧ B' ⊆ Ioi (0 : ℝ) ∧
      Disjoint A' B' ∧ A' ∪ B' = Iio (1 : ℝ) ∪ Ioi (0 : ℝ) := by
  rintro ⟨A', B', hA', hB', hAsub, hBsub, hdisj, hunion⟩
  have hcov : (univ : Set ℝ) ⊆ A' ∪ B' := by
    intro x _
    rw [hunion]
    rcases lt_or_ge x 1 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (lt_of_lt_of_le zero_lt_one hx)
  have h0A : (0 : ℝ) ∈ A' := by
    rcases hcov (mem_univ (0 : ℝ)) with h0 | h0
    · exact h0
    · exact ((lt_irrefl (0 : ℝ)) (hBsub h0)).elim
  have h1B : (1 : ℝ) ∈ B' := by
    rcases hcov (mem_univ (1 : ℝ)) with h1 | h1
    · exact ((lt_irrefl (1 : ℝ)) (hAsub h1)).elim
    · exact h1
  obtain ⟨x, -, hxA, hxB⟩ :=
    isPreconnected_univ A' B' hA' hB' hcov ⟨0, mem_univ 0, h0A⟩ ⟨1, mem_univ 1, h1B⟩
  exact disjoint_left.mp hdisj hxA hxB

/-- Sharpness of $\xi \ge 2$ for Borel uniformization on $\mathbb{R} \times \mathbb{N}$: the open
($\boldsymbol{\Sigma}^0_1$) relation $((-\infty, 1) \times \{0\}) \cup ((0, \infty) \times \{1\})$
admits no open ($\boldsymbol{\Sigma}^0_1$) uniformization. -/
theorem exists_isOpen_not_isOpen_uniformization_real_nat :
    ∃ P : Set (ℝ × ℕ),
      IsOpen P ∧ ¬ ∃ P_star : Set (ℝ × ℕ), IsOpen P_star ∧ IsUniformization P_star P := by
  let P : Set (ℝ × ℕ) := (Iio (1 : ℝ) ×ˢ ({0} : Set ℕ)) ∪ (Ioi (0 : ℝ) ×ˢ ({1} : Set ℕ))
  refine ⟨P, (isOpen_Iio.prod (isOpen_discrete _)).union (isOpen_Ioi.prod (isOpen_discrete _)), ?_⟩
  rintro ⟨P_star, hP_open, hU⟩
  let A' : Set ℝ := (fun x : ℝ ↦ (x, (0 : ℕ))) ⁻¹' P_star
  let B' : Set ℝ := (fun x : ℝ ↦ (x, (1 : ℕ))) ⁻¹' P_star
  apply not_isOpen_reduction_Iio_Ioi_real
  refine ⟨A', B', hP_open.preimage (continuous_id.prodMk continuous_const),
    hP_open.preimage (continuous_id.prodMk continuous_const), ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hU.subset hx with ⟨hx1, _⟩ | ⟨_, h01⟩
    · exact hx1
    · exact (Nat.zero_ne_one (mem_singleton_iff.mp h01)).elim
  · intro x hx
    rcases hU.subset hx with ⟨_, h10⟩ | ⟨hx0, _⟩
    · exact (Nat.one_ne_zero (mem_singleton_iff.mp h10)).elim
    · exact hx0
  · rw [disjoint_left]
    intro x hxA hxB
    exact Nat.zero_ne_one (hU.eq_of_mem hxA hxB)
  · ext x
    constructor
    · rintro (hxA | hxB)
      · rcases hU.subset hxA with ⟨hx1, _⟩ | ⟨_, h01⟩
        · exact Or.inl hx1
        · exact (Nat.zero_ne_one (mem_singleton_iff.mp h01)).elim
      · rcases hU.subset hxB with ⟨_, h10⟩ | ⟨hx0, _⟩
        · exact (Nat.one_ne_zero (mem_singleton_iff.mp h10)).elim
        · exact Or.inr hx0
    · intro hx
      have hdom : ∃ n : ℕ, (x, n) ∈ P := by
        rcases hx with hx1 | hx0
        · exact ⟨0, Or.inl ⟨hx1, mem_singleton 0⟩⟩
        · exact ⟨1, Or.inr ⟨hx0, mem_singleton 1⟩⟩
      obtain ⟨n, hn⟩ := hU.exists_mem hdom
      rcases hU.subset hn with ⟨_, h0⟩ | ⟨_, h1⟩
      · have hn0 : n = 0 := mem_singleton_iff.mp h0
        subst hn0
        exact Or.inl hn
      · have hn1 : n = 1 := mem_singleton_iff.mp h1
        subst hn1
        exact Or.inr hn

/-- Positive companion witness at level $2$: the open relation
$P = ((-\infty, 1) \times \{0\}) \cup ((0, \infty) \times \{1\}) \subseteq \mathbb{R} \times
\mathbb{N}$ does admit an `IsBoldfaceSigma0 2` (and `IsSelivanovSigma0 2`) uniformization. -/
theorem exists_isBoldfaceSigma0_two_uniformization_open_real_nat :
    let P : Set (ℝ × ℕ) := (Iio (1 : ℝ) ×ˢ ({0} : Set ℕ)) ∪ (Ioi (0 : ℝ) ×ˢ ({1} : Set ℕ))
    ∃ P_star : Set (ℝ × ℕ), IsBoldfaceSigma0 2 P_star ∧ IsUniformization P_star P := by
  intro P
  have hopen : IsOpen P :=
    (isOpen_Iio.prod (isOpen_discrete _)).union (isOpen_Ioi.prod (isOpen_discrete _))
  have hP2 : IsBoldfaceSigma0 2 P := (isBoldfaceSigma0_one_iff.mpr hopen).succ
  exact exists_isBoldfaceSigma0_uniformization_nat le_rfl hP2

end SharpnessWitnesses

end Descriptive
