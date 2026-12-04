module

public import PaperLib.Combinatorics.Ramsey.VIP.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Infinite `VIP`-Systems, McCutcheon's Level Decomposition, and Shift-to-Set-Polynomial

This module develops infinite $\mathrm{VIP}$-systems on $\mathcal F(\mathbb{N})$ (Bergelson--
Furstenberg--McCutcheon 1996), McCutcheon's level-decomposition characterization (McCutcheon
1999, Proposition 2.5), Bergelson--Leibman's shift-to-set-polynomial representation
(Bergelson--Leibman 1999, p. 66), and multivariate polynomial $\mathrm{VIP}$-systems:

1. **Infinite `VIP`-systems (`PaperLib.Combinatorics.IsVIPSystem`)**:
   - Defined via `g ∅ = 0` and vanishing of the alternating inclusion-exclusion sum over all
     nonempty subsets of any `(D + 1)`-tuple of pairwise disjoint nonempty finite subsets of `ℕ`.
   - Equivalence `PaperLib.Combinatorics.isVIPSystem_iff_isVIPPolynomial` linking
     `PaperLib.Combinatorics.IsVIPSystem` to `PaperLib.Combinatorics.IsVIPPolynomial`, degree
     monotonicity `PaperLib.Combinatorics.IsVIPSystem.mono`, degree-`0` vanishing
     `PaperLib.Combinatorics.IsVIPSystem.eq_zero_of_zero`, and additive/module/map closure.
2. **McCutcheon's Level Decomposition**
   (`PaperLib.Combinatorics.isVIPSystem_iff_exists_levelDecomposition`):
   - Boolean-lattice Möbius coefficients `PaperLib.Combinatorics.vipMobius`, inversion identity
     `PaperLib.Combinatorics.sum_vipMobius`, and vanishing above degree `D`
     (`PaperLib.Combinatorics.IsVIPSystem.vipMobius_eq_zero_of_lt`) proved by strong induction on
     `γ.card`.
   - Reverse direction `PaperLib.Combinatorics.isVIPSystem_of_levelDecomposition` via Fubini
     exchange and superset alternating-sum cancellation.
3. **Shift-to-Set-Polynomial**
   (`PaperLib.Combinatorics.IsVIPSystem.exists_disjoint_additive_setMap`):
   - Construction of a finitely additive set map `η : Finset (Fin D → ℕ) → G` on disjoint subsets
     satisfying `η (Fintype.piFinset fun _ : Fin D ↦ α) = g α` for every nonempty `α : Finset ℕ`.
4. **Polynomial `VIP`-systems and strict separation witnesses**:
   - `PaperLib.Combinatorics.IsVIPSystem.of_mvPolynomial` and
     `PaperLib.Combinatorics.IsVIPSystem.of_mvPolynomial_pi` for zero-constant multivariate
     polynomials over any commutative ring.
   - Strict degree separation between degree `1` and degree `2` (`g α = (∑ k ∈ α, (k : ℤ)) ^ 2`),
     counterexample showing the constant-`1` indicator on nonempty sets is not a `VIP`-system of
     any degree, and an explicit binomial level decomposition for `(α.card : ℤ) ^ 2`.

## Main declarations

- `PaperLib.Combinatorics.IsVIPSystem`, `PaperLib.Combinatorics.isVIPSystem_iff_isVIPPolynomial`,
  `PaperLib.Combinatorics.IsVIPSystem.mono`, `PaperLib.Combinatorics.IsVIPSystem.eq_zero_of_zero`.
- `PaperLib.Combinatorics.vipMobius`, `PaperLib.Combinatorics.sum_vipMobius`,
  `PaperLib.Combinatorics.IsVIPSystem.vipMobius_eq_zero_of_lt`,
  `PaperLib.Combinatorics.isVIPSystem_of_levelDecomposition`,
  `PaperLib.Combinatorics.isVIPSystem_iff_exists_levelDecomposition`.
- `PaperLib.Combinatorics.IsVIPSystem.exists_disjoint_additive_setMap`.
- `PaperLib.Combinatorics.IsVIPSystem.of_mvPolynomial`,
  `PaperLib.Combinatorics.IsVIPSystem.of_mvPolynomial_pi`.
- `PaperLib.Combinatorics.isVIPSystem_sq_sum`, `PaperLib.Combinatorics.not_isVIPSystem_one_sq_sum`,
  `PaperLib.Combinatorics.not_isVIPSystem_indicator_nonempty`,
  `PaperLib.Combinatorics.exists_levelDecomposition_card_sq`.
-/

public section

open scoped Finset

namespace PaperLib.Combinatorics

private lemma finset_univ_fin_eq_insert_empty (D : ℕ) :
    (Finset.univ : Finset (Finset (Fin (D + 1)))) =
      insert ∅ ((Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty) := by
  ext I; by_cases hI : I = ∅ <;> simp [hI, Finset.nonempty_iff_ne_empty]

/-! ### 1. Infinite `VIP`-Systems and Basic Properties -/

section VIPSystem

variable {G : Type*} [AddCommGroup G]

/-- An infinite `VIP`-system of degree at most `D` in an additive abelian group `G` is a map
`g : Finset ℕ → G` satisfying `g ∅ = 0` and vanishing of the alternating inclusion-exclusion sum
`∑_{∅ ≠ I ⊆ Fin (D + 1)} (-1)^|I| • g(⋃_{i ∈ I} α_i) = 0` for all `(D + 1)`-tuples of pairwise
disjoint nonempty finite subsets of `ℕ`. -/
@[expose] def IsVIPSystem (D : ℕ) (g : Finset ℕ → G) : Prop :=
  g ∅ = 0 ∧
    ∀ α : Fin (D + 1) → Finset ℕ,
      (∀ i : Fin (D + 1), (α i).Nonempty) →
      Pairwise (fun i j ↦ Disjoint (α i) (α j)) →
      ∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ I.card • g (I.biUnion α) = 0

/-- Definitional equality for `PaperLib.Combinatorics.IsVIPSystem`. -/
theorem isVIPSystem_def (D : ℕ) (g : Finset ℕ → G) :
    IsVIPSystem D g =
      (g ∅ = 0 ∧
        ∀ α : Fin (D + 1) → Finset ℕ,
          (∀ i : Fin (D + 1), (α i).Nonempty) →
          Pairwise (fun i j ↦ Disjoint (α i) (α j)) →
          ∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
            (-1 : ℤ) ^ I.card • g (I.biUnion α) = 0) := rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsVIPSystem`. -/
@[grind =] theorem isVIPSystem_iff {D : ℕ} {g : Finset ℕ → G} :
    IsVIPSystem D g ↔
      g ∅ = 0 ∧
        ∀ α : Fin (D + 1) → Finset ℕ,
          (∀ i : Fin (D + 1), (α i).Nonempty) →
          Pairwise (fun i j ↦ Disjoint (α i) (α j)) →
          ∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
            (-1 : ℤ) ^ I.card • g (I.biUnion α) = 0 := Iff.rfl

/-- `PaperLib.Combinatorics.IsVIPSystem D g` holds if and only if `g ∅ = 0` and
`PaperLib.Combinatorics.IsVIPPolynomial D g`. -/
theorem isVIPSystem_iff_isVIPPolynomial {D : ℕ} {g : Finset ℕ → G} :
    IsVIPSystem D g ↔ g ∅ = 0 ∧ IsVIPPolynomial D g := by
  rw [isVIPSystem_iff, isVIPPolynomial_iff_sum_empty]
  refine and_congr_right fun hg0 ↦ forall₃_congr fun α _ _ ↦ ?_
  have hnot : (∅ : Finset (Fin (D + 1))) ∉
      ((Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty) := by simp
  have hsum :
      ∑ I : Finset (Fin (D + 1)), (-1 : ℤ) ^ (D + 1 + I.card) • g (I.biUnion α) =
        (-1 : ℤ) ^ (D + 1) •
          ∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
            (-1 : ℤ) ^ I.card • g (I.biUnion α) := by
    conv_lhs => rw [finset_univ_fin_eq_insert_empty D]
    rw [Finset.sum_insert hnot, Finset.biUnion_empty, hg0, smul_zero, zero_add,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← mul_zsmul, ← pow_add]
  rw [hsum]
  constructor
  · intro h
    rw [h, smul_zero]
  · intro h
    have hsq : ((-1 : ℤ) ^ (D + 1)) * ((-1 : ℤ) ^ (D + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      ∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
          (-1 : ℤ) ^ I.card • g (I.biUnion α)
        = (1 : ℤ) • _ := (one_zsmul _).symm
      _ = (((-1 : ℤ) ^ (D + 1)) * ((-1 : ℤ) ^ (D + 1))) • _ := by rw [hsq]
      _ = (-1 : ℤ) ^ (D + 1) • ((-1 : ℤ) ^ (D + 1) • _) := mul_zsmul _ _ _
      _ = 0 := by rw [h, smul_zero]

/-- Value at `∅` of any `VIP`-system vanishes. -/
theorem IsVIPSystem.zero_apply {D : ℕ} {g : Finset ℕ → G} (hg : IsVIPSystem D g) : g ∅ = 0 :=
  hg.1

/-- Degree monotonicity for `PaperLib.Combinatorics.IsVIPSystem`: if `D₁ ≤ D₂`, every `VIP`-system
of degree at most `D₁` has degree at most `D₂`. -/
theorem IsVIPSystem.mono {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {g : Finset ℕ → G} (hg : IsVIPSystem D₁ g) :
    IsVIPSystem D₂ g := by
  rw [isVIPSystem_iff_isVIPPolynomial] at hg ⊢
  exact ⟨hg.1, hg.2.mono hD⟩

/-- A `VIP`-system of degree at most `0` is identically zero. -/
theorem IsVIPSystem.eq_zero_of_zero {g : Finset ℕ → G} (hg : IsVIPSystem 0 g) (α : Finset ℕ) :
    g α = 0 := by
  rw [isVIPSystem_iff_isVIPPolynomial, isVIPPolynomial_zero_iff] at hg
  exact (hg.2 α).trans hg.1

/-- The zero map is a `VIP`-system of every degree `D`. -/
theorem isVIPSystem_zero (D : ℕ) : IsVIPSystem D (0 : Finset ℕ → G) :=
  isVIPSystem_iff_isVIPPolynomial.mpr ⟨rfl, isVIPPolynomial_zero D⟩

/-- Sum of `VIP`-systems of degree at most `D`. -/
theorem IsVIPSystem.add {D : ℕ} {g₁ g₂ : Finset ℕ → G} (hg₁ : IsVIPSystem D g₁)
    (hg₂ : IsVIPSystem D g₂) : IsVIPSystem D (g₁ + g₂) := by
  rw [isVIPSystem_iff_isVIPPolynomial] at hg₁ hg₂ ⊢
  exact ⟨by simp [hg₁.1, hg₂.1], hg₁.2.add hg₂.2⟩

/-- Negation of a `VIP`-system of degree at most `D`. -/
theorem IsVIPSystem.neg {D : ℕ} {g : Finset ℕ → G} (hg : IsVIPSystem D g) : IsVIPSystem D (-g) := by
  rw [isVIPSystem_iff_isVIPPolynomial] at hg ⊢
  exact ⟨by simp [hg.1], hg.2.neg⟩

/-- Difference of `VIP`-systems of degree at most `D`. -/
theorem IsVIPSystem.sub {D : ℕ} {g₁ g₂ : Finset ℕ → G} (hg₁ : IsVIPSystem D g₁)
    (hg₂ : IsVIPSystem D g₂) : IsVIPSystem D (g₁ - g₂) := by
  rw [isVIPSystem_iff_isVIPPolynomial] at hg₁ hg₂ ⊢
  exact ⟨by simp [hg₁.1, hg₂.1], hg₁.2.sub hg₂.2⟩

/-- Scalar multiple of a `VIP`-system of degree at most `D`. -/
theorem IsVIPSystem.smul {R : Type*} [DistribSMul R G]
    {D : ℕ} (c : R) {g : Finset ℕ → G} (hg : IsVIPSystem D g) : IsVIPSystem D (c • g) := by
  rw [isVIPSystem_iff_isVIPPolynomial] at hg ⊢
  exact ⟨by simp [hg.1], hg.2.smul c⟩

/-- Additive group homomorphisms preserve `PaperLib.Combinatorics.IsVIPSystem`. -/
theorem IsVIPSystem.map {G' : Type*} [AddCommGroup G'] (f : G →+ G') {D : ℕ}
    {g : Finset ℕ → G} (hg : IsVIPSystem D g) : IsVIPSystem D (f ∘ g) := by
  rw [isVIPSystem_iff_isVIPPolynomial] at hg ⊢
  exact ⟨by simp [hg.1], hg.2.map f⟩

end VIPSystem

/-! ### 2. McCutcheon's Level Decomposition -/

section LevelDecomposition

variable {G : Type*} [AddCommGroup G]

/-- The Boolean-lattice Möbius transform `μ_g(γ) = ∑_{∅ ≠ δ ⊆ γ} (-1)^{|γ| + |δ|} • g(δ)`. -/
@[expose] def vipMobius (g : Finset ℕ → G) (γ : Finset ℕ) : G :=
  ∑ δ ∈ γ.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (γ.card + δ.card) • g δ

/-- Definitional equality for `PaperLib.Combinatorics.vipMobius`. -/
theorem vipMobius_def (g : Finset ℕ → G) (γ : Finset ℕ) :
    vipMobius g γ =
      ∑ δ ∈ γ.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (γ.card + δ.card) • g δ := rfl

/-- At `γ = ∅`, `PaperLib.Combinatorics.vipMobius g ∅` vanishes. -/
@[simp] theorem vipMobius_empty (g : Finset ℕ → G) : vipMobius g ∅ = 0 := by
  have hemp : ((∅ : Finset ℕ).powerset.filter Finset.Nonempty) = ∅ := by decide
  rw [vipMobius_def, hemp, Finset.sum_empty]

/-- Boolean-lattice Möbius inversion: for any `g : Finset ℕ → G` with `g ∅ = 0` and any
`α : Finset ℕ`, `∑_{∅ ≠ γ ⊆ α} vipMobius g γ = g α`. -/
theorem sum_vipMobius {g : Finset ℕ → G} (hg0 : g ∅ = 0) (α : Finset ℕ) :
    ∑ γ ∈ α.powerset.filter Finset.Nonempty, vipMobius g γ = g α := by
  have hrewrite :
      ∑ γ ∈ α.powerset.filter Finset.Nonempty, vipMobius g γ =
        ∑ γ ∈ α.powerset, ∑ δ ∈ γ.powerset, (-1 : ℤ) ^ (γ.card + δ.card) • g δ := by
    have hpow : α.powerset = insert ∅ (α.powerset.filter Finset.Nonempty) := by
      ext γ; by_cases hγ : γ = ∅ <;> simp [hγ, Finset.nonempty_iff_ne_empty]
    have hnot_α : (∅ : Finset ℕ) ∉ α.powerset.filter Finset.Nonempty := by simp
    conv_rhs => rw [hpow, Finset.sum_insert hnot_α]
    have hemp_sum : (∑ δ ∈ (∅ : Finset ℕ).powerset,
        (-1 : ℤ) ^ ((∅ : Finset ℕ).card + δ.card) • g δ) = 0 := by
      simp [hg0]
    rw [hemp_sum, zero_add]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hgpow : γ.powerset = insert ∅ (γ.powerset.filter Finset.Nonempty) := by
      ext δ; by_cases hδ : δ = ∅ <;> simp [hδ, Finset.nonempty_iff_ne_empty]
    have hnot_γ : (∅ : Finset ℕ) ∉ γ.powerset.filter Finset.Nonempty := by simp
    rw [vipMobius_def]
    conv_rhs => rw [hgpow, Finset.sum_insert hnot_γ]
    simp [hg0]
  rw [hrewrite]
  have hswap :
      ∑ γ ∈ α.powerset, ∑ δ ∈ γ.powerset, (-1 : ℤ) ^ (γ.card + δ.card) • g δ =
        ∑ δ ∈ α.powerset,
          (∑ γ ∈ α.powerset.filter (fun γ ↦ δ ⊆ γ), (-1 : ℤ) ^ (γ.card + δ.card)) • g δ := by
    have hite : ∀ γ ∈ α.powerset,
        (∑ δ ∈ γ.powerset, (-1 : ℤ) ^ (γ.card + δ.card) • g δ) =
          ∑ δ ∈ α.powerset,
            if δ ⊆ γ then (-1 : ℤ) ^ (γ.card + δ.card) • g δ else 0 := by
      intro γ hγ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext δ
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hδ ↦ ⟨hδ.trans (Finset.mem_powerset.mp hγ), hδ⟩, fun h ↦ h.2⟩
    calc
      ∑ γ ∈ α.powerset, ∑ δ ∈ γ.powerset, (-1 : ℤ) ^ (γ.card + δ.card) • g δ
        = ∑ γ ∈ α.powerset, ∑ δ ∈ α.powerset,
            if δ ⊆ γ then (-1 : ℤ) ^ (γ.card + δ.card) • g δ else 0 :=
          Finset.sum_congr rfl hite
      _ = ∑ δ ∈ α.powerset, ∑ γ ∈ α.powerset,
            if δ ⊆ γ then (-1 : ℤ) ^ (γ.card + δ.card) • g δ else 0 := Finset.sum_comm
      _ = ∑ δ ∈ α.powerset,
            (∑ γ ∈ α.powerset.filter (fun γ ↦ δ ⊆ γ), (-1 : ℤ) ^ (γ.card + δ.card)) • g δ := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_smul]
  rw [hswap]
  have hcoeff : ∀ δ ∈ α.powerset,
      (∑ γ ∈ α.powerset.filter (fun γ ↦ δ ⊆ γ), (-1 : ℤ) ^ (γ.card + δ.card)) • g δ =
        if δ = α then g α else 0 := by
    intro δ hδα
    have hsub : δ ⊆ α := Finset.mem_powerset.mp hδα
    by_cases heq : δ = α
    · subst heq
      have hfilt : δ.powerset.filter (fun γ ↦ δ ⊆ γ) = {δ} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
          fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
      simp only [↓reduceIte, ← two_mul, pow_mul]
      norm_num
    · split_ifs
      have hne : (α \ δ).Nonempty :=
        Finset.sdiff_nonempty.mpr fun h ↦ heq (Finset.Subset.antisymm hsub h)
      have hbij :
          ∑ γ ∈ α.powerset.filter (fun γ ↦ δ ⊆ γ), (-1 : ℤ) ^ (γ.card + δ.card) =
            ∑ J ∈ (α \ δ).powerset, (-1 : ℤ) ^ J.card := by
        refine Finset.sum_bij' (fun γ _ ↦ γ \ δ) (fun J _ ↦ δ ∪ J) ?_ ?_ ?_ ?_ ?_
        · intro γ hγ
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hγ).1)
            Finset.Subset.rfl
        · intro J hJ
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset hsub ((Finset.mem_powerset.mp hJ).trans Finset.sdiff_subset)),
            Finset.subset_union_left⟩
        · intro γ hγ
          exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hγ).2
        · intro J hJ
          have hdisj : Disjoint δ J := Finset.disjoint_left.mpr fun x hxδ hxJ ↦
            (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hJ hxJ)).2 hxδ
          exact Finset.union_sdiff_cancel_left hdisj
        · intro γ hγ
          have hδγ : δ ⊆ γ := (Finset.mem_filter.mp hγ).2
          have hcard : γ.card = δ.card + (γ \ δ).card := by
            rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset hδγ]
          rw [hcard, show δ.card + (γ \ δ).card + δ.card = 2 * δ.card + (γ \ δ).card by omega,
            pow_add, pow_mul]
          norm_num
      rw [hbij, sum_powerset_neg_one_pow hne, zero_zsmul]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq']
  simp only [Finset.mem_powerset_self, ↓reduceIte]

/-- For any `VIP`-system `g` of degree at most `D`, the Möbius coefficient
`PaperLib.Combinatorics.vipMobius g γ` vanishes whenever `D < γ.card`. -/
theorem IsVIPSystem.vipMobius_eq_zero_of_lt {D : ℕ} {g : Finset ℕ → G} (hg : IsVIPSystem D g) :
    ∀ γ : Finset ℕ, D < γ.card → vipMobius g γ = 0 := by
  intro γ hD
  have hstrong : ∀ n : ℕ, D < n → ∀ γ : Finset ℕ, γ.card = n → vipMobius g γ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn γ hγ_card
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (by omega : D ≤ γ.card)
      let e : Fin D ↪o ℕ := S.orderEmbOfFin hS_card
      let B : Finset ℕ := γ \ S
      have hB_ne : B.Nonempty := Finset.sdiff_nonempty.mpr fun h ↦ by
        have hle := Finset.card_le_card h
        omega
      let α : Fin (D + 1) → Finset ℕ := Fin.cons B fun j : Fin D ↦ {e j}
      have hα_ne : ∀ i : Fin (D + 1), (α i).Nonempty := fun i ↦
        Fin.cases hB_ne (fun j ↦ Finset.singleton_nonempty (e j)) i
      have hα_disj : Pairwise (fun i j ↦ Disjoint (α i) (α j)) := by
        intro i₁ i₂ hne
        refine Fin.cases (fun i₂ ↦ Fin.cases (fun h ↦ absurd rfl h) (fun j₂ _ ↦ ?_) i₂)
          (fun j₁ i₂ ↦ Fin.cases (fun _ ↦ ?_) (fun j₂ h ↦ ?_) i₂) i₁ i₂ hne
        · exact Finset.disjoint_singleton_right.mpr
            fun heB ↦ (Finset.mem_sdiff.mp heB).2 (Finset.orderEmbOfFin_mem S hS_card j₂)
        · exact Finset.disjoint_singleton_left.mpr
            fun heB ↦ (Finset.mem_sdiff.mp heB).2 (Finset.orderEmbOfFin_mem S hS_card j₁)
        · exact Finset.disjoint_singleton.mpr
            fun heq ↦ h (congrArg Fin.succ (e.injective heq))
      have hunion : (Finset.univ : Finset (Fin (D + 1))).biUnion α = γ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.cases (fun hiB ↦ Finset.sdiff_subset hiB) (fun j hij ↦ ?_) i hi
          have hmem : x = e j := Finset.mem_singleton.mp hij
          exact hmem ▸ hS_sub (Finset.orderEmbOfFin_mem S hS_card j)
        · intro hxγ
          by_cases hxS : x ∈ S
          · rw [← Finset.image_orderEmbOfFin_univ S hS_card] at hxS
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
            exact ⟨j.succ, Finset.mem_singleton_self _⟩
          · exact ⟨0, Finset.mem_sdiff.mpr ⟨hxγ, hxS⟩⟩
      have hvip := hg.2 α hα_ne hα_disj
      have hexp :
          ∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
              (-1 : ℤ) ^ I.card • g (I.biUnion α) =
            ∑ θ ∈ γ.powerset.filter Finset.Nonempty,
              (∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
                if θ ⊆ I.biUnion α then (-1 : ℤ) ^ I.card else 0) • vipMobius g θ := by
        have hstep1 : ∀ I : Finset (Fin (D + 1)),
            g (I.biUnion α) =
              ∑ θ ∈ γ.powerset.filter Finset.Nonempty,
                if θ ⊆ I.biUnion α then vipMobius g θ else 0 := by
          intro I
          rw [← sum_vipMobius hg.1 (I.biUnion α), ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext θ
          simp only [Finset.mem_filter, Finset.mem_powerset]
          have hsub_γ : I.biUnion α ⊆ γ := hunion ▸ Finset.biUnion_subset_biUnion_of_subset_left
            α (Finset.subset_univ I)
          exact ⟨fun ⟨hθI, hθne⟩ ↦ ⟨⟨hθI.trans hsub_γ, hθne⟩, hθI⟩,
            fun ⟨⟨_, hθne⟩, hθI⟩ ↦ ⟨hθI, hθne⟩⟩
        simp_rw [hstep1, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        split_ifs <;> simp
      rw [hexp] at hvip
      have hterm : ∀ θ ∈ γ.powerset.filter Finset.Nonempty,
          (∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
            if θ ⊆ I.biUnion α then (-1 : ℤ) ^ I.card else 0) • vipMobius g θ =
            if θ = γ then (-1 : ℤ) ^ (D + 1) • vipMobius g γ else 0 := by
        intro θ hθ
        obtain ⟨hθγ_pow, hθ_ne⟩ := Finset.mem_filter.mp hθ
        have hθγ : θ ⊆ γ := Finset.mem_powerset.mp hθγ_pow
        let supp : Finset (Fin (D + 1)) :=
          Finset.univ.filter fun i : Fin (D + 1) ↦ (θ ∩ α i).Nonempty
        have hsupp_ne : supp.Nonempty := by
          obtain ⟨x, hxθ⟩ := hθ_ne
          have hx_bi : x ∈ (Finset.univ : Finset (Fin (D + 1))).biUnion α := hunion ▸ hθγ hxθ
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx_bi
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, Finset.mem_inter.mpr ⟨hxθ, hxi⟩⟩⟩⟩
        have hiff : ∀ I : Finset (Fin (D + 1)),
            (I.Nonempty ∧ θ ⊆ I.biUnion α) ↔ supp ⊆ I := by
          intro I
          constructor
          · rintro ⟨_, hθI⟩ i hi
            obtain ⟨x, hx_inter⟩ := (Finset.mem_filter.mp hi).2
            obtain ⟨hxθ, hxi⟩ := Finset.mem_inter.mp hx_inter
            obtain ⟨j, hjI, hxj⟩ := Finset.mem_biUnion.mp (hθI hxθ)
            have hij : i = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hα_disj hne) hxi hxj
            exact hij ▸ hjI
          · intro hsuppI
            refine ⟨hsupp_ne.mono hsuppI, fun x hxθ ↦ ?_⟩
            have hx_bi : x ∈ (Finset.univ : Finset (Fin (D + 1))).biUnion α := hunion ▸ hθγ hxθ
            obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx_bi
            have hi_supp : i ∈ supp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, ⟨x, Finset.mem_inter.mpr ⟨hxθ, hxi⟩⟩⟩
            exact Finset.mem_biUnion.mpr ⟨i, hsuppI hi_supp, hxi⟩
        have hcoeff_eq :
            (∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
              if θ ⊆ I.biUnion α then (-1 : ℤ) ^ I.card else 0) =
              ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (D + 1)) ↦ supp ⊆ I),
                (-1 : ℤ) ^ I.card := by
          conv_lhs => rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext I
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_univ]
          exact hiff I
        rw [hcoeff_eq]
        by_cases hsupp_univ : supp = Finset.univ
        · have hfilt_univ :
              Finset.univ.filter (fun I : Finset (Fin (D + 1)) ↦ supp ⊆ I) = {Finset.univ} := by
            ext I
            simp [hsupp_univ, Finset.eq_univ_iff_forall, Finset.subset_iff]
          rw [hfilt_univ, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]
          by_cases hθ_eq : θ = γ
          · subst hθ_eq; simp only [↓reduceIte]
          · split_ifs
            have h0_mem : (0 : Fin (D + 1)) ∈ supp := hsupp_univ ▸ Finset.mem_univ 0
            have hBθ : (θ ∩ B).Nonempty := (Finset.mem_filter.mp h0_mem).2
            have hSθ : S ⊆ θ := by
              intro x hxS
              rw [← Finset.image_orderEmbOfFin_univ S hS_card] at hxS
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
              have hj_mem : j.succ ∈ supp := hsupp_univ ▸ Finset.mem_univ j.succ
              obtain ⟨y, hy_inter⟩ := (Finset.mem_filter.mp hj_mem).2
              obtain ⟨hyθ, hy_eq⟩ := Finset.mem_inter.mp hy_inter
              have heq_y : y = e j := Finset.mem_singleton.mp hy_eq
              exact heq_y ▸ hyθ
            have hdisj_SB : Disjoint (θ ∩ B) S := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 hx2
            have hθ_gt_D : D < θ.card := by
              have hsub_u : (θ ∩ B) ∪ S ⊆ θ := Finset.union_subset Finset.inter_subset_left hSθ
              have hcard_u : ((θ ∩ B) ∪ S).card = (θ ∩ B).card + D := by
                rw [Finset.card_union_of_disjoint hdisj_SB, hS_card]
              have hpos : 0 < (θ ∩ B).card := Finset.card_pos.mpr hBθ
              have := Finset.card_le_card hsub_u
              omega
            have hθ_lt_n : θ.card < n := by
              rw [← hγ_card]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hθγ, hθ_eq⟩)
            rw [ih θ.card hθ_lt_n hθ_gt_D θ rfl, smul_zero]
        · rw [sum_filter_subset_neg_one_pow hsupp_univ, zero_zsmul]
          split_ifs with hθ_eq
          · exfalso
            apply hsupp_univ
            ext i
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            obtain ⟨x, hx⟩ := hα_ne i
            have hxθ : x ∈ θ := by
              rw [hθ_eq, ← hunion]
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
            exact ⟨x, Finset.mem_inter.mpr ⟨hxθ, hx⟩⟩
          · rfl
      rw [Finset.sum_congr rfl hterm] at hvip
      have hγ_mem : γ ∈ γ.powerset.filter Finset.Nonempty :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset_self γ,
          Finset.card_pos.mp (hγ_card.symm ▸ lt_of_le_of_lt (Nat.zero_le D) hn)⟩
      rw [Finset.sum_ite_eq'] at hvip
      simp only [hγ_mem, ↓reduceIte] at hvip
      have hsq : ((-1 : ℤ) ^ (D + 1)) * ((-1 : ℤ) ^ (D + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        vipMobius g γ = (1 : ℤ) • vipMobius g γ := (one_zsmul _).symm
        _ = (((-1 : ℤ) ^ (D + 1)) * ((-1 : ℤ) ^ (D + 1))) • vipMobius g γ := by rw [hsq]
        _ = (-1 : ℤ) ^ (D + 1) • ((-1 : ℤ) ^ (D + 1) • vipMobius g γ) := mul_zsmul _ _ _
        _ = (-1 : ℤ) ^ (D + 1) • 0 := by rw [hvip]
        _ = 0 := smul_zero _
  exact hstrong γ.card hD γ rfl

/-- Reverse direction of McCutcheon's level decomposition: any `g : Finset ℕ → G` with `g ∅ = 0`
admitting a level decomposition `g α = ∑ t ∈ Icc 1 (min α.card D), ∑ γ ∈ α.powersetCard t, η t γ`
on nonempty `α` is a `VIP`-system of degree at most `D`. -/
theorem isVIPSystem_of_levelDecomposition {D : ℕ} {g : Finset ℕ → G} (η : ℕ → Finset ℕ → G)
    (hg0 : g ∅ = 0)
    (hdec : ∀ α : Finset ℕ, α.Nonempty →
      g α = ∑ t ∈ Finset.Icc 1 (min α.card D), ∑ γ ∈ α.powersetCard t, η t γ) :
    IsVIPSystem D g := by
  refine ⟨hg0, fun α _ hα_disj ↦ ?_⟩
  have hdec_all : ∀ s : Finset ℕ,
      g s = ∑ t ∈ Finset.Icc 1 D, ∑ γ ∈ s.powersetCard t, η t γ := by
    intro s
    by_cases hs : s.Nonempty
    · rw [hdec s hs]
      have hIcc : Finset.Icc 1 D =
          Finset.Icc 1 (min s.card D) ∪ Finset.Icc (min s.card D + 1) D := by
        ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_Icc :
          Disjoint (Finset.Icc 1 (min s.card D)) (Finset.Icc (min s.card D + 1) D) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisj_Icc]
      have hzero :
          ∑ t ∈ Finset.Icc (min s.card D + 1) D, ∑ γ ∈ s.powersetCard t, η t γ = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        have hlt : s.card < t := by omega
        rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty]
      rw [hzero, add_zero]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, hg0]
      symm
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
  have hnot : (∅ : Finset (Fin (D + 1))) ∉
      (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty := by simp
  have hfull :
      ∑ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
          (-1 : ℤ) ^ I.card • g (I.biUnion α) =
        ∑ I : Finset (Fin (D + 1)), (-1 : ℤ) ^ I.card • g (I.biUnion α) := by
    conv_rhs => rw [finset_univ_fin_eq_insert_empty D, Finset.sum_insert hnot,
      Finset.biUnion_empty, hg0, smul_zero, zero_add]
  rw [hfull]
  simp_rw [hdec_all]
  have hsmul_in :
      ∑ I : Finset (Fin (D + 1)),
          (-1 : ℤ) ^ I.card • ∑ t ∈ Finset.Icc 1 D, ∑ γ ∈ (I.biUnion α).powersetCard t, η t γ =
        ∑ I : Finset (Fin (D + 1)),
          ∑ t ∈ Finset.Icc 1 D,
            (-1 : ℤ) ^ I.card • ∑ γ ∈ (I.biUnion α).powersetCard t, η t γ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
  rw [hsmul_in, Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have htD : t ≤ D := (Finset.mem_Icc.mp ht).2
  let U : Finset ℕ := (Finset.univ : Finset (Fin (D + 1))).biUnion α
  have hswap :
      ∑ I : Finset (Fin (D + 1)),
          (-1 : ℤ) ^ I.card • ∑ γ ∈ (I.biUnion α).powersetCard t, η t γ =
        ∑ γ ∈ U.powersetCard t,
          (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (D + 1)) ↦ γ ⊆ I.biUnion α),
            (-1 : ℤ) ^ I.card) • η t γ := by
    have hrewrite : ∀ I : Finset (Fin (D + 1)),
        (-1 : ℤ) ^ I.card • ∑ γ ∈ (I.biUnion α).powersetCard t, η t γ =
          ∑ γ ∈ U.powersetCard t,
            if γ ⊆ I.biUnion α then (-1 : ℤ) ^ I.card • η t γ else 0 := by
      intro I
      rw [Finset.smul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext γ
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      have hIU : I.biUnion α ⊆ U := Finset.biUnion_subset_biUnion_of_subset_left α
        (Finset.subset_univ I)
      exact ⟨fun ⟨hγI, hcard⟩ ↦ ⟨⟨hγI.trans hIU, hcard⟩, hγI⟩, fun ⟨⟨_, hcard⟩, hγI⟩ ↦ ⟨hγI, hcard⟩⟩
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_smul]
  rw [hswap]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  obtain ⟨hγU, hγ_card⟩ := Finset.mem_powersetCard.mp hγ
  let supp : Finset (Fin (D + 1)) :=
    Finset.univ.filter fun i : Fin (D + 1) ↦ (γ ∩ α i).Nonempty
  have hiff : ∀ I : Finset (Fin (D + 1)), γ ⊆ I.biUnion α ↔ supp ⊆ I := by
    intro I
    constructor
    · intro hγI i hi
      obtain ⟨x, hx_inter⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hxγ, hxi⟩ := Finset.mem_inter.mp hx_inter
      obtain ⟨j, hjI, hxj⟩ := Finset.mem_biUnion.mp (hγI hxγ)
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hα_disj hne) hxi hxj
      exact hij ▸ hjI
    · intro hsuppI x hxγ
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hγU hxγ)
      have hi_supp : i ∈ supp := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, ⟨x, Finset.mem_inter.mpr ⟨hxγ, hxi⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i, hsuppI hi_supp, hxi⟩
  have hsupp_card : supp.card ≤ t := by
    have hle_sum : supp.card ≤ ∑ i ∈ supp, (γ ∩ α i).card := by
      calc
        supp.card = ∑ _i ∈ supp, 1 := by simp
        _ ≤ ∑ i ∈ supp, (γ ∩ α i).card := Finset.sum_le_sum fun i hi ↦
            Finset.card_pos.mpr (Finset.mem_filter.mp hi).2
    have hdisj_part : (supp : Set (Fin (D + 1))).PairwiseDisjoint (fun i ↦ γ ∩ α i) := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun x h1 h2 ↦
        Finset.disjoint_left.mp (hα_disj hij) (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hbi_sub : supp.biUnion (fun i ↦ γ ∩ α i) ⊆ γ :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
    have hcard_le := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hdisj_part, hγ_card] at hcard_le
    exact hle_sum.trans hcard_le
  have hsupp_ne : supp ≠ Finset.univ := by
    intro heq
    have : supp.card = D + 1 := by rw [heq, Finset.card_univ, Fintype.card_fin]
    omega
  have hfilt_eq : Finset.univ.filter (fun I : Finset (Fin (D + 1)) ↦ γ ⊆ I.biUnion α) =
      Finset.univ.filter (fun I : Finset (Fin (D + 1)) ↦ supp ⊆ I) := by
    ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff I
  rw [hfilt_eq, sum_filter_subset_neg_one_pow hsupp_ne, zero_zsmul]

/-- **McCutcheon's Level Decomposition**: `g : Finset ℕ → G` is a `VIP`-system of degree at most
`D` if and only if `g ∅ = 0` and there exist level functions `η : ℕ → Finset ℕ → G` supported on
`{1, …, D}` and `t`-element subsets of `ℕ` such that for every nonempty `α : Finset ℕ`,
`g α = ∑ t ∈ Finset.Icc 1 (min α.card D), ∑ γ ∈ α.powersetCard t, η t γ`. -/
theorem isVIPSystem_iff_exists_levelDecomposition {D : ℕ} {g : Finset ℕ → G} :
    IsVIPSystem D g ↔
      ∃ η : ℕ → Finset ℕ → G,
        (∀ t γ, (t < 1 ∨ D < t ∨ γ.card ≠ t) → η t γ = 0) ∧
        g ∅ = 0 ∧
        ∀ α : Finset ℕ, α.Nonempty →
          g α = ∑ t ∈ Finset.Icc 1 (min α.card D), ∑ γ ∈ α.powersetCard t, η t γ := by
  constructor
  · intro hg
    let η : ℕ → Finset ℕ → G := fun t γ ↦
      if 1 ≤ t ∧ t ≤ D ∧ γ.card = t then vipMobius g γ else 0
    refine ⟨η, fun t γ hbad ↦ ?_, hg.1, fun α _ ↦ ?_⟩
    · simp only [η]
      split_ifs with hok
      · rcases hbad with h1 | h2 | h3 <;> omega
      · rfl
    · rw [← sum_vipMobius hg.1 α]
      have hpart :
          α.powerset.filter Finset.Nonempty =
            (Finset.Icc 1 α.card).biUnion fun t ↦ α.powersetCard t := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hγα, hγ_ne⟩
          exact ⟨γ.card, ⟨Finset.card_pos.mpr hγ_ne, Finset.card_le_card hγα⟩, hγα, rfl⟩
        · rintro ⟨t, ⟨ht1, _⟩, hγα, hcard⟩
          exact ⟨hγα, Finset.card_pos.mp (hcard.symm ▸ ht1)⟩
      have hdisj :
          (Finset.Icc 1 α.card : Set ℕ).PairwiseDisjoint (fun t ↦ α.powersetCard t) := by
        intro t₁ _ t₂ _ hne
        exact Finset.disjoint_left.mpr fun γ h1 h2 ↦
          hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hpart, Finset.sum_biUnion hdisj]
      have hIcc : Finset.Icc 1 α.card =
          Finset.Icc 1 (min α.card D) ∪ Finset.Icc (min α.card D + 1) α.card := by
        ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_Icc :
          Disjoint (Finset.Icc 1 (min α.card D)) (Finset.Icc (min α.card D + 1) α.card) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisj_Icc]
      have htail_zero :
          ∑ t ∈ Finset.Icc (min α.card D + 1) α.card,
            ∑ γ ∈ α.powersetCard t, vipMobius g γ = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hlo : min α.card D + 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hhi : t ≤ α.card := (Finset.mem_Icc.mp ht).2
        have hDt : D < t := by omega
        exact hg.vipMobius_eq_zero_of_lt γ ((Finset.mem_powersetCard.mp hγ).2 ▸ hDt)
      rw [htail_zero, add_zero]
      refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun γ hγ ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htD : t ≤ D := le_trans (Finset.mem_Icc.mp ht).2 (min_le_right _ _)
      have hcard : γ.card = t := (Finset.mem_powersetCard.mp hγ).2
      simp [η, ht1, htD, hcard]
  · rintro ⟨η, _, hg0, hdec⟩
    exact isVIPSystem_of_levelDecomposition η hg0 hdec

end LevelDecomposition

/-! ### 3. Shift-to-Set-Polynomial Representation -/

section ShiftToSetPolynomial

private def IsLevelTuple (D t : ℕ) (x : Fin D → ℕ) : Prop :=
  (∀ i j : Fin D, i < j → j.1 < t → x i < x j) ∧
    ∀ i j : Fin D, t ≤ i.1 + 1 → i ≤ j → x i = x j

private noncomputable instance instDecidableIsLevelTuple (D t : ℕ) :
    DecidablePred (IsLevelTuple D t) :=
  Classical.decPred _

/-- **Bergelson--Leibman Shift-to-Set-Polynomial Lemma**: for any `VIP`-system
`g : Finset ℕ → G` of degree at most `D`, there exists a finitely additive map
`η : Finset (Fin D → ℕ) → G` on disjoint sets such that `η ∅ = 0` and
`η (Fintype.piFinset fun _ : Fin D ↦ α) = g α` for every nonempty `α : Finset ℕ`. -/
theorem IsVIPSystem.exists_disjoint_additive_setMap {G : Type*} [AddCommGroup G]
    {D : ℕ} {g : Finset ℕ → G} (hg : IsVIPSystem D g) :
    ∃ η : Finset (Fin D → ℕ) → G,
      η ∅ = 0 ∧
      (∀ α : Finset ℕ, α.Nonempty → η (Fintype.piFinset fun _ : Fin D ↦ α) = g α) ∧
      ∀ ⦃A B : Finset (Fin D → ℕ)⦄, Disjoint A B → η (A ∪ B) = η A + η B := by
  classical
  obtain ⟨ηL, _, _, hdec⟩ := isVIPSystem_iff_exists_levelDecomposition.mp hg
  let pointVal : (Fin D → ℕ) → G := fun x ↦
    ∑ t ∈ Finset.Icc 1 D, if IsLevelTuple D t x then ηL t (Finset.univ.image x) else 0
  let η : Finset (Fin D → ℕ) → G := fun A ↦ ∑ x ∈ A, pointVal x
  refine ⟨η, Finset.sum_empty, fun α hα ↦ ?_, fun _ _ hAB ↦ Finset.sum_union hAB⟩
  let A : Finset (Fin D → ℕ) := Fintype.piFinset fun _ : Fin D ↦ α
  calc
    η A = ∑ x ∈ A, ∑ t ∈ Finset.Icc 1 D,
        if IsLevelTuple D t x then ηL t (Finset.univ.image x) else 0 := rfl
    _ = ∑ t ∈ Finset.Icc 1 D, ∑ x ∈ A,
        if IsLevelTuple D t x then ηL t (Finset.univ.image x) else 0 := Finset.sum_comm
    _ = ∑ t ∈ Finset.Icc 1 (min α.card D), ∑ γ ∈ α.powersetCard t, ηL t γ := ?_
    _ = g α := (hdec α hα).symm
  have hsplit : Finset.Icc 1 D =
      Finset.Icc 1 (min α.card D) ∪ Finset.Icc (min α.card D + 1) D := by
    ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj :
      Disjoint (Finset.Icc 1 (min α.card D)) (Finset.Icc (min α.card D + 1) D) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail_zero :
      ∑ t ∈ Finset.Icc (min α.card D + 1) D,
        ∑ x ∈ A, (if IsLevelTuple D t x then ηL t (Finset.univ.image x) else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun x hxA ↦ ?_
    have ht_gt : α.card < t := by
      have := (Finset.mem_Icc.mp ht).1
      have := (Finset.mem_Icc.mp ht).2
      omega
    have htD : t ≤ D := (Finset.mem_Icc.mp ht).2
    split_ifs with hlev
    · let f : Fin t → α := fun k ↦
        ⟨x ⟨k.1, lt_of_lt_of_le k.2 htD⟩, Fintype.mem_piFinset.mp hxA _⟩
      have hf_inj : Function.Injective f := by
        intro k₁ k₂ heq
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · have hxl := hlev.1 ⟨k₁.1, lt_of_lt_of_le k₁.2 htD⟩ ⟨k₂.1, lt_of_lt_of_le k₂.2 htD⟩
            hlt k₂.2
          have heq_val :
              x ⟨k₁.1, lt_of_lt_of_le k₁.2 htD⟩ = x ⟨k₂.1, lt_of_lt_of_le k₂.2 htD⟩ :=
            congrArg Subtype.val heq
          omega
        · rfl
        · have hxl := hlev.1 ⟨k₂.1, lt_of_lt_of_le k₂.2 htD⟩ ⟨k₁.1, lt_of_lt_of_le k₁.2 htD⟩
            hgt k₁.2
          have heq_val :
              x ⟨k₂.1, lt_of_lt_of_le k₂.2 htD⟩ = x ⟨k₁.1, lt_of_lt_of_le k₁.2 htD⟩ :=
            (congrArg Subtype.val heq).symm
          omega
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard_le
      omega
    · rfl
  rw [htail_zero, add_zero]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htD : t ≤ D := le_trans (Finset.mem_Icc.mp ht).2 (min_le_right _ _)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ Finset.univ.image x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    obtain ⟨hxA, hlev⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.image_subset_iff.mpr fun j _ ↦ Fintype.mem_piFinset.mp hxA j, ?_⟩
    let emb : Fin t ↪ ℕ :=
      ⟨fun k ↦ x ⟨k.1, lt_of_lt_of_le k.2 htD⟩, fun k₁ k₂ heq ↦ by
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact absurd heq (ne_of_lt (hlev.1 _ _ hlt k₂.2))
        · rfl
        · exact absurd heq.symm (ne_of_lt (hlev.1 _ _ hgt k₁.2))⟩
    have himg : Finset.univ.image x = Finset.univ.map emb := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j.1 < t
        · exact ⟨⟨j.1, hj⟩, rfl⟩
        · have hle : ⟨t - 1, by omega⟩ ≤ j := by simp [Fin.le_def]; omega
          have heq := hlev.2 ⟨t - 1, by omega⟩ j (by simp; omega) hle
          exact ⟨⟨t - 1, by omega⟩, heq⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨k.1, lt_of_lt_of_le k.2 htD⟩, rfl⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  · intro x₁ hx₁ x₂ hx₂ himg
    have hlev1 := (Finset.mem_filter.mp hx₁).2
    have hlev2 := (Finset.mem_filter.mp hx₂).2
    let γ : Finset ℕ := Finset.univ.image x₁
    have hcard1 : γ.card = t := by
      let emb : Fin t ↪ ℕ :=
        ⟨fun k ↦ x₁ ⟨k.1, lt_of_lt_of_le k.2 htD⟩, fun k₁ k₂ heq ↦ by
          rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
          · exact absurd heq (ne_of_lt (hlev1.1 _ _ hlt k₂.2))
          · rfl
          · exact absurd heq.symm (ne_of_lt (hlev1.1 _ _ hgt k₁.2))⟩
      have himg1 : γ = Finset.univ.map emb := by
        ext y
        simp only [γ, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · rintro ⟨j, rfl⟩
          by_cases hj : j.1 < t
          · exact ⟨⟨j.1, hj⟩, rfl⟩
          · have hle : ⟨t - 1, by omega⟩ ≤ j := by simp [Fin.le_def]; omega
            exact ⟨⟨t - 1, by omega⟩, hlev1.2 ⟨t - 1, by omega⟩ j (by simp; omega) hle⟩
        · rintro ⟨k, rfl⟩
          exact ⟨⟨k.1, lt_of_lt_of_le k.2 htD⟩, rfl⟩
      rw [himg1, Finset.card_map, Finset.card_fin]
    let f₁ : Fin t → ℕ := fun k ↦ x₁ ⟨k.1, lt_of_lt_of_le k.2 htD⟩
    let f₂ : Fin t → ℕ := fun k ↦ x₂ ⟨k.1, lt_of_lt_of_le k.2 htD⟩
    have hf₁_eq : f₁ = γ.orderEmbOfFin hcard1 :=
      Finset.orderEmbOfFin_unique hcard1 (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (fun k₁ k₂ hk ↦ hlev1.1 _ _ hk k₂.2)
    have hf₂_eq : f₂ = γ.orderEmbOfFin hcard1 :=
      Finset.orderEmbOfFin_unique hcard1
        (fun k ↦ by dsimp only [γ]; rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (fun k₁ k₂ hk ↦ hlev2.1 _ _ hk k₂.2)
    ext j
    by_cases hj : j.1 < t
    · exact congrFun (hf₁_eq.trans hf₂_eq.symm) ⟨j.1, hj⟩
    · have hle : ⟨t - 1, by omega⟩ ≤ j := by simp [Fin.le_def]; omega
      have h1 := hlev1.2 ⟨t - 1, by omega⟩ j (by simp; omega) hle
      have h2 := hlev2.2 ⟨t - 1, by omega⟩ j (by simp; omega) hle
      have h0 := congrFun (hf₁_eq.trans hf₂_eq.symm) ⟨t - 1, by omega⟩
      exact h1.symm.trans (h0.trans h2)
  · intro γ hγ
    obtain ⟨hγα, hγ_card⟩ := Finset.mem_powersetCard.mp hγ
    let e := γ.orderEmbOfFin hγ_card
    let x : Fin D → ℕ := fun j ↦ e ⟨min j.1 (t - 1), by omega⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
      hγα (Finset.orderEmbOfFin_mem γ hγ_card _), ⟨?_, ?_⟩⟩, ?_⟩
    · intro i j hij hjt
      have hi_min : min i.1 (t - 1) = i.1 := min_eq_left (by omega)
      have hj_min : min j.1 (t - 1) = j.1 := min_eq_left (by omega)
      have hlt_fin : (⟨min i.1 (t - 1), by omega⟩ : Fin t) < ⟨min j.1 (t - 1), by omega⟩ := by
        simp only [Fin.lt_def, hi_min, hj_min]; exact hij
      exact e.strictMono hlt_fin
    · intro i j hi hij
      have hi_min : min i.1 (t - 1) = t - 1 := min_eq_right (by omega)
      have hj_min : min j.1 (t - 1) = t - 1 := min_eq_right (by omega)
      simp [x, hi_min, hj_min]
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
      constructor
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem γ hγ_card _
      · intro hyγ
        rw [← Finset.image_orderEmbOfFin_univ γ hγ_card] at hyγ
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hyγ
        refine ⟨⟨k.1, lt_of_lt_of_le k.2 htD⟩, ?_⟩
        have hk_min : min k.1 (t - 1) = k.1 := min_eq_left (by omega)
        simp [e, hk_min]

end ShiftToSetPolynomial

/-! ### 4. Polynomial `VIP`-Systems and Strict Separation Witnesses -/

section PolynomialAndWitnesses

/-- For any zero-constant multivariate polynomial `p : MvPolynomial σ R` over a commutative ring
`R` and any sequence `n : ℕ → σ → R`, `α ↦ MvPolynomial.eval (∑ k ∈ α, n k) p` is a `VIP`-system
of degree at most `p.totalDegree`. -/
theorem IsVIPSystem.of_mvPolynomial {R : Type*} [CommRing R] {σ : Type*}
    (p : MvPolynomial σ R) (hp : MvPolynomial.eval 0 p = 0) (n : ℕ → σ → R) :
    IsVIPSystem p.totalDegree (fun α : Finset ℕ ↦ MvPolynomial.eval (∑ k ∈ α, n k) p) := by
  rw [isVIPSystem_iff_isVIPPolynomial]
  exact ⟨by simpa using hp, isVIPPolynomial_mvPolynomial p n⟩

/-- Tuple-valued multivariate polynomials with zero constant terms generate `VIP`-systems in
`Fin d' → R` of degree at most `Finset.univ.sup fun j ↦ (p j).totalDegree`. -/
theorem IsVIPSystem.of_mvPolynomial_pi {d' : ℕ} {R : Type*} [CommRing R] {σ : Type*}
    (p : Fin d' → MvPolynomial σ R) (hp : ∀ j : Fin d', MvPolynomial.eval 0 (p j) = 0)
    (n : ℕ → σ → R) :
    IsVIPSystem (Finset.univ.sup fun j ↦ (p j).totalDegree)
      (fun α : Finset ℕ ↦ fun j : Fin d' ↦ MvPolynomial.eval (∑ k ∈ α, n k) (p j)) := by
  rw [isVIPSystem_iff_isVIPPolynomial, isVIPPolynomial_pi_iff]
  refine ⟨by ext j; simpa using hp j, fun j ↦ ?_⟩
  exact (isVIPPolynomial_mvPolynomial (p j) n).mono
    (Finset.le_sup (f := fun j ↦ (p j).totalDegree) (Finset.mem_univ j))

/-- Concrete degree-`2` quadratic `VIP`-system on `ℕ`: `α ↦ (∑ k ∈ α, (k : ℤ)) ^ 2`. -/
theorem isVIPSystem_sq_sum :
    IsVIPSystem 2 (fun α : Finset ℕ ↦ (∑ k ∈ α, (k : ℤ)) ^ 2) := by
  let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 ^ 2
  have hdeg : p.totalDegree ≤ 2 := by simp [p]
  have hp0 : MvPolynomial.eval 0 p = 0 := by simp [p]
  have hvip := IsVIPSystem.of_mvPolynomial p hp0 (fun k _ ↦ (k : ℤ))
  have heq : (fun α : Finset ℕ ↦ MvPolynomial.eval (∑ k ∈ α, fun _ : Fin 1 ↦ (k : ℤ)) p) =
      fun α : Finset ℕ ↦ (∑ k ∈ α, (k : ℤ)) ^ 2 := by
    ext α; simp [p]
  rw [heq] at hvip
  exact hvip.mono hdeg

/-- Strict degree separation: `α ↦ (∑ k ∈ α, (k : ℤ)) ^ 2` is not a `VIP`-system of degree `1`.
-/
theorem not_isVIPSystem_one_sq_sum :
    ¬ IsVIPSystem 1 (fun α : Finset ℕ ↦ (∑ k ∈ α, (k : ℤ)) ^ 2) := by
  intro h
  let α : Fin 2 → Finset ℕ := ![{1}, {2}]
  have hne : ∀ i : Fin 2, (α i).Nonempty := fun i ↦ by fin_cases i <;> simp [α]
  have hdisj : Pairwise (fun i j ↦ Disjoint (α i) (α j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [α]
  have hsum := h.2 α hne hdisj
  have hfilt :
      ((Finset.univ : Finset (Fin 2)).powerset.filter Finset.Nonempty) =
        {{0}, {1}, {0, 1}} := by decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  simp only [Finset.card_singleton, pow_one, neg_smul, one_zsmul, Finset.singleton_biUnion,
    Finset.biUnion_insert, α] at hsum
  have h01_card : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have hdisj12 : Disjoint ({1} : Finset ℕ) {2} := by decide
  rw [h01_card] at hsum
  norm_num [Finset.sum_union hdisj12] at hsum

/-- For every `D : ℕ`, the constant-`1` indicator on nonempty subsets of `ℕ` is not a
`VIP`-system of degree `D`. -/
theorem not_isVIPSystem_indicator_nonempty (D : ℕ) :
    ¬ IsVIPSystem D (fun α : Finset ℕ ↦ if α.Nonempty then (1 : ℤ) else 0) := by
  intro h
  let α : Fin (D + 1) → Finset ℕ := fun i ↦ {i.1}
  have hne : ∀ i : Fin (D + 1), (α i).Nonempty := fun i ↦ Finset.singleton_nonempty i.1
  have hdisj : Pairwise (fun i j ↦ Disjoint (α i) (α j)) := fun i j hij ↦
    Finset.disjoint_singleton.mpr fun heq ↦ hij (Fin.ext heq)
  have hsum := h.2 α hne hdisj
  have hval : ∀ I ∈ (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ I.card • (if (I.biUnion α).Nonempty then (1 : ℤ) else 0) = (-1 : ℤ) ^ I.card := by
    intro I hI
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hI).2
    have hbi_ne : (I.biUnion α).Nonempty :=
      ⟨i.1, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_singleton_self _⟩⟩
    simp [hbi_ne]
  rw [Finset.sum_congr rfl hval] at hsum
  have hne_univ : (∅ : Finset (Fin (D + 1))) ≠ Finset.univ := fun heq ↦
    Finset.notMem_empty 0 (heq.symm ▸ Finset.mem_univ 0)
  have htot := sum_filter_subset_neg_one_pow (U := (∅ : Finset (Fin (D + 1)))) hne_univ
  have hfilt : Finset.univ.filter (fun I : Finset (Fin (D + 1)) ↦ ∅ ⊆ I) = Finset.univ := by
    ext I; simp
  rw [hfilt] at htot
  have hnot : (∅ : Finset (Fin (D + 1))) ∉
      (Finset.univ : Finset (Fin (D + 1))).powerset.filter Finset.Nonempty := by simp
  conv_lhs at htot => rw [finset_univ_fin_eq_insert_empty D]
  rw [Finset.sum_insert hnot, Finset.card_empty, pow_zero, hsum, add_zero] at htot
  omega

/-- Concrete binomial level decomposition for `g α = (α.card : ℤ) ^ 2` at `D = 2`:
`η_1 {k} = 1` and `η_2 {a, b} = 2`. -/
theorem exists_levelDecomposition_card_sq :
    IsVIPSystem 2 (fun α : Finset ℕ ↦ (α.card : ℤ) ^ 2) ∧
      ∀ α : Finset ℕ, α.Nonempty →
        (α.card : ℤ) ^ 2 =
          ∑ t ∈ Finset.Icc 1 (min α.card 2),
            ∑ _γ ∈ α.powersetCard t, if t = 1 then (1 : ℤ) else 2 := by
  let η : ℕ → Finset ℕ → ℤ := fun t _ ↦ if t = 1 then 1 else 2
  have hdec : ∀ α : Finset ℕ, α.Nonempty →
      (α.card : ℤ) ^ 2 =
        ∑ t ∈ Finset.Icc 1 (min α.card 2), ∑ _γ ∈ α.powersetCard t, η t _γ := by
    intro α hα
    have hpos : 1 ≤ α.card := Finset.card_pos.mpr hα
    rcases eq_or_lt_of_le hpos with h1 | h2
    · have hmin : min α.card 2 = 1 := by omega
      rw [hmin, Finset.Icc_self, Finset.sum_singleton]
      simp [η, ← h1]
    · have hmin : min α.card 2 = 2 := by omega
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hmin, hIcc, Finset.sum_pair (by decide)]
      simp only [η, ↓reduceIte, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
        mul_one, OfNat.ofNat_ne_one, Nat.choose_one_right]
      have hchoose : (Nat.choose α.card 2 : ℤ) * 2 = (α.card : ℤ) * ((α.card : ℤ) - 1) := by
        have hnat := Nat.choose_two_right α.card
        have hdiv : Nat.choose α.card 2 * 2 = α.card * (α.card - 1) := by
          rw [hnat]
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self α.card).two_dvd
        zify [hpos] at hdiv
        exact hdiv
      linarith
  exact ⟨isVIPSystem_of_levelDecomposition η (by simp) hdec, hdec⟩

end PolynomialAndWitnesses

end PaperLib.Combinatorics
