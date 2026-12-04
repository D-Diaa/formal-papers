/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Perm.Automorphism.FinSix

/-!
# Abelian and Conjugate Homomorphisms and the Artin–Lin Classification

This module develops `MonoidHom.IsAbelian` and `MonoidHom.AreConjugate` with composition and
automorphism-congruence APIs, proves `Equiv.Perm.isAbelian_of_alternatingGroup_le_ker`,
establishes the Artin–Lin homomorphism theorem classifying all group homomorphisms
`Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)` for `m ≤ n` and `5 ≤ n`, and records concrete
positive, outer, and nontrivial abelian witnesses, all under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MonoidHom.IsAbelian`: predicate asserting that all values in the image of a monoid
  homomorphism commute pairwise.
* `MonoidHom.AreConjugate`: predicate asserting that two homomorphisms into a group are conjugate
  by an element of the codomain.

## Main results

* `MonoidHom.isAbelian_one`, `MonoidHom.isAbelian_of_isMulCommutative`,
  `MonoidHom.isAbelian_iff_isMulCommutative_range`, `MonoidHom.IsAbelian.comp_right`,
  `MonoidHom.IsAbelian.comp_left`, `MonoidHom.isAbelian_comp_iff_of_surjective`,
  `MonoidHom.isAbelian_comp_iff_of_injective`, `MonoidHom.isAbelian_comp_mulEquiv_iff`,
  `MonoidHom.isAbelian_mulEquiv_comp_iff`: characterizations and invariance of
  `MonoidHom.IsAbelian`.
* `MonoidHom.areConjugate_refl`, `MonoidHom.AreConjugate.symm`, `MonoidHom.areConjugate_comm`,
  `MonoidHom.AreConjugate.trans`, `MonoidHom.AreConjugate.ker_eq`,
  `MonoidHom.AreConjugate.isAbelian_iff`, `MonoidHom.AreConjugate.comp_right`,
  `MonoidHom.AreConjugate.comp_left`, `MonoidHom.areConjugate_comp_mulEquiv_iff`,
  `MonoidHom.areConjugate_mulEquiv_comp_iff`, `MonoidHom.areConjugate_id_iff_mem_innerAut`:
  equivalence-relation, composition, and inner-automorphism APIs for `MonoidHom.AreConjugate`.
* `Equiv.Perm.isAbelian_of_alternatingGroup_le_ker`,
  `Equiv.Perm.monoidHom_perm_fin_of_lt`,
  `Equiv.Perm.monoidHom_perm_fin_self_classification`,
  `Equiv.Perm.monoidHom_perm_fin_classification`,
  `Equiv.Perm.monoidHom_perm_fin_classification_of_ne_six`: Artin–Lin homomorphism theorem.
* `Equiv.Perm.exists_monoidHom_perm_fin_five_areConjugate_id`,
  `Equiv.Perm.exists_monoidHom_perm_fin_six_not_isAbelian_not_areConjugate_id`,
  `Equiv.Perm.exists_monoidHom_perm_fin_five_four_isAbelian_ne_one`: concrete witnesses.

## References

* E. Artin, *Braids and permutations*, *Ann. of Math.* (2) **48** (1947), 643–649.
* V. Ya. Lin, *Artin braids and the groups and spaces connected with them*, *Itogi Nauki i
  Tekhniki*, *Algebra. Topology. Geometry*, Vol. 17 (1979), 159–227; English transl. in
  *J. Soviet Math.* **18** (1982), 736–788.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer-Verlag, New York, 1996.

## Tags

symmetric group, homomorphism, outer automorphism, Artin–Lin theorem
-/

public section

/-! ### 1. Abelian and conjugate monoid homomorphisms -/

namespace MonoidHom

section IsAbelian

/-- A monoid homomorphism `φ : G →* H` is abelian if every pair of values in its image
commutes. -/
@[expose]
def IsAbelian {G H : Type*} [MulOneClass G] [MulOneClass H] (φ : G →* H) : Prop :=
  ∀ x y : G, Commute (φ x) (φ y)

/-- Definitional unfolding of `MonoidHom.IsAbelian`. -/
theorem isAbelian_def {G H : Type*} [MulOneClass G] [MulOneClass H] (φ : G →* H) :
    φ.IsAbelian = ∀ x y : G, Commute (φ x) (φ y) := rfl

/-- Characterization of `MonoidHom.IsAbelian`. -/
theorem isAbelian_iff {G H : Type*} [MulOneClass G] [MulOneClass H] (φ : G →* H) :
    φ.IsAbelian ↔ ∀ x y : G, Commute (φ x) (φ y) := Iff.rfl

/-- The trivial homomorphism `1 : G →* H` is abelian. -/
theorem isAbelian_one {G H : Type*} [MulOneClass G] [MulOneClass H] :
    (1 : G →* H).IsAbelian := fun _ _ ↦ Commute.one_left 1

/-- Every homomorphism into a commutative target is abelian. -/
theorem isAbelian_of_isMulCommutative {G H : Type*} [MulOneClass G] [MulOneClass H]
    [IsMulCommutative H] (φ : G →* H) : φ.IsAbelian :=
  fun x y ↦ mul_comm' (φ x) (φ y)

/-- A group homomorphism is abelian if and only if its range is commutative. -/
theorem isAbelian_iff_isMulCommutative_range {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    φ.IsAbelian ↔ IsMulCommutative φ.range := by
  refine ⟨fun h ↦ IsMulCommutative.of_setLike_mul_comm ?_, fun hc x y ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact h x y
  · exact congrArg Subtype.val (mul_comm' (⟨φ x, x, rfl⟩ : φ.range) ⟨φ y, y, rfl⟩)

/-- Precomposing an abelian homomorphism preserves abelianness. -/
theorem IsAbelian.comp_right {G H K : Type*} [MulOneClass G] [MulOneClass H] [MulOneClass K]
    {φ : G →* H} (hφ : φ.IsAbelian) (ψ : K →* G) : (φ.comp ψ).IsAbelian :=
  fun x y ↦ hφ (ψ x) (ψ y)

/-- Postcomposing an abelian homomorphism preserves abelianness. -/
theorem IsAbelian.comp_left {G H K : Type*} [MulOneClass G] [MulOneClass H] [MulOneClass K]
    {φ : G →* H} (hφ : φ.IsAbelian) (ψ : H →* K) : (ψ.comp φ).IsAbelian :=
  fun x y ↦ (hφ x y).map ψ

/-- Precomposing with a surjective homomorphism preserves and reflects `MonoidHom.IsAbelian`. -/
theorem isAbelian_comp_iff_of_surjective {G H K : Type*} [MulOneClass G] [MulOneClass H]
    [MulOneClass K] (φ : G →* H) {ψ : K →* G} (hψ : Function.Surjective ψ) :
    (φ.comp ψ).IsAbelian ↔ φ.IsAbelian := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ h.comp_right ψ⟩
  obtain ⟨x', rfl⟩ := hψ x; obtain ⟨y', rfl⟩ := hψ y; exact h x' y'

/-- Postcomposing with an injective homomorphism preserves and reflects `MonoidHom.IsAbelian`. -/
theorem isAbelian_comp_iff_of_injective {G H K : Type*} [MulOneClass G] [MulOneClass H]
    [MulOneClass K] (φ : G →* H) {ψ : H →* K} (hψ : Function.Injective ψ) :
    (ψ.comp φ).IsAbelian ↔ φ.IsAbelian :=
  ⟨fun h x y ↦ hψ (by simpa [Commute, SemiconjBy] using h x y), fun h ↦ h.comp_left ψ⟩

/-- Precomposing with a group isomorphism preserves and reflects `MonoidHom.IsAbelian`. -/
theorem isAbelian_comp_mulEquiv_iff {G H K : Type*} [MulOneClass G] [MulOneClass H]
    [MulOneClass K] (φ : G →* H) (e : K ≃* G) :
    (φ.comp e.toMonoidHom).IsAbelian ↔ φ.IsAbelian :=
  isAbelian_comp_iff_of_surjective φ e.surjective

/-- Postcomposing with a group isomorphism preserves and reflects `MonoidHom.IsAbelian`. -/
theorem isAbelian_mulEquiv_comp_iff {G H K : Type*} [MulOneClass G] [MulOneClass H]
    [MulOneClass K] (φ : G →* H) (e : H ≃* K) :
    (e.toMonoidHom.comp φ).IsAbelian ↔ φ.IsAbelian :=
  isAbelian_comp_iff_of_injective φ e.injective

end IsAbelian

section AreConjugate

/-- Two homomorphisms `φ₁, φ₂ : G →* H` are conjugate if `φ₂ g = x * φ₁ g * x⁻¹` for some
`x : H` and all `g : G`. -/
@[expose]
def AreConjugate {G H : Type*} [MulOneClass G] [Group H] (φ₁ φ₂ : G →* H) : Prop :=
  ∃ x : H, ∀ g : G, φ₂ g = x * φ₁ g * x⁻¹

/-- Definitional unfolding of `MonoidHom.AreConjugate`. -/
theorem areConjugate_def {G H : Type*} [MulOneClass G] [Group H] (φ₁ φ₂ : G →* H) :
    AreConjugate φ₁ φ₂ = ∃ x : H, ∀ g : G, φ₂ g = x * φ₁ g * x⁻¹ := rfl

/-- Characterization of `MonoidHom.AreConjugate`. -/
theorem areConjugate_iff {G H : Type*} [MulOneClass G] [Group H] (φ₁ φ₂ : G →* H) :
    AreConjugate φ₁ φ₂ ↔ ∃ x : H, ∀ g : G, φ₂ g = x * φ₁ g * x⁻¹ := Iff.rfl

/-- `MonoidHom.AreConjugate` is reflexive. -/
@[refl]
theorem areConjugate_refl {G H : Type*} [MulOneClass G] [Group H] (φ : G →* H) :
    AreConjugate φ φ :=
  ⟨1, fun g ↦ by simp⟩

/-- `MonoidHom.AreConjugate` is symmetric. -/
@[symm]
theorem AreConjugate.symm {G H : Type*} [MulOneClass G] [Group H] {φ₁ φ₂ : G →* H}
    (h : AreConjugate φ₁ φ₂) : AreConjugate φ₂ φ₁ := by
  rcases h with ⟨x, hx⟩; exact ⟨x⁻¹, fun g ↦ by rw [hx g]; group⟩

/-- Symmetry equivalence for `MonoidHom.AreConjugate`. -/
theorem areConjugate_comm {G H : Type*} [MulOneClass G] [Group H] {φ₁ φ₂ : G →* H} :
    AreConjugate φ₁ φ₂ ↔ AreConjugate φ₂ φ₁ :=
  ⟨AreConjugate.symm, AreConjugate.symm⟩

/-- `MonoidHom.AreConjugate` is transitive. -/
@[trans]
theorem AreConjugate.trans {G H : Type*} [MulOneClass G] [Group H] {φ₁ φ₂ φ₃ : G →* H}
    (h₁₂ : AreConjugate φ₁ φ₂) (h₂₃ : AreConjugate φ₂ φ₃) : AreConjugate φ₁ φ₃ := by
  rcases h₁₂ with ⟨x, hx⟩; rcases h₂₃ with ⟨y, hy⟩
  exact ⟨y * x, fun g ↦ by rw [hy g, hx g]; group⟩

/-- Conjugate homomorphisms have equal kernels. -/
theorem AreConjugate.ker_eq {G H : Type*} [Group G] [Group H] {φ₁ φ₂ : G →* H}
    (h : AreConjugate φ₁ φ₂) : φ₁.ker = φ₂.ker := by
  rcases h with ⟨x, hx⟩; ext g; simp only [mem_ker, hx g, mul_inv_eq_one]
  exact ⟨fun h₁ ↦ by rw [h₁, mul_one], fun h₂ ↦ mul_left_cancel (h₂.trans (mul_one x).symm)⟩

/-- Conjugate homomorphisms are simultaneously abelian or nonabelian. -/
theorem AreConjugate.isAbelian_iff {G H : Type*} [MulOneClass G] [Group H] {φ₁ φ₂ : G →* H}
    (h : AreConjugate φ₁ φ₂) : φ₁.IsAbelian ↔ φ₂.IsAbelian := by
  rcases h with ⟨x, hx⟩
  have heq : φ₂ = (MulAut.conj x).toMonoidHom.comp φ₁ := MonoidHom.ext fun g ↦ hx g
  rw [heq, isAbelian_mulEquiv_comp_iff]

/-- Precomposition preserves `MonoidHom.AreConjugate`. -/
theorem AreConjugate.comp_right {G H K : Type*} [MulOneClass G] [Group H] [MulOneClass K]
    {φ₁ φ₂ : G →* H} (h : AreConjugate φ₁ φ₂) (ψ : K →* G) :
    AreConjugate (φ₁.comp ψ) (φ₂.comp ψ) := by
  rcases h with ⟨x, hx⟩; exact ⟨x, fun k ↦ hx (ψ k)⟩

/-- Postcomposition preserves `MonoidHom.AreConjugate`. -/
theorem AreConjugate.comp_left {G H K : Type*} [MulOneClass G] [Group H] [Group K]
    {φ₁ φ₂ : G →* H} (h : AreConjugate φ₁ φ₂) (ψ : H →* K) :
    AreConjugate (ψ.comp φ₁) (ψ.comp φ₂) := by
  rcases h with ⟨x, hx⟩
  exact ⟨ψ x, fun g ↦ by simp only [comp_apply, hx g, map_mul, map_inv]⟩

/-- Precomposing with a domain equivalence is a congruence for `MonoidHom.AreConjugate`. -/
theorem areConjugate_comp_mulEquiv_iff {G H K : Type*} [MulOneClass G] [Group H] [MulOneClass K]
    (φ₁ φ₂ : G →* H) (e : K ≃* G) :
    AreConjugate (φ₁.comp e.toMonoidHom) (φ₂.comp e.toMonoidHom) ↔ AreConjugate φ₁ φ₂ :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun g ↦ by simpa using hx (e.symm g)⟩,
    fun h ↦ h.comp_right e.toMonoidHom⟩

/-- Postcomposing with a codomain equivalence is a congruence for `MonoidHom.AreConjugate`. -/
theorem areConjugate_mulEquiv_comp_iff {G H K : Type*} [MulOneClass G] [Group H] [Group K]
    (φ₁ φ₂ : G →* H) (e : H ≃* K) :
    AreConjugate (e.toMonoidHom.comp φ₁) (e.toMonoidHom.comp φ₂) ↔ AreConjugate φ₁ φ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_left e.toMonoidHom⟩
  rcases h.comp_left e.symm.toMonoidHom with ⟨x, hx⟩
  exact ⟨x, fun g ↦ by simpa using hx g⟩

/-- An automorphism is conjugate to `MonoidHom.id G` iff it is an inner automorphism. -/
theorem areConjugate_id_iff_mem_innerAut {G : Type*} [Group G] (φ : MulAut G) :
    AreConjugate φ.toMonoidHom (MonoidHom.id G) ↔ φ ∈ MulAut.innerAut G := by
  rw [areConjugate_iff, MulAut.mem_innerAut_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x⁻¹, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x⁻¹, fun g ↦ ?_⟩⟩
  · ext g; have h := congrArg (fun z ↦ x⁻¹ * z * x) (hx g)
    simpa [MulAut.conj_apply, mul_assoc] using h
  · rw [← hx, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply]; group

end AreConjugate

end MonoidHom

/-! ### 2. Artin–Lin homomorphism theorem and concrete witnesses -/

namespace Equiv.Perm

section ArtinLin

/-- Any homomorphism out of `Equiv.Perm α` whose kernel contains `alternatingGroup α` is
abelian. -/
theorem isAbelian_of_alternatingGroup_le_ker {α H : Type*} [Fintype α] [DecidableEq α] [Group H]
    {φ : Perm α →* H} (hker : alternatingGroup α ≤ φ.ker) : φ.IsAbelian := by
  intro x y
  have hc : x * y * x⁻¹ * y⁻¹ ∈ alternatingGroup α := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (sign x) (sign y)]
    group
  have h1 : φ (x * y * x⁻¹ * y⁻¹) = 1 := MonoidHom.mem_ker.mp (hker hc)
  simp only [map_mul, map_inv] at h1
  calc φ x * φ y = (φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹) * (φ y * φ x) := by group
    _ = φ y * φ x := by rw [h1, one_mul]

private lemma card_perm_lt_of_lt {m n : ℕ} (hmn : m < n) (hn : 2 ≤ n) :
    Nat.factorial m < Nat.factorial n := by
  have h1 : Nat.factorial m ≤ Nat.factorial (n - 1) := Nat.factorial_le (by omega)
  have h2 : Nat.factorial (n - 1) < n * Nat.factorial (n - 1) :=
    lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
  have hne : n ≠ 0 := by omega
  rw [Nat.mul_factorial_pred hne] at h2
  exact lt_of_le_of_lt h1 h2

/-- When `m < n` and `5 ≤ n`, every homomorphism `Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)` is
abelian. -/
theorem monoidHom_perm_fin_of_lt {n m : ℕ} (hmn : m < n) (hn : 5 ≤ n)
    (φ : Perm (Fin n) →* Perm (Fin m)) : φ.IsAbelian := by
  rcases normal_eq_bot_or_alternating_or_top hn φ.ker with hbot | halt | htop
  · exfalso
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff _).mp hbot
    have hcard := Fintype.card_le_of_injective φ hinj
    rw [Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin] at hcard
    exact absurd (card_perm_lt_of_lt hmn (by omega)) (not_lt.mpr hcard)
  · exact isAbelian_of_alternatingGroup_le_ker halt.symm.le
  · exact isAbelian_of_alternatingGroup_le_ker (htop ▸ le_top)

private lemma permCongr_castOrderIso_rfl {n : ℕ} (g : Perm (Fin n)) :
    Equiv.permCongr (Fin.castOrderIso (rfl : n = n)).toEquiv g = g := by
  ext x; rfl

private lemma permCongr_castOrderIso_symm_rfl {n : ℕ} (g : Perm (Fin n)) :
    Equiv.permCongr (Fin.castOrderIso (rfl : n = n)).toEquiv.symm g = g := by
  ext x; rfl

private lemma finSixOuterAut_conj_castOrderIso_rfl :
    ((Equiv.permCongrHom (Fin.castOrderIso (rfl : 6 = 6)).toEquiv).symm.toMonoidHom.comp
      (finSixOuterAut.toMonoidHom.comp
        (Equiv.permCongrHom (Fin.castOrderIso (rfl : 6 = 6)).toEquiv).toMonoidHom)) =
      finSixOuterAut.toMonoidHom := by
  ext σ : 1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_symm,
    Equiv.permCongrHom_coe, permCongr_castOrderIso_rfl, permCongr_castOrderIso_symm_rfl]

/-- *Artin–Lin Homomorphism Theorem* (self-endomorphism form): for `5 ≤ n`, every homomorphism
`φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)` is either abelian, conjugate to `MonoidHom.id _`,
or `n = 6` and `φ` is conjugate to `finSixOuterAut` (transported along `n = 6`). -/
theorem monoidHom_perm_fin_self_classification {n : ℕ} (hn : 5 ≤ n)
    (φ : Perm (Fin n) →* Perm (Fin n)) :
    φ.IsAbelian ∨ MonoidHom.AreConjugate φ (MonoidHom.id _) ∨
      ∃ h6 : n = 6, MonoidHom.AreConjugate φ
        ((Equiv.permCongrHom (Fin.castOrderIso h6).toEquiv).symm.toMonoidHom.comp
          (finSixOuterAut.toMonoidHom.comp
            (Equiv.permCongrHom (Fin.castOrderIso h6).toEquiv).toMonoidHom)) := by
  rcases normal_eq_bot_or_alternating_or_top hn φ.ker with hbot | halt | htop
  · right
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff _).mp hbot
    let α : MulAut (Perm (Fin n)) := MulEquiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
    have hα_to : α.toMonoidHom = φ := rfl
    by_cases hn6 : n = 6
    · subst hn6
      rcases mulAut_fin_six_dichotomy α with ⟨_, g, hg⟩ | ⟨_, _, g, hg⟩
      · left; rw [← hα_to, MonoidHom.areConjugate_id_iff_mem_innerAut]; exact ⟨g, hg⟩
      · right; refine ⟨rfl, ?_⟩
        rw [finSixOuterAut_conj_castOrderIso_rfl]
        refine ⟨(finSixOuterAut g)⁻¹, fun σ ↦ ?_⟩
        have hmul := congrArg (fun (ψ : MulAut (Perm (Fin 6))) ↦ finSixOuterAut (ψ σ)) hg
        simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] at hmul
        change finSixOuterAut σ = (finSixOuterAut g)⁻¹ * φ σ * ((finSixOuterAut g)⁻¹)⁻¹
        have hinv : finSixOuterAut (finSixOuterAut⁻¹ (α σ)) = φ σ := by
          change finSixOuterAut (finSixOuterAut.symm (α σ)) = φ σ
          exact finSixOuterAut.apply_symm_apply (α σ)
        rw [hinv] at hmul
        rw [← hmul]; group
    · left
      rw [← hα_to, MonoidHom.areConjugate_id_iff_mem_innerAut]
      exact conj_surjective_of_five_le_of_ne_six hn hn6 α
  · left; exact isAbelian_of_alternatingGroup_le_ker halt.symm.le
  · left; exact isAbelian_of_alternatingGroup_le_ker (htop ▸ le_top)

/-- *Artin–Lin Homomorphism Theorem*: for `m ≤ n` and `5 ≤ n`, every homomorphism
`φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)` is either abelian, or `n = m` and `φ` is
conjugate to `Equiv.permCongr (Fin.castOrderIso he).toEquiv`, or `n = m = 6` and `φ` is
conjugate to `finSixOuterAut` under the canonical identification. -/
theorem monoidHom_perm_fin_classification {n m : ℕ} (hmn : m ≤ n) (hn : 5 ≤ n)
    (φ : Perm (Fin n) →* Perm (Fin m)) :
    φ.IsAbelian ∨
      ∃ he : n = m,
        (∃ x : Perm (Fin m), ∀ g : Perm (Fin n),
          φ g = x * Equiv.permCongr (Fin.castOrderIso he).toEquiv g * x⁻¹) ∨
        (∃ (hn6 : n = 6) (hm6 : m = 6) (x : Perm (Fin m)), ∀ g : Perm (Fin n),
          φ g = x * Equiv.permCongr (Fin.castOrderIso hm6).toEquiv.symm
            (finSixOuterAut (Equiv.permCongr (Fin.castOrderIso hn6).toEquiv g)) * x⁻¹) := by
  rcases lt_or_eq_of_le hmn with hlt | rfl
  · exact Or.inl (monoidHom_perm_fin_of_lt hlt hn φ)
  · rcases monoidHom_perm_fin_self_classification hn φ with hAb | hId | ⟨h6, hOut⟩
    · exact Or.inl hAb
    · obtain ⟨x, hx⟩ := hId
      refine Or.inr ⟨rfl, Or.inl ⟨x⁻¹, fun g ↦ ?_⟩⟩
      rw [permCongr_castOrderIso_rfl]
      have hxg := congrArg (fun z ↦ x⁻¹ * z * x) (hx g)
      simpa [mul_assoc] using hxg.symm
    · subst h6
      obtain ⟨x, hx⟩ := hOut
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, x⁻¹, fun g ↦ ?_⟩⟩
      rw [permCongr_castOrderIso_rfl, permCongr_castOrderIso_symm_rfl]
      rw [finSixOuterAut_conj_castOrderIso_rfl] at hx
      have hxg' := congrArg (fun z ↦ x⁻¹ * z * x) (hx g)
      simpa [mul_assoc] using hxg'.symm

/-- *Artin–Lin Homomorphism Theorem* for `n ≠ 6`: when `m ≤ n`, `5 ≤ n`, and `n ≠ 6`, every
homomorphism `φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)` is either abelian or `n = m` and `φ`
is conjugate to `Equiv.permCongr (Fin.castOrderIso he).toEquiv`. -/
theorem monoidHom_perm_fin_classification_of_ne_six {n m : ℕ} (hmn : m ≤ n) (hn : 5 ≤ n)
    (hn6 : n ≠ 6) (φ : Perm (Fin n) →* Perm (Fin m)) :
    φ.IsAbelian ∨
      ∃ (he : n = m) (x : Perm (Fin m)), ∀ g : Perm (Fin n),
        φ g = x * Equiv.permCongr (Fin.castOrderIso he).toEquiv g * x⁻¹ := by
  rcases monoidHom_perm_fin_classification hmn hn φ with hAb | ⟨he, hIn | ⟨hn6', _⟩⟩
  · exact Or.inl hAb
  · exact Or.inr ⟨he, hIn⟩
  · exact absurd hn6' hn6

/-- Positive witness for `n = 5`: inner conjugation by `Equiv.swap 0 1` on `Equiv.Perm (Fin 5)`
is nonabelian and conjugate to `MonoidHom.id _`. -/
theorem exists_monoidHom_perm_fin_five_areConjugate_id :
    ∃ φ : Perm (Fin 5) →* Perm (Fin 5),
      ¬ φ.IsAbelian ∧ MonoidHom.AreConjugate φ (MonoidHom.id _) := by
  refine ⟨(MulAut.conj (Equiv.swap (0 : Fin 5) 1)).toMonoidHom, ?_, ?_⟩
  · intro hAb
    have hcomm := (hAb (Equiv.swap 0 1) (Equiv.swap 1 2)).eq
    rw [← map_mul, ← map_mul] at hcomm
    have hc := (MulAut.conj (Equiv.swap (0 : Fin 5) 1)).injective hcomm
    exact absurd (DFunLike.congr_fun hc 0) (by decide)
  · exact (MonoidHom.areConjugate_id_iff_mem_innerAut _).mpr ⟨Equiv.swap 0 1, rfl⟩

/-- Non-inner witness for `n = 6`: `Equiv.Perm.finSixOuterAut` on `Equiv.Perm (Fin 6)` is
neither abelian nor conjugate to `MonoidHom.id _`. -/
theorem exists_monoidHom_perm_fin_six_not_isAbelian_not_areConjugate_id :
    ∃ φ : Perm (Fin 6) →* Perm (Fin 6),
      ¬ φ.IsAbelian ∧ ¬ MonoidHom.AreConjugate φ (MonoidHom.id _) := by
  refine ⟨finSixOuterAut.toMonoidHom, ?_, ?_⟩
  · intro hAb
    have hcomm := (hAb (Equiv.swap 0 1) (Equiv.swap 1 2)).eq
    rw [← map_mul, ← map_mul] at hcomm
    have hc := finSixOuterAut.injective hcomm
    exact absurd (DFunLike.congr_fun hc 0) (by decide)
  · rw [MonoidHom.areConjugate_id_iff_mem_innerAut]
    exact finSixOuterAut_notMem_innerAut

/-- Nontrivial abelian witness `Equiv.Perm (Fin 5) →* Equiv.Perm (Fin 4)`: the sign-induced
homomorphism is abelian and nontrivial. -/
theorem exists_monoidHom_perm_fin_five_four_isAbelian_ne_one :
    ∃ φ : Perm (Fin 5) →* Perm (Fin 4), φ.IsAbelian ∧ φ ≠ 1 := by
  let φ : Perm (Fin 5) →* Perm (Fin 4) :=
    { toFun := fun σ ↦ if sign σ = 1 then 1 else Equiv.swap 0 1
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        simp only [sign_mul]
        rcases Int.units_eq_one_or (sign σ) with hσ | hσ <;>
          rcases Int.units_eq_one_or (sign τ) with hτ | hτ <;> simp [hσ, hτ] }
  refine ⟨φ, fun σ τ ↦ ?_, fun h1 ↦ ?_⟩
  · change Commute (φ σ) (φ τ)
    dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hσ : sign σ = 1 <;> by_cases hτ : sign τ = 1 <;> simp [hσ, hτ]
  · have hswap := DFunLike.congr_fun h1 (Equiv.swap (0 : Fin 5) 1)
    have hneq : φ (Equiv.swap (0 : Fin 5) 1) = Equiv.swap 0 1 := by
      dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
      exact ite_eq_right (by rw [sign_swap (by decide)]; decide)
    rw [hneq] at hswap
    exact absurd (DFunLike.congr_fun hswap 0) (by decide)

end ArtinLin

end Equiv.Perm
