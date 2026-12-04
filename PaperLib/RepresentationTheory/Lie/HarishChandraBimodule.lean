/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Basic
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.CharacteristicRadical
public import PaperLib.RepresentationTheory.Lie.PrimitiveIdeal
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Harish-Chandra Bimodules, Associated Varieties, and Dixmier Algebras

This module develops the filtered-bimodule theory of Harish-Chandra bimodules over
almost-commutative filtered algebras and specializes it to Dixmier algebras over universal
enveloping algebras, proved unconditionally under standard Lean axioms:

1. **Left and right annihilators (`Algebra.Filtration`)**:
   - `Algebra.Filtration.leftAnnihilator` and `Algebra.Filtration.rightAnnihilator`: two-sided
     annihilator ideals of a left `A`-module or right (`Aᵐᵒᵖ`-)module `B`, vanishing on nontrivial
     modules over simple rings and on the regular bimodule `A`.
2. **Compatible and good bimodule filtrations and Harish-Chandra bimodules
   (`Algebra.Filtration`)**:
   - `Algebra.Filtration.IsCompatibleBimoduleFiltration`: exhaustive increasing bimodule
     filtration `Γ` on an `(A, A)`-bimodule `B` compatible with a commutator-degree-`d` algebra
     filtration `F` on `A` (both left and right multiplications add degrees, and the left-right
     commutator `a • b - op a • b` drops degree by `d`).
   - `Algebra.Filtration.IsGoodBimoduleFiltration` and
     `Algebra.Filtration.IsHarishChandraBimodule`: existence of a compatible bimodule filtration
     whose associated graded module is finitely generated over `AssociatedGraded F`, together with
     the regular-bimodule witness `isHarishChandraBimodule_self`.
   - `Algebra.Filtration.bimoduleAssociatedVarietyIdeal` and `Algebra.Filtration.HasFullSupport`:
     the filtration-independent associated variety radical ideal
     `√(Ann_{gr F}(gr Γ))` (`bimoduleAssociatedVarietyIdeal_eq_characteristicRadical`) and the
     full-support predicate (`bimoduleAssociatedVarietyIdeal = nilradical (gr F)`), proved for the
     regular bimodule (`hasFullSupport_self`).
3. **Dixmier algebras (`UniversalEnvelopingAlgebra`)**:
   - `UniversalEnvelopingAlgebra.IsDixmierAlgebra`: an `R`-algebra `A` with an `R`-algebra
     homomorphism `φ : U(L) →ₐ[R] A` such that `A` is a Harish-Chandra `(U(L), U(L))`-bimodule
     with respect to the PBW filtration of `U(L)`.
   - `UniversalEnvelopingAlgebra.isDixmierAlgebra_id`: `(U(L), id)` is a Dixmier algebra.
   - `UniversalEnvelopingAlgebra.DixmierAlgebraEquiv`: `R`-algebra isomorphisms intertwining the
     enveloping structure maps, with `refl`, `symm`, `trans`, and invariance
     `IsDixmierAlgebra.of_equiv`.

## Main definitions

* `Algebra.Filtration.leftAnnihilator`, `Algebra.Filtration.rightAnnihilator`.
* `Algebra.Filtration.IsCompatibleBimoduleFiltration`,
  `Algebra.Filtration.IsGoodBimoduleFiltration`, `Algebra.Filtration.IsHarishChandraBimodule`.
* `Algebra.Filtration.bimoduleAssociatedVarietyIdeal`, `Algebra.Filtration.HasFullSupport`.
* `UniversalEnvelopingAlgebra.IsDixmierAlgebra`, `UniversalEnvelopingAlgebra.DixmierAlgebraEquiv`.

## Main results

* `Algebra.Filtration.leftAnnihilator_eq_bot_of_isSimpleRing`,
  `Algebra.Filtration.rightAnnihilator_eq_bot_of_isSimpleRing`,
  `Algebra.Filtration.leftAnnihilator_self`, `Algebra.Filtration.rightAnnihilator_self`.
* `Algebra.Filtration.isHarishChandraBimodule_self`,
  `Algebra.Filtration.bimoduleAssociatedVarietyIdeal_eq_characteristicRadical`,
  `Algebra.Filtration.hasFullSupport_self`.
* `UniversalEnvelopingAlgebra.isDixmierAlgebra_id`,
  `UniversalEnvelopingAlgebra.IsDixmierAlgebra.of_equiv`.

## References

* [J. Dixmier, *Enveloping Algebras*][dixmier1996] (1996), Graduate Studies in Mathematics,
  vol. 11, American Mathematical Society, doi:10.1090/gsm/011.
* [D. A. Vogan Jr., *Gelfand-Kirillov dimension for Harish-Chandra modules*][vogan1978]
  (1978), Inventiones Mathematicae, doi:10.1007/bf01390063.

## Tags

Harish-Chandra bimodule, Dixmier algebra, associated variety, characteristic radical,
universal enveloping algebra
-/

public section

universe u v w w₁ w₂ w₃

open scoped DirectSum

/-! ### 1. Left and right annihilators of modules and bimodules -/

namespace Algebra.Filtration

section Annihilators

/-- The left annihilator `{a : A | ∀ b : B, a • b = 0}` of a left `A`-module `B`, bundled as a
two-sided ideal of `A`. -/
def leftAnnihilator (A : Type u) (B : Type v) [Ring A] [AddCommGroup B] [Module A B] :
    TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | ∀ b : B, a • b = 0}
    (fun b ↦ zero_smul A b)
    (fun {x y} hx hy b ↦ by rw [add_smul, hx b, hy b, add_zero])
    (fun {x} hx b ↦ by rw [neg_smul, hx b, neg_zero])
    (fun {r x} hx b ↦ by rw [mul_smul, hx b, smul_zero])
    (fun {x r} hx b ↦ by rw [mul_smul, hx (r • b)])

/-- Membership in `Algebra.Filtration.leftAnnihilator A B`. -/
@[simp, grind =]
theorem mem_leftAnnihilator_iff {A : Type u} {B : Type v} [Ring A] [AddCommGroup B] [Module A B]
    (a : A) : a ∈ leftAnnihilator A B ↔ ∀ b : B, a • b = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- Definitional characterization of `Algebra.Filtration.leftAnnihilator` as a carrier set. -/
theorem leftAnnihilator_def (A : Type u) (B : Type v) [Ring A] [AddCommGroup B] [Module A B] :
    (leftAnnihilator A B : Set A) = {a : A | ∀ b : B, a • b = 0} :=
  Set.ext fun a ↦ mem_leftAnnihilator_iff a

/-- The underlying left ideal of `leftAnnihilator A B` equals `Module.annihilator A B`. -/
theorem leftAnnihilator_asIdeal (A : Type u) (B : Type v) [Ring A] [AddCommGroup B] [Module A B] :
    (leftAnnihilator A B).asIdeal = Module.annihilator A B := by
  ext a
  simp only [TwoSidedIdeal.mem_asIdeal, mem_leftAnnihilator_iff, Module.mem_annihilator]

/-- The left annihilator of a nontrivial module is a proper two-sided ideal. -/
theorem leftAnnihilator_ne_top_of_nontrivial (A : Type u) (B : Type v) [Ring A] [AddCommGroup B]
    [Module A B] [Nontrivial B] : leftAnnihilator A B ≠ ⊤ := by
  intro htop
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  have h1 : (1 : A) ∈ leftAnnihilator A B := htop ▸ TwoSidedIdeal.mem_top A
  exact hb (by simpa only [one_smul] using (mem_leftAnnihilator_iff 1).mp h1 b)

/-- Over a simple unital ring `A`, every nontrivial left `A`-module has zero left annihilator. -/
theorem leftAnnihilator_eq_bot_of_isSimpleRing (A : Type u) (B : Type v) [Ring A] [IsSimpleRing A]
    [AddCommGroup B] [Module A B] [Nontrivial B] : leftAnnihilator A B = ⊥ :=
  (eq_bot_or_eq_top (leftAnnihilator A B)).resolve_right
    (leftAnnihilator_ne_top_of_nontrivial A B)

/-- The regular left `A`-module `A` has zero left annihilator. -/
@[simp]
theorem leftAnnihilator_self (A : Type u) [Ring A] : leftAnnihilator A A = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [TwoSidedIdeal.mem_bot]
  simpa only [smul_eq_mul, mul_one] using (mem_leftAnnihilator_iff a).mp ha 1

/-- The right annihilator `{a : A | ∀ b : B, MulOpposite.op a • b = 0}` of a right `A`-module
(i.e. `Aᵐᵒᵖ`-module) `B`, bundled as a two-sided ideal of `A`. -/
def rightAnnihilator (A : Type u) (B : Type v) [Ring A] [AddCommGroup B] [Module Aᵐᵒᵖ B] :
    TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | ∀ b : B, MulOpposite.op a • b = 0}
    (fun b ↦ by rw [MulOpposite.op_zero, zero_smul])
    (fun {x y} hx hy b ↦ by rw [MulOpposite.op_add, add_smul, hx b, hy b, add_zero])
    (fun {x} hx b ↦ by rw [MulOpposite.op_neg, neg_smul, hx b, neg_zero])
    (fun {r x} hx b ↦ by rw [MulOpposite.op_mul, mul_smul, hx (MulOpposite.op r • b)])
    (fun {x r} hx b ↦ by rw [MulOpposite.op_mul, mul_smul, hx b, smul_zero])

/-- Membership in `Algebra.Filtration.rightAnnihilator A B`. -/
@[simp, grind =]
theorem mem_rightAnnihilator_iff {A : Type u} {B : Type v} [Ring A] [AddCommGroup B]
    [Module Aᵐᵒᵖ B] (a : A) :
    a ∈ rightAnnihilator A B ↔ ∀ b : B, MulOpposite.op a • b = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- Definitional characterization of `Algebra.Filtration.rightAnnihilator` as a carrier set. -/
theorem rightAnnihilator_def (A : Type u) (B : Type v) [Ring A] [AddCommGroup B] [Module Aᵐᵒᵖ B] :
    (rightAnnihilator A B : Set A) = {a : A | ∀ b : B, MulOpposite.op a • b = 0} :=
  Set.ext fun a ↦ mem_rightAnnihilator_iff a

/-- The right annihilator of a nontrivial right module is a proper two-sided ideal. -/
theorem rightAnnihilator_ne_top_of_nontrivial (A : Type u) (B : Type v) [Ring A] [AddCommGroup B]
    [Module Aᵐᵒᵖ B] [Nontrivial B] : rightAnnihilator A B ≠ ⊤ := by
  intro htop
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  have h1 : (1 : A) ∈ rightAnnihilator A B := htop ▸ TwoSidedIdeal.mem_top A
  exact hb (by simpa only [MulOpposite.op_one, one_smul] using
    (mem_rightAnnihilator_iff 1).mp h1 b)

/-- Over a simple unital ring `A`, every nontrivial right `A`-module has zero right annihilator. -/
theorem rightAnnihilator_eq_bot_of_isSimpleRing (A : Type u) (B : Type v) [Ring A]
    [IsSimpleRing A] [AddCommGroup B] [Module Aᵐᵒᵖ B] [Nontrivial B] :
    rightAnnihilator A B = ⊥ :=
  (eq_bot_or_eq_top (rightAnnihilator A B)).resolve_right
    (rightAnnihilator_ne_top_of_nontrivial A B)

/-- The regular right `A`-module `A` has zero right annihilator. -/
@[simp]
theorem rightAnnihilator_self (A : Type u) [Ring A] : rightAnnihilator A A = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [TwoSidedIdeal.mem_bot]
  simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] using
    (mem_rightAnnihilator_iff a).mp ha 1

end Annihilators

/-! ### 2. Compatible and good bimodule filtrations and Harish-Chandra bimodules -/

section BimoduleFiltration

variable {R : Type u} {A : Type v}
  [CommRing R] [Ring A] [_root_.Algebra R A]

/-- An `ℕ`-indexed filtration `Γ : ℕ → Submodule R B` on an `(A, A)`-bimodule `B` is a *compatible
bimodule filtration* of commutator degree `d` (`1 ≤ d`) with respect to `F : ℕ → Submodule R A` if
`Γ` is increasing and exhaustive, both the left and right `A`-actions add filtration degrees, and
the left–right commutator `a • b - MulOpposite.op a • b` vanishes below degree `d` and drops degree
by `d` at or above degree `d`. -/
structure IsCompatibleBimoduleFiltration {B : Type w} [AddCommGroup B] [Module R B]
    [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] (F : ℕ → Submodule R A) (d : ℕ)
    (Γ : ℕ → Submodule R B) : Prop where
  /-- The commutator degree is at least `1`. -/
  one_le : 1 ≤ d
  /-- The filtration steps are increasing. -/
  mono : Monotone Γ
  /-- The filtration is exhaustive (`⨆ k, Γ k = ⊤`). -/
  exhaustive : IsExhaustiveModule Γ
  /-- Left scalar multiplication adds filtration degrees. -/
  smul_mem_left : ∀ ⦃i j : ℕ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ F i → b ∈ Γ j → a • b ∈ Γ (i + j)
  /-- Right scalar multiplication adds filtration degrees. -/
  smul_mem_right : ∀ ⦃i j : ℕ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ F i → b ∈ Γ j →
    MulOpposite.op a • b ∈ Γ (i + j)
  /-- Left–right commutators drop filtration degree by `d`. -/
  commutator_mem : ∀ ⦃i j : ℕ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ F i → b ∈ Γ j →
    (i + j < d → a • b - MulOpposite.op a • b = 0) ∧
    (d ≤ i + j → a • b - MulOpposite.op a • b ∈ Γ (i + j - d))

/-- Characterization of `IsCompatibleBimoduleFiltration` as a conjunction of its six axioms. -/
@[grind =]
theorem isCompatibleBimoduleFiltration_iff {B : Type w} [AddCommGroup B] [Module R B]
    [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] (F : ℕ → Submodule R A) (d : ℕ)
    (Γ : ℕ → Submodule R B) :
    IsCompatibleBimoduleFiltration F d Γ ↔
      1 ≤ d ∧ Monotone Γ ∧ IsExhaustiveModule Γ ∧
        (∀ ⦃i j : ℕ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ F i → b ∈ Γ j → a • b ∈ Γ (i + j)) ∧
        (∀ ⦃i j : ℕ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ F i → b ∈ Γ j → MulOpposite.op a • b ∈ Γ (i + j)) ∧
        (∀ ⦃i j : ℕ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ F i → b ∈ Γ j →
          (i + j < d → a • b - MulOpposite.op a • b = 0) ∧
          (d ≤ i + j → a • b - MulOpposite.op a • b ∈ Γ (i + j - d))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Left–right commutator vanishing below total degree `d`. -/
theorem IsCompatibleBimoduleFiltration.commutator_eq_zero_of_lt {B : Type w} [AddCommGroup B]
    [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] {F : ℕ → Submodule R A}
    {d : ℕ} {Γ : ℕ → Submodule R B} (h : IsCompatibleBimoduleFiltration F d Γ)
    {i j : ℕ} {a : A} {b : B} (ha : a ∈ F i) (hb : b ∈ Γ j) (hij : i + j < d) :
    a • b - MulOpposite.op a • b = 0 :=
  (h.commutator_mem ha hb).1 hij

/-- Left–right commutator degree drop at or above total degree `d`. -/
theorem IsCompatibleBimoduleFiltration.commutator_mem_of_le {B : Type w} [AddCommGroup B]
    [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] {F : ℕ → Submodule R A}
    {d : ℕ} {Γ : ℕ → Submodule R B} (h : IsCompatibleBimoduleFiltration F d Γ)
    {i j : ℕ} {a : A} {b : B} (ha : a ∈ F i) (hb : b ∈ Γ j) (hij : d ≤ i + j) :
    a • b - MulOpposite.op a • b ∈ Γ (i + j - d) :=
  (h.commutator_mem ha hb).2 hij

/-- Left–right commutators of a compatible bimodule filtration land in `modulePrev Γ (i + j)`
(so the left and right actions agree on the associated graded module). -/
theorem IsCompatibleBimoduleFiltration.commutator_mem_modulePrev {B : Type w} [AddCommGroup B]
    [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] {F : ℕ → Submodule R A}
    {d : ℕ} {Γ : ℕ → Submodule R B} (h : IsCompatibleBimoduleFiltration F d Γ)
    {i j : ℕ} {a : A} {b : B} (ha : a ∈ F i) (hb : b ∈ Γ j) :
    a • b - MulOpposite.op a • b ∈ modulePrev Γ (i + j) := by
  have hd : 1 ≤ d := h.one_le
  cases hk : i + j with
  | zero =>
    rw [h.commutator_eq_zero_of_lt ha hb (by omega)]
    exact Submodule.zero_mem _
  | succ k =>
    rw [modulePrev_succ]
    by_cases hij : i + j < d
    · rw [h.commutator_eq_zero_of_lt ha hb hij]
      exact Submodule.zero_mem _
    · exact h.mono (by omega : i + j - d ≤ k)
        (h.commutator_mem_of_le ha hb (Nat.le_of_not_lt hij))

/-- A compatible bimodule filtration satisfies `SetLike.GradedSMul F Γ` for the left action. -/
theorem IsCompatibleBimoduleFiltration.gradedSMul {B : Type w} [AddCommGroup B] [Module R B]
    [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] {F : ℕ → Submodule R A} {d : ℕ}
    {Γ : ℕ → Submodule R B} (h : IsCompatibleBimoduleFiltration F d Γ) :
    SetLike.GradedSMul F Γ where
  smul_mem := h.smul_mem_left

/-- A compatible bimodule filtration over `[IsRingFiltration F (prev F)]` satisfies
`IsModuleFiltration F (prev F) Γ (modulePrev Γ)`. -/
theorem IsCompatibleBimoduleFiltration.isModuleFiltration {B : Type w} [AddCommGroup B]
    [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] {F : ℕ → Submodule R A}
    [IsRingFiltration F (prev F)] {d : ℕ} {Γ : ℕ → Submodule R B}
    (h : IsCompatibleBimoduleFiltration F d Γ) :
    IsModuleFiltration F (prev F) Γ (modulePrev Γ) :=
  let _ := h.gradedSMul
  Algebra.Filtration.isModuleFiltration h.mono

/-- A compatible bimodule filtration `Γ` on `B` is a *good bimodule filtration* (of commutator
degree `d`) if `AssociatedGradedModule Γ` is finitely generated over `AssociatedGraded F`. -/
def IsGoodBimoduleFiltration {B : Type w} [AddCommGroup B] [Module R B] [Module A B]
    [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B] (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] (d : ℕ) (Γ : ℕ → Submodule R B) : Prop :=
  ∃ h : IsCompatibleBimoduleFiltration F d Γ,
    let _ := h.isModuleFiltration
    Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ)

/-- Definitional unfolding of `Algebra.Filtration.IsGoodBimoduleFiltration`. -/
theorem isGoodBimoduleFiltration_def {B : Type w} [AddCommGroup B] [Module R B] [Module A B]
    [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B] (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] (d : ℕ) (Γ : ℕ → Submodule R B) :
    IsGoodBimoduleFiltration F d Γ =
      (∃ h : IsCompatibleBimoduleFiltration F d Γ,
        let _ := h.isModuleFiltration
        Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ)) := by
  rfl

/-- Characterization of `Algebra.Filtration.IsGoodBimoduleFiltration`. -/
@[grind =]
theorem isGoodBimoduleFiltration_iff {B : Type w} [AddCommGroup B] [Module R B] [Module A B]
    [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B] (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] (d : ℕ) (Γ : ℕ → Submodule R B) :
    IsGoodBimoduleFiltration F d Γ ↔
      ∃ h : IsCompatibleBimoduleFiltration F d Γ,
        let _ := h.isModuleFiltration
        Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ) := by
  rfl

/-- Extracting the compatibility witness from `IsGoodBimoduleFiltration`. -/
theorem IsGoodBimoduleFiltration.compatible {B : Type w} [AddCommGroup B] [Module R B]
    [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B]
    {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)] {d : ℕ} {Γ : ℕ → Submodule R B}
    (h : IsGoodBimoduleFiltration F d Γ) : IsCompatibleBimoduleFiltration F d Γ :=
  ((isGoodBimoduleFiltration_iff F d Γ).mp h).1

/-- Extracting `IsModuleFiltration` from `IsGoodBimoduleFiltration`. -/
theorem IsGoodBimoduleFiltration.isModuleFiltration {B : Type w} [AddCommGroup B] [Module R B]
    [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B]
    {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)] {d : ℕ} {Γ : ℕ → Submodule R B}
    (h : IsGoodBimoduleFiltration F d Γ) : IsModuleFiltration F (prev F) Γ (modulePrev Γ) :=
  h.compatible.isModuleFiltration

/-- Every good bimodule filtration is a good left `F`-module filtration. -/
theorem IsGoodBimoduleFiltration.isGoodModuleFiltration {B : Type w} [AddCommGroup B] [Module R B]
    [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B]
    {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)] {d : ℕ} {Γ : ℕ → Submodule R B}
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (h : IsGoodBimoduleFiltration F d Γ) : IsGoodModuleFiltration F Γ :=
  (isGoodModuleFiltration_iff F Γ).mpr ⟨h.compatible.exhaustive, h.2⟩

/-- When `[IsModuleFiltration F (prev F) Γ (modulePrev Γ)]` is already available,
`IsGoodBimoduleFiltration F d Γ` is equivalent to compatibility together with
`IsGoodModuleFiltration F Γ`. -/
theorem isGoodBimoduleFiltration_iff_isGoodModuleFiltration {B : Type w} [AddCommGroup B]
    [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B]
    (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] (d : ℕ) (Γ : ℕ → Submodule R B)
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] :
    IsGoodBimoduleFiltration F d Γ ↔
      IsCompatibleBimoduleFiltration F d Γ ∧ IsGoodModuleFiltration F Γ :=
  ⟨fun h ↦ ⟨h.compatible, h.isGoodModuleFiltration⟩,
    fun ⟨hc, hg⟩ ↦ ⟨hc, ((isGoodModuleFiltration_iff F Γ).mp hg).2⟩⟩

/-- An `(A, A)`-bimodule `B` is a *Harish-Chandra bimodule* (of commutator degree `d`) for `(A, F)`
if it admits a good bimodule filtration `Γ`. -/
def IsHarishChandraBimodule (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    (d : ℕ) (B : Type w) [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B]
    [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B] : Prop :=
  ∃ Γ : ℕ → Submodule R B, IsGoodBimoduleFiltration F d Γ

/-- Definitional unfolding of `Algebra.Filtration.IsHarishChandraBimodule`. -/
theorem isHarishChandraBimodule_def (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    (d : ℕ) (B : Type w) [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B]
    [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B] :
    IsHarishChandraBimodule F d B =
      (∃ Γ : ℕ → Submodule R B, IsGoodBimoduleFiltration F d Γ) := by
  rfl

/-- Characterization of `Algebra.Filtration.IsHarishChandraBimodule` as existence of a good
bimodule filtration. -/
@[simp, grind =]
theorem isHarishChandraBimodule_iff (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    (d : ℕ) (B : Type w) [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B]
    [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B] :
    IsHarishChandraBimodule F d B ↔
      ∃ Γ : ℕ → Submodule R B, IsGoodBimoduleFiltration F d Γ := by
  rfl

/-! ### 3. Regular bimodule witness, associated variety ideal, and full support -/

private lemma prev_eq_modulePrev (F : ℕ → Submodule R A) : prev F = modulePrev F := by
  funext n
  cases n with
  | zero => simp
  | succ n => simp

/-- The algebra filtration `F` itself is a compatible bimodule filtration on the regular
`(A, A)`-bimodule `A` whenever `F` is exhaustive and has commutator degree `d`. -/
theorem isCompatibleBimoduleFiltration_self (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsExhaustive F] {d : ℕ} (hd : HasCommutatorDegree F d) :
    IsCompatibleBimoduleFiltration F d F where
  one_le := hd.one_le
  mono := mono F
  exhaustive := ⟨iSup_eq_top_of_isExhaustive F⟩
  smul_mem_left {_ _ _ _} ha hb := SetLike.mul_mem_graded ha hb
  smul_mem_right {_ _ _ _} ha hb := by
    change _ * _ ∈ F _
    rw [Nat.add_comm]
    exact SetLike.mul_mem_graded hb ha
  commutator_mem {_ _ _ _} ha hb :=
    ⟨hd.commutator_eq_zero_of_lt ha hb, hd.commutator_mem_of_le ha hb⟩

/-- On the regular bimodule `(A, F)`, the associated graded module `AssociatedGradedModule F` is
generated over `AssociatedGraded F` by the degree-`0` symbol of `1`. -/
theorem span_singleton_moduleSymbol_one_eq_top (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) F (modulePrev F)] :
    Submodule.span (AssociatedGraded F)
        {moduleSymbol F 0 ⟨1, SetLike.one_mem_graded F⟩} = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun u ↦ ?_
  induction u using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | of n v =>
    obtain ⟨a, rfl⟩ := modulePrincipalSymbol_surjective F n v
    have hsmul : symbol F n a • moduleSymbol F 0 ⟨1, SetLike.one_mem_graded F⟩ =
        moduleSymbol F n a := by
      rw [symbol_smul_moduleSymbol]
      exact moduleSymbol_congr_deg (Nat.add_zero n) _ _ (mul_one a.1)
    rw [← DirectSum.lof_eq_of R, lof_modulePrincipalSymbol, ← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The algebra filtration `F` is a good bimodule filtration on the regular `(A, A)`-bimodule `A`
whenever `F` is exhaustive and has commutator degree `d`. -/
theorem isGoodBimoduleFiltration_self (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsExhaustive F] {d : ℕ} (hd : HasCommutatorDegree F d) :
    IsGoodBimoduleFiltration F d F := by
  refine ⟨isCompatibleBimoduleFiltration_self F hd, ?_⟩
  let _ := (isCompatibleBimoduleFiltration_self F hd).isModuleFiltration
  refine Module.finite_def.mpr ?_
  rw [← span_singleton_moduleSymbol_one_eq_top F]
  exact Submodule.fg_span_singleton _

/-- **Regular bimodule witness**: for any exhaustive ring filtration `F` of commutator degree `d`,
the algebra `A` itself is a Harish-Chandra bimodule over `(A, F)`. -/
theorem isHarishChandraBimodule_self (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsExhaustive F] {d : ℕ} (hd : HasCommutatorDegree F d) :
    IsHarishChandraBimodule F d A :=
  ⟨F, isGoodBimoduleFiltration_self F hd⟩

/-- For the regular bimodule `(A, F)`, the annihilator of `AssociatedGradedModule F` over
`AssociatedGraded F` is `⊥`. -/
theorem annihilator_associatedGradedModule_self_eq_bot (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) F (modulePrev F)] :
    Module.annihilator (AssociatedGraded F) (AssociatedGradedModule F) = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [Submodule.mem_bot]
  ext n
  rw [DirectSum.zero_apply]
  obtain ⟨a, ha⟩ := principalSymbol_surjective F n (s n)
  have h0 := congrArg (fun z : AssociatedGradedModule F ↦ z (n + 0))
    (Module.mem_annihilator.mp hs (moduleSymbol F 0 ⟨1, SetLike.one_mem_graded F⟩))
  rw [smul_moduleSymbol_apply_add, ← ha, gradedModuleSMul_principalSymbol,
    DirectSum.zero_apply, modulePrincipalSymbol_eq_zero_iff] at h0
  have ha_prev : (a : A) ∈ prev F n := by
    rw [prev_eq_modulePrev]
    simpa only [Nat.add_zero, smul_eq_mul, mul_one] using h0
  rw [← ha, principalSymbol_eq_zero_iff]
  exact ha_prev

/-- For an almost-commutative filtration `F`, the characteristic radical of the regular module
`(A, F)` equals the nilradical of `AssociatedGraded F`. -/
theorem characteristicRadical_self_eq_nilradical (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    [IsModuleFiltration F (prev F) F (modulePrev F)] :
    characteristicRadical F F = nilradical (AssociatedGraded F) := by
  rw [characteristicRadical_def, annihilator_associatedGradedModule_self_eq_bot F]
  rfl

/-- The associated variety ideal `J(B) = √(Ann_{gr F}(gr Γ))` of a Harish-Chandra bimodule `B`
over an almost-commutative filtered algebra `(A, F)`, defined via a chosen good bimodule
filtration and proved independent of the choice in
`bimoduleAssociatedVarietyIdeal_eq_characteristicRadical`. -/
noncomputable def bimoduleAssociatedVarietyIdeal (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] (d : ℕ) (B : Type w)
    [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B]
    [IsScalarTower R A B] (hB : IsHarishChandraBimodule F d B) : Ideal (AssociatedGraded F) :=
  let h := (isHarishChandraBimodule_iff F d B).mp hB
  let _ := (Classical.choose_spec h).isModuleFiltration
  characteristicRadical F (Classical.choose h)

/-- Definitional unfolding of `Algebra.Filtration.bimoduleAssociatedVarietyIdeal`. -/
theorem bimoduleAssociatedVarietyIdeal_def (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] (d : ℕ) (B : Type w)
    [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B]
    [IsScalarTower R A B] (hB : IsHarishChandraBimodule F d B) :
    bimoduleAssociatedVarietyIdeal F d B hB =
      let h := (isHarishChandraBimodule_iff F d B).mp hB
      let _ := (Classical.choose_spec h).isModuleFiltration
      characteristicRadical F (Classical.choose h) := by
  rfl

/-- **Filtration-independence of the bimodule associated variety ideal**:
`bimoduleAssociatedVarietyIdeal F d B hB` equals `characteristicRadical F Γ` for every good
bimodule filtration `Γ` of `B`. -/
theorem bimoduleAssociatedVarietyIdeal_eq_characteristicRadical (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] (d : ℕ) {B : Type w}
    [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B]
    [IsScalarTower R A B] (hB : IsHarishChandraBimodule F d B) {Γ : ℕ → Submodule R B}
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (hΓ : IsGoodBimoduleFiltration F d Γ) :
    bimoduleAssociatedVarietyIdeal F d B hB = characteristicRadical F Γ := by
  rw [bimoduleAssociatedVarietyIdeal_def]
  let h := (isHarishChandraBimodule_iff F d B).mp hB
  let _ := (Classical.choose_spec h).isModuleFiltration
  exact characteristicRadical_eq_of_isGoodModuleFiltration
    (Classical.choose_spec h).isGoodModuleFiltration hΓ.isGoodModuleFiltration

/-- The associated variety ideal of a Harish-Chandra bimodule is a radical ideal. -/
theorem bimoduleAssociatedVarietyIdeal_isRadical (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] (d : ℕ) (B : Type w)
    [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B]
    [IsScalarTower R A B] (hB : IsHarishChandraBimodule F d B) :
    (bimoduleAssociatedVarietyIdeal F d B hB).IsRadical := by
  rw [bimoduleAssociatedVarietyIdeal_def]
  let h := (isHarishChandraBimodule_iff F d B).mp hB
  let _ := (Classical.choose_spec h).isModuleFiltration
  rw [characteristicRadical_def]
  exact Ideal.radical_isRadical _

/-- The associated variety ideal of any Harish-Chandra bimodule contains the nilradical of
`AssociatedGraded F`. -/
theorem nilradical_le_bimoduleAssociatedVarietyIdeal (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] (d : ℕ) (B : Type w)
    [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B]
    [IsScalarTower R A B] (hB : IsHarishChandraBimodule F d B) :
    nilradical (AssociatedGraded F) ≤ bimoduleAssociatedVarietyIdeal F d B hB := by
  rw [bimoduleAssociatedVarietyIdeal_def]
  let h := (isHarishChandraBimodule_iff F d B).mp hB
  let _ := (Classical.choose_spec h).isModuleFiltration
  rw [characteristicRadical_def]
  exact Ideal.radical_mono bot_le

/-- A Harish-Chandra bimodule `B` has *full support* if its associated variety ideal equals the
nilradical of `AssociatedGraded F` (equivalently, its support is all of `Spec (gr F)`). -/
def HasFullSupport (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    (d : ℕ) (B : Type w) [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B]
    [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B] (hB : IsHarishChandraBimodule F d B) : Prop :=
  bimoduleAssociatedVarietyIdeal F d B hB = nilradical (AssociatedGraded F)

/-- Definitional unfolding of `Algebra.Filtration.HasFullSupport`. -/
theorem hasFullSupport_def (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    [IsAlmostCommutative F] (d : ℕ) (B : Type w) [AddCommGroup B] [Module R B] [Module A B]
    [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B]
    (hB : IsHarishChandraBimodule F d B) :
    HasFullSupport F d B hB =
      (bimoduleAssociatedVarietyIdeal F d B hB = nilradical (AssociatedGraded F)) := by
  rfl

/-- Characterization of `Algebra.Filtration.HasFullSupport`. -/
@[simp, grind =]
theorem hasFullSupport_iff (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    [IsAlmostCommutative F] (d : ℕ) (B : Type w) [AddCommGroup B] [Module R B] [Module A B]
    [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B]
    (hB : IsHarishChandraBimodule F d B) :
    HasFullSupport F d B hB ↔
      bimoduleAssociatedVarietyIdeal F d B hB = nilradical (AssociatedGraded F) := by
  rfl

/-- `HasFullSupport F d B hB` holds iff `characteristicRadical F Γ = nilradical (gr F)` for any
good bimodule filtration `Γ` of `B`. -/
theorem hasFullSupport_iff_characteristicRadical (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] (d : ℕ) {B : Type w}
    [AddCommGroup B] [Module R B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B]
    [IsScalarTower R A B] (hB : IsHarishChandraBimodule F d B) {Γ : ℕ → Submodule R B}
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (hΓ : IsGoodBimoduleFiltration F d Γ) :
    HasFullSupport F d B hB ↔
      characteristicRadical F Γ = nilradical (AssociatedGraded F) := by
  rw [hasFullSupport_iff, bimoduleAssociatedVarietyIdeal_eq_characteristicRadical F d hB hΓ]

/-- The regular Harish-Chandra bimodule `A` has full support. -/
theorem hasFullSupport_self (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsExhaustive F] {d : ℕ} (hd : HasCommutatorDegree F d) :
    let _ := hd.isAlmostCommutative
    HasFullSupport F d A (isHarishChandraBimodule_self F hd) := by
  let _ := hd.isAlmostCommutative
  let _ := (isCompatibleBimoduleFiltration_self F hd).isModuleFiltration
  rw [hasFullSupport_iff_characteristicRadical F d _ (isGoodBimoduleFiltration_self F hd)]
  exact characteristicRadical_self_eq_nilradical F

end BimoduleFiltration

end Algebra.Filtration

/-! ### 4. Dixmier algebras over universal enveloping algebras -/

namespace UniversalEnvelopingAlgebra

section DixmierAlgebra

open scoped PBWFiltration

/-- Scalar-tower compatibility between `R` and `U(L)` for the left `U(L)`-module action induced
on an `R`-algebra `A` by an `R`-algebra homomorphism `φ : U(L) →ₐ[R] A`. -/
theorem isScalarTower_compHom_of_algHom {R : Type u} {L : Type v} {A : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A) :
    let _ : Module (UniversalEnvelopingAlgebra R L) A := Module.compHom A φ.toRingHom
    IsScalarTower R (UniversalEnvelopingAlgebra R L) A :=
  let _ : Module (UniversalEnvelopingAlgebra R L) A := Module.compHom A φ.toRingHom
  ⟨fun r u a ↦ by
    change φ (r • u) * a = r • (φ u * a)
    rw [map_smul, smul_mul_assoc]⟩

/-- Commutativity of the left and right `U(L)`-actions induced on an `R`-algebra `A` by an
`R`-algebra homomorphism `φ : U(L) →ₐ[R] A`, via associativity of multiplication in `A`. -/
theorem smulCommClass_compHom_of_algHom {R : Type u} {L : Type v} {A : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A) :
    let _ : Module (UniversalEnvelopingAlgebra R L) A := Module.compHom A φ.toRingHom
    let _ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A := Module.compHom A φ.toRingHom.op
    SMulCommClass (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A :=
  let _ : Module (UniversalEnvelopingAlgebra R L) A := Module.compHom A φ.toRingHom
  let _ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A := Module.compHom A φ.toRingHom.op
  ⟨fun u v a ↦ by
    change φ u * (a * φ (MulOpposite.unop v)) = φ u * a * φ (MulOpposite.unop v)
    exact (mul_assoc _ _ _).symm⟩

/-- An `R`-algebra `A` equipped with an `R`-algebra homomorphism
`φ : UniversalEnvelopingAlgebra R L →ₐ[R] A` is a *Dixmier algebra* if `A`, regarded as a
`(U(L), U(L))`-bimodule via `u • a = φ u * a` and `MulOpposite.op u • a = a * φ u`, is a
Harish-Chandra bimodule with respect to the PBW filtration of `U(L)` (of commutator degree `1`). -/
def IsDixmierAlgebra (R : Type u) (L : Type v) (A : Type w)
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A) : Prop :=
  let _ : Module (UniversalEnvelopingAlgebra R L) A := Module.compHom A φ.toRingHom
  let _ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A := Module.compHom A φ.toRingHom.op
  let _ : SMulCommClass (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A :=
    smulCommClass_compHom_of_algHom φ
  let _ : IsScalarTower R (UniversalEnvelopingAlgebra R L) A :=
    isScalarTower_compHom_of_algHom φ
  Algebra.Filtration.IsHarishChandraBimodule
    (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) 1 A

/-- Definitional unfolding of `UniversalEnvelopingAlgebra.IsDixmierAlgebra`. -/
theorem isDixmierAlgebra_def (R : Type u) (L : Type v) (A : Type w)
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A) :
    IsDixmierAlgebra R L A φ =
      (let _ : Module (UniversalEnvelopingAlgebra R L) A := Module.compHom A φ.toRingHom
       let _ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A := Module.compHom A φ.toRingHom.op
       let _ : SMulCommClass (UniversalEnvelopingAlgebra R L)
           (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A :=
         smulCommClass_compHom_of_algHom φ
       let _ : IsScalarTower R (UniversalEnvelopingAlgebra R L) A :=
         isScalarTower_compHom_of_algHom φ
       Algebra.Filtration.IsHarishChandraBimodule
         (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) 1 A) := by
  rfl

/-- Characterization of `UniversalEnvelopingAlgebra.IsDixmierAlgebra` in terms of a good bimodule
filtration on `A` for the bimodule structure induced by `φ`. -/
theorem isDixmierAlgebra_iff (R : Type u) (L : Type v) (A : Type w)
    [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A) :
    IsDixmierAlgebra R L A φ ↔
      let _ : Module (UniversalEnvelopingAlgebra R L) A := Module.compHom A φ.toRingHom
      let _ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A := Module.compHom A φ.toRingHom.op
      let _ : SMulCommClass (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A :=
        smulCommClass_compHom_of_algHom φ
      let _ : IsScalarTower R (UniversalEnvelopingAlgebra R L) A :=
        isScalarTower_compHom_of_algHom φ
      ∃ Γ : ℕ → Submodule R A,
        Algebra.Filtration.IsGoodBimoduleFiltration
          (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) 1 Γ := by
  rfl

/-- The universal enveloping algebra `U(L)` equipped with `AlgHom.id R (U(L))` is a Dixmier
algebra. -/
theorem isDixmierAlgebra_id (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsDixmierAlgebra R L (UniversalEnvelopingAlgebra R L)
      (AlgHom.id R (UniversalEnvelopingAlgebra R L)) := by
  rw [isDixmierAlgebra_def]
  let mR₀ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ (UniversalEnvelopingAlgebra R L) :=
    inferInstance
  have hAux :
      ∀ (mL : Module (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L))
        (mR : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ (UniversalEnvelopingAlgebra R L)),
        mL = Semiring.toModule → mR = mR₀ →
        ∀ (hC : @SMulCommClass (UniversalEnvelopingAlgebra R L)
            (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ (UniversalEnvelopingAlgebra R L)
            mL.toSMul mR.toSMul)
          (hT : @IsScalarTower R (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)
            _ mL.toSMul _),
        @Algebra.Filtration.IsHarishChandraBimodule R (UniversalEnvelopingAlgebra R L) _ _ _
          (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) _ 1
          (UniversalEnvelopingAlgebra R L) _ _ mL mR hC hT := by
    rintro _ _ rfl rfl _ _
    exact Algebra.Filtration.isHarishChandraBimodule_self
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)
      (hasCommutatorDegree_pbwFiltration_one R L)
  exact hAux _ _ (by ext u x; rfl) (by ext u x; rfl) _ _

/-- An equivalence of Dixmier algebras `(A₁, φ₁) ≃ (A₂, φ₂)` is an `R`-algebra isomorphism
`A₁ ≃ₐ[R] A₂` intertwining the structure maps `φ₁` and `φ₂`. -/
structure DixmierAlgebraEquiv {R : Type u} {L : Type v} {A₁ : Type w₁} {A₂ : Type w₂}
    [CommRing R] [LieRing L] [LieAlgebra R L]
    [Ring A₁] [Algebra R A₁] [Ring A₂] [Algebra R A₂]
    (φ₁ : UniversalEnvelopingAlgebra R L →ₐ[R] A₁)
    (φ₂ : UniversalEnvelopingAlgebra R L →ₐ[R] A₂) extends A₁ ≃ₐ[R] A₂ where
  /-- Compatibility of the underlying `R`-algebra isomorphism with the enveloping structure maps. -/
  comm_hom : toAlgEquiv.toAlgHom.comp φ₁ = φ₂

namespace DixmierAlgebraEquiv

variable {R : Type u} {L : Type v} {A₁ : Type w₁} {A₂ : Type w₂} {A₃ : Type w₃}
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [Ring A₁] [Algebra R A₁] [Ring A₂] [Algebra R A₂] [Ring A₃] [Algebra R A₃]
  {φ₁ : UniversalEnvelopingAlgebra R L →ₐ[R] A₁}
  {φ₂ : UniversalEnvelopingAlgebra R L →ₐ[R] A₂}
  {φ₃ : UniversalEnvelopingAlgebra R L →ₐ[R] A₃}

/-- Extensionality for `DixmierAlgebraEquiv`: two equivalences are equal if their underlying
`R`-algebra isomorphisms agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : DixmierAlgebraEquiv φ₁ φ₂} (h : ∀ a : A₁, e₁.toAlgEquiv a = e₂.toAlgEquiv a) :
    e₁ = e₂ := by
  cases e₁; cases e₂
  congr 1
  exact AlgEquiv.ext h

/-- Evaluation of a `DixmierAlgebraEquiv` on the structure map `φ₁`. -/
@[simp, grind =]
theorem map_hom (e : DixmierAlgebraEquiv φ₁ φ₂) (u : UniversalEnvelopingAlgebra R L) :
    e.toAlgEquiv (φ₁ u) = φ₂ u :=
  AlgHom.congr_fun e.comm_hom u

/-- Evaluation of the inverse of a `DixmierAlgebraEquiv` on the structure map `φ₂`. -/
@[simp, grind =]
theorem symm_map_hom (e : DixmierAlgebraEquiv φ₁ φ₂) (u : UniversalEnvelopingAlgebra R L) :
    e.toAlgEquiv.symm (φ₂ u) = φ₁ u := by
  rw [← e.map_hom u, AlgEquiv.symm_apply_apply]

/-- The identity Dixmier algebra equivalence. -/
@[expose]
def refl (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A₁) : DixmierAlgebraEquiv φ φ where
  toAlgEquiv := AlgEquiv.refl
  comm_hom := AlgHom.id_comp φ

/-- The underlying `R`-algebra equivalence of `DixmierAlgebraEquiv.refl` is `AlgEquiv.refl`. -/
@[simp]
theorem toAlgEquiv_refl (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A₁) :
    (refl φ).toAlgEquiv = AlgEquiv.refl := by
  rfl

/-- The inverse of a Dixmier algebra equivalence. -/
@[expose]
def symm (e : DixmierAlgebraEquiv φ₁ φ₂) : DixmierAlgebraEquiv φ₂ φ₁ where
  toAlgEquiv := e.toAlgEquiv.symm
  comm_hom := AlgHom.ext fun u ↦ e.symm_map_hom u

/-- The underlying `R`-algebra equivalence of `e.symm` is `e.toAlgEquiv.symm`. -/
@[simp]
theorem toAlgEquiv_symm (e : DixmierAlgebraEquiv φ₁ φ₂) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm := by
  rfl

/-- Composition of Dixmier algebra equivalences. -/
@[expose]
def trans (e₁ : DixmierAlgebraEquiv φ₁ φ₂) (e₂ : DixmierAlgebraEquiv φ₂ φ₃) :
    DixmierAlgebraEquiv φ₁ φ₃ where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  comm_hom := AlgHom.ext fun u ↦ by
    change e₂.toAlgEquiv (e₁.toAlgEquiv (φ₁ u)) = φ₃ u
    rw [e₁.map_hom, e₂.map_hom]

/-- The underlying `R`-algebra equivalence of `e₁.trans e₂` is
`e₁.toAlgEquiv.trans e₂.toAlgEquiv`. -/
@[simp]
theorem toAlgEquiv_trans (e₁ : DixmierAlgebraEquiv φ₁ φ₂) (e₂ : DixmierAlgebraEquiv φ₂ φ₃) :
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv := by
  rfl

end DixmierAlgebraEquiv

/-- Being a Dixmier algebra is invariant under `DixmierAlgebraEquiv`. -/
theorem IsDixmierAlgebra.of_equiv {R : Type u} {L : Type v} {A₁ : Type w₁} {A₂ : Type w₂}
    [CommRing R] [LieRing L] [LieAlgebra R L]
    [Ring A₁] [Algebra R A₁] [Ring A₂] [Algebra R A₂]
    {φ₁ : UniversalEnvelopingAlgebra R L →ₐ[R] A₁}
    {φ₂ : UniversalEnvelopingAlgebra R L →ₐ[R] A₂}
    (e : DixmierAlgebraEquiv φ₁ φ₂) (h₁ : IsDixmierAlgebra R L A₁ φ₁) :
    IsDixmierAlgebra R L A₂ φ₂ := by
  rw [isDixmierAlgebra_iff] at h₁ ⊢
  let _ : Module (UniversalEnvelopingAlgebra R L) A₁ := Module.compHom A₁ φ₁.toRingHom
  let _ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A₁ := Module.compHom A₁ φ₁.toRingHom.op
  let _ : SMulCommClass (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A₁ :=
    smulCommClass_compHom_of_algHom φ₁
  let _ : IsScalarTower R (UniversalEnvelopingAlgebra R L) A₁ :=
    isScalarTower_compHom_of_algHom φ₁
  let _ : Module (UniversalEnvelopingAlgebra R L) A₂ := Module.compHom A₂ φ₂.toRingHom
  let _ : Module (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A₂ := Module.compHom A₂ φ₂.toRingHom.op
  let _ : SMulCommClass (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ A₂ :=
    smulCommClass_compHom_of_algHom φ₂
  let _ : IsScalarTower R (UniversalEnvelopingAlgebra R L) A₂ :=
    isScalarTower_compHom_of_algHom φ₂
  obtain ⟨Γ₁, hcomp₁, hfin₁⟩ := h₁
  let _ := hcomp₁.isModuleFiltration
  let _ : Algebra.Filtration.IsExhaustiveModule Γ₁ := hcomp₁.exhaustive
  -- Step 1: Promote `e.toAlgEquiv` to a surjective left `U(L)`-linear map.
  let f : A₁ →ₗ[UniversalEnvelopingAlgebra R L] A₂ :=
    { toFun := e.toAlgEquiv
      map_add' := fun x y ↦ map_add e.toAlgEquiv x y
      map_smul' := fun u x ↦ by
        change e.toAlgEquiv (φ₁ u * x) = φ₂ u * e.toAlgEquiv x
        rw [map_mul, e.map_hom] }
  have hf_surj : Function.Surjective f := e.toAlgEquiv.surjective
  -- Step 2: Push `Γ₁` forward along `f` to a compatible bimodule filtration on `A₂`.
  have hcomp₂ : Algebra.Filtration.IsCompatibleBimoduleFiltration
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) 1
      (Algebra.Filtration.pushforwardModuleFiltration Γ₁ f) :=
    { one_le := hcomp₁.one_le
      mono := fun _ _ hmn ↦ by
        rw [Algebra.Filtration.pushforwardModuleFiltration_def,
          Algebra.Filtration.pushforwardModuleFiltration_def]
        exact Submodule.map_mono (hcomp₁.mono hmn)
      exhaustive := Algebra.Filtration.isExhaustiveModule_pushforward_of_surjective Γ₁ hf_surj
      smul_mem_left := fun {_ _ u b} hu hb ↦ by
        rw [Algebra.Filtration.mem_pushforwardModuleFiltration_iff] at hb ⊢
        rcases hb with ⟨a, ha, rfl⟩
        exact ⟨u • a, hcomp₁.smul_mem_left hu ha, f.map_smul u a⟩
      smul_mem_right := fun {_ _ u b} hu hb ↦ by
        rw [Algebra.Filtration.mem_pushforwardModuleFiltration_iff] at hb ⊢
        rcases hb with ⟨a, ha, rfl⟩
        refine ⟨MulOpposite.op u • a, hcomp₁.smul_mem_right hu ha, ?_⟩
        change e.toAlgEquiv (a * φ₁ u) = e.toAlgEquiv a * φ₂ u
        rw [map_mul, e.map_hom]
      commutator_mem := fun {_ _ u b} hu hb ↦ by
        rw [Algebra.Filtration.mem_pushforwardModuleFiltration_iff] at hb
        rcases hb with ⟨a, ha, rfl⟩
        have hcomm : u • f a - MulOpposite.op u • f a =
            f (u • a - MulOpposite.op u • a) := by
          change φ₂ u * e.toAlgEquiv a - e.toAlgEquiv a * φ₂ u =
            e.toAlgEquiv (φ₁ u * a - a * φ₁ u)
          rw [map_sub, map_mul, map_mul, e.map_hom]
        rw [hcomm]
        exact ⟨fun hlt ↦ by rw [(hcomp₁.commutator_mem hu ha).1 hlt, map_zero],
          fun hle ↦ (Algebra.Filtration.mem_pushforwardModuleFiltration_iff Γ₁ f _ _).mpr
            ⟨u • a - MulOpposite.op u • a, (hcomp₁.commutator_mem hu ha).2 hle, rfl⟩⟩ }
  -- Step 3: Show `mapAssociatedGradedModule` is surjective to transfer finite generation.
  refine ⟨Algebra.Filtration.pushforwardModuleFiltration Γ₁ f, hcomp₂, ?_⟩
  let _ := hcomp₂.isModuleFiltration
  have hmap_surj : Function.Surjective
      (Algebra.Filtration.mapAssociatedGradedModule
        (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)
        (Algebra.Filtration.isFilteredLinearMap_pushforward Γ₁ f)) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add p q hp hq =>
      rcases hp with ⟨x₁, rfl⟩; rcases hq with ⟨x₂, rfl⟩
      exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩
    | of n v =>
      obtain ⟨⟨b, hb⟩, rfl⟩ := Algebra.Filtration.modulePrincipalSymbol_surjective
        (Algebra.Filtration.pushforwardModuleFiltration Γ₁ f) n v
      rw [Algebra.Filtration.mem_pushforwardModuleFiltration_iff] at hb
      rcases hb with ⟨a, ha, rfl⟩
      refine ⟨Algebra.Filtration.moduleSymbol Γ₁ n ⟨a, ha⟩, ?_⟩
      rw [Algebra.Filtration.mapAssociatedGradedModule_moduleSymbol,
        Algebra.Filtration.moduleSymbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
  exact Module.Finite.of_surjective _ hmap_surj

end DixmierAlgebra

end UniversalEnvelopingAlgebra
