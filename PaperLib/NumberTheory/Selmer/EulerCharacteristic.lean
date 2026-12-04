module

public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import PaperLib.NumberTheory.Selmer.GreenbergComparison
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.LocalRing.Quotient
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.GroupTheory.Index.Exact
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Exact-Sequence Cardinality, Herbrand Euler Characteristics, and Iwasawa Control Formulas

This module develops module-theoretic cardinality laws, Herbrand `x`-Euler characteristics, and
Iwasawa specialization formulas for Selmer control theorems and Greenberg's Euler characteristic
formula:
1. Short, five-term, and six-term exact-sequence cardinality formulas, the `3 × 2` Greenberg
   control diagram via the Snake Lemma, and Greenberg's image-subobject kernel comparison.
2. Herbrand `x`-Euler characteristics `HasFiniteEulerChar` and `eulerChar` over commutative rings,
   short exact sequence and product multiplicativity, finite-module triviality, and invariance
   under maps with finite kernel/cokernel and pseudo-isomorphisms.
3. Cyclic power-series quotients `O⟦X⟧ ⧸ (f)`, principal-quotient cardinality multiplicativity,
   and Greenberg's Iwasawa Euler characteristic formula in comparison, `charIdeal`, and DVR forms.
4. Rank-1 specialization non-torsion and rank-1 criteria for modules over `O⟦X⟧`, together with
   concrete `[Nontrivial]` witnesses over `ℤ⟦X⟧`.

## Main declarations

* `NumberTheory.natCard_eq_mul_of_exact`, `NumberTheory.finite_iff_of_exact`,
  `NumberTheory.natCard_mul_card_mul_card_of_exact₅`,
  `NumberTheory.natCard_mul_card_mul_card_of_exact₆`, `NumberTheory.snakeDelta`,
  `NumberTheory.snake_sixTerm_exact`, `NumberTheory.natCard_ker_mul_coker_of_control_diagram`,
  `NumberTheory.natCard_mul_ker_eq_of_control_diagram_of_surjective`,
  `NumberTheory.greenberg_fiveTerm_exact`,
  `NumberTheory.natCard_ker_domRestrict_mul_quot_of_linearMap`
* `NumberTheory.range_lsmul_eq_span_smul_top`, `NumberTheory.HasFiniteEulerChar`,
  `NumberTheory.eulerChar`, `NumberTheory.HasFiniteEulerChar.of_exact`,
  `NumberTheory.natCard_coker_lsmul_mul_ker_of_exact`, `NumberTheory.eulerChar_of_exact`,
  `NumberTheory.eulerChar_of_finite`, `NumberTheory.eulerChar_eq_of_finite_ker_of_finite_coker`,
  `NumberTheory.eulerChar_eq_of_isPseudoIsomorphism`,
  `NumberTheory.eulerChar_eq_of_isPseudoIsomorphism_local`
* `NumberTheory.ker_lsmul_X_quotient_span_eq_bot`, `NumberTheory.cokerLsmulXQuotientSpanEquiv`,
  `NumberTheory.eulerChar_X_quotient_span`, `NumberTheory.natCard_quotient_span_mul`,
  `NumberTheory.natCard_quotient_span_prod`, `NumberTheory.greenberg_eulerChar_of_finite_ker_coker`,
  `NumberTheory.greenberg_natCard_coker_lsmul_X_of_finite_ker_coker`,
  `NumberTheory.greenberg_eulerChar_of_charIdeal_eq`,
  `NumberTheory.greenberg_natCard_coker_lsmul_X_of_charIdeal_eq`,
  `NumberTheory.greenberg_eulerChar_of_dvr`
* `NumberTheory.rankOneSpecializationMap`, `NumberTheory.not_isTorsion_coker_lsmul_X_of_isTorsion`,
  `NumberTheory.rank_coker_lsmul_X_eq_one_of_isTorsion`,
  `NumberTheory.finrank_tensorProduct_coker_lsmul_X_eq_one_of_isTorsion`,
  `NumberTheory.not_isTorsion_coker_lsmul_X_of_finite`,
  `NumberTheory.rank_coker_lsmul_X_eq_one_of_finite`,
  `NumberTheory.finrank_tensorProduct_coker_lsmul_X_eq_one_of_finite`
* `NumberTheory.exists_nontrivial_eulerChar_powerSeries_int`,
  `NumberTheory.exists_nontrivial_eulerChar_failure_powerSeries_int`,
  `NumberTheory.exists_nontrivial_rankOneSpecialization_int`
-/

@[expose] public section

open scoped Pointwise PowerSeries TensorProduct

namespace NumberTheory

section ExactCardinality

section ShortExact

variable {R A B C : Type*} [Semiring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Cardinality multiplicativity along a short exact sequence `0 → A → B → C → 0` of `R`-modules:
`Nat.card B = Nat.card A * Nat.card C` (with infinite types contributing `0`). -/
theorem natCard_eq_mul_of_exact {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Nat.card B = Nat.card A * Nat.card C := by
  have hrange : Nat.card (LinearMap.range g) = Nat.card C := by
    rw [LinearMap.range_eq_top.mpr hg]
    exact Nat.card_congr (Submodule.topEquiv (R := R) (M := C)).toEquiv
  have hker : Nat.card (LinearMap.ker g) = Nat.card A := by
    rw [hfg.linearMap_ker_eq]
    exact Nat.card_congr (LinearEquiv.ofInjective f hf).symm.toEquiv
  rw [LinearMap.card_eq_card_range_mul_card_ker g, hrange, hker, mul_comm]

/-- In a short exact sequence `0 → A → B → C → 0` of `R`-modules, the middle term `B` is finite
if and only if both outer terms `A` and `C` are finite. -/
theorem finite_iff_of_exact {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Finite B ↔ Finite A ∧ Finite C :=
  ⟨fun _ ↦ ⟨Finite.of_injective f hf, Finite.of_surjective g hg⟩, fun ⟨_, _⟩ ↦ hfg.finite⟩

end ShortExact

section FiveSixTerm

variable {R A₀ A₁ A₂ A₃ A₄ A₅ : Type*} [Semiring R]
  [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
  [AddCommGroup A₄] [Module R A₄] [AddCommGroup A₅] [Module R A₅]

/-- Alternating cardinality product formula along a six-term exact sequence
`0 → A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → 0` of `R`-modules:
`Nat.card A₀ * Nat.card A₂ * Nat.card A₄ = Nat.card A₁ * Nat.card A₃ * Nat.card A₅`. -/
theorem natCard_mul_card_mul_card_of_exact₆
    (f₀ : A₀ →ₗ[R] A₁) (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃)
    (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
    (h₀ : Function.Injective f₀) (h₁ : Function.Exact f₀ f₁) (h₂ : Function.Exact f₁ f₂)
    (h₃ : Function.Exact f₂ f₃) (h₄ : Function.Exact f₃ f₄) (h₅ : Function.Surjective f₄) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ = Nat.card A₁ * Nat.card A₃ * Nat.card A₅ :=
  AddMonoidHom.card_mul_card_mul_card_of_exact
    f₀.toAddMonoidHom f₁.toAddMonoidHom f₂.toAddMonoidHom f₃.toAddMonoidHom f₄.toAddMonoidHom
    h₀ h₁.addMonoidHom_ker_eq.symm h₂.addMonoidHom_ker_eq.symm
    h₃.addMonoidHom_ker_eq.symm h₄.addMonoidHom_ker_eq.symm h₅

/-- Alternating cardinality product formula along a five-term exact sequence
`0 → A₀ → A₁ → A₂ → A₃ → A₄ → 0` of `R`-modules:
`Nat.card A₀ * Nat.card A₂ * Nat.card A₄ = Nat.card A₁ * Nat.card A₃`. -/
theorem natCard_mul_card_mul_card_of_exact₅
    (f₀ : A₀ →ₗ[R] A₁) (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄)
    (h₀ : Function.Injective f₀) (h₁ : Function.Exact f₀ f₁) (h₂ : Function.Exact f₁ f₂)
    (h₃ : Function.Exact f₂ f₃) (h₄ : Function.Surjective f₃) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ = Nat.card A₁ * Nat.card A₃ := by
  simpa using natCard_mul_card_mul_card_of_exact₆ f₀ f₁ f₂ f₃ (0 : A₄ →ₗ[R] PUnit.{1})
    h₀ h₁ h₂ h₃ ((LinearMap.exact_zero_iff_surjective PUnit.{1} f₃).mpr h₄)
    (Function.surjective_to_subsingleton _)

end FiveSixTerm

section ControlDiagram

variable {R A₁ B₁ P₁ A₂ B₂ P₂ : Type*} [CommRing R]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁] [AddCommGroup P₁] [Module R P₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂] [AddCommGroup P₂] [Module R P₂]
  {i₁ : A₁ →ₗ[R] B₁} {p₁ : B₁ →ₗ[R] P₁}
  {i₂ : A₂ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] P₂}
  {r : A₁ →ₗ[R] A₂} {s : B₁ →ₗ[R] B₂} {t : P₁ →ₗ[R] P₂}

/-- The Snake Lemma connecting homomorphism `ker t →ₗ[R] A₂ ⧸ range r` attached to a `3 × 2`
commutative control diagram with exact rows `0 → A₁ → B₁ → P₁ → 0` and
`0 → A₂ → B₂ → P₂ → 0`. -/
noncomputable def snakeDelta
    (hi₂ : Function.Injective i₂) (hp₁ : Function.Surjective p₁)
    (hrow₁ : Function.Exact i₁ p₁) (hrow₂ : Function.Exact i₂ p₂)
    (hs₁ : s ∘ₗ i₁ = i₂ ∘ₗ r) (ht₁ : t ∘ₗ p₁ = p₂ ∘ₗ s) :
    LinearMap.ker t →ₗ[R] (A₂ ⧸ LinearMap.range r) :=
  SnakeLemma.δ' r s t i₁ p₁ hrow₁ i₂ p₂ hrow₂ hs₁.symm ht₁.symm
    (LinearMap.ker t).subtype (LinearMap.exact_subtype_ker_map t)
    (LinearMap.range r).mkQ (LinearMap.exact_map_mkQ_range r) hp₁ hi₂

/-- Characterization of `snakeDelta`: if `p₁ b = x` and `i₂ a = s b`, then `snakeDelta x` is the
class of `a` modulo `range r`. -/
theorem snakeDelta_eq
    (hi₂ : Function.Injective i₂) (hp₁ : Function.Surjective p₁)
    (hrow₁ : Function.Exact i₁ p₁) (hrow₂ : Function.Exact i₂ p₂)
    (hs₁ : s ∘ₗ i₁ = i₂ ∘ₗ r) (ht₁ : t ∘ₗ p₁ = p₂ ∘ₗ s)
    (x : LinearMap.ker t) {b : B₁} (hb : p₁ b = x) {a : A₂} (ha : i₂ a = s b) :
    snakeDelta hi₂ hp₁ hrow₁ hrow₂ hs₁ ht₁ x = Submodule.Quotient.mk a :=
  SnakeLemma.δ'_eq r s t i₁ p₁ hrow₁ i₂ p₂ hrow₂ hs₁.symm ht₁.symm
    (LinearMap.ker t).subtype (LinearMap.exact_subtype_ker_map t)
    (LinearMap.range r).mkQ (LinearMap.exact_map_mkQ_range r) hp₁ hi₂ x b hb a ha

/-- The six-term kernel–cokernel exact sequence of the Snake Lemma for a `3 × 2` commutative
control diagram:
`0 → ker r → ker s → ker t → (A₂ ⧸ range r) → (B₂ ⧸ range s) → (P₂ ⧸ range t) → 0`. -/
theorem snake_sixTerm_exact
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁) (hrow₁ : Function.Exact i₁ p₁)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂) (hrow₂ : Function.Exact i₂ p₂)
    (hs₁ : s ∘ₗ i₁ = i₂ ∘ₗ r) (ht₁ : t ∘ₗ p₁ = p₂ ∘ₗ s) :
    let f₀ : LinearMap.ker r →ₗ[R] LinearMap.ker s :=
      i₁.restrict fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        simpa [hx] using LinearMap.congr_fun hs₁ x
    let f₁ : LinearMap.ker s →ₗ[R] LinearMap.ker t :=
      p₁.restrict fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        simpa [hx] using LinearMap.congr_fun ht₁ x
    let δ := snakeDelta hi₂ hp₁ hrow₁ hrow₂ hs₁ ht₁
    let g₀ : (A₂ ⧸ LinearMap.range r) →ₗ[R] (B₂ ⧸ LinearMap.range s) :=
      (LinearMap.range r).mapQ (LinearMap.range s) i₂ fun _ ⟨x, hx⟩ ↦ by
        subst hx; exact ⟨i₁ x, LinearMap.congr_fun hs₁ x⟩
    let g₁ : (B₂ ⧸ LinearMap.range s) →ₗ[R] (P₂ ⧸ LinearMap.range t) :=
      (LinearMap.range s).mapQ (LinearMap.range t) p₂ fun _ ⟨x, hx⟩ ↦ by
        subst hx; exact ⟨p₁ x, LinearMap.congr_fun ht₁ x⟩
    Function.Injective f₀ ∧ Function.Exact f₀ f₁ ∧ Function.Exact f₁ δ ∧
      Function.Exact δ g₀ ∧ Function.Exact g₀ g₁ ∧ Function.Surjective g₁ := by
  intro f₀ f₁ δ g₀ g₁
  refine ⟨fun x y hxy ↦ Subtype.ext (hi₁ (congrArg Subtype.val hxy)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ Subtype.ext (ha ▸ hrow₁.apply_apply_eq_zero a.1)⟩
    obtain ⟨a, ha⟩ := (hrow₁ x.1).mp (congrArg Subtype.val hx)
    refine ⟨⟨a, hi₂ ?_⟩, Subtype.ext ha⟩
    have hcomp := LinearMap.congr_fun hs₁ a
    simp only [LinearMap.comp_apply, ha] at hcomp
    rw [← hcomp, LinearMap.mem_ker.mp x.2, map_zero]
  · exact SnakeLemma.exact_δ'_right r s t i₁ p₁ hrow₁ i₂ p₂ hrow₂ hs₁.symm ht₁.symm
      (LinearMap.ker s).subtype (LinearMap.exact_subtype_ker_map s)
      (LinearMap.ker t).subtype (LinearMap.exact_subtype_ker_map t)
      (LinearMap.range r).mkQ (LinearMap.exact_map_mkQ_range r)
      hp₁ hi₂ f₁ rfl (LinearMap.ker t).injective_subtype
  · exact SnakeLemma.exact_δ'_left r s t i₁ p₁ hrow₁ i₂ p₂ hrow₂ hs₁.symm ht₁.symm
      (LinearMap.ker t).subtype (LinearMap.exact_subtype_ker_map t)
      (LinearMap.range r).mkQ (LinearMap.exact_map_mkQ_range r)
      (LinearMap.range s).mkQ (LinearMap.exact_map_mkQ_range s)
      hp₁ hi₂ g₀ (by ext; rfl) (LinearMap.range r).mkQ_surjective
  · intro q
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨fun hq ↦ ?_, fun ⟨q', hq'⟩ ↦ ?_⟩
    · change Submodule.Quotient.mk (p₂ b) = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hq
      rcases hq with ⟨p, hp⟩
      obtain ⟨b₁, rfl⟩ := hp₁ p
      have hp₂_eq : p₂ (b - s b₁) = 0 := by
        have hcomp := LinearMap.congr_fun ht₁ b₁
        simp only [LinearMap.comp_apply] at hcomp
        rw [map_sub, ← hcomp, hp, sub_self]
      obtain ⟨a, ha⟩ := (hrow₂ (b - s b₁)).mp hp₂_eq
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      change Submodule.Quotient.mk (i₂ a) = Submodule.Quotient.mk b
      rw [ha, Submodule.Quotient.eq]
      exact ⟨-b₁, by simp [sub_eq_add_neg]⟩
    · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q'
      rw [← hq']
      change Submodule.Quotient.mk (p₂ (i₂ a)) = 0
      rw [hrow₂.apply_apply_eq_zero a, Submodule.Quotient.mk_zero]
  · intro q
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨b, rfl⟩ := hp₂ p
    exact ⟨Submodule.Quotient.mk b, rfl⟩

/-- General cardinality identity for a `3 × 2` commutative control diagram with exact rows
`0 → A₁ → B₁ → P₁ → 0` and `0 → A₂ → B₂ → P₂ → 0`, without requiring `s` to be surjective or any
finiteness assumptions:
`#A₁ * #(ker t) * #(B₂ ⧸ range s) = #A₂ * #(ker s) * #(P₂ ⧸ range t)`. -/
theorem natCard_ker_mul_coker_of_control_diagram
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁) (hrow₁ : Function.Exact i₁ p₁)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂) (hrow₂ : Function.Exact i₂ p₂)
    (hs₁ : s ∘ₗ i₁ = i₂ ∘ₗ r) (ht₁ : t ∘ₗ p₁ = p₂ ∘ₗ s) :
    Nat.card A₁ * Nat.card (LinearMap.ker t) * Nat.card (B₂ ⧸ LinearMap.range s) =
      Nat.card A₂ * Nat.card (LinearMap.ker s) * Nat.card (P₂ ⧸ LinearMap.range t) := by
  rcases snake_sixTerm_exact hi₁ hp₁ hrow₁ hi₂ hp₂ hrow₂ hs₁ ht₁ with ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
  have hsnake := natCard_mul_card_mul_card_of_exact₆ _ _ _ _ _ h₀ h₁ h₂ h₃ h₄ h₅
  calc
    Nat.card A₁ * Nat.card (LinearMap.ker t) * Nat.card (B₂ ⧸ LinearMap.range s)
      = Nat.card (LinearMap.range r) *
          (Nat.card (LinearMap.ker r) * Nat.card (LinearMap.ker t) *
            Nat.card (B₂ ⧸ LinearMap.range s)) := by
        rw [LinearMap.card_eq_card_range_mul_card_ker r]; ring
    _ = Nat.card (LinearMap.range r) *
          (Nat.card (LinearMap.ker s) * Nat.card (A₂ ⧸ LinearMap.range r) *
            Nat.card (P₂ ⧸ LinearMap.range t)) := by rw [hsnake]
    _ = Nat.card A₂ * Nat.card (LinearMap.ker s) * Nat.card (P₂ ⧸ LinearMap.range t) := by
        rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range r)]; ring

/-- Specialization of `natCard_ker_mul_coker_of_control_diagram` when the middle vertical map `s`
is surjective: `Nat.card A₁ * Nat.card (LinearMap.ker t) = Nat.card A₂ * Nat.card (LinearMap.ker s)`
(holding unconditionally for `Nat.card`, and in particular when all four terms are finite). -/
theorem natCard_mul_ker_eq_of_control_diagram_of_surjective
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁) (hrow₁ : Function.Exact i₁ p₁)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂) (hrow₂ : Function.Exact i₂ p₂)
    (hs₁ : s ∘ₗ i₁ = i₂ ∘ₗ r) (ht₁ : t ∘ₗ p₁ = p₂ ∘ₗ s) (hs : Function.Surjective s) :
    Nat.card A₁ * Nat.card (LinearMap.ker t) = Nat.card A₂ * Nat.card (LinearMap.ker s) := by
  have ht : Function.Surjective t := by
    have hcomp : Function.Surjective (t ∘ₗ p₁) := ht₁ ▸ hp₂.comp hs
    rw [LinearMap.coe_comp] at hcomp
    exact hcomp.of_comp
  have := Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hs)
  have := Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr ht)
  simpa [Nat.card_unique] using
    natCard_ker_mul_coker_of_control_diagram hi₁ hp₁ hrow₁ hi₂ hp₂ hrow₂ hs₁ ht₁

end ControlDiagram

section GreenbergImageComparison

variable {R P₁ P₂ : Type*} [Ring R]
  [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]

/-- **Greenberg image-subobject five-term exact sequence**: given `f : P₁ →ₗ[R] P₂` and a
submodule `G₁ ≤ P₁`, with composition `τ := f ∘ₗ G₁.subtype` (equal to `f.domRestrict G₁`), the
sequence `0 → ker τ → ker f → P₁ ⧸ G₁ → P₂ ⧸ range τ → P₂ ⧸ range f → 0` is exact. -/
theorem greenberg_fiveTerm_exact (f : P₁ →ₗ[R] P₂) (G₁ : Submodule R P₁) :
    let τ : G₁ →ₗ[R] P₂ := f ∘ₗ G₁.subtype
    let eQ : (P₁ ⧸ LinearMap.range G₁.subtype) ≃ₗ[R] (P₁ ⧸ G₁) :=
      Submodule.quotEquivOfEq (LinearMap.range G₁.subtype) G₁ G₁.range_subtype
    let u₀ : LinearMap.ker τ →ₗ[R] LinearMap.ker f := G₁.subtype.kerCompToKer f
    let u₁ : LinearMap.ker f →ₗ[R] (P₁ ⧸ G₁) := eQ.toLinearMap ∘ₗ G₁.subtype.kerToCoker f
    let u₂ : (P₁ ⧸ G₁) →ₗ[R] (P₂ ⧸ LinearMap.range τ) :=
      (G₁.subtype.cokerToCokerComp f) ∘ₗ eQ.symm.toLinearMap
    let u₃ : (P₂ ⧸ LinearMap.range τ) →ₗ[R] (P₂ ⧸ LinearMap.range f) :=
      Submodule.factor (LinearMap.range_comp_le_range G₁.subtype f)
    Function.Injective u₀ ∧ Function.Exact u₀ u₁ ∧ Function.Exact u₁ u₂ ∧
      Function.Exact u₂ u₃ ∧ Function.Surjective u₃ := by
  intro τ eQ u₀ u₁ u₂ u₃
  have h₀ : Function.Injective u₀ := fun x y hxy ↦ by
    have hval : (G₁.subtype.kerCompToKer f x : P₁) = (G₁.subtype.kerCompToKer f y : P₁) :=
      congrArg Subtype.val hxy
    rw [LinearMap.coe_kerCompToKer_apply, LinearMap.coe_kerCompToKer_apply] at hval
    exact Subtype.ext (Subtype.ext hval)
  have h₁ : Function.Exact u₀ u₁ := fun x ↦
    ⟨fun hx ↦ (G₁.subtype.exact_kerCompToKer_kerToCoker f x).mp
        (eQ.injective (by simpa [u₁] using hx)),
      fun ⟨y, hy⟩ ↦ by
        rw [← hy]; simp only [u₁, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [(G₁.subtype.exact_kerCompToKer_kerToCoker f (u₀ y)).mpr ⟨y, rfl⟩, map_zero]⟩
  have h₂ : Function.Exact u₁ u₂ := fun q ↦ by
    simp only [u₁, u₂, LinearMap.comp_apply, LinearEquiv.coe_coe, Set.mem_range]
    exact ⟨fun hq ↦ by
        obtain ⟨x, hx⟩ := (G₁.subtype.exact_kerToCoker_cokerToCokerComp f (eQ.symm q)).mp hq
        exact ⟨x, eQ.eq_symm_apply.mp hx⟩,
      fun ⟨x, hx⟩ ↦ by
        rw [← hx, eQ.symm_apply_apply]
        exact (G₁.subtype.exact_kerToCoker_cokerToCokerComp f _).mpr ⟨x, rfl⟩⟩
  have h₃ : Function.Exact u₂ u₃ := fun y ↦
    ⟨fun hy ↦ by
        obtain ⟨w, hw⟩ := (G₁.subtype.exact_cokerToCokerComp_factor f y).mp hy
        exact ⟨eQ w, by simp [u₂, hw]⟩,
      fun ⟨q, hq⟩ ↦ by
        rw [← hq]; exact (G₁.subtype.exact_cokerToCokerComp_factor f _).mpr ⟨eQ.symm q, rfl⟩⟩
  exact ⟨h₀, h₁, h₂, h₃, Submodule.factor_surjective _⟩

/-- **Greenberg image-subobject kernel comparison** (cardinality form): for `f : P₁ →ₗ[R] P₂` and
`G₁ ≤ P₁`, writing `τ := f.domRestrict G₁`,
`#(ker τ) * #(P₁ ⧸ G₁) * #(P₂ ⧸ range f) = #(ker f) * #(P₂ ⧸ range τ)`. -/
theorem natCard_ker_domRestrict_mul_quot_of_linearMap (f : P₁ →ₗ[R] P₂) (G₁ : Submodule R P₁) :
    Nat.card (LinearMap.ker (f.domRestrict G₁)) * Nat.card (P₁ ⧸ G₁) *
        Nat.card (P₂ ⧸ LinearMap.range f) =
      Nat.card (LinearMap.ker f) * Nat.card (P₂ ⧸ LinearMap.range (f.domRestrict G₁)) := by
  have hdom : f.domRestrict G₁ = f ∘ₗ G₁.subtype := LinearMap.ext fun _ ↦ rfl
  rw [hdom]
  rcases greenberg_fiveTerm_exact f G₁ with ⟨h₀, h₁, h₂, h₃, h₄⟩
  exact natCard_mul_card_mul_card_of_exact₅ _ _ _ _ h₀ h₁ h₂ h₃ h₄

end GreenbergImageComparison

end ExactCardinality

section EulerCharacteristic

variable {R : Type*} [CommRing R]

/-- The range of left scalar multiplication by `x : R` on `M` equals
`Ideal.span {x} • (⊤ : Submodule R M)`. -/
@[simp]
theorem range_lsmul_eq_span_smul_top (x : R) (M : Type*) [AddCommGroup M] [Module R M] :
    LinearMap.range (LinearMap.lsmul R M x) = Ideal.span {x} • (⊤ : Submodule R M) := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def, Submodule.map_top]
  rfl

/-- The range of left scalar multiplication by `x : R` on `M` equals `x • (⊤ : Submodule R M)`. -/
theorem range_lsmul_eq_smul_top (x : R) (M : Type*) [AddCommGroup M] [Module R M] :
    LinearMap.range (LinearMap.lsmul R M x) = x • (⊤ : Submodule R M) := by
  rw [range_lsmul_eq_span_smul_top, Submodule.ideal_span_singleton_smul]

/-- An `R`-module `M` has finite `x`-Euler characteristic if both the kernel and the cokernel of
left scalar multiplication by `x` on `M` are finite. -/
def HasFiniteEulerChar (x : R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  Finite (LinearMap.ker (LinearMap.lsmul R M x)) ∧
    Finite (M ⧸ LinearMap.range (LinearMap.lsmul R M x))

/-- Definitional characterization of `HasFiniteEulerChar x M`. -/
theorem hasFiniteEulerChar_def (x : R) (M : Type*) [AddCommGroup M] [Module R M] :
    HasFiniteEulerChar x M ↔
      Finite (LinearMap.ker (LinearMap.lsmul R M x)) ∧
        Finite (M ⧸ LinearMap.range (LinearMap.lsmul R M x)) :=
  Iff.rfl

/-- `HasFiniteEulerChar x M` holds if and only if both `ker (lsmul R M x)` and
`M ⧸ range (lsmul R M x)` are finite. -/
@[simp, grind =]
theorem hasFiniteEulerChar_iff {x : R} {M : Type*} [AddCommGroup M] [Module R M] :
    HasFiniteEulerChar x M ↔
      Finite (LinearMap.ker (LinearMap.lsmul R M x)) ∧
        Finite (M ⧸ LinearMap.range (LinearMap.lsmul R M x)) :=
  Iff.rfl

private noncomputable def kerLsmulEquivTorsionBy (x : R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    LinearMap.ker (LinearMap.lsmul R M x) ≃ₗ[R] Submodule.torsionBy R M x :=
  LinearEquiv.ofEq _ _ (Submodule.torsionBy_eq_ker_lsmul x).symm

private noncomputable def cokerLsmulEquivQuotSMulTop (x : R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    (M ⧸ LinearMap.range (LinearMap.lsmul R M x)) ≃ₗ[R] QuotSMulTop x M :=
  Submodule.quotEquivOfEq _ _ (range_lsmul_eq_smul_top x M)

/-- Bridge relating `HasFiniteEulerChar x M` to finiteness of `Submodule.torsionBy R M x` and
`QuotSMulTop x M`. -/
theorem hasFiniteEulerChar_iff_torsionBy_quotSMulTop (x : R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    HasFiniteEulerChar x M ↔
      Finite (Submodule.torsionBy R M x) ∧ Finite (QuotSMulTop x M) := by
  rw [hasFiniteEulerChar_def]
  exact and_congr
    (Equiv.finite_iff (kerLsmulEquivTorsionBy x M).toEquiv)
    (Equiv.finite_iff (cokerLsmulEquivQuotSMulTop x M).toEquiv)

/-- The Herbrand `x`-Euler characteristic of an `R`-module `M`, defined as
`#(M ⧸ xM) / #M[x]` in `ℚ` (returning `0` when the cokernel or kernel is infinite; meaningful
under `HasFiniteEulerChar x M`). -/
noncomputable def eulerChar (x : R) (M : Type*) [AddCommGroup M] [Module R M] : ℚ :=
  (Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul R M x)) : ℚ) /
    (Nat.card (LinearMap.ker (LinearMap.lsmul R M x)) : ℚ)

/-- Definitional formula for `eulerChar x M`. -/
theorem eulerChar_def (x : R) (M : Type*) [AddCommGroup M] [Module R M] :
    eulerChar x M =
      (Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul R M x)) : ℚ) /
        (Nat.card (LinearMap.ker (LinearMap.lsmul R M x)) : ℚ) :=
  rfl

/-- Bridge expressing `eulerChar x M` via `QuotSMulTop x M` and `Submodule.torsionBy R M x`. -/
theorem eulerChar_eq_quotSMulTop_div_torsionBy (x : R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    eulerChar x M =
      (Nat.card (QuotSMulTop x M) : ℚ) / Nat.card (Submodule.torsionBy R M x) := by
  rw [eulerChar_def,
    Nat.card_congr (cokerLsmulEquivQuotSMulTop x M).toEquiv,
    Nat.card_congr (kerLsmulEquivTorsionBy x M).toEquiv]

section EquivAndFinite

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private noncomputable def torsionByCongr (x : R) (e : M ≃ₗ[R] N) :
    Submodule.torsionBy R M x ≃ₗ[R] Submodule.torsionBy R N x :=
  e.ofSubmodules (Submodule.torsionBy R M x) (Submodule.torsionBy R N x) (by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_torsionBy_iff, LinearEquiv.coe_coe]
    exact ⟨fun ⟨m, hm, hmy⟩ ↦ hmy ▸ (by rw [← map_smul, hm, map_zero]),
      fun hy ↦ ⟨e.symm y, by rw [← map_smul, hy, map_zero], e.apply_symm_apply y⟩⟩)

/-- `HasFiniteEulerChar x` is invariant under `R`-linear equivalence. -/
theorem hasFiniteEulerChar_congr {x : R} (e : M ≃ₗ[R] N) :
    HasFiniteEulerChar x M ↔ HasFiniteEulerChar x N := by
  rw [hasFiniteEulerChar_iff_torsionBy_quotSMulTop, hasFiniteEulerChar_iff_torsionBy_quotSMulTop]
  exact and_congr (Equiv.finite_iff (torsionByCongr x e).toEquiv)
    (Equiv.finite_iff (QuotSMulTop.congr x e).toEquiv)

/-- `eulerChar x` is invariant under `R`-linear equivalence. -/
theorem eulerChar_congr {x : R} (e : M ≃ₗ[R] N) :
    eulerChar x M = eulerChar x N := by
  rw [eulerChar_eq_quotSMulTop_div_torsionBy, eulerChar_eq_quotSMulTop_div_torsionBy,
    Nat.card_congr (torsionByCongr x e).toEquiv, Nat.card_congr (QuotSMulTop.congr x e).toEquiv]

end EquivAndFinite

/-- Every finite `R`-module has finite `x`-Euler characteristic. -/
theorem hasFiniteEulerChar_of_finite (x : R) (M : Type*) [AddCommGroup M] [Module R M] [Finite M] :
    HasFiniteEulerChar x M :=
  ⟨Finite.of_injective _ Subtype.coe_injective, Finite.of_surjective _ (Submodule.mkQ_surjective _)⟩

/-- For a finite `R`-module `M`, the cokernel and kernel of left multiplication by `x` have the
same cardinality. -/
theorem natCard_coker_lsmul_eq_natCard_ker_lsmul (x : R) (M : Type*)
    [AddCommGroup M] [Module R M] [Finite M] :
    Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul R M x)) =
      Nat.card (LinearMap.ker (LinearMap.lsmul R M x)) := by
  rw [Nat.card_congr (cokerLsmulEquivQuotSMulTop x M).toEquiv,
    Nat.card_congr (kerLsmulEquivTorsionBy x M).toEquiv]
  exact TauCeti.natCard_quotSMulTop_eq_natCard_torsionBy x

/-- The `x`-Euler characteristic of any finite `R`-module is `1`. -/
@[simp]
theorem eulerChar_of_finite (x : R) (M : Type*) [AddCommGroup M] [Module R M] [Finite M] :
    eulerChar x M = 1 := by
  rw [eulerChar_def, natCard_coker_lsmul_eq_natCard_ker_lsmul x M]
  exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

section ExactEuler

variable {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- In a short exact sequence `0 → A → B → C → 0` of `R`-modules, if `A` and `C` have finite
`x`-Euler characteristic, then so does `B`. -/
theorem HasFiniteEulerChar.of_exact {x : R} {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hA : HasFiniteEulerChar x A) (hC : HasFiniteEulerChar x C) :
    HasFiniteEulerChar x B := by
  rw [hasFiniteEulerChar_iff_torsionBy_quotSMulTop] at hA hC ⊢
  have := hA.1; have := hA.2; have := hC.1; have := hC.2
  exact ⟨(TauCeti.exact_torsionByMap (r := x) hfg hf).finite,
    (QuotSMulTop.map_exact x hfg hg).finite⟩

/-- Unconditional six-term cardinality identity along a short exact sequence `0 → A → B → C → 0`:
`#(B ⧸ xB) * #A[x] * #C[x] = #B[x] * #(A ⧸ xA) * #(C ⧸ xC)`. -/
theorem natCard_coker_lsmul_mul_ker_of_exact (x : R) {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Nat.card (B ⧸ LinearMap.range (LinearMap.lsmul R B x)) *
        Nat.card (LinearMap.ker (LinearMap.lsmul R A x)) *
        Nat.card (LinearMap.ker (LinearMap.lsmul R C x)) =
      Nat.card (LinearMap.ker (LinearMap.lsmul R B x)) *
        Nat.card (A ⧸ LinearMap.range (LinearMap.lsmul R A x)) *
        Nat.card (C ⧸ LinearMap.range (LinearMap.lsmul R C x)) := by
  rw [Nat.card_congr (cokerLsmulEquivQuotSMulTop x B).toEquiv,
    Nat.card_congr (cokerLsmulEquivQuotSMulTop x A).toEquiv,
    Nat.card_congr (cokerLsmulEquivQuotSMulTop x C).toEquiv,
    Nat.card_congr (kerLsmulEquivTorsionBy x A).toEquiv,
    Nat.card_congr (kerLsmulEquivTorsionBy x B).toEquiv,
    Nat.card_congr (kerLsmulEquivTorsionBy x C).toEquiv]
  linarith [TauCeti.natCard_torsionBy_mul_natCard_quotSMulTop_of_exact x hfg hf hg]

/-- **Multiplicativity of the Herbrand `x`-Euler characteristic** along a short exact sequence
`0 → A → B → C → 0` when `A` and `C` have finite `x`-Euler characteristic:
`eulerChar x B = eulerChar x A * eulerChar x C`. -/
theorem eulerChar_of_exact {x : R} {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hA : HasFiniteEulerChar x A) (hC : HasFiniteEulerChar x C) :
    eulerChar x B = eulerChar x A * eulerChar x C := by
  rw [hasFiniteEulerChar_iff_torsionBy_quotSMulTop] at hA hC
  have := hA.1; have := hC.1
  rw [eulerChar_eq_quotSMulTop_div_torsionBy, eulerChar_eq_quotSMulTop_div_torsionBy,
    eulerChar_eq_quotSMulTop_div_torsionBy]
  exact TauCeti.natCard_quotSMulTop_div_natCard_torsionBy_of_exact x hfg hf hg

end ExactEuler

section ProductEuler

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- `HasFiniteEulerChar x` on a binary product is equivalent to finiteness on both factors. -/
theorem hasFiniteEulerChar_prod_iff (x : R) :
    HasFiniteEulerChar x (M × N) ↔ HasFiniteEulerChar x M ∧ HasFiniteEulerChar x N := by
  refine ⟨fun h ↦ ?_, fun ⟨hM, hN⟩ ↦
    HasFiniteEulerChar.of_exact LinearMap.inl_injective .inl_snd LinearMap.snd_surjective hM hN⟩
  rw [hasFiniteEulerChar_iff_torsionBy_quotSMulTop] at h
  have := h.1; have := h.2
  rw [hasFiniteEulerChar_iff_torsionBy_quotSMulTop, hasFiniteEulerChar_iff_torsionBy_quotSMulTop]
  exact ⟨⟨Finite.of_injective (TauCeti.torsionByMap x (LinearMap.inl R M N))
      (TauCeti.injective_torsionByMap LinearMap.inl_injective),
    Finite.of_surjective (QuotSMulTop.map x (LinearMap.fst R M N))
      (QuotSMulTop.map_surjective x LinearMap.fst_surjective)⟩,
    ⟨Finite.of_injective (TauCeti.torsionByMap x (LinearMap.inr R M N))
      (TauCeti.injective_torsionByMap LinearMap.inr_injective),
    Finite.of_surjective (QuotSMulTop.map x (LinearMap.snd R M N))
      (QuotSMulTop.map_surjective x LinearMap.snd_surjective)⟩⟩

/-- Multiplicativity of `eulerChar x` on a binary product with finite `x`-Euler characteristics. -/
theorem eulerChar_prod {x : R} (hM : HasFiniteEulerChar x M) (hN : HasFiniteEulerChar x N) :
    eulerChar x (M × N) = eulerChar x M * eulerChar x N :=
  eulerChar_of_exact LinearMap.inl_injective .inl_snd LinearMap.snd_surjective hM hN

private def piFinSuccEquiv (n : ℕ) (F : Fin (n + 1) → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    (∀ i, F i) ≃ₗ[R] F 0 × (∀ i : Fin n, F i.succ) where
  toFun g := (g 0, fun i ↦ g i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv g := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem hasFiniteEulerChar_pi_fin_iff (x : R) :
    ∀ (n : ℕ) (F : Fin n → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)],
      HasFiniteEulerChar x (∀ i, F i) ↔ ∀ i, HasFiniteEulerChar x (F i)
  | 0, _, _, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ hasFiniteEulerChar_of_finite x _⟩
  | n + 1, F, _, _ => by
    rw [hasFiniteEulerChar_congr (piFinSuccEquiv (R := R) n F), hasFiniteEulerChar_prod_iff,
      hasFiniteEulerChar_pi_fin_iff x n (fun i ↦ F i.succ)]
    exact ⟨fun ⟨h0, hS⟩ ↦ Fin.cases h0 hS, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩

private theorem eulerChar_pi_fin (x : R) :
    ∀ (n : ℕ) (F : Fin n → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)],
      (∀ i, HasFiniteEulerChar x (F i)) →
      eulerChar x (∀ i, F i) = ∏ i, eulerChar x (F i)
  | 0, _, _, _, _ => by rw [Fin.prod_univ_zero]; exact eulerChar_of_finite x _
  | n + 1, F, _, _, hF => by
    have hS : HasFiniteEulerChar x (∀ i : Fin n, F i.succ) :=
      (hasFiniteEulerChar_pi_fin_iff x n (fun i ↦ F i.succ)).mpr fun i ↦ hF i.succ
    rw [eulerChar_congr (piFinSuccEquiv (R := R) n F), eulerChar_prod (hF 0) hS,
      eulerChar_pi_fin x n (fun i ↦ F i.succ) (fun i ↦ hF i.succ), Fin.prod_univ_succ]

/-- `HasFiniteEulerChar x` on a finite product `∀ i : ι, F i` holds if and only if it holds on
each factor. -/
theorem hasFiniteEulerChar_pi_iff {ι : Type*} [Finite ι] (x : R)
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    HasFiniteEulerChar x (∀ i, F i) ↔ ∀ i, HasFiniteEulerChar x (F i) := by
  cases nonempty_fintype ι
  let eFin := Fintype.equivFin ι
  rw [hasFiniteEulerChar_congr (LinearEquiv.piCongrLeft' R F eFin), hasFiniteEulerChar_pi_fin_iff]
  exact ⟨fun h i ↦ by have hi := h (eFin i); rwa [eFin.symm_apply_apply] at hi,
    fun h j ↦ h (eFin.symm j)⟩

/-- Multiplicativity of `eulerChar x` over a finite product `∀ i : ι, F i`. -/
theorem eulerChar_pi {ι : Type*} [Fintype ι] {x : R}
    {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (hF : ∀ i, HasFiniteEulerChar x (F i)) :
    eulerChar x (∀ i, F i) = ∏ i, eulerChar x (F i) := by
  let eFin := Fintype.equivFin ι
  rw [eulerChar_congr (LinearEquiv.piCongrLeft' R F eFin),
    eulerChar_pi_fin x _ _ (fun j ↦ hF (eFin.symm j))]
  exact Fintype.prod_equiv eFin.symm _ _ fun _ ↦ rfl

end ProductEuler

section Invariance

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear map `f : M →ₗ[R] N` with finite kernel and finite cokernel preserves
`HasFiniteEulerChar x`. -/
theorem hasFiniteEulerChar_iff_of_finite_ker_of_finite_coker (x : R) (f : M →ₗ[R] N)
    [Finite (LinearMap.ker f)] [Finite (N ⧸ LinearMap.range f)] :
    HasFiniteEulerChar x M ↔ HasFiniteEulerChar x N := by
  rw [hasFiniteEulerChar_iff_torsionBy_quotSMulTop, hasFiniteEulerChar_iff_torsionBy_quotSMulTop]
  exact and_congr
    (TauCeti.finite_torsionBy_iff_of_finite_ker_of_finite_coker x f)
    (TauCeti.finite_quotSMulTop_iff_of_finite_ker_of_finite_coker x f)

/-- Cross-product cardinality invariance under a linear map `f : M →ₗ[R] N` with finite kernel and
finite cokernel: `#(M ⧸ xM) * #N[x] = #(N ⧸ xN) * #M[x]`. -/
theorem natCard_coker_lsmul_mul_ker_of_finite_ker_of_finite_coker (x : R) (f : M →ₗ[R] N)
    [Finite (LinearMap.ker f)] [Finite (N ⧸ LinearMap.range f)] :
    Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul R M x)) *
        Nat.card (LinearMap.ker (LinearMap.lsmul R N x)) =
      Nat.card (N ⧸ LinearMap.range (LinearMap.lsmul R N x)) *
        Nat.card (LinearMap.ker (LinearMap.lsmul R M x)) := by
  rw [Nat.card_congr (cokerLsmulEquivQuotSMulTop x M).toEquiv,
    Nat.card_congr (cokerLsmulEquivQuotSMulTop x N).toEquiv,
    Nat.card_congr (kerLsmulEquivTorsionBy x M).toEquiv,
    Nat.card_congr (kerLsmulEquivTorsionBy x N).toEquiv]
  exact TauCeti.natCard_quotSMulTop_mul_natCard_torsionBy_of_finite_ker_of_finite_coker x f

/-- Invariance of `eulerChar x` under any linear map `f : M →ₗ[R] N` with finite kernel and
finite cokernel. -/
theorem eulerChar_eq_of_finite_ker_of_finite_coker (x : R) (f : M →ₗ[R] N)
    [Finite (LinearMap.ker f)] [Finite (N ⧸ LinearMap.range f)] :
    eulerChar x M = eulerChar x N := by
  rw [eulerChar_eq_quotSMulTop_div_torsionBy, eulerChar_eq_quotSMulTop_div_torsionBy]
  exact TauCeti.natCard_quotSMulTop_div_natCard_torsionBy_eq_of_finite_ker_of_finite_coker x f

/-- Pseudo-isomorphism invariance of `HasFiniteEulerChar x` under the hypothesis that `ker f` and
`coker f` are finite as pseudo-null `R`-modules. -/
theorem hasFiniteEulerChar_iff_of_isPseudoIsomorphism
    (x : R) {f : M →ₗ[R] N} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f)
    (hker : TauCeti.Iwasawa.IsPseudoNull R (LinearMap.ker f) → Finite (LinearMap.ker f))
    (hcoker : TauCeti.Iwasawa.IsPseudoNull R (N ⧸ LinearMap.range f) →
      Finite (N ⧸ LinearMap.range f)) :
    HasFiniteEulerChar x M ↔ HasFiniteEulerChar x N := by
  have := hker hf.isPseudoNull_ker
  have := hcoker hf.isPseudoNull_coker
  exact hasFiniteEulerChar_iff_of_finite_ker_of_finite_coker x f

/-- Pseudo-isomorphism invariance of `eulerChar x` when `ker f` and `coker f` are finite as
pseudo-null modules. -/
theorem eulerChar_eq_of_isPseudoIsomorphism
    (x : R) {f : M →ₗ[R] N} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f)
    (hker : TauCeti.Iwasawa.IsPseudoNull R (LinearMap.ker f) → Finite (LinearMap.ker f))
    (hcoker : TauCeti.Iwasawa.IsPseudoNull R (N ⧸ LinearMap.range f) →
      Finite (N ⧸ LinearMap.range f)) :
    eulerChar x M = eulerChar x N := by
  have := hker hf.isPseudoNull_ker
  have := hcoker hf.isPseudoNull_coker
  exact eulerChar_eq_of_finite_ker_of_finite_coker x f

/-- Over a Noetherian local ring of Krull dimension `2` with finite residue field (such as
`O⟦X⟧` over a DVR with finite residue field), every pseudo-isomorphism preserves
`HasFiniteEulerChar x`. -/
theorem hasFiniteEulerChar_iff_of_isPseudoIsomorphism_local
    [IsLocalRing R] [IsNoetherianRing R] [Finite (IsLocalRing.ResidueField R)]
    (hdim : ringKrullDim R = 2) (x : R) {f : M →ₗ[R] N}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    HasFiniteEulerChar x M ↔ HasFiniteEulerChar x N := by
  have hfin := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
  have := hfin.1; have := hfin.2
  exact hasFiniteEulerChar_iff_of_finite_ker_of_finite_coker x f

/-- Over a Noetherian local ring of Krull dimension `2` with finite residue field, every
pseudo-isomorphism preserves `eulerChar x`. -/
theorem eulerChar_eq_of_isPseudoIsomorphism_local
    [IsLocalRing R] [IsNoetherianRing R] [Finite (IsLocalRing.ResidueField R)]
    (hdim : ringKrullDim R = 2) (x : R) {f : M →ₗ[R] N}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    eulerChar x M = eulerChar x N := by
  have hfin := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
  have := hfin.1; have := hfin.2
  exact eulerChar_eq_of_finite_ker_of_finite_coker x f

end Invariance

end EulerCharacteristic

section PowerSeriesEuler

section CyclicQuotient

/-- If `O` is an integral domain and `f : O⟦X⟧` has nonzero constant coefficient, then left
multiplication by `PowerSeries.X` on `O⟦X⟧ ⧸ Ideal.span {f}` is injective (`ker = ⊥`). -/
theorem ker_lsmul_X_quotient_span_eq_bot {O : Type*} [CommRing O] [IsDomain O]
    {f : O⟦X⟧} (hf : PowerSeries.constantCoeff f ≠ 0) :
    LinearMap.ker (LinearMap.lsmul O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) PowerSeries.X) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← Ideal.Quotient.mk_eq_mk,
    ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    smul_eq_mul, Ideal.mem_span_singleton] at hq
  rcases hq with ⟨h, hh⟩
  have hconst : PowerSeries.constantCoeff h = 0 := by
    have hc := congrArg PowerSeries.constantCoeff hh
    simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hf
  rcases PowerSeries.X_dvd_iff.mpr hconst with ⟨h₁, rfl⟩
  have hg : g = f * h₁ := mul_left_cancel₀ (PowerSeries.X_ne_zero (R := O))
    (hh.trans (by ring))
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨h₁, hg⟩

/-- For any commutative ring `O` and any `f : O⟦X⟧`, the cokernel of multiplication by
`PowerSeries.X` on `O⟦X⟧ ⧸ Ideal.span {f}` is `O`-linearly equivalent to
`O ⧸ Ideal.span {PowerSeries.constantCoeff f}`. -/
noncomputable def cokerLsmulXQuotientSpanEquiv {O : Type*} [CommRing O] (f : O⟦X⟧) :
    ((O⟦X⟧ ⧸ Ideal.span {f}) ⧸
        LinearMap.range (LinearMap.lsmul O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) PowerSeries.X)) ≃ₗ[O]
      (O ⧸ Ideal.span {PowerSeries.constantCoeff f}) where
  toFun := Quotient.lift
    (Quotient.lift
      (fun g : O⟦X⟧ ↦ Ideal.Quotient.mk (Ideal.span {PowerSeries.constantCoeff f})
        (PowerSeries.constantCoeff g))
      fun g₁ g₂ h ↦ by
        rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def (Ideal.span {f})).mp h) with
          ⟨u, hu⟩
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub, hu, map_mul]
        exact Ideal.mem_span_singleton.mpr ⟨PowerSeries.constantCoeff u, rfl⟩)
    fun q₁ q₂ h ↦ by
      obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      rcases (Submodule.quotientRel_def _).mp h with ⟨q₀, hq₀⟩
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      rw [LinearMap.lsmul_apply, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, Ideal.Quotient.mk_eq_mk, ← map_sub, Ideal.Quotient.eq] at hq₀
      rcases Ideal.mem_span_singleton.mp hq₀ with ⟨v, hv⟩
      change Ideal.Quotient.mk _ (PowerSeries.constantCoeff g₁) =
        Ideal.Quotient.mk _ (PowerSeries.constantCoeff g₂)
      apply Ideal.Quotient.eq.mpr
      have hc := congrArg PowerSeries.constantCoeff hv
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hc
      exact Ideal.mem_span_singleton.mpr ⟨-PowerSeries.constantCoeff v, by linear_combination -hc⟩
  invFun := Quotient.lift
    (fun a : O ↦ Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.C a)))
    fun a₁ a₂ h ↦ by
      rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp h) with ⟨c, hc⟩
      apply (Submodule.Quotient.eq _).mpr
      rw [← map_sub]
      have hconst :
          PowerSeries.constantCoeff (PowerSeries.C (a₁ - a₂) - PowerSeries.C c * f) = 0 := by
        simp [hc, mul_comm]
      rcases PowerSeries.X_dvd_iff.mpr hconst with ⟨u, hu⟩
      refine ⟨Ideal.Quotient.mk (Ideal.span {f}) u, ?_⟩
      rw [LinearMap.lsmul_apply, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, Ideal.Quotient.mk_eq_mk, ← map_sub, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr ⟨-PowerSeries.C c, by linear_combination -hu⟩
  map_add' x y := by
    obtain ⟨q₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨q₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [← Submodule.Quotient.mk_add, ← map_add]
    change Ideal.Quotient.mk _ (PowerSeries.constantCoeff (g₁ + g₂)) = _
    rw [map_add, map_add]; rfl
  map_smul' a x := by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hsmul : a • (Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) g) :
        (O⟦X⟧ ⧸ Ideal.span {f}) ⧸
          LinearMap.range (LinearMap.lsmul O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) PowerSeries.X)) =
        Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.C a * g)) := by
      change Submodule.Quotient.mk (a • Ideal.Quotient.mk (Ideal.span {f}) g) = _
      have ha : a • Ideal.Quotient.mk (Ideal.span {f}) g =
          (PowerSeries.C a : O⟦X⟧) • Ideal.Quotient.mk (Ideal.span {f}) g := by
        rw [← algebraMap_smul O⟦X⟧ a, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
      rw [ha, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        Ideal.Quotient.mk_eq_mk]
    rw [hsmul, RingHom.id_apply]
    change Ideal.Quotient.mk _ (PowerSeries.constantCoeff (PowerSeries.C a * g)) =
      a • Ideal.Quotient.mk _ (PowerSeries.constantCoeff g)
    rw [map_mul, PowerSeries.constantCoeff_C, ← Ideal.Quotient.mk_eq_mk, ← smul_eq_mul,
      Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk]
  left_inv q := by
    obtain ⟨q₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    change Submodule.Quotient.mk
        (Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.C (PowerSeries.constantCoeff g))) =
      Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) g)
    have hg : PowerSeries.constantCoeff (g - PowerSeries.C (PowerSeries.constantCoeff g)) = 0 := by
      simp
    rcases PowerSeries.X_dvd_iff.mpr hg with ⟨u, hu⟩
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨Ideal.Quotient.mk (Ideal.span {f}) (-u), ?_⟩
    rw [LinearMap.lsmul_apply, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, ← map_sub, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq]
    have heq : PowerSeries.X * (-u) - (PowerSeries.C (PowerSeries.constantCoeff g) - g) = 0 := by
      linear_combination hu
    rw [heq]
    exact (Ideal.span {f}).zero_mem
  right_inv y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ (PowerSeries.constantCoeff (PowerSeries.C a)) = _
    rw [PowerSeries.constantCoeff_C]

@[simp]
theorem cokerLsmulXQuotientSpanEquiv_apply_mk {O : Type*} [CommRing O] (f g : O⟦X⟧) :
    cokerLsmulXQuotientSpanEquiv f
        (Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) g)) =
      Ideal.Quotient.mk (Ideal.span {PowerSeries.constantCoeff f})
        (PowerSeries.constantCoeff g) :=
  rfl

@[simp]
theorem cokerLsmulXQuotientSpanEquiv_symm_apply_mk {O : Type*} [CommRing O] (f : O⟦X⟧) (a : O) :
    (cokerLsmulXQuotientSpanEquiv f).symm
        (Ideal.Quotient.mk (Ideal.span {PowerSeries.constantCoeff f}) a) =
      Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.C a)) :=
  rfl

/-- Finiteness of the `X`-Euler characteristic on a cyclic quotient `O⟦X⟧ ⧸ (f)` when `O` is
a domain, `constantCoeff f ≠ 0`, and `O ⧸ (constantCoeff f)` is finite. -/
theorem hasFiniteEulerChar_X_quotient_span {O : Type*} [CommRing O] [IsDomain O]
    {f : O⟦X⟧} (hf : PowerSeries.constantCoeff f ≠ 0)
    [Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff f})] :
    HasFiniteEulerChar (PowerSeries.X : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {f}) := by
  refine ⟨?_, Equiv.finite_iff (cokerLsmulXQuotientSpanEquiv f).toEquiv |>.mpr inferInstance⟩
  rw [ker_lsmul_X_quotient_span_eq_bot hf]; infer_instance

/-- Evaluation of `eulerChar PowerSeries.X` on a cyclic quotient `O⟦X⟧ ⧸ (f)` over an integral
domain `O` with `constantCoeff f ≠ 0`: `eulerChar PowerSeries.X (O⟦X⟧ ⧸ (f)) = #(O ⧸ (f(0)))`. -/
theorem eulerChar_X_quotient_span {O : Type*} [CommRing O] [IsDomain O]
    {f : O⟦X⟧} (hf : PowerSeries.constantCoeff f ≠ 0) :
    eulerChar (PowerSeries.X : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {f}) =
      (Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff f}) : ℚ) := by
  have hker1 : Nat.card (LinearMap.ker
      (LinearMap.lsmul O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) PowerSeries.X)) = 1 := by
    rw [ker_lsmul_X_quotient_span_eq_bot hf]; exact Nat.card_unique
  rw [eulerChar_def, hker1, Nat.cast_one, div_one,
    Nat.card_congr (cokerLsmulXQuotientSpanEquiv f).toEquiv]

end CyclicQuotient

section PrincipalQuotientProd

variable {O : Type*} [CommRing O] [IsDomain O]

/-- Cardinality multiplicativity for principal ideals in an integral domain: if `a ≠ 0`, then
`#(O ⧸ Ideal.span {a * b}) = #(O ⧸ Ideal.span {a}) * #(O ⧸ Ideal.span {b})`. -/
theorem natCard_quotient_span_mul {a : O} (ha : a ≠ 0) (b : O) :
    Nat.card (O ⧸ Ideal.span {a * b}) =
      Nat.card (O ⧸ Ideal.span {a}) * Nat.card (O ⧸ Ideal.span {b}) := by
  let Ia := Ideal.span {a}; let Ib := Ideal.span {b}; let Iab := Ideal.span {a * b}
  have hle₁ : Ib ≤ Submodule.comap (LinearMap.lsmul O O a) Iab := fun x hx ↦ by
    rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨c, by ring⟩
  let f : (O ⧸ Ib) →ₗ[O] (O ⧸ Iab) := Ib.mapQ Iab (LinearMap.lsmul O O a) hle₁
  have hle₂ : Iab ≤ Ia := Ideal.span_singleton_le_span_singleton.mpr ⟨b, rfl⟩
  let g : (O ⧸ Iab) →ₗ[O] (O ⧸ Ia) := Submodule.factor hle₂
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk Iab (a * x) = 0 at hq
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq) with ⟨c, hc⟩
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨c, mul_left_cancel₀ ha (by linear_combination hc)⟩
  have hfg : Function.Exact f g := fun q ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨fun hy ↦ ?_, fun ⟨q', hq'⟩ ↦ ?_⟩
    · rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy) with ⟨x, rfl⟩
      exact ⟨Ideal.Quotient.mk Ib x, rfl⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q'
      rw [← hq']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right x Ia (Ideal.subset_span rfl))
  rw [natCard_eq_mul_of_exact hf hfg (Submodule.factor_surjective hle₂), mul_comm]

/-- Finiteness equivalence for principal quotients in an integral domain: for `a ≠ 0`,
`Finite (O ⧸ Ideal.span {a * b}) ↔ Finite (O ⧸ Ideal.span {a}) ∧ Finite (O ⧸ Ideal.span {b})`. -/
theorem finite_quotient_span_mul_iff {a : O} (ha : a ≠ 0) (b : O) :
    Finite (O ⧸ Ideal.span {a * b}) ↔
      Finite (O ⧸ Ideal.span {a}) ∧ Finite (O ⧸ Ideal.span {b}) := by
  have hiff (x : O) : Finite (O ⧸ Ideal.span {x}) ↔ Nat.card (O ⧸ Ideal.span {x}) ≠ 0 :=
    ⟨fun _ ↦ Nat.card_pos.ne', fun h ↦ Nat.finite_of_card_ne_zero h⟩
  rw [hiff, hiff, hiff, natCard_quotient_span_mul ha b, mul_ne_zero_iff]

/-- Finite-product cardinality formula for principal quotients in an integral domain. -/
theorem natCard_quotient_span_prod {ι : Type*} (s : Finset ι) (a : ι → O)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    Nat.card (O ⧸ Ideal.span {∏ i ∈ s, a i}) = ∏ i ∈ s, Nat.card (O ⧸ Ideal.span {a i}) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Ideal.span_singleton_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, natCard_quotient_span_mul (ha i (Finset.mem_insert_self i s)),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi]

/-- Finite-product finiteness equivalence for principal quotients in an integral domain. -/
theorem finite_quotient_span_prod_iff {ι : Type*} (s : Finset ι) (a : ι → O)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    Finite (O ⧸ Ideal.span {∏ i ∈ s, a i}) ↔ ∀ i ∈ s, Finite (O ⧸ Ideal.span {a i}) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have : Subsingleton (O ⧸ (⊤ : Ideal O)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    simp [Ideal.span_singleton_one, Finite.of_subsingleton]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, finite_quotient_span_mul_iff (ha i (Finset.mem_insert_self i s)),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)), Finset.forall_mem_insert]

end PrincipalQuotientProd

section GreenbergFormula

/-- **Greenberg's Iwasawa Euler characteristic formula (elementary comparison form)**:
if `M` admits an `O⟦X⟧`-linear map `φ : M →ₗ[O⟦X⟧] ∀ i : ι, O⟦X⟧ ⧸ Ideal.span {f i}` with finite
kernel and cokernel, where `ι` is finite, `F = ∏ i, f i` has `constantCoeff F ≠ 0`, and
`O ⧸ Ideal.span {constantCoeff F}` is finite, then `M` has finite `X`-Euler characteristic equal
to `#(O ⧸ Ideal.span {constantCoeff F})`. -/
theorem greenberg_eulerChar_of_finite_ker_coker {O ι M : Type*} [CommRing O] [IsDomain O]
    [Fintype ι] [AddCommGroup M] [Module O⟦X⟧ M]
    (f : ι → O⟦X⟧) (φ : M →ₗ[O⟦X⟧] (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {f i}))
    [Finite (LinearMap.ker φ)]
    [Finite ((∀ i : ι, O⟦X⟧ ⧸ Ideal.span {f i}) ⧸ LinearMap.range φ)]
    (hF : PowerSeries.constantCoeff (∏ i : ι, f i) ≠ 0)
    [Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff (∏ i : ι, f i)})] :
    HasFiniteEulerChar (PowerSeries.X : O⟦X⟧) M ∧
      eulerChar (PowerSeries.X : O⟦X⟧) M =
        (Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff (∏ i : ι, f i)}) : ℚ) := by
  have hc : PowerSeries.constantCoeff (∏ i : ι, f i) =
      ∏ i : ι, PowerSeries.constantCoeff (f i) := map_prod PowerSeries.constantCoeff f Finset.univ
  have hfi : ∀ i ∈ (Finset.univ : Finset ι), PowerSeries.constantCoeff (f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (hc ▸ hF)
  have hfin_i : ∀ i : ι, Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff (f i)}) := by
    have hfinProd : Finite (O ⧸ Ideal.span {∏ i : ι, PowerSeries.constantCoeff (f i)}) := by
      rwa [← hc]
    exact fun i ↦ ((finite_quotient_span_prod_iff Finset.univ
      (fun j ↦ PowerSeries.constantCoeff (f j)) hfi).mp hfinProd) i (Finset.mem_univ i)
  have hfinFactor (i : ι) :
      HasFiniteEulerChar (PowerSeries.X : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {f i}) := by
    have := hfin_i i; exact hasFiniteEulerChar_X_quotient_span (hfi i (Finset.mem_univ i))
  have hfinM : HasFiniteEulerChar (PowerSeries.X : O⟦X⟧) M :=
    (hasFiniteEulerChar_iff_of_finite_ker_of_finite_coker (PowerSeries.X : O⟦X⟧) φ).mpr
      ((hasFiniteEulerChar_pi_iff _ _).mpr hfinFactor)
  refine ⟨hfinM, ?_⟩
  rw [eulerChar_eq_of_finite_ker_of_finite_coker (PowerSeries.X : O⟦X⟧) φ, eulerChar_pi hfinFactor]
  simp_rw [eulerChar_X_quotient_span (hfi _ (Finset.mem_univ _))]
  rw [← Nat.cast_prod, ← natCard_quotient_span_prod Finset.univ _ hfi, ← hc]

/-- Cardinality product form of `greenberg_eulerChar_of_finite_ker_coker`:
`#(M ⧸ X M) = #M[X] * #(O ⧸ (F(0)))`. -/
theorem greenberg_natCard_coker_lsmul_X_of_finite_ker_coker {O ι M : Type*} [CommRing O]
    [IsDomain O] [Fintype ι] [AddCommGroup M] [Module O⟦X⟧ M]
    (f : ι → O⟦X⟧) (φ : M →ₗ[O⟦X⟧] (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {f i}))
    [Finite (LinearMap.ker φ)]
    [Finite ((∀ i : ι, O⟦X⟧ ⧸ Ideal.span {f i}) ⧸ LinearMap.range φ)]
    (hF : PowerSeries.constantCoeff (∏ i : ι, f i) ≠ 0)
    [Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff (∏ i : ι, f i)})] :
    Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) =
      Nat.card (LinearMap.ker (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) *
        Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff (∏ i : ι, f i)}) := by
  obtain ⟨hfinM, heuler⟩ := greenberg_eulerChar_of_finite_ker_coker f φ hF
  have := hfinM.1
  rw [eulerChar_def, div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at heuler
  exact_mod_cast (by linarith :
    (Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) : ℚ) =
      Nat.card (LinearMap.ker (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) *
        Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff (∏ i : ι, f i)}))

private theorem span_constantCoeff_eq_of_span_eq {O : Type*} [CommRing O] [IsDomain O]
    {F G : O⟦X⟧} (h : Ideal.span {F} = Ideal.span {G}) :
    Ideal.span {PowerSeries.constantCoeff F} = Ideal.span {PowerSeries.constantCoeff G} := by
  rcases Ideal.span_singleton_eq_span_singleton.mp h with ⟨u, hu⟩
  have hc : PowerSeries.constantCoeff F * PowerSeries.constantCoeff (u : O⟦X⟧) =
      PowerSeries.constantCoeff G := by simpa [map_mul] using congrArg PowerSeries.constantCoeff hu
  exact Ideal.span_singleton_eq_span_singleton.mpr
    ⟨(u.isUnit.map PowerSeries.constantCoeff).unit, hc⟩

private theorem isTorsion_pi_fin {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (F : Fin n → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)],
      (∀ i, Module.IsTorsion R (F i)) → Module.IsTorsion R (∀ i, F i)
  | 0, _, _, _, _ => fun _ ↦ ⟨1, Subsingleton.elim _ _⟩
  | n + 1, F, _, _, hF => fun x ↦ by
    have hprod := (hF 0).prod (isTorsion_pi_fin n (fun i ↦ F i.succ) (fun i ↦ hF i.succ))
    obtain ⟨r, hr⟩ := @hprod (piFinSuccEquiv (R := R) n F x)
    exact ⟨r, (piFinSuccEquiv (R := R) n F).injective (by
      rw [Submonoid.smul_def, map_smul, ← Submonoid.smul_def, hr, map_zero])⟩

private theorem charIdeal_pi_quotient_span {O : Type*} [CommRing O] [IsDomain O]
    [IsNoetherianRing O⟦X⟧] [UniqueFactorizationMonoid O⟦X⟧] :
    ∀ (n : ℕ) (g : Fin n → O⟦X⟧), (∀ i, g i ≠ 0) →
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (∀ i, O⟦X⟧ ⧸ Ideal.span {g i}) = Ideal.span {∏ i, g i}
  | 0, _, _ => by simp
  | n + 1, g, hg => by
    have ht (i : Fin (n + 1)) : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g i}) :=
      Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
        (mem_nonZeroDivisors_of_ne_zero (hg i))
    have htS : Module.IsTorsion O⟦X⟧ (∀ i : Fin n, O⟦X⟧ ⧸ Ideal.span {g i.succ}) :=
      isTorsion_pi_fin n _ fun i ↦ ht i.succ
    rw [(piFinSuccEquiv (R := O⟦X⟧) n (fun i ↦ O⟦X⟧ ⧸ Ideal.span {g i})).charIdeal_eq,
      charIdeal_prod (ht 0) htS, TauCeti.Iwasawa.charIdeal_quotient_span_singleton (hg 0),
      charIdeal_pi_quotient_span n (fun i ↦ g i.succ) (fun i ↦ hg i.succ),
      Ideal.span_singleton_mul_span_singleton, Fin.prod_univ_succ]

universe u in
/-- **Greenberg's Iwasawa Euler characteristic formula (characteristic-ideal form)**:
over `O⟦X⟧` (assumed Noetherian, factorial, and integrally closed), if `M` is a finitely generated
torsion `O⟦X⟧`-module with `charIdeal O⟦X⟧ M = Ideal.span {F}`, `constantCoeff F ≠ 0`,
`Finite (O ⧸ Ideal.span {constantCoeff F})`, and every pseudo-null `O⟦X⟧`-module is finite, then
`M` has finite `X`-Euler characteristic equal to `#(O ⧸ Ideal.span {constantCoeff F})`. -/
theorem greenberg_eulerChar_of_charIdeal_eq {O M : Type u} [CommRing O] [IsDomain O]
    [IsNoetherianRing O⟦X⟧] [UniqueFactorizationMonoid O⟦X⟧] [IsIntegrallyClosed O⟦X⟧]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    (hpn : ∀ (P : Type u) [AddCommGroup P] [Module O⟦X⟧ P],
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ P → Finite P)
    {F : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hF : PowerSeries.constantCoeff F ≠ 0)
    [Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff F})] :
    HasFiniteEulerChar (PowerSeries.X : O⟦X⟧) M ∧
      eulerChar (PowerSeries.X : O⟦X⟧) M =
        (Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff F}) : ℚ) := by
  classical
  obtain ⟨ι, hfinι, 𝔭, n, h𝔭n, φ₀, hφ₀⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_pi_quotient_pow hM
  choose p hp using fun i ↦
    (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (h𝔭n i).1).principal
  have hp_ne (i : ι) : p i ≠ 0 := fun h0 ↦ by
    have hbot : (𝔭 i).asIdeal = ⊥ := by
      rw [hp i, h0, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot]
    have hh := (h𝔭n i).1
    rw [hbot, Ideal.height_bot] at hh
    exact zero_ne_one hh
  let f : ι → O⟦X⟧ := fun i ↦ p i ^ n i
  let eFin := Fintype.equivFin ι
  let g : Fin (Fintype.card ι) → O⟦X⟧ := fun j ↦ f (eFin.symm j)
  let eqv : (∀ i, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) ≃ₗ[O⟦X⟧] (∀ j, O⟦X⟧ ⧸ Ideal.span {g j}) :=
    (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _
        (by rw [hp i, Ideal.submodule_span_eq, Ideal.span_singleton_pow])) ≪≫ₗ
      LinearEquiv.piCongrLeft' O⟦X⟧ (fun i ↦ O⟦X⟧ ⧸ Ideal.span {f i}) eFin
  let φ : M →ₗ[O⟦X⟧] (∀ j, O⟦X⟧ ⧸ Ideal.span {g j}) := eqv.toLinearMap ∘ₗ φ₀
  have hφ : TauCeti.Iwasawa.IsPseudoIsomorphism φ :=
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eqv.bijective).comp hφ₀
  have := hpn _ hφ.isPseudoNull_ker
  have := hpn _ hφ.isPseudoNull_coker
  have hspan_eq : Ideal.span {F} = Ideal.span {∏ j, g j} := by
    rw [← hchar, hφ.charIdeal_eq, charIdeal_pi_quotient_span _ g (fun _ ↦ pow_ne_zero _ (hp_ne _))]
  have hc_span := span_constantCoeff_eq_of_span_eq hspan_eq
  have hG_ne : PowerSeries.constantCoeff (∏ j, g j) ≠ 0 := fun h0 ↦ by
    rw [h0, Ideal.span_singleton_zero, Ideal.span_singleton_eq_bot] at hc_span
    exact hF hc_span
  have hcard_eq : Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff F}) =
      Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff (∏ j, g j)}) :=
    Nat.card_congr (Submodule.quotEquivOfEq _ _ hc_span).toEquiv
  have : Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff (∏ j, g j)}) :=
    Equiv.finite_iff (Submodule.quotEquivOfEq _ _ hc_span).toEquiv |>.mp inferInstance
  obtain ⟨hfinM, heuler⟩ := greenberg_eulerChar_of_finite_ker_coker g φ hG_ne
  exact ⟨hfinM, heuler.trans (congrArg Nat.cast hcard_eq.symm)⟩

universe u in
/-- Cardinality product form of `greenberg_eulerChar_of_charIdeal_eq`:
`#(M ⧸ X M) = #M[X] * #(O ⧸ (F(0)))`. -/
theorem greenberg_natCard_coker_lsmul_X_of_charIdeal_eq {O M : Type u} [CommRing O] [IsDomain O]
    [IsNoetherianRing O⟦X⟧] [UniqueFactorizationMonoid O⟦X⟧] [IsIntegrallyClosed O⟦X⟧]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    (hpn : ∀ (P : Type u) [AddCommGroup P] [Module O⟦X⟧ P],
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ P → Finite P)
    {F : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hF : PowerSeries.constantCoeff F ≠ 0)
    [Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff F})] :
    Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) =
      Nat.card (LinearMap.ker (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) *
        Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff F}) := by
  obtain ⟨hfinM, heuler⟩ := greenberg_eulerChar_of_charIdeal_eq hM hpn hchar hF
  have := hfinM.1
  rw [eulerChar_def, div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at heuler
  exact_mod_cast (by linarith :
    (Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) : ℚ) =
      Nat.card (LinearMap.ker (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) *
        Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff F}))

universe u in
/-- **Greenberg's Iwasawa Euler characteristic formula over a discrete valuation ring** with finite
residue field: here `O⟦X⟧` is automatically a `2`-dimensional regular local UFD whose pseudo-null
modules are finite. -/
theorem greenberg_eulerChar_of_dvr {O M : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    {F : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hF : PowerSeries.constantCoeff F ≠ 0) :
    HasFiniteEulerChar (PowerSeries.X : O⟦X⟧) M ∧
      eulerChar (PowerSeries.X : O⟦X⟧) M =
        (Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff F}) : ℚ) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim.le
  have : Finite (O ⧸ Ideal.span {PowerSeries.constantCoeff F}) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hF hϖ
    have hspan : Ideal.span {PowerSeries.constantCoeff F} = IsLocalRing.maximalIdeal O ^ k := by
      rw [hu, mul_comm, ← Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.mul_top, ← Ideal.span_singleton_pow,
        hϖ.maximalIdeal_eq]
    exact IsLocalRing.finite_quotient_iff.mpr ⟨k, hspan.ge⟩
  exact greenberg_eulerChar_of_charIdeal_eq hM
    (fun P _ _ hP ↦ (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp hP) hchar hF

end GreenbergFormula

section RankOneSpecialization

section MapDef

variable {O M T : Type*} [CommRing O]
  [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
  [AddCommGroup T] [Module O⟦X⟧ T]

/-- Given an `O⟦X⟧`-linear map `φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T`, the `O`-linear specialization functional
`(M ⧸ X M) →ₗ[O] O` sending `m mod X M` to `PowerSeries.constantCoeff (φ m).1`. -/
noncomputable def rankOneSpecializationMap (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T) :
    (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) →ₗ[O] O where
  toFun := Quotient.lift (fun m : M ↦ PowerSeries.constantCoeff (φ m).1) fun m₁ m₂ h ↦ by
    rcases (Submodule.quotientRel_def _).mp h with ⟨u, hu⟩
    have hc := congrArg (fun x : M ↦ PowerSeries.constantCoeff (φ x).1) hu
    simp only [LinearMap.lsmul_apply, map_sub, map_smul, Prod.smul_fst, Prod.fst_sub,
      smul_eq_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hc
    exact sub_eq_zero.mp hc.symm
  map_add' x y := by
    obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_add]
    change PowerSeries.constantCoeff (φ (m₁ + m₂)).1 =
      PowerSeries.constantCoeff (φ m₁).1 + PowerSeries.constantCoeff (φ m₂).1
    rw [map_add, Prod.fst_add, map_add]
  map_smul' a x := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    change PowerSeries.constantCoeff (φ (a • m)).1 = a • PowerSeries.constantCoeff (φ m).1
    have hsmul : φ (a • m) = (PowerSeries.C a : O⟦X⟧) • φ m := by
      rw [← algebraMap_smul O⟦X⟧ a m, map_smul, PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self_apply]
    rw [hsmul, Prod.smul_fst, smul_eq_mul, map_mul, PowerSeries.constantCoeff_C, smul_eq_mul]

@[simp]
theorem rankOneSpecializationMap_apply_mk (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T) (m : M) :
    rankOneSpecializationMap φ (Submodule.Quotient.mk m) = PowerSeries.constantCoeff (φ m).1 :=
  rfl

end MapDef

section DomainRankOne

variable {O M T : Type*} [CommRing O]
  [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
  [AddCommGroup T] [Module O T] [Module O⟦X⟧ T] [IsScalarTower O O⟦X⟧ T]

/-- **Rank-1 specialization non-torsion criterion**: over an integral domain `O`, if
`φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T` has `O`-torsion cokernel (for instance finite cokernel when `O` is
infinite), then `rankOneSpecializationMap φ` has nonzero image in `O`, and `M ⧸ X M` is not
`O`-torsion. -/
theorem not_isTorsion_coker_lsmul_X_of_isTorsion [IsDomain O] (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T)
    (hcoker : Module.IsTorsion O ((O⟦X⟧ × T) ⧸ LinearMap.range φ)) :
    LinearMap.range (rankOneSpecializationMap φ) ≠ ⊥ ∧
      ¬ Module.IsTorsion O (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) := by
  obtain ⟨r, hr⟩ := @hcoker (Submodule.Quotient.mk ((1 : O⟦X⟧), (0 : T)))
  have hr_ne : (r : O) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp r.2
  have hmk : Submodule.Quotient.mk ((r : O) • ((1 : O⟦X⟧), (0 : T))) =
      (0 : (O⟦X⟧ × T) ⧸ LinearMap.range φ) := by
    rw [Submodule.Quotient.mk_smul, ← Submonoid.smul_def, hr]
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hmk
  rcases hmk with ⟨m, hm⟩
  have hval : rankOneSpecializationMap φ (Submodule.Quotient.mk m) = (r : O) := by
    rw [rankOneSpecializationMap_apply_mk, hm, Prod.smul_fst, ← algebraMap_smul O⟦X⟧ (r : O),
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, smul_eq_mul, mul_one,
      PowerSeries.constantCoeff_C]
  refine ⟨fun hbot ↦ hr_ne ?_, fun htors ↦ ?_⟩
  · have hmem : (r : O) ∈ LinearMap.range (rankOneSpecializationMap φ) :=
      ⟨Submodule.Quotient.mk m, hval⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  · obtain ⟨s, hs⟩ := @htors (Submodule.Quotient.mk m)
    have hmap := congrArg (rankOneSpecializationMap φ) hs
    rw [Submonoid.smul_def, map_smul, hval, map_zero, smul_eq_mul] at hmap
    exact mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.2) hr_ne hmap

/-- If `φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T` has `O`-torsion kernel and cokernel and `T ⧸ X T` is `O`-torsion,
then `rankOneSpecializationMap φ` has `O`-torsion kernel and cokernel. -/
theorem isTorsion_ker_coker_rankOneSpecializationMap (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T)
    (hker : Module.IsTorsion O (LinearMap.ker φ))
    (hcoker : Module.IsTorsion O ((O⟦X⟧ × T) ⧸ LinearMap.range φ))
    (hT : Module.IsTorsion O (T ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ T PowerSeries.X))) :
    Module.IsTorsion O (LinearMap.ker (rankOneSpecializationMap φ)) ∧
      Module.IsTorsion O (O ⧸ LinearMap.range (rankOneSpecializationMap φ)) := by
  constructor
  · intro ⟨q, hq⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, rankOneSpecializationMap_apply_mk] at hq
    rcases PowerSeries.X_dvd_iff.mpr hq with ⟨g, hg⟩
    obtain ⟨t₁, ht₁⟩ := @hT (Submodule.Quotient.mk (φ m).2)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at ht₁
    rcases ht₁ with ⟨w, hw⟩
    obtain ⟨t₂, ht₂⟩ := @hcoker (Submodule.Quotient.mk ((t₁ : O) • g, w))
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at ht₂
    rcases ht₂ with ⟨u, hu⟩
    have hm_ker : (t₂ : O) • ((t₁ : O) • m) - (PowerSeries.X : O⟦X⟧) • u ∈ LinearMap.ker φ := by
      have hmap : φ ((t₂ : O) • ((t₁ : O) • m) - (PowerSeries.X : O⟦X⟧) • u) =
          (t₂ : O) • ((t₁ : O) • φ m) - (PowerSeries.X : O⟦X⟧) • φ u := by
        rw [map_sub, ← algebraMap_smul O⟦X⟧ (t₂ : O), ← algebraMap_smul O⟦X⟧ (t₁ : O) m,
          map_smul, map_smul, map_smul, algebraMap_smul, algebraMap_smul]
      rw [LinearMap.mem_ker, hmap, hu]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, ← algebraMap_smul O⟦X⟧ (t₂ : O),
          ← algebraMap_smul O⟦X⟧ (t₁ : O), PowerSeries.algebraMap_apply,
          Algebra.algebraMap_self_apply, smul_eq_mul, hg]
        ring
      · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_zero]
        rw [LinearMap.lsmul_apply] at hw
        rw [smul_comm (PowerSeries.X : O⟦X⟧) (t₂ : O), hw, sub_self]
    obtain ⟨t₃, ht₃⟩ := @hker ⟨_, hm_ker⟩
    refine ⟨t₃ * (t₂ * t₁), Subtype.ext ?_⟩
    rw [Submonoid.smul_def, SetLike.val_smul, Submonoid.coe_mul, Submonoid.coe_mul,
      mul_smul, mul_smul, ZeroMemClass.coe_zero]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨(t₃ : O) • u, ?_⟩
    have ht₃' :
        (t₃ : O) • ((t₂ : O) • ((t₁ : O) • m) - (PowerSeries.X : O⟦X⟧) • u) = 0 := by
      simpa [Submonoid.smul_def] using congrArg Subtype.val ht₃
    rw [smul_sub, sub_eq_zero] at ht₃'
    rw [LinearMap.lsmul_apply, ← algebraMap_smul O⟦X⟧ (t₃ : O),
      smul_comm (PowerSeries.X : O⟦X⟧), algebraMap_smul, ht₃']
  · intro y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨r, hr⟩ := @hcoker (Submodule.Quotient.mk (PowerSeries.C a, (0 : T)))
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at hr
    rcases hr with ⟨m, hm⟩
    refine ⟨r, ?_⟩
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range]
    refine ⟨Submodule.Quotient.mk m, ?_⟩
    rw [rankOneSpecializationMap_apply_mk, hm, Prod.smul_fst, ← algebraMap_smul O⟦X⟧ (r : O),
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, smul_eq_mul, ← map_mul,
      PowerSeries.constantCoeff_C, smul_eq_mul]

private theorem rank_eq_zero_of_isTorsion {R N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup N] [Module R N] (hN : Module.IsTorsion R N) :
    Module.rank R N = 0 := by
  have : Subsingleton (FractionRing R ⊗[R] N) :=
    (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct (FractionRing R)).mp hN
  have hlift := (TensorProduct.isBaseChange R N (FractionRing R)).lift_rank_eq
  rw [rank_subsingleton', Cardinal.lift_zero] at hlift
  exact Cardinal.lift_eq_zero.mp hlift.symm

/-- Under the hypotheses of `isTorsion_ker_coker_rankOneSpecializationMap`, the `O`-rank of
`M ⧸ X M` is equal to `1`. -/
theorem rank_coker_lsmul_X_eq_one_of_isTorsion [IsDomain O] (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T)
    (hker : Module.IsTorsion O (LinearMap.ker φ))
    (hcoker : Module.IsTorsion O ((O⟦X⟧ × T) ⧸ LinearMap.range φ))
    (hT : Module.IsTorsion O (T ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ T PowerSeries.X))) :
    Module.rank O (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) = 1 := by
  let ψ := rankOneSpecializationMap φ
  obtain ⟨hkerψ, hcokerψ⟩ := isTorsion_ker_coker_rankOneSpecializationMap φ hker hcoker hT
  have hr_range : Module.rank O (LinearMap.range ψ) = 1 := by
    have hadd := rank_quotient_add_rank_of_isDomain (LinearMap.range ψ)
    rwa [rank_eq_zero_of_isTorsion hcokerψ, zero_add, CommSemiring.rank_self] at hadd
  have hlift := LinearMap.lift_rank_range_add_rank_ker ψ
  rw [hr_range, rank_eq_zero_of_isTorsion hkerψ, Cardinal.lift_one, Cardinal.lift_zero,
    add_zero] at hlift
  exact Cardinal.lift_eq_one.mp hlift.symm

/-- Under the hypotheses of `rank_coker_lsmul_X_eq_one_of_isTorsion`, the `FractionRing O`-vector
space `(FractionRing O) ⊗[O] (M ⧸ X M)` has `finrank = 1`. -/
theorem finrank_tensorProduct_coker_lsmul_X_eq_one_of_isTorsion [IsDomain O]
    (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T)
    (hker : Module.IsTorsion O (LinearMap.ker φ))
    (hcoker : Module.IsTorsion O ((O⟦X⟧ × T) ⧸ LinearMap.range φ))
    (hT : Module.IsTorsion O (T ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ T PowerSeries.X))) :
    Module.finrank (FractionRing O)
        (FractionRing O ⊗[O] (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X))) = 1 := by
  rw [(TensorProduct.isBaseChange O
      (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) (FractionRing O)).finrank_eq,
    Module.finrank, rank_coker_lsmul_X_eq_one_of_isTorsion φ hker hcoker hT]
  simp

private theorem isTorsion_of_finite_of_infinite {R N : Type*} [CommRing R] [IsDomain R]
    [Infinite R] [AddCommGroup N] [Module R N] [Finite N] :
    Module.IsTorsion R N := fun x ↦ by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : R ↦ r • x)
  exact ⟨⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hab)⟩,
    by simp [Submonoid.smul_def, sub_smul, sub_eq_zero.mpr heq]⟩

/-- Finite-cokernel specialization of `not_isTorsion_coker_lsmul_X_of_isTorsion` when `O` is an
infinite integral domain (such as `ℤ` or `ℤ_p`). -/
theorem not_isTorsion_coker_lsmul_X_of_finite [IsDomain O] [Infinite O] (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T)
    [Finite ((O⟦X⟧ × T) ⧸ LinearMap.range φ)] :
    LinearMap.range (rankOneSpecializationMap φ) ≠ ⊥ ∧
      ¬ Module.IsTorsion O (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) :=
  not_isTorsion_coker_lsmul_X_of_isTorsion φ isTorsion_of_finite_of_infinite

/-- Finite-kernel/cokernel specialization of `rank_coker_lsmul_X_eq_one_of_isTorsion` when `O` is
an infinite integral domain. -/
theorem rank_coker_lsmul_X_eq_one_of_finite [IsDomain O] [Infinite O]
    (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T)
    [Finite (LinearMap.ker φ)] [Finite ((O⟦X⟧ × T) ⧸ LinearMap.range φ)]
    [Finite (T ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ T PowerSeries.X))] :
    Module.rank O (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X)) = 1 :=
  rank_coker_lsmul_X_eq_one_of_isTorsion φ
    isTorsion_of_finite_of_infinite isTorsion_of_finite_of_infinite isTorsion_of_finite_of_infinite

/-- Finite-kernel/cokernel specialization of
`finrank_tensorProduct_coker_lsmul_X_eq_one_of_isTorsion` when `O` is an infinite integral
domain. -/
theorem finrank_tensorProduct_coker_lsmul_X_eq_one_of_finite [IsDomain O] [Infinite O]
    (φ : M →ₗ[O⟦X⟧] O⟦X⟧ × T)
    [Finite (LinearMap.ker φ)] [Finite ((O⟦X⟧ × T) ⧸ LinearMap.range φ)]
    [Finite (T ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ T PowerSeries.X))] :
    Module.finrank (FractionRing O)
        (FractionRing O ⊗[O] (M ⧸ LinearMap.range (LinearMap.lsmul O⟦X⟧ M PowerSeries.X))) = 1 :=
  finrank_tensorProduct_coker_lsmul_X_eq_one_of_isTorsion φ
    isTorsion_of_finite_of_infinite isTorsion_of_finite_of_infinite isTorsion_of_finite_of_infinite

end DomainRankOne

end RankOneSpecialization

section Witnesses

/-- Concrete positive witness over `ℤ⟦X⟧` with `f = 3 + X`: the cyclic quotient
`M = ℤ⟦X⟧ ⧸ Ideal.span {3 + X}` is nontrivial, has trivial `X`-torsion, and satisfies
`HasFiniteEulerChar X M` and `eulerChar X M = 3`. -/
theorem exists_nontrivial_eulerChar_powerSeries_int :
    let f : ℤ⟦X⟧ := (3 : ℤ⟦X⟧) + PowerSeries.X
    let M := ℤ⟦X⟧ ⧸ Ideal.span {f}
    Nontrivial M ∧
      LinearMap.ker (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X) = ⊥ ∧
      HasFiniteEulerChar (PowerSeries.X : ℤ⟦X⟧) M ∧
      eulerChar (PowerSeries.X : ℤ⟦X⟧) M = 3 := by
  intro f M
  have hf_const : PowerSeries.constantCoeff f = 3 := by
    simp [f, map_ofNat PowerSeries.constantCoeff 3]
  have hf_ne : PowerSeries.constantCoeff f ≠ 0 := by omega
  have heq3 : (ℤ ⧸ Ideal.span {PowerSeries.constantCoeff f}) ≃+* ZMod 3 := by
    rw [hf_const]; exact Int.quotientSpanNatEquivZMod 3
  have : Finite (ℤ ⧸ Ideal.span {PowerSeries.constantCoeff f}) :=
    Equiv.finite_iff heq3.toEquiv |>.mpr inferInstance
  have hnt : Nontrivial M := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    rcases Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ⟦X⟧) ∈ _) with
      ⟨g, hg⟩
    have hc := congrArg PowerSeries.constantCoeff hg
    simp only [map_one, map_mul, hf_const] at hc
    omega
  refine ⟨hnt, ker_lsmul_X_quotient_span_eq_bot hf_ne, hasFiniteEulerChar_X_quotient_span hf_ne, ?_⟩
  rw [eulerChar_X_quotient_span hf_ne, Nat.card_congr heq3.toEquiv, Nat.card_zmod]
  norm_num

/-- Concrete negative witness over `ℤ⟦X⟧` with `f = X`: when `constantCoeff f = 0`, the quotient
`M = ℤ⟦X⟧ ⧸ Ideal.span {X}` is nontrivial, has `ker (lsmul X) ≠ ⊥`, and fails
`HasFiniteEulerChar`. -/
theorem exists_nontrivial_eulerChar_failure_powerSeries_int :
    let M := ℤ⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ⟦X⟧)}
    Nontrivial M ∧
      LinearMap.ker (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X) ≠ ⊥ ∧
      ¬ HasFiniteEulerChar (PowerSeries.X : ℤ⟦X⟧) M := by
  intro M
  have h1_ne : (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ⟦X⟧)}) 1 : M) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      map_one]
    exact one_ne_zero
  have hker_ne : LinearMap.ker (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X) ≠ ⊥ := fun hbot ↦ h1_ne <| by
    have hmem : (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ⟦X⟧)}) 1 : M) ∈
        LinearMap.ker (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X) := by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← Ideal.Quotient.mk_eq_mk,
        ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Ideal.Quotient.mk_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rwa [hbot, Submodule.mem_bot] at hmem
  have hnot_fin : ¬ HasFiniteEulerChar (PowerSeries.X : ℤ⟦X⟧) M := fun hfin ↦ by
    have : Infinite (ℤ ⧸ Ideal.span {PowerSeries.constantCoeff (PowerSeries.X : ℤ⟦X⟧)}) := by
      rw [PowerSeries.constantCoeff_X, Ideal.span_singleton_zero]
      exact Infinite.of_injective (Ideal.Quotient.mk (⊥ : Ideal ℤ)) fun a b hab ↦ by
        rwa [Ideal.Quotient.eq, Submodule.mem_bot, sub_eq_zero] at hab
    have : Finite (ℤ ⧸ Ideal.span {PowerSeries.constantCoeff (PowerSeries.X : ℤ⟦X⟧)}) :=
      Equiv.finite_iff (cokerLsmulXQuotientSpanEquiv (PowerSeries.X : ℤ⟦X⟧)).toEquiv |>.mp hfin.2
    exact not_finite (ℤ ⧸ Ideal.span {PowerSeries.constantCoeff (PowerSeries.X : ℤ⟦X⟧)})
  exact ⟨⟨⟨_, 0, h1_ne⟩⟩, hker_ne, hnot_fin⟩

/-- Concrete active witness over `ℤ⟦X⟧` for the rank-1 specialization criterion on
`M = ℤ⟦X⟧ × (ℤ⟦X⟧ ⧸ Ideal.span {3 + X})`. -/
theorem exists_nontrivial_rankOneSpecialization_int :
    let T := ℤ⟦X⟧ ⧸ Ideal.span {(3 : ℤ⟦X⟧) + PowerSeries.X}
    let M := ℤ⟦X⟧ × T
    Nontrivial M ∧
      ¬ Module.IsTorsion ℤ (M ⧸ LinearMap.range (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X)) ∧
      Module.rank ℤ (M ⧸ LinearMap.range (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X)) = 1 ∧
      Module.finrank ℚ
        (ℚ ⊗[ℤ] (M ⧸ LinearMap.range (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X))) = 1 := by
  intro T M
  let f : ℤ⟦X⟧ := (3 : ℤ⟦X⟧) + PowerSeries.X
  have hf_const : PowerSeries.constantCoeff f = 3 := by
    simp [f, map_ofNat PowerSeries.constantCoeff 3]
  have heq3 : (ℤ ⧸ Ideal.span {PowerSeries.constantCoeff f}) ≃+* ZMod 3 := by
    rw [hf_const]; exact Int.quotientSpanNatEquivZMod 3
  have : Finite (ℤ ⧸ Ideal.span {PowerSeries.constantCoeff f}) :=
    Equiv.finite_iff heq3.toEquiv |>.mpr inferInstance
  have : Finite (T ⧸ LinearMap.range (LinearMap.lsmul ℤ⟦X⟧ T PowerSeries.X)) :=
    Equiv.finite_iff (cokerLsmulXQuotientSpanEquiv f).toEquiv |>.mpr inferInstance
  have hstT : IsScalarTower ℤ ℤ⟦X⟧ T :=
    ⟨fun z r x ↦ by rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul]⟩
  have hstM : IsScalarTower ℤ ℤ⟦X⟧ M :=
    ⟨fun z r x ↦ by rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul]⟩
  let φ : M →ₗ[ℤ⟦X⟧] ℤ⟦X⟧ × T := LinearMap.id
  have : Subsingleton (LinearMap.ker φ) := by rw [LinearMap.ker_id]; infer_instance
  have : Subsingleton ((ℤ⟦X⟧ × T) ⧸ LinearMap.range φ) :=
    Submodule.Quotient.subsingleton_iff.mpr LinearMap.range_id
  have hrank : Module.rank ℤ (M ⧸ LinearMap.range (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X)) = 1 :=
    @rank_coker_lsmul_X_eq_one_of_finite ℤ M T _ _ _ _ hstM _ _ _ hstT _ _ φ _ _ _
  refine ⟨inferInstance, (@not_isTorsion_coker_lsmul_X_of_finite ℤ M T _ _ _ _ hstM _ _ _ hstT _ _
      φ _).2, hrank, ?_⟩
  have hbc : IsBaseChange ℚ (TensorProduct.mk ℤ ℚ
      (M ⧸ LinearMap.range (LinearMap.lsmul ℤ⟦X⟧ M PowerSeries.X)) 1) :=
    TensorProduct.isBaseChange ℤ _ ℚ
  rw [hbc.finrank_eq, Module.finrank, hrank]
  simp

end Witnesses

end PowerSeriesEuler

end NumberTheory
