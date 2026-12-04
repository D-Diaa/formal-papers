/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.FilteredAlgebra.TensorProduct.Map

/-!
# Decreasing Ideal Filtrations, Associated Graded Algebras, and Completion Invariance

For a decreasing multiplicative filtration by two-sided ideals `F : TauCeti.AlgFiltration A` on an
associative ring or `R`-algebra `A` (not necessarily commutative), this module develops the
following theory under standard Lean axioms:

1. **Order, algebraic constructions, and separation/nilpotency**: the bounded meet-semilattice
   (`SemilatticeInf`, `BoundedOrder`) on `TauCeti.AlgFiltration A`, pullback `comap` and
   `restrictSubalgebra`, degree rescaling `rescale`, product filtration `prod`, separation
   `IsSeparated` (`⨅ k, F.ideal k = ⊥`), nilpotency `IsNilpotent` (`∃ N, F.ideal N = ⊥`),
   surjectivity of completion projections, injectivity iff separated, and the discrete completion
   equivalence `toCompletionEquivOfIsNilpotent`.
2. **Associated graded algebra**: `GradedPiece R F k := F_k / F_{k+1}`, the direct-sum
   associated graded `R`-algebra `AssociatedGraded R F := ⨁ k : ℕ, GradedPiece R F k`,
   homogeneous symbols `principalSymbol` and `symbol`, and `AlgHom` extensionality.
3. **Functoriality and tensor products**: filtered algebra homomorphisms `IsFilteredAlgHom`,
   induced graded algebra homomorphisms `mapAssociatedGraded` (with identity and composition
   functoriality), and the surjective canonical tensor comparison
   `tensorAssociatedGraded : AssociatedGraded R F ⊗[R] AssociatedGraded R G →ₐ[R]
     AssociatedGraded R (F.tensorProduct R G)`.
4. **Unconditional associated graded invariance under completion**: the canonical map
   `F.toCompletionₐ` induces an `R`-algebra isomorphism
   `grToCompletionEquiv : AssociatedGraded R F ≃ₐ[R] AssociatedGraded R F.completionFiltration`
   without assuming separatedness or commutativity.
5. **Concrete witnesses**: discrete versus top filtrations on `ℤ` and the `(X)`-adic filtration
   on `ℤ[X]`.

## Main definitions

- `TauCeti.AlgFiltration.instSemilatticeInf`, `TauCeti.AlgFiltration.instBoundedOrder`,
  `TauCeti.AlgFiltration.comap`, `TauCeti.AlgFiltration.restrictSubalgebra`,
  `TauCeti.AlgFiltration.rescale`, `TauCeti.AlgFiltration.prodIdeal`,
  `TauCeti.AlgFiltration.prod`, `TauCeti.AlgFiltration.IsSeparated`,
  `TauCeti.AlgFiltration.IsNilpotent`, `TauCeti.AlgFiltration.toCompletionEquivOfIsNilpotent`.
- `TauCeti.AlgFiltration.stepSubmodule`, `TauCeti.AlgFiltration.grSubmodule`,
  `TauCeti.AlgFiltration.GradedPiece`, `TauCeti.AlgFiltration.AssociatedGraded`,
  `TauCeti.AlgFiltration.principalSymbol`, `TauCeti.AlgFiltration.gradedMul`,
  `TauCeti.AlgFiltration.gradedOne`, `TauCeti.AlgFiltration.gradedAlgebraMapZero`,
  `TauCeti.AlgFiltration.symbol`, `TauCeti.AlgFiltration.IsFilteredAlgHom`,
  `TauCeti.AlgFiltration.mapGradedPiece`, `TauCeti.AlgFiltration.mapAssociatedGraded`,
  `TauCeti.AlgFiltration.tensorAssociatedGraded`, `TauCeti.AlgFiltration.grToCompletion`,
  `TauCeti.AlgFiltration.grToCompletionEquiv`.

## Main results

- `TauCeti.AlgFiltration.projection_surjective`,
  `TauCeti.AlgFiltration.injective_toCompletion_iff_isSeparated`,
  `TauCeti.AlgFiltration.bijective_toCompletion_of_isNilpotent`.
- `TauCeti.AlgFiltration.symbol_mul_symbol`, `TauCeti.AlgFiltration.AssociatedGraded.algHom_ext`,
  `TauCeti.AlgFiltration.mapAssociatedGraded_id`, `TauCeti.AlgFiltration.mapAssociatedGraded_comp`,
  `TauCeti.AlgFiltration.tensorAssociatedGraded_surjective`,
  `TauCeti.AlgFiltration.grToCompletion_bijective`.
- `TauCeti.AlgFiltration.isSeparated_bot_int`, `TauCeti.AlgFiltration.not_isSeparated_top_int`,
  `TauCeti.AlgFiltration.isSeparated_polynomial_X_int`,
  `TauCeti.AlgFiltration.not_isNilpotent_polynomial_X_int`.

## References

- N. Bourbaki, *Commutative Algebra. Chapters 1–7*, Springer-Verlag, Berlin, 1989, Ch. III, §2,
  `ISBN 3-540-19371-5`.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, American Mathematical Society, 2001, `doi:10.1090/gsm/030`.
-/

public section

open scoped DirectSum TensorProduct

namespace TauCeti.AlgFiltration

/-! ### 1. Lattice structure, constructions, separation, and discrete completions -/

section LatticeAndConstructions

variable {A B : Type*} [Semiring A] [Semiring B]

/-- Partial order on decreasing ideal filtrations: `F ≤ G` iff `F.ideal k ≤ G.ideal k` for all
`k : ℕ`. -/
instance instPartialOrder : PartialOrder (AlgFiltration A) where
  le F G := ∀ k : ℕ, F.ideal k ≤ G.ideal k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ k := (h₁ k).trans (h₂ k)
  le_antisymm _ _ h₁ h₂ := by
    ext k x
    exact ⟨fun hx ↦ h₁ k hx, fun hx ↦ h₂ k hx⟩

/-- Characterization of `F ≤ G` for decreasing ideal filtrations. -/
@[simp, grind =]
theorem le_iff {F G : AlgFiltration A} : F ≤ G ↔ ∀ k : ℕ, F.ideal k ≤ G.ideal k := Iff.rfl

/-- Top decreasing ideal filtration `⊤_k = ⊤`. -/
instance instTop : Top (AlgFiltration A) where
  top :=
    { ideal := fun _ ↦ ⊤
      isTwoSided := fun _ ↦ inferInstance
      antitone := fun _ _ _ ↦ le_rfl
      ideal_zero := rfl
      mul_mem := fun _ _ ↦ trivial }

@[simp, grind =]
theorem top_ideal (k : ℕ) : (⊤ : AlgFiltration A).ideal k = ⊤ := rfl

/-- Discrete (bottom) decreasing ideal filtration: `⊥_0 = ⊤` and `⊥_{k+1} = ⊥`. -/
instance instBot : Bot (AlgFiltration A) where
  bot :=
    { ideal := fun k ↦ if k = 0 then ⊤ else ⊥
      isTwoSided := fun k ↦ by
        cases k with
        | zero => simp only [↓reduceIte]; infer_instance
        | succ _ =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          infer_instance
      antitone := fun a b hab ↦ by
        cases a with
        | zero => simp
        | succ a =>
          have hb : b ≠ 0 := by omega
          simp [hb]
      ideal_zero := rfl
      mul_mem := fun {a b x y} hx hy ↦ by
        cases a with
        | zero =>
          cases b with
          | zero => simp
          | succ b =>
            simp only [Nat.zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Ideal.mem_bot] at hy ⊢
            rw [hy, mul_zero]
        | succ a =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Ideal.mem_bot] at hx
          have hab : a + 1 + b ≠ 0 := by omega
          simp only [hab, ↓reduceIte, Ideal.mem_bot, hx, zero_mul] }

@[simp, grind =]
theorem bot_ideal_zero : (⊥ : AlgFiltration A).ideal 0 = ⊤ := rfl

@[simp, grind =]
theorem bot_ideal_succ (k : ℕ) : (⊥ : AlgFiltration A).ideal (k + 1) = ⊥ := rfl

/-- Meet (infimum) of two decreasing ideal filtrations `(F ⊓ G)_k = F_k ⊓ G_k`. -/
instance instMin : Min (AlgFiltration A) where
  min F G :=
    { ideal := fun k ↦ F.ideal k ⊓ G.ideal k
      isTwoSided := fun k ↦
        { mul_mem_of_left := fun {x y} hx ↦
            ⟨(F.ideal k).mul_mem_right y hx.1, (G.ideal k).mul_mem_right y hx.2⟩ }
      antitone := fun _ _ h ↦ inf_le_inf (F.antitone h) (G.antitone h)
      ideal_zero := by simp
      mul_mem := fun hx hy ↦ ⟨F.mul_mem hx.1 hy.1, G.mul_mem hx.2 hy.2⟩ }

@[simp, grind =]
theorem inf_ideal (F G : AlgFiltration A) (k : ℕ) :
    (F ⊓ G).ideal k = F.ideal k ⊓ G.ideal k := rfl

/-- Bounded meet-semilattice structure on `TauCeti.AlgFiltration A`. -/
instance instSemilatticeInf : SemilatticeInf (AlgFiltration A) where
  __ := instPartialOrder
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ k := le_inf (h₁ k) (h₂ k)

/-- `BoundedOrder` structure on `TauCeti.AlgFiltration A` with `⊤` and discrete `⊥`. -/
instance instBoundedOrder : BoundedOrder (AlgFiltration A) where
  top := ⊤
  le_top _ _ := le_top
  bot := ⊥
  bot_le _ k := by cases k <;> simp

/-- Pullback of a decreasing ideal filtration `F` on `A` along a ring homomorphism `f : B →+* A`. -/
@[expose] def comap (f : B →+* A) (F : AlgFiltration A) : AlgFiltration B where
  ideal k := (F.ideal k).comap f
  isTwoSided k :=
    { mul_mem_of_left := fun {x y} hx ↦ by
        rw [Ideal.mem_comap, map_mul]
        exact (F.ideal k).mul_mem_right (f y) hx }
  antitone _ _ h := Ideal.comap_mono (F.antitone h)
  ideal_zero := by simp
  mul_mem hx hy := by
    rw [Ideal.mem_comap, map_mul]
    exact F.mul_mem hx hy

@[simp, grind =]
theorem comap_ideal (f : B →+* A) (F : AlgFiltration A) (k : ℕ) :
    (F.comap f).ideal k = (F.ideal k).comap f := rfl

/-- Restriction of a decreasing ideal filtration `F` on an `R`-algebra `A` to a subalgebra
`S : Subalgebra R A`. -/
@[expose] def restrictSubalgebra {R : Type*} [CommSemiring R] [Algebra R A]
    (S : Subalgebra R A) (F : AlgFiltration A) : AlgFiltration S :=
  F.comap S.val.toRingHom

/-- Ideal at degree `k` of the restricted filtration `F.restrictSubalgebra S`. -/
@[grind =]
theorem restrictSubalgebra_ideal {R : Type*} [CommSemiring R] [Algebra R A]
    (S : Subalgebra R A) (F : AlgFiltration A) (k : ℕ) :
    (F.restrictSubalgebra S).ideal k = (F.ideal k).comap S.val.toRingHom := rfl

/-- Membership in `F.restrictSubalgebra S` at degree `k`. -/
@[simp, grind =]
theorem mem_restrictSubalgebra_ideal {R : Type*} [CommSemiring R] [Algebra R A]
    (S : Subalgebra R A) (F : AlgFiltration A) (k : ℕ) (x : S) :
    x ∈ (F.restrictSubalgebra S).ideal k ↔ (x : A) ∈ F.ideal k := Iff.rfl

/-- `d`-rescaled decreasing ideal filtration `k ↦ F_{d * k}`. -/
@[expose] def rescale (d : ℕ) (F : AlgFiltration A) : AlgFiltration A where
  ideal k := F.ideal (d * k)
  isTwoSided _ := inferInstance
  antitone _ _ h := F.antitone (Nat.mul_le_mul_left d h)
  ideal_zero := by simp
  mul_mem hx hy := by
    rw [mul_add]
    exact F.mul_mem hx hy

@[simp, grind =]
theorem rescale_ideal (d : ℕ) (F : AlgFiltration A) (k : ℕ) :
    (F.rescale d).ideal k = F.ideal (d * k) := rfl

/-- Product of two ideals on `A × B` as an ideal of `A × B`. -/
@[expose] def prodIdeal (I : Ideal A) (J : Ideal B) : Ideal (A × B) where
  carrier := { p : A × B | p.1 ∈ I ∧ p.2 ∈ J }
  zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
  add_mem' hx hy := ⟨I.add_mem hx.1 hy.1, J.add_mem hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨I.mul_mem_left c.1 hx.1, J.mul_mem_left c.2 hx.2⟩

@[simp, grind =]
theorem mem_prodIdeal {I : Ideal A} {J : Ideal B} {p : A × B} :
    p ∈ prodIdeal I J ↔ p.1 ∈ I ∧ p.2 ∈ J := Iff.rfl

/-- Two-sidedness of the product ideal `prodIdeal I J`. -/
instance prodIdeal_isTwoSided (I : Ideal A) (J : Ideal B) [I.IsTwoSided] [J.IsTwoSided] :
    (prodIdeal I J).IsTwoSided where
  mul_mem_of_left {_ y} hx := ⟨I.mul_mem_right y.1 hx.1, J.mul_mem_right y.2 hx.2⟩

/-- Product decreasing ideal filtration `(F × G)_k = F_k × G_k` on `A × B`. -/
@[expose] def prod (F : AlgFiltration A) (G : AlgFiltration B) : AlgFiltration (A × B) where
  ideal k := prodIdeal (F.ideal k) (G.ideal k)
  isTwoSided _ := inferInstance
  antitone _ _ h _ hx := ⟨F.antitone h hx.1, G.antitone h hx.2⟩
  ideal_zero := by
    ext ⟨a, b⟩
    simp
  mul_mem hx hy := ⟨F.mul_mem hx.1 hy.1, G.mul_mem hx.2 hy.2⟩

/-- Membership in `(F.prod G).ideal k` reduces to componentwise membership. -/
@[simp, grind =]
theorem mem_prod_ideal (F : AlgFiltration A) (G : AlgFiltration B) (k : ℕ) (x : A × B) :
    x ∈ (F.prod G).ideal k ↔ x.1 ∈ F.ideal k ∧ x.2 ∈ G.ideal k := Iff.rfl

/-- A decreasing ideal filtration `F` is separated if `⨅ k : ℕ, F.ideal k = ⊥`. -/
@[expose] def IsSeparated (F : AlgFiltration A) : Prop := (⨅ k : ℕ, F.ideal k) = ⊥

/-- Definitional unfolding of `IsSeparated`. -/
theorem isSeparated_def (F : AlgFiltration A) :
    F.IsSeparated = ((⨅ k : ℕ, F.ideal k) = ⊥) := rfl

/-- Characterization of `IsSeparated` as vanishing of `⨅ k : ℕ, F.ideal k`. -/
@[grind =]
theorem isSeparated_iff (F : AlgFiltration A) :
    F.IsSeparated ↔ (⨅ k : ℕ, F.ideal k) = ⊥ := Iff.rfl

/-- A decreasing ideal filtration `F` is nilpotent (discrete) if `F.ideal N = ⊥` for some
`N : ℕ`. -/
@[expose] def IsNilpotent (F : AlgFiltration A) : Prop := ∃ N : ℕ, F.ideal N = ⊥

/-- Definitional unfolding of `IsNilpotent`. -/
theorem isNilpotent_def (F : AlgFiltration A) :
    F.IsNilpotent = (∃ N : ℕ, F.ideal N = ⊥) := rfl

/-- Characterization of `IsNilpotent` as existence of `N` with `F.ideal N = ⊥`. -/
@[grind =]
theorem isNilpotent_iff (F : AlgFiltration A) :
    F.IsNilpotent ↔ ∃ N : ℕ, F.ideal N = ⊥ := Iff.rfl

/-- Every nilpotent decreasing ideal filtration is separated. -/
theorem IsNilpotent.isSeparated {F : AlgFiltration A} (hF : F.IsNilpotent) : F.IsSeparated := by
  obtain ⟨N, hN⟩ := hF
  rw [isSeparated_iff, eq_bot_iff]
  exact (iInf_le F.ideal N).trans (le_of_eq hN)

end LatticeAndConstructions

section CompletionProperties

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (F : AlgFiltration A)

/-- Every finite-order projection `F.projection k : F.completion →+* A ⧸ F.ideal (k + 1)` is
surjective. -/
theorem projection_surjective (k : ℕ) : Function.Surjective (F.projection k) := fun q ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨F.toCompletion a, F.projection_toCompletion k a⟩

/-- The canonical map `F.toCompletion : A →+* F.completion` is injective iff `F` is separated. -/
theorem injective_toCompletion_iff_isSeparated :
    Function.Injective F.toCompletion ↔ F.IsSeparated := by
  rw [RingHom.injective_iff_ker_eq_bot, F.ker_toCompletion, isSeparated_iff]

/-- If `F` is nilpotent (`F.ideal N = ⊥` for some `N`), then `F.toCompletion : A →+* F.completion`
is bijective. -/
theorem bijective_toCompletion_of_isNilpotent (hF : F.IsNilpotent) :
    Function.Bijective F.toCompletion := by
  refine ⟨F.injective_toCompletion_iff_isSeparated.mpr hF.isSeparated, fun x ↦ ?_⟩
  obtain ⟨N, hN⟩ := hF
  cases N with
  | zero =>
    rw [ideal_zero] at hN
    have h10 : (1 : A) = 0 := Ideal.mem_bot.mp (hN ▸ Submodule.mem_top)
    have : Subsingleton A := ⟨fun a b ↦ by
      rw [← mul_one a, h10, mul_zero, ← mul_zero b, ← h10, mul_one]⟩
    exact ⟨0, F.completion_ext fun k ↦ Subsingleton.elim _ _⟩
  | succ m =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (F.projection m x)
    refine ⟨a, F.completion_ext fun k ↦ ?_⟩
    rw [F.projection_toCompletion]
    rcases le_total k m with hkm | hmk
    · rw [← F.factor_projection hkm x, ← ha, Ideal.Quotient.factor_mk]
    · have hfac := F.factor_projection hmk x
      rw [← ha] at hfac
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (F.projection k x)
      rw [← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, hN, Ideal.mem_bot] at hfac
      rw [← hb, sub_eq_zero.mp hfac]

/-- Canonical `R`-algebra isomorphism `A ≃ₐ[R] F.completion` for a nilpotent filtration `F`. -/
@[expose] noncomputable def toCompletionEquivOfIsNilpotent (hF : F.IsNilpotent) :
    A ≃ₐ[R] F.completion :=
  AlgEquiv.ofBijective (F.toCompletionₐ (R := R)) <| by
    have hcoe : (⇑(F.toCompletionₐ (R := R))) = ⇑F.toCompletion := by
      funext a
      exact F.toCompletionₐ_apply (R := R) a
    rw [hcoe]
    exact F.bijective_toCompletion_of_isNilpotent hF

@[simp, grind =]
theorem toCompletionEquivOfIsNilpotent_apply (hF : F.IsNilpotent) (a : A) :
    F.toCompletionEquivOfIsNilpotent (R := R) hF a = F.toCompletion a :=
  F.toCompletionₐ_apply (R := R) a

end CompletionProperties

/-! ### 2. Associated graded `R`-algebra of a decreasing ideal filtration -/

section AssociatedGradedDef

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (F : AlgFiltration A)

/-- The `k`-th filtration submodule `F_k ⊆ A` over `R`. -/
abbrev stepSubmodule (k : ℕ) : Submodule R A := (F.ideal k).restrictScalars R

/-- Membership in `F.stepSubmodule R k` reduces to membership in `F.ideal k`. -/
@[grind =]
theorem mem_stepSubmodule_iff (k : ℕ) (x : A) :
    x ∈ F.stepSubmodule R k ↔ x ∈ F.ideal k := Iff.rfl

/-- Pullback of `F_{k+1}` into `F_k` along the inclusion `F_k ↪ A`. -/
@[expose] def grSubmodule (k : ℕ) : Submodule R (F.stepSubmodule R k) :=
  (F.stepSubmodule R (k + 1)).comap (F.stepSubmodule R k).subtype

/-- Definitional unfolding of `F.grSubmodule R k`. -/
theorem grSubmodule_def (k : ℕ) :
    F.grSubmodule R k = (F.stepSubmodule R (k + 1)).comap (F.stepSubmodule R k).subtype := rfl

@[simp, grind =]
theorem mem_grSubmodule_iff (k : ℕ) (x : F.stepSubmodule R k) :
    x ∈ F.grSubmodule R k ↔ (x : A) ∈ F.ideal (k + 1) := Iff.rfl

/-- Degree-`k` associated graded piece `F_k / F_{k+1}` of `F`. -/
abbrev GradedPiece (k : ℕ) : Type _ := F.stepSubmodule R k ⧸ F.grSubmodule R k

/-- Associated graded `R`-algebra `⨁ k : ℕ, F_k / F_{k+1}` of `F`. -/
abbrev AssociatedGraded : Type _ := ⨁ k : ℕ, F.GradedPiece R k

/-- Canonical surjective `R`-linear projection `F_k →ₗ[R] GradedPiece R F k`. -/
@[expose] def principalSymbol (k : ℕ) : F.stepSubmodule R k →ₗ[R] F.GradedPiece R k :=
  Submodule.mkQ (F.grSubmodule R k)

/-- Definitional unfolding of `F.principalSymbol R k`. -/
theorem principalSymbol_def (k : ℕ) :
    F.principalSymbol R k = Submodule.mkQ (F.grSubmodule R k) := rfl

/-- `F.principalSymbol R k` is surjective onto `F.GradedPiece R k`. -/
theorem principalSymbol_surjective (k : ℕ) : Function.Surjective (F.principalSymbol R k) :=
  Submodule.Quotient.mk_surjective _

@[simp, grind =]
theorem principalSymbol_eq_zero_iff {k : ℕ} (x : F.stepSubmodule R k) :
    F.principalSymbol R k x = 0 ↔ (x : A) ∈ F.ideal (k + 1) := by
  rw [principalSymbol_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_grSubmodule_iff]

private theorem mul_mem_step_left {i j : ℕ} {a b : A} (ha : a ∈ F.ideal (i + 1))
    (hb : b ∈ F.ideal j) : a * b ∈ F.ideal (i + j + 1) := by
  have h := F.mul_mem ha hb
  rwa [Nat.add_right_comm] at h

/-- Homogeneous multiplication `GradedPiece R F i →ₗ[R] GradedPiece R F j →ₗ[R]
GradedPiece R F (i + j)` induced by multiplication in `A`. -/
@[expose] def gradedMul (i j : ℕ) :
    F.GradedPiece R i →ₗ[R] F.GradedPiece R j →ₗ[R] F.GradedPiece R (i + j) :=
  let preMul : F.stepSubmodule R i →ₗ[R] F.stepSubmodule R j →ₗ[R] F.GradedPiece R (i + j) :=
    (LinearMap.mk₂ R
      (fun (x : F.stepSubmodule R i) (y : F.stepSubmodule R j) ↦
        (⟨(x : A) * y, F.mul_mem x.2 y.2⟩ : F.stepSubmodule R (i + j)))
      (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
      (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
      (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
      (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))).compr₂ (F.principalSymbol R (i + j))
  preMul.liftQ₂ (F.grSubmodule R i) (F.grSubmodule R j)
    (fun x hx ↦ by
      rw [mem_grSubmodule_iff] at hx
      rw [LinearMap.mem_ker]
      ext y
      change F.principalSymbol R (i + j) ⟨(x : A) * y, F.mul_mem x.2 y.2⟩ = 0
      rw [principalSymbol_eq_zero_iff]
      exact mul_mem_step_left F hx y.2)
    (fun y hy ↦ by
      rw [mem_grSubmodule_iff] at hy
      rw [LinearMap.mem_ker]
      ext x
      have hx' : (x : A) ∈ F.ideal i := x.2
      change F.principalSymbol R (i + j) ⟨(x : A) * y, F.mul_mem x.2 y.2⟩ = 0
      rw [principalSymbol_eq_zero_iff]
      simpa only [Nat.add_assoc] using F.mul_mem hx' hy)

@[simp]
theorem gradedMul_principalSymbol (i j : ℕ) (x : F.stepSubmodule R i)
    (y : F.stepSubmodule R j) :
    F.gradedMul R i j (F.principalSymbol R i x) (F.principalSymbol R j y) =
      F.principalSymbol R (i + j) ⟨(x : A) * y, F.mul_mem x.2 y.2⟩ := rfl

private theorem coe_cast_step {i j : ℕ} (h : i = j) (x : F.stepSubmodule R i) :
    ((cast (congrArg (fun k ↦ ↥(F.stepSubmodule R k)) h) x : F.stepSubmodule R j) : A) =
      x.1 := by
  subst h; rfl

private theorem gradedPiece_cast_mk {i j : ℕ} (h : i = j) (x : F.stepSubmodule R i) :
    cast (congrArg (F.GradedPiece R) h) (F.principalSymbol R i x) =
      F.principalSymbol R j (cast (congrArg (fun k ↦ ↥(F.stepSubmodule R k)) h) x) := by
  subst h; rfl

private theorem gradedMul_mk_eq_cast {i j k : ℕ} (h : i + j = k) (x : F.stepSubmodule R i)
    (y : F.stepSubmodule R j) (z : F.stepSubmodule R k) (hz : (x : A) * y = z) :
    cast (congrArg (F.GradedPiece R) h)
        (F.gradedMul R i j (F.principalSymbol R i x) (F.principalSymbol R j y)) =
      F.principalSymbol R k z := by
  rw [gradedMul_principalSymbol, gradedPiece_cast_mk R F h]
  exact congrArg (F.principalSymbol R k) (Subtype.ext ((coe_cast_step R F h _).trans hz))

private theorem one_mem_ideal_zero_aux : (1 : A) ∈ F.ideal 0 := by simp

private theorem algebraMap_mem_ideal_zero_aux (r : R) : algebraMap R A r ∈ F.ideal 0 := by simp

/-- Degree-zero multiplicative unit `[1]_0` in `GradedPiece R F 0`. -/
@[expose] def gradedOne : F.GradedPiece R 0 :=
  F.principalSymbol R 0 ⟨1, by simp⟩

/-- Degree-zero `R`-scalar map `R →+ GradedPiece R F 0`. -/
@[expose] def gradedAlgebraMapZero : R →+ F.GradedPiece R 0 where
  toFun r := F.principalSymbol R 0 ⟨algebraMap R A r, by simp⟩
  map_zero' := by rw [principalSymbol_eq_zero_iff]; simp
  map_add' r s := by
    rw [← map_add]
    exact congrArg (F.principalSymbol R 0) (Subtype.ext (map_add (algebraMap R A) r s))

@[simp, grind =]
theorem gradedAlgebraMapZero_apply (r : R) :
    F.gradedAlgebraMapZero R r =
      F.principalSymbol R 0 ⟨algebraMap R A r, by simp⟩ := rfl

/-- `GradedMonoid.GOne` instance on `F.GradedPiece R`. -/
instance instGOne : GradedMonoid.GOne (F.GradedPiece R) where one := F.gradedOne R

/-- `GradedMonoid.GMul` instance on `F.GradedPiece R`. -/
instance instGMul : GradedMonoid.GMul (F.GradedPiece R) where
  mul {_ _} x y := F.gradedMul R _ _ x y

/-- `GradedMonoid.GMonoid` instance on `F.GradedPiece R`. -/
instance instGMonoid : GradedMonoid.GMonoid (F.GradedPiece R) :=
  { instGMul R F, instGOne R F with
    one_mul := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.zero_add k) <|
      heq_of_cast_eq (congrArg (F.GradedPiece R) (Nat.zero_add k)) <| by
        obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k x
        exact gradedMul_mk_eq_cast R F (Nat.zero_add k) ⟨1, one_mem_ideal_zero_aux F⟩ x x
          (one_mul x.1)
    mul_one := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.add_zero k) <|
      heq_of_cast_eq (congrArg (F.GradedPiece R) (Nat.add_zero k)) <| by
        obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k x
        exact gradedMul_mk_eq_cast R F (Nat.add_zero k) x ⟨1, one_mem_ideal_zero_aux F⟩ x
          (mul_one x.1)
    mul_assoc := fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦ Sigma.ext (Nat.add_assoc i j k) <|
      heq_of_cast_eq (congrArg (F.GradedPiece R) (Nat.add_assoc i j k)) <| by
        obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R i x
        obtain ⟨y, rfl⟩ := F.principalSymbol_surjective R j y
        obtain ⟨z, rfl⟩ := F.principalSymbol_surjective R k z
        change cast _ (F.gradedMul R (i + j) k
            (F.gradedMul R i j (F.principalSymbol R i x) (F.principalSymbol R j y))
            (F.principalSymbol R k z)) =
          F.gradedMul R i (j + k) (F.principalSymbol R i x)
            (F.gradedMul R j k (F.principalSymbol R j y) (F.principalSymbol R k z))
        rw [gradedMul_principalSymbol, gradedMul_principalSymbol, gradedMul_principalSymbol]
        exact gradedMul_mk_eq_cast R F (Nat.add_assoc i j k)
          ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩ z
          ⟨x.1 * (y.1 * z.1), F.mul_mem x.2 (F.mul_mem y.2 z.2)⟩
          (mul_assoc x.1 y.1 z.1) }

/-- `DirectSum.GRing` instance on `F.GradedPiece R`. -/
instance instGRing : DirectSum.GRing (F.GradedPiece R) where
  mul_zero x := (F.gradedMul R _ _ x).map_zero
  zero_mul x := by change F.gradedMul R _ _ 0 x = 0; rw [LinearMap.map_zero]; rfl
  mul_add x y z := (F.gradedMul R _ _ x).map_add y z
  add_mul x y z := by change F.gradedMul R _ _ (x + y) z = _; rw [LinearMap.map_add]; rfl
  natCast n := F.gradedAlgebraMapZero R n
  natCast_zero := by change F.gradedAlgebraMapZero R (0 : ℕ) = 0; rw [Nat.cast_zero, map_zero]
  natCast_succ n := by
    change F.gradedAlgebraMapZero R ((n + 1 : ℕ) : R) =
      F.gradedAlgebraMapZero R n + F.gradedOne R
    rw [Nat.cast_succ, map_add]
    congr 1
    exact congrArg (F.principalSymbol R 0) (Subtype.ext (map_one (algebraMap R A)))
  intCast z := F.gradedAlgebraMapZero R z
  intCast_ofNat n := by
    change F.gradedAlgebraMapZero R ((n : ℤ) : R) = F.gradedAlgebraMapZero R n; norm_cast
  intCast_negSucc_ofNat n := by
    change F.gradedAlgebraMapZero R ((Int.negSucc n : ℤ) : R) =
      -F.gradedAlgebraMapZero R ((n + 1 : ℕ) : R)
    rw [Int.cast_negSucc, map_neg]

/-- `DirectSum.GSemiring` instance on `F.GradedPiece R`. -/
instance instGSemiring : DirectSum.GSemiring (F.GradedPiece R) :=
  @DirectSum.GRing.toGSemiring ℕ (F.GradedPiece R) _ _ (instGRing R F)

/-- `DirectSum.GAlgebra` instance on `F.GradedPiece R`. -/
instance instGAlgebra : DirectSum.GAlgebra R (F.GradedPiece R) where
  toFun := F.gradedAlgebraMapZero R
  map_one := congrArg (F.principalSymbol R 0) (Subtype.ext (map_one (algebraMap R A)))
  map_mul r s := Sigma.ext rfl <| heq_of_eq <| by
    change F.principalSymbol R 0
        ⟨algebraMap R A (r * s), algebraMap_mem_ideal_zero_aux R F (r * s)⟩ =
      F.gradedMul R 0 0
        (F.principalSymbol R 0 ⟨algebraMap R A r, algebraMap_mem_ideal_zero_aux R F r⟩)
        (F.principalSymbol R 0 ⟨algebraMap R A s, algebraMap_mem_ideal_zero_aux R F s⟩)
    rw [gradedMul_principalSymbol]
    exact congrArg (F.principalSymbol R 0) (Subtype.ext (map_mul (algebraMap R A) r s))
  commutes r := fun ⟨k, x⟩ ↦ Sigma.ext ((Nat.zero_add k).trans (Nat.add_zero k).symm) <|
    heq_of_cast_eq (congrArg (F.GradedPiece R) ((Nat.zero_add k).trans (Nat.add_zero k).symm)) <|
      by
        obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k x
        change cast _ (F.gradedMul R 0 k
            (F.principalSymbol R 0 ⟨algebraMap R A r, algebraMap_mem_ideal_zero_aux R F r⟩)
            (F.principalSymbol R k x)) =
          F.gradedMul R k 0 (F.principalSymbol R k x)
            (F.principalSymbol R 0 ⟨algebraMap R A r, algebraMap_mem_ideal_zero_aux R F r⟩)
        conv_rhs => rw [gradedMul_principalSymbol]
        exact gradedMul_mk_eq_cast R F ((Nat.zero_add k).trans (Nat.add_zero k).symm)
          ⟨algebraMap R A r, algebraMap_mem_ideal_zero_aux R F r⟩ x
          ⟨x.1 * algebraMap R A r, F.mul_mem x.2 (algebraMap_mem_ideal_zero_aux R F r)⟩
          (Algebra.commutes r x.1)
  smul_def r := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.zero_add k).symm <|
    heq_of_cast_eq (congrArg (F.GradedPiece R) (Nat.zero_add k).symm) <| by
      obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k x
      change cast _ (r • F.principalSymbol R k x) =
        F.gradedMul R 0 k
          (F.principalSymbol R 0 ⟨algebraMap R A r, algebraMap_mem_ideal_zero_aux R F r⟩)
          (F.principalSymbol R k x)
      symm
      rw [← map_smul]
      simpa only [cast_cast, cast_eq] using
        congrArg (cast (congrArg (F.GradedPiece R) (Nat.zero_add k).symm))
          (gradedMul_mk_eq_cast R F (Nat.zero_add k)
            ⟨algebraMap R A r, algebraMap_mem_ideal_zero_aux R F r⟩ x (r • x)
            (Algebra.smul_def r x.1).symm)

/-- Ring structure on `AssociatedGraded R F`. -/
noncomputable instance instRingAssociatedGraded : Ring (F.AssociatedGraded R) :=
  DirectSum.ring (F.GradedPiece R)

/-- `R`-algebra structure on `AssociatedGraded R F`. -/
noncomputable instance instAlgebraAssociatedGraded : Algebra R (F.AssociatedGraded R) :=
  inferInstance

/-- Homogeneous degree-`k` symbol map `F_k →ₗ[R] AssociatedGraded R F`. -/
@[expose] noncomputable def symbol (k : ℕ) : F.stepSubmodule R k →ₗ[R] F.AssociatedGraded R :=
  DirectSum.lof R ℕ (F.GradedPiece R) k ∘ₗ F.principalSymbol R k

/-- Definitional unfolding of `F.symbol R k`. -/
theorem symbol_def (k : ℕ) :
    F.symbol R k = DirectSum.lof R ℕ (F.GradedPiece R) k ∘ₗ F.principalSymbol R k := rfl

@[simp]
theorem lof_principalSymbol (k : ℕ) (x : F.stepSubmodule R k) :
    DirectSum.lof R ℕ (F.GradedPiece R) k (F.principalSymbol R k x) = F.symbol R k x := rfl

@[simp, grind =]
theorem symbol_eq_zero_iff {k : ℕ} (x : F.stepSubmodule R k) :
    F.symbol R k x = 0 ↔ (x : A) ∈ F.ideal (k + 1) := by
  refine ⟨fun h ↦ (F.principalSymbol_eq_zero_iff R x).mp ?_, fun hx ↦ ?_⟩
  · have hn := congrArg (fun z : F.AssociatedGraded R ↦ z k) h
    rw [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      DirectSum.zero_apply] at hn
    exact hn
  · rw [symbol_def, LinearMap.comp_apply, (F.principalSymbol_eq_zero_iff R x).mpr hx, map_zero]

/-- Two elements of `F_k` have equal degree-`k` symbols iff their difference lies in `F_{k+1}`. -/
theorem symbol_eq_symbol_iff {k : ℕ} (x y : F.stepSubmodule R k) :
    F.symbol R k x = F.symbol R k y ↔ (x : A) - y ∈ F.ideal (k + 1) := by
  rw [← sub_eq_zero, ← map_sub, symbol_eq_zero_iff]
  rfl

/-- Compatibility of `symbol` with degree equality. -/
theorem symbol_congr {m n : ℕ} (h : m = n) {x : F.stepSubmodule R m}
    {y : F.stepSubmodule R n} (hxy : (x : A) = y) :
    F.symbol R m x = F.symbol R n y := by
  subst h
  exact congrArg (F.symbol R m) (Subtype.ext hxy)

/-- Product rule `[x]_i * [y]_j = [x * y]_{i + j}` in `AssociatedGraded R F`. -/
@[simp, grind =]
theorem symbol_mul_symbol {i j : ℕ} (x : F.stepSubmodule R i) (y : F.stepSubmodule R j) :
    F.symbol R i x * F.symbol R j y =
      F.symbol R (i + j) ⟨(x : A) * y, F.mul_mem x.2 y.2⟩ := by
  simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  exact congrArg (DirectSum.of (F.GradedPiece R) (i + j)) (F.gradedMul_principalSymbol R i j x y)

@[simp, grind =]
theorem symbol_one : F.symbol R 0 ⟨1, by simp⟩ = 1 := rfl

@[simp, grind =]
theorem symbol_algebraMap (r : R) :
    F.symbol R 0 ⟨algebraMap R A r, by simp⟩ =
      algebraMap R (F.AssociatedGraded R) r := rfl

/-- Induction principle on `AssociatedGraded R F` along homogeneous symbols `F.symbol R k x`. -/
@[elab_as_elim]
theorem AssociatedGraded.induction_on {motive : F.AssociatedGraded R → Prop}
    (u : F.AssociatedGraded R) (zero : motive 0)
    (of : ∀ (k : ℕ) (x : F.stepSubmodule R k), motive (F.symbol R k x))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive u := by
  induction u using DirectSum.induction_on with
  | zero => exact zero
  | of k a => obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k a; exact of k x
  | add _ _ ih₁ ih₂ => exact add _ _ ih₁ ih₂

/-- Two `R`-linear maps out of `AssociatedGraded R F` agree if they agree on all homogeneous
symbols. -/
theorem AssociatedGraded.linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : F.AssociatedGraded R →ₗ[R] M}
    (h : ∀ (k : ℕ) (x : F.stepSubmodule R k), f (F.symbol R k x) = g (F.symbol R k x)) :
    f = g :=
  DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun u ↦ by
    obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k u
    exact h k x

/-- Two `R`-algebra homomorphisms out of `AssociatedGraded R F` agree if they agree on all
homogeneous symbols. -/
theorem AssociatedGraded.algHom_ext {S : Type*} [Semiring S] [Algebra R S]
    {f g : F.AssociatedGraded R →ₐ[R] S}
    (h : ∀ (k : ℕ) (x : F.stepSubmodule R k), f (F.symbol R k x) = g (F.symbol R k x)) :
    f = g := by
  apply AlgHom.toLinearMap_injective
  exact AssociatedGraded.linearMap_ext R F h

end AssociatedGradedDef

/-! ### 3. Functoriality and tensor products of associated graded algebras -/

section FunctorialityAndTensor

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- An `R`-algebra homomorphism `φ : A →ₐ[R] B` is filtered with respect to `F` and `G` if
`F.ideal k ≤ (G.ideal k).comap φ` for every `k : ℕ`. -/
@[expose] def IsFilteredAlgHom (F : AlgFiltration A) (G : AlgFiltration B) (φ : A →ₐ[R] B) :
    Prop :=
  ∀ k : ℕ, F.ideal k ≤ (G.ideal k).comap φ

/-- Definitional unfolding of `IsFilteredAlgHom`. -/
theorem isFilteredAlgHom_def (F : AlgFiltration A) (G : AlgFiltration B) (φ : A →ₐ[R] B) :
    IsFilteredAlgHom F G φ = ∀ k : ℕ, F.ideal k ≤ (G.ideal k).comap φ := rfl

/-- Characterization of `IsFilteredAlgHom` as `F.ideal k ≤ (G.ideal k).comap φ` for all `k`. -/
@[grind =]
theorem isFilteredAlgHom_iff {F : AlgFiltration A} {G : AlgFiltration B} {φ : A →ₐ[R] B} :
    IsFilteredAlgHom F G φ ↔ ∀ k : ℕ, F.ideal k ≤ (G.ideal k).comap φ := Iff.rfl

/-- The identity `R`-algebra homomorphism is filtered with respect to any filtration `F`. -/
theorem isFilteredAlgHom_id (F : AlgFiltration A) : IsFilteredAlgHom F F (AlgHom.id R A) :=
  fun _ _ hx ↦ hx

/-- Composition of filtered `R`-algebra homomorphisms is filtered. -/
theorem IsFilteredAlgHom.comp {F : AlgFiltration A} {G : AlgFiltration B} {H : AlgFiltration C}
    {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B} (hψ : IsFilteredAlgHom G H ψ)
    (hφ : IsFilteredAlgHom F G φ) : IsFilteredAlgHom F H (ψ.comp φ) :=
  fun k _ hx ↦ hψ k (hφ k hx)

variable (R)

/-- Induced `R`-linear map `GradedPiece R F k →ₗ[R] GradedPiece R G k` of a filtered algebra
homomorphism. -/
@[expose] def mapGradedPiece {F : AlgFiltration A} {G : AlgFiltration B} {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom F G φ) (k : ℕ) : F.GradedPiece R k →ₗ[R] G.GradedPiece R k :=
  Submodule.mapQ (F.grSubmodule R k) (G.grSubmodule R k)
    { toFun := fun x ↦ ⟨φ x.1, hφ k x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x.1) }
    fun _ hx ↦ hφ (k + 1) hx

@[simp]
theorem mapGradedPiece_principalSymbol {F : AlgFiltration A} {G : AlgFiltration B}
    {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom F G φ) (k : ℕ) (x : F.stepSubmodule R k) :
    mapGradedPiece R hφ k (F.principalSymbol R k x) =
      G.principalSymbol R k ⟨φ x.1, hφ k x.2⟩ := rfl

/-- Induced graded `R`-algebra homomorphism `AssociatedGraded R F →ₐ[R] AssociatedGraded R G` of a
filtered `R`-algebra homomorphism `φ : A →ₐ[R] B`. -/
@[expose] noncomputable def mapAssociatedGraded {F : AlgFiltration A} {G : AlgFiltration B}
    {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom F G φ) :
    F.AssociatedGraded R →ₐ[R] G.AssociatedGraded R :=
  DirectSum.toAlgebra R (F.GradedPiece R)
    (fun k ↦ DirectSum.lof R ℕ (G.GradedPiece R) k ∘ₗ mapGradedPiece R hφ k)
    (by
      change G.symbol R 0 ⟨φ 1, hφ 0 (by simp)⟩ = 1
      rw [← G.symbol_one R]
      exact G.symbol_congr R rfl (map_one φ))
    (fun {i j} x y ↦ by
      obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R i x
      obtain ⟨y, rfl⟩ := F.principalSymbol_surjective R j y
      change G.symbol R (i + j) ⟨φ (x.1 * y.1), _⟩ =
        G.symbol R i ⟨φ x.1, _⟩ * G.symbol R j ⟨φ y.1, _⟩
      rw [G.symbol_mul_symbol R]
      exact G.symbol_congr R rfl (map_mul φ x.1 y.1))

@[simp, grind =]
theorem mapAssociatedGraded_symbol {F : AlgFiltration A} {G : AlgFiltration B} {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom F G φ) {k : ℕ} (x : F.stepSubmodule R k) :
    mapAssociatedGraded R hφ (F.symbol R k x) = G.symbol R k ⟨φ x.1, hφ k x.2⟩ :=
  DirectSum.toAddMonoid_of
    (fun i ↦ (DirectSum.lof R ℕ (G.GradedPiece R) i ∘ₗ mapGradedPiece R hφ i).toAddMonoidHom)
    k (F.principalSymbol R k x)

@[simp]
theorem mapAssociatedGraded_id (F : AlgFiltration A) :
    mapAssociatedGraded R (isFilteredAlgHom_id (R := R) F) =
      AlgHom.id R (F.AssociatedGraded R) :=
  AssociatedGraded.algHom_ext R F fun _ x ↦ mapAssociatedGraded_symbol R _ x

/-- Functoriality of `mapAssociatedGraded` under composition of filtered `R`-algebra
homomorphisms. -/
theorem mapAssociatedGraded_comp {F : AlgFiltration A} {G : AlgFiltration B}
    {H : AlgFiltration C} {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B}
    (hψ : IsFilteredAlgHom G H ψ) (hφ : IsFilteredAlgHom F G φ) :
    mapAssociatedGraded R (hψ.comp hφ) =
      (mapAssociatedGraded R hψ).comp (mapAssociatedGraded R hφ) :=
  AssociatedGraded.algHom_ext R F fun _ x ↦ by simp

/-- The left tensor inclusion `A →ₐ[R] A ⊗[R] B` is filtered for `F.tensorProduct R G`. -/
theorem includeLeft_isFiltered (F : AlgFiltration A) (G : AlgFiltration B) :
    IsFilteredAlgHom F (F.tensorProduct R G)
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) :=
  F.ideal_le_comap_includeLeft R G

/-- The right tensor inclusion `B →ₐ[R] A ⊗[R] B` is filtered for `F.tensorProduct R G`. -/
theorem includeRight_isFiltered (F : AlgFiltration A) (G : AlgFiltration B) :
    IsFilteredAlgHom G (F.tensorProduct R G)
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) :=
  F.ideal_le_comap_includeRight R G

/-- Canonical `R`-algebra homomorphism `gr_F(A) ⊗_R gr_G(B) → gr_{F⊗G}(A ⊗_R B)` sending
`[a]_p ⊗ [b]_q ↦ [a ⊗ b]_{p + q}`. -/
@[expose] noncomputable def tensorAssociatedGraded (F : AlgFiltration A) (G : AlgFiltration B) :
    F.AssociatedGraded R ⊗[R] G.AssociatedGraded R →ₐ[R]
      (F.tensorProduct R G).AssociatedGraded R :=
  Algebra.TensorProduct.lift
    (mapAssociatedGraded R (includeLeft_isFiltered R F G))
    (mapAssociatedGraded R (includeRight_isFiltered R F G))
    (fun u v ↦ by
      refine AssociatedGraded.induction_on R F u (by simp)
        (fun p a ↦ AssociatedGraded.induction_on R G v (by simp) (fun q b ↦ ?_)
          fun y₁ y₂ ih₁ ih₂ ↦ by
            rw [map_add, Commute, SemiconjBy, mul_add, add_mul, ih₁.eq, ih₂.eq])
        fun x₁ x₂ ih₁ ih₂ ↦ by
          rw [map_add, Commute, SemiconjBy, add_mul, mul_add, ih₁.eq, ih₂.eq]
      simp only [Commute, SemiconjBy, mapAssociatedGraded_symbol, symbol_mul_symbol,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact (F.tensorProduct R G).symbol_congr R (Nat.add_comm p q) rfl)

/-- Evaluation of `tensorAssociatedGraded` on pure tensors `u ⊗ₜ[R] v`. -/
@[grind =]
theorem tensorAssociatedGraded_tmul (F : AlgFiltration A) (G : AlgFiltration B)
    (u : F.AssociatedGraded R) (v : G.AssociatedGraded R) :
    tensorAssociatedGraded R F G (u ⊗ₜ[R] v) =
      mapAssociatedGraded R (includeLeft_isFiltered R F G) u *
        mapAssociatedGraded R (includeRight_isFiltered R F G) v := rfl

@[simp, grind =]
theorem tensorAssociatedGraded_symbol_tmul (F : AlgFiltration A) (G : AlgFiltration B)
    {p q : ℕ} (a : F.stepSubmodule R p) (b : G.stepSubmodule R q) :
    tensorAssociatedGraded R F G (F.symbol R p a ⊗ₜ[R] G.symbol R q b) =
      (F.tensorProduct R G).symbol R (p + q)
        ⟨(a : A) ⊗ₜ[R] (b : B), F.tmul_mem_tensorProduct_ideal R G le_rfl a.2 b.2⟩ := by
  simp only [tensorAssociatedGraded_tmul, mapAssociatedGraded_symbol, symbol_mul_symbol,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The canonical map `gr_F(A) ⊗_R gr_G(B) → gr_{F⊗G}(A ⊗_R B)` is always surjective. -/
theorem tensorAssociatedGraded_surjective (F : AlgFiltration A) (G : AlgFiltration B) :
    Function.Surjective (tensorAssociatedGraded R F G) := by
  intro w
  refine AssociatedGraded.induction_on R (F.tensorProduct R G) w ⟨0, map_zero _⟩ (fun n z ↦ ?_)
    fun _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
  obtain ⟨z, hz⟩ := z
  let S : Submodule R (A ⊗[R] B) :=
    { carrier := { t : A ⊗[R] B | ∃ ht : t ∈ (F.tensorProduct R G).ideal n,
        ∃ u, tensorAssociatedGraded R F G u = (F.tensorProduct R G).symbol R n ⟨t, ht⟩ }
      zero_mem' := ⟨((F.tensorProduct R G).ideal n).zero_mem, 0, by
        rw [map_zero]
        exact (map_zero ((F.tensorProduct R G).symbol R n)).symm⟩
      add_mem' := fun ⟨hx, u₁, hu₁⟩ ⟨hy, u₂, hu₂⟩ ↦
        ⟨((F.tensorProduct R G).ideal n).add_mem hx hy, u₁ + u₂, by
          rw [map_add, hu₁, hu₂, ← map_add]
          rfl⟩
      smul_mem' := fun r _ ⟨hx, u, hu⟩ ↦
        ⟨((F.tensorProduct R G).stepSubmodule R n).smul_mem r hx, r • u, by
          rw [map_smul, hu, ← map_smul]
          rfl⟩ }
  have hle : ((F.tensorProduct R G).ideal n).restrictScalars R ≤ S := by
    change (F.tensorProduct R G).stepSubmodule R n ≤ S
    intro t ht
    change t ∈ (F.tensorProduct R G).ideal n at ht
    rw [F.mem_tensorProduct_ideal_iff R G,
      TauCeti.tensorFiltrationTail_eq_iSup_add_eq _ _ (fun _ _ h ↦ F.antitone h)
        (fun _ _ h ↦ G.antitone h) n] at ht
    have hle' : (⨆ p, ⨆ q, ⨆ (_ : p + q = n),
        Submodule.map₂ (TensorProduct.mk R A B)
          ((F.ideal p).restrictScalars R) ((G.ideal q).restrictScalars R)) ≤ S := by
      refine iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun hpq ↦ ?_
      rw [Submodule.map₂_le]
      intro a ha b hb
      subst hpq
      exact ⟨F.tmul_mem_tensorProduct_ideal R G le_rfl ha hb,
        F.symbol R p ⟨a, ha⟩ ⊗ₜ[R] G.symbol R q ⟨b, hb⟩,
        tensorAssociatedGraded_symbol_tmul R F G ⟨a, ha⟩ ⟨b, hb⟩⟩
    exact hle' ht
  obtain ⟨_, u, hu⟩ := hle hz
  exact ⟨u, hu⟩

end FunctorialityAndTensor

/-! ### 4. Unconditional associated graded invariance under completion -/

section CompletionGradedInvariance

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (F : AlgFiltration A)

/-- The canonical map `F.toCompletionₐ : A →ₐ[R] F.completion` is filtered for `F` and
`F.completionFiltration`. -/
theorem toCompletion_isFiltered :
    IsFilteredAlgHom F F.completionFiltration (F.toCompletionₐ (R := R)) := fun k _ ha ↦ by
  rw [Ideal.mem_comap, AlgFiltration.completionFiltration_ideal, toCompletionₐ_apply,
    F.toCompletion_mem_completionIdeal_iff]
  exact ha

/-- Graded `R`-algebra homomorphism `gr(ι_F) : AssociatedGraded R F →ₐ[R]
AssociatedGraded R F.completionFiltration` induced by `F.toCompletionₐ`. -/
@[expose] noncomputable def grToCompletion :
    F.AssociatedGraded R →ₐ[R] F.completionFiltration.AssociatedGraded R :=
  mapAssociatedGraded R (F.toCompletion_isFiltered R)

@[simp, grind =]
theorem grToCompletion_symbol {k : ℕ} (x : F.stepSubmodule R k) :
    F.grToCompletion R (F.symbol R k x) =
      F.completionFiltration.symbol R k
        ⟨F.toCompletionₐ (R := R) x.1, F.toCompletion_isFiltered R k x.2⟩ :=
  mapAssociatedGraded_symbol R (F.toCompletion_isFiltered R) x

private theorem exists_representative_sub_mem_completionIdeal_succ (k : ℕ) {x : F.completion}
    (hx : x ∈ F.completionIdeal k) :
    ∃ a ∈ F.ideal k, x - F.toCompletion a ∈ F.completionIdeal (k + 1) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (F.projection k x)
  have ha_mem : a ∈ F.ideal k := by
    cases k with
    | zero => simp
    | succ m =>
      rw [completionIdeal_succ, RingHom.mem_ker] at hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hfac := congrArg
        (Ideal.Quotient.factor (F.antitone (Nat.le_succ (m + 1)))) ha
      rw [Ideal.Quotient.factor_mk, F.factor_projection (Nat.le_succ m)] at hfac
      exact hfac.trans hx
  refine ⟨a, ha_mem, ?_⟩
  rw [completionIdeal_succ, RingHom.mem_ker, map_sub, F.projection_toCompletion, ha, sub_self]

private theorem mapGradedPiece_toCompletion_injective (k : ℕ) :
    Function.Injective (mapGradedPiece R (F.toCompletion_isFiltered R) k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k q
  rw [mapGradedPiece_principalSymbol, principalSymbol_eq_zero_iff] at hq
  change F.toCompletionₐ (R := R) x.1 ∈ F.completionFiltration.ideal (k + 1) at hq
  rw [F.completionFiltration_ideal, toCompletionₐ_apply,
    F.toCompletion_mem_completionIdeal_iff] at hq
  exact (F.principalSymbol_eq_zero_iff R x).mpr hq

private theorem mapGradedPiece_toCompletion_surjective (k : ℕ) :
    Function.Surjective (mapGradedPiece R (F.toCompletion_isFiltered R) k) := by
  intro q
  obtain ⟨x, rfl⟩ := F.completionFiltration.principalSymbol_surjective R k q
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ F.completionIdeal k := by
    simpa only [mem_stepSubmodule_iff, completionFiltration_ideal] using hx
  obtain ⟨a, ha_mem, hdiff⟩ := F.exists_representative_sub_mem_completionIdeal_succ k hx'
  refine ⟨F.principalSymbol R k ⟨a, ha_mem⟩, ?_⟩
  rw [mapGradedPiece_principalSymbol, principalSymbol_def, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq, mem_grSubmodule_iff, completionFiltration_ideal]
  change F.toCompletionₐ (R := R) a - x ∈ F.completionIdeal (k + 1)
  rw [toCompletionₐ_apply]
  simpa only [neg_sub] using (F.completionIdeal (k + 1)).neg_mem hdiff

/-- Unconditional bijectivity of `gr(ι_F) : AssociatedGraded R F →ₐ[R]
AssociatedGraded R F.completionFiltration`. -/
theorem grToCompletion_bijective : Function.Bijective (F.grToCompletion R) := by
  let e : ∀ k : ℕ, F.GradedPiece R k ≃ₗ[R] F.completionFiltration.GradedPiece R k :=
    fun k ↦ LinearEquiv.ofBijective (mapGradedPiece R (F.toCompletion_isFiltered R) k)
      ⟨F.mapGradedPiece_toCompletion_injective R k, F.mapGradedPiece_toCompletion_surjective R k⟩
  let inv : F.completionFiltration.AssociatedGraded R →ₗ[R] F.AssociatedGraded R :=
    DirectSum.toModule R ℕ (F.AssociatedGraded R)
      fun k ↦ DirectSum.lof R ℕ (F.GradedPiece R) k ∘ₗ (e k).symm.toLinearMap
  have hleft : Function.LeftInverse inv (F.grToCompletion R) := by
    intro z
    refine AssociatedGraded.induction_on R F z (by simp) (fun k x ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    rw [grToCompletion_symbol]
    change inv (DirectSum.lof R ℕ (F.completionFiltration.GradedPiece R) k
      (mapGradedPiece R (F.toCompletion_isFiltered R) k (F.principalSymbol R k x))) =
      F.symbol R k x
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    have hinv : ((e k).symm.toLinearMap) (mapGradedPiece R (F.toCompletion_isFiltered R) k
        (F.principalSymbol R k x)) = F.principalSymbol R k x :=
      (e k).left_inv (F.principalSymbol R k x)
    rw [hinv, lof_principalSymbol]
  have hright : Function.RightInverse inv (F.grToCompletion R) := by
    intro w
    refine AssociatedGraded.induction_on R F.completionFiltration w (by simp) (fun k y ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    change (F.grToCompletion R) (inv (DirectSum.lof R ℕ (F.completionFiltration.GradedPiece R) k
      (F.completionFiltration.principalSymbol R k y))) = F.completionFiltration.symbol R k y
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    obtain ⟨q, hq⟩ := (e k).surjective (F.completionFiltration.principalSymbol R k y)
    have hsymm : (e k).symm.toLinearMap (F.completionFiltration.principalSymbol R k y) = q :=
      (e k).symm_apply_eq.mpr hq.symm
    obtain ⟨x, rfl⟩ := F.principalSymbol_surjective R k q
    rw [hsymm, F.lof_principalSymbol R, F.grToCompletion_symbol R]
    simp only [F.completionFiltration.symbol_def R, LinearMap.comp_apply]
    congr 1
  exact ⟨hleft.injective, hright.surjective⟩

/-- Unconditional graded `R`-algebra isomorphism `AssociatedGraded R F ≃ₐ[R]
AssociatedGraded R F.completionFiltration` induced by `F.toCompletionₐ`. -/
@[expose] noncomputable def grToCompletionEquiv :
    F.AssociatedGraded R ≃ₐ[R] F.completionFiltration.AssociatedGraded R :=
  AlgEquiv.ofBijective (F.grToCompletion R) (F.grToCompletion_bijective R)

@[simp, grind =]
theorem grToCompletionEquiv_apply (z : F.AssociatedGraded R) :
    F.grToCompletionEquiv R z = F.grToCompletion R z := rfl

end CompletionGradedInvariance

/-! ### 5. Concrete separation and nilpotency witnesses -/

section Witnesses

/-- On `ℤ`, the discrete filtration `⊥ : AlgFiltration ℤ` is nilpotent and separated. -/
theorem isSeparated_bot_int : (⊥ : AlgFiltration ℤ).IsSeparated :=
  IsNilpotent.isSeparated ⟨1, bot_ideal_succ 0⟩

/-- On `ℤ`, the top filtration `⊤ : AlgFiltration ℤ` is not separated. -/
theorem not_isSeparated_top_int : ¬ (⊤ : AlgFiltration ℤ).IsSeparated := by
  rw [isSeparated_iff]
  intro h
  have h1 : (1 : ℤ) ∈ (⨅ k : ℕ, (⊤ : AlgFiltration ℤ).ideal k) :=
    (Submodule.mem_iInf _).mpr fun _ ↦ Submodule.mem_top
  rw [h, Ideal.mem_bot] at h1
  exact one_ne_zero h1

/-- On `ℤ[X]`, the `(X)`-adic filtration `(Ideal.span {Polynomial.X}).algFiltration` is
separated (`IsSeparated`). -/
theorem isSeparated_polynomial_X_int :
    (Ideal.span {Polynomial.X} : Ideal (Polynomial ℤ)).algFiltration.IsSeparated := by
  rw [isSeparated_iff, eq_bot_iff]
  intro p hp
  rw [Ideal.mem_bot]
  ext n
  have hmem : p ∈ (Ideal.span {Polynomial.X} : Ideal (Polynomial ℤ)).algFiltration.ideal (n + 1) :=
    (Submodule.mem_iInf _).mp hp (n + 1)
  rw [Ideal.algFiltration_ideal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, rfl⟩
  rw [Polynomial.coeff_X_pow_mul']
  simp

/-- On `ℤ[X]`, the `(X)`-adic filtration is not nilpotent (`X ^ N ≠ 0` for all `N`). -/
theorem not_isNilpotent_polynomial_X_int :
    ¬ (Ideal.span {Polynomial.X} : Ideal (Polynomial ℤ)).algFiltration.IsNilpotent := by
  rintro ⟨N, hN⟩
  have hmem : Polynomial.X ^ N ∈
      (Ideal.span {Polynomial.X} : Ideal (Polynomial ℤ)).algFiltration.ideal N := by
    rw [Ideal.algFiltration_ideal, Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl
  rw [hN, Ideal.mem_bot] at hmem
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff N) hmem
  simp at hcoeff

end Witnesses

end TauCeti.AlgFiltration
