/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.FineStructureDeterminacy.CombinatorialPrinciples

import PaperLib.SetTheory.FineStructureDeterminacy.JensenDiamond
import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquare

/-!
# Gödel Constructibility and Jensen Fine Structure

Formalizes the canonical fine-structural predicates, base-case witnesses, and main theorems for
Gödel's constructible universe $L$ and Jensen's hierarchy $(J_\alpha)_{\alpha \in \mathrm{On}}$,
together with their combinatorial and cardinal-arithmetic consequences under $V = L$ (all proved
under standard Lean axioms):

1. **Fine-structural predicates, base cases, and sharpness**:
   - `PaperLib.ZFSet.HasGlobalConstructibleWellOrder`: existence of a parameter-free $\Sigma_1$
     global well-ordering $<_L$ on `constructibleClass` with initial segments `jensen α` and exact
     order types $\omega$ on $J_1$ and $\kappa$ on $J_\kappa$ ($\kappa > \aleph_0$).
   - `PaperLib.ZFSet.HasSigmaUniformization`: $\Sigma_n$ uniformization over $(J_\alpha, \in)$,
     including the base case `PaperLib.ZFSet.hasSigmaUniformization_zero`.
   - `PaperLib.ZFSet.IsSigma1SetEmbedding`: $\Sigma_1$-elementary embeddings between set
     structures, with membership, identity, composition, and the sharpness obstruction
     `PaperLib.ZFSet.not_isSigma1SetEmbedding_singleton_empty_empty`.
   - `PaperLib.ZFSet.jensenSigmaHull`, `PaperLib.ZFSet.IsJensenHullParam`, and
     `PaperLib.ZFSet.IsStandardJensenParam`: $\Sigma_n$ Skolem hulls and standard parameters
     $p_n(J_\alpha)$, with monotonicity, base cases, and condensation uniqueness
     `PaperLib.ZFSet.jensen_condensation_unique`.
   - `PaperLib.ZFSet.exists_constructibleClass_superset_Iio`: bounded ordinal covering in $L$.
2. **Main constructibility and fine-structure theorems**:
   - $L = J$ (`PaperLib.ZFSet.constructibleClass_eq_jensenClass`),
     $L \models \mathrm{ZFC}$ (`PaperLib.ZFSet.isInnerModelZFC_constructibleClass`),
     $L \models \mathrm{GCH}$ (`PaperLib.ZFSet.satisfiesGCH_constructibleClass`),
     parameter-free $V = L$ sentence (`PaperLib.ZFSet.exists_constructibility_sentence`),
     global $\Sigma_1$ well-ordering (`PaperLib.ZFSet.hasGlobalConstructibleWellOrder`),
     $\Sigma_n$ uniformization (`PaperLib.ZFSet.hasSigmaUniformization_jensen`),
     standard parameters (`PaperLib.ZFSet.exists_isStandardJensenParam`), and
     Jensen condensation (`PaperLib.ZFSet.jensen_condensation`).
3. **Combinatorial and cardinal-arithmetic consequences of $V = L$**:
   - Stationary diamond (`PaperLib.ZFSet.hasDiamondOn_of_constructibleClass_eq_univ`),
     Jensen's square (`PaperLib.ZFSet.hasSquare_of_constructibleClass_eq_univ`),
     $\mathrm{GCH}$ (`PaperLib.ZFSet.gch_of_constructibleClass_eq_univ`), and
     $\mathrm{CH}$ (`PaperLib.ZFSet.continuum_eq_aleph_one_of_constructibleClass_eq_univ`).

## Main definitions

* `PaperLib.ZFSet.HasGlobalConstructibleWellOrder`, `PaperLib.ZFSet.HasSigmaUniformization`,
  `PaperLib.ZFSet.IsSigma1SetEmbedding`, `PaperLib.ZFSet.jensenSigmaHull`,
  `PaperLib.ZFSet.IsJensenHullParam`, `PaperLib.ZFSet.IsStandardJensenParam`.

## Main results

* `PaperLib.ZFSet.hasSigmaUniformization_zero`, `PaperLib.ZFSet.isSigma1SetEmbedding_id`,
  `PaperLib.ZFSet.IsSigma1SetEmbedding.comp`,
  `PaperLib.ZFSet.not_isSigma1SetEmbedding_singleton_empty_empty`,
  `PaperLib.ZFSet.jensen_condensation_unique`, `PaperLib.ZFSet.isJensenHullParam_zero_nil`,
  `PaperLib.ZFSet.isStandardJensenParam_zero`,
  `PaperLib.ZFSet.exists_constructibleClass_superset_Iio`.
* `PaperLib.ZFSet.constructibleClass_eq_jensenClass`,
  `PaperLib.ZFSet.isInnerModelZFC_constructibleClass`,
  `PaperLib.ZFSet.satisfiesGCH_constructibleClass`,
  `PaperLib.ZFSet.exists_constructibility_sentence`,
  `PaperLib.ZFSet.hasGlobalConstructibleWellOrder`,
  `PaperLib.ZFSet.hasSigmaUniformization_jensen`,
  `PaperLib.ZFSet.exists_isStandardJensenParam`,
  `PaperLib.ZFSet.jensen_condensation`.
* `PaperLib.ZFSet.hasDiamondOn_of_constructibleClass_eq_univ`,
  `PaperLib.ZFSet.hasSquare_of_constructibleClass_eq_univ`,
  `PaperLib.ZFSet.gch_of_constructibleClass_eq_univ`,
  `PaperLib.ZFSet.continuum_eq_aleph_one_of_constructibleClass_eq_univ`.

## References

* K. Gödel, *The Consistency of the Axiom of Choice and of the Generalized Continuum-Hypothesis
  with the Axioms of Set Theory*, Annals of Mathematics Studies, no. 3, Princeton University Press,
  1940.
* R. B. Jensen, *The fine structure of the constructible hierarchy*, Ann. Math. Logic **4** (1972),
  229–308, DOI `10.1016/0003-4843(72)90001-0`.
* K. J. Devlin, *Constructibility*, Perspectives in Mathematical Logic, Springer-Verlag, Berlin,
  1984, DOI `10.1007/978-3-662-21723-8`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  DOI `10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
-/

public section

universe u

open scoped Cardinal Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace PaperLib.ZFSet

open _root_.ZFSet

/-! ### Fine-Structural Predicates and Skolem Hulls -/

section FineStructurePredicates

/-- Predicate asserting that Gödel's constructible universe $L$ admits a parameter-free $\Sigma_1$
formula $\varphi_{<_L}$ in `FirstOrder.Language.set` defining a strict global well-ordering $<_L$
on `constructibleClass` in which every Jensen stage $J_\alpha$ ($J_\alpha \subseteq L$) is an
initial segment, with order type $\omega$ on $J_1 = V_\omega$ and order type $\kappa$ on
$J_\kappa$ for every uncountable cardinal $\kappa$. -/
@[expose] def HasGlobalConstructibleWellOrder : Prop :=
  (∀ α : Ordinal.{u}, ∀ x ∈ jensen α, x ∈ constructibleClass.{u}) ∧
  ∃ φWL : Language.set.BoundedFormula Empty 2,
    φWL.IsLevySigma 1 ∧
    IsWellOrder (constructibleClass.{u} : Type (u + 1))
      (fun x y ↦ φWL.Realize Empty.elim ![x, y]) ∧
    (∀ α : Ordinal.{u}, ∀ y : constructibleClass.{u}, y.1 ∈ jensen α →
      ∀ x : constructibleClass.{u}, φWL.Realize Empty.elim ![x, y] → x.1 ∈ jensen α) ∧
    (∃ (r : Shrink.{u} (jensen 1) → Shrink.{u} (jensen 1) → Prop)
      (_ : IsWellOrder (Shrink.{u} (jensen 1)) r),
      (∀ s₁ s₂ : Shrink.{u} (jensen 1),
        r s₁ s₂ ↔
          ∃ h₁ : ((equivShrink.{u} (jensen 1)).symm s₁).1 ∈ constructibleClass.{u},
          ∃ h₂ : ((equivShrink.{u} (jensen 1)).symm s₂).1 ∈ constructibleClass.{u},
            φWL.Realize Empty.elim
              ![(⟨_, h₁⟩ : constructibleClass.{u}), (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
      Ordinal.type r = Ordinal.omega0) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ < κ →
      ∃ (r : Shrink.{u} (jensen κ.ord) → Shrink.{u} (jensen κ.ord) → Prop)
        (_ : IsWellOrder (Shrink.{u} (jensen κ.ord)) r),
        (∀ s₁ s₂ : Shrink.{u} (jensen κ.ord),
          r s₁ s₂ ↔
            ∃ h₁ : ((equivShrink.{u} (jensen κ.ord)).symm s₁).1 ∈ constructibleClass.{u},
            ∃ h₂ : ((equivShrink.{u} (jensen κ.ord)).symm s₂).1 ∈ constructibleClass.{u},
              φWL.Realize Empty.elim
                ![(⟨_, h₁⟩ : constructibleClass.{u}), (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
        Ordinal.type r = κ.ord

/-- Definitional unfolding of `PaperLib.ZFSet.HasGlobalConstructibleWellOrder`. -/
theorem hasGlobalConstructibleWellOrder_def :
    HasGlobalConstructibleWellOrder.{u} =
      ((∀ α : Ordinal.{u}, ∀ x ∈ jensen α, x ∈ constructibleClass.{u}) ∧
        ∃ φWL : Language.set.BoundedFormula Empty 2,
          φWL.IsLevySigma 1 ∧
          IsWellOrder (constructibleClass.{u} : Type (u + 1))
            (fun x y ↦ φWL.Realize Empty.elim ![x, y]) ∧
          (∀ α : Ordinal.{u}, ∀ y : constructibleClass.{u}, y.1 ∈ jensen α →
            ∀ x : constructibleClass.{u}, φWL.Realize Empty.elim ![x, y] → x.1 ∈ jensen α) ∧
          (∃ (r : Shrink.{u} (jensen 1) → Shrink.{u} (jensen 1) → Prop)
            (_ : IsWellOrder (Shrink.{u} (jensen 1)) r),
            (∀ s₁ s₂ : Shrink.{u} (jensen 1),
              r s₁ s₂ ↔
                ∃ h₁ : ((equivShrink.{u} (jensen 1)).symm s₁).1 ∈ constructibleClass.{u},
                ∃ h₂ : ((equivShrink.{u} (jensen 1)).symm s₂).1 ∈ constructibleClass.{u},
                  φWL.Realize Empty.elim
                    ![(⟨_, h₁⟩ : constructibleClass.{u}),
                      (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
            Ordinal.type r = Ordinal.omega0) ∧
          ∀ κ : Cardinal.{u}, ℵ₀ < κ →
            ∃ (r : Shrink.{u} (jensen κ.ord) → Shrink.{u} (jensen κ.ord) → Prop)
              (_ : IsWellOrder (Shrink.{u} (jensen κ.ord)) r),
              (∀ s₁ s₂ : Shrink.{u} (jensen κ.ord),
                r s₁ s₂ ↔
                  ∃ h₁ : ((equivShrink.{u} (jensen κ.ord)).symm s₁).1 ∈ constructibleClass.{u},
                  ∃ h₂ : ((equivShrink.{u} (jensen κ.ord)).symm s₂).1 ∈ constructibleClass.{u},
                    φWL.Realize Empty.elim
                      ![(⟨_, h₁⟩ : constructibleClass.{u}),
                        (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
              Ordinal.type r = κ.ord) := rfl

/-- Characterization equivalence for `PaperLib.ZFSet.HasGlobalConstructibleWellOrder`. -/
@[grind =] theorem hasGlobalConstructibleWellOrder_iff :
    HasGlobalConstructibleWellOrder.{u} ↔
      (∀ α : Ordinal.{u}, ∀ x ∈ jensen α, x ∈ constructibleClass.{u}) ∧
      ∃ φWL : Language.set.BoundedFormula Empty 2,
        φWL.IsLevySigma 1 ∧
        IsWellOrder (constructibleClass.{u} : Type (u + 1))
          (fun x y ↦ φWL.Realize Empty.elim ![x, y]) ∧
        (∀ α : Ordinal.{u}, ∀ y : constructibleClass.{u}, y.1 ∈ jensen α →
          ∀ x : constructibleClass.{u}, φWL.Realize Empty.elim ![x, y] → x.1 ∈ jensen α) ∧
        (∃ (r : Shrink.{u} (jensen 1) → Shrink.{u} (jensen 1) → Prop)
          (_ : IsWellOrder (Shrink.{u} (jensen 1)) r),
          (∀ s₁ s₂ : Shrink.{u} (jensen 1),
            r s₁ s₂ ↔
              ∃ h₁ : ((equivShrink.{u} (jensen 1)).symm s₁).1 ∈ constructibleClass.{u},
              ∃ h₂ : ((equivShrink.{u} (jensen 1)).symm s₂).1 ∈ constructibleClass.{u},
                φWL.Realize Empty.elim
                  ![(⟨_, h₁⟩ : constructibleClass.{u}),
                    (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
          Ordinal.type r = Ordinal.omega0) ∧
        ∀ κ : Cardinal.{u}, ℵ₀ < κ →
          ∃ (r : Shrink.{u} (jensen κ.ord) → Shrink.{u} (jensen κ.ord) → Prop)
            (_ : IsWellOrder (Shrink.{u} (jensen κ.ord)) r),
            (∀ s₁ s₂ : Shrink.{u} (jensen κ.ord),
              r s₁ s₂ ↔
                ∃ h₁ : ((equivShrink.{u} (jensen κ.ord)).symm s₁).1 ∈ constructibleClass.{u},
                ∃ h₂ : ((equivShrink.{u} (jensen κ.ord)).symm s₂).1 ∈ constructibleClass.{u},
                  φWL.Realize Empty.elim
                    ![(⟨_, h₁⟩ : constructibleClass.{u}),
                      (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
            Ordinal.type r = κ.ord := Iff.rfl

/-- Predicate asserting $\Sigma_n$ uniformization over $(J_\alpha, \in)$: every $\Sigma_n$ binary
relation on $J_\alpha$ (with parameters in $J_\alpha$) is uniformized by a $\Sigma_n$ partial
function on $J_\alpha$ (with parameters in $J_\alpha$) having the same domain. -/
@[expose] def HasSigmaUniformization (α : Ordinal.{u}) (n : ℕ) : Prop :=
  ∀ (k : ℕ) (φ : Language.set.BoundedFormula Empty (k + 2))
    (p : Fin k → (jensen α : ZFClass.{u})),
    φ.IsLevySigma n →
    ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + 2))
      (q : Fin m → (jensen α : ZFClass.{u})),
      ψ.IsLevySigma n ∧
      (∀ x y : (jensen α : ZFClass.{u}),
        ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) →
        φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) ∧
      ∀ x : (jensen α : ZFClass.{u}),
        (∃ y : (jensen α : ZFClass.{u}),
          φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) →
        ∃ y : (jensen α : ZFClass.{u}),
          ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) ∧
          ∀ y' : (jensen α : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.cons y' (Fin.cons x q)) → y' = y

/-- Definitional unfolding of `PaperLib.ZFSet.HasSigmaUniformization`. -/
theorem hasSigmaUniformization_def (α : Ordinal.{u}) (n : ℕ) :
    HasSigmaUniformization α n =
      (∀ (k : ℕ) (φ : Language.set.BoundedFormula Empty (k + 2))
        (p : Fin k → (jensen α : ZFClass.{u})),
        φ.IsLevySigma n →
        ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + 2))
          (q : Fin m → (jensen α : ZFClass.{u})),
          ψ.IsLevySigma n ∧
          (∀ x y : (jensen α : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) →
            φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) ∧
          ∀ x : (jensen α : ZFClass.{u}),
            (∃ y : (jensen α : ZFClass.{u}),
              φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) →
            ∃ y : (jensen α : ZFClass.{u}),
              ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) ∧
              ∀ y' : (jensen α : ZFClass.{u}),
                ψ.Realize Empty.elim (Fin.cons y' (Fin.cons x q)) → y' = y) := rfl

/-- Characterization equivalence for `PaperLib.ZFSet.HasSigmaUniformization`. -/
@[grind =] theorem hasSigmaUniformization_iff {α : Ordinal.{u}} {n : ℕ} :
    HasSigmaUniformization α n ↔
      ∀ (k : ℕ) (φ : Language.set.BoundedFormula Empty (k + 2))
        (p : Fin k → (jensen α : ZFClass.{u})),
        φ.IsLevySigma n →
        ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + 2))
          (q : Fin m → (jensen α : ZFClass.{u})),
          ψ.IsLevySigma n ∧
          (∀ x y : (jensen α : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) →
            φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) ∧
          ∀ x : (jensen α : ZFClass.{u}),
            (∃ y : (jensen α : ZFClass.{u}),
              φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) →
            ∃ y : (jensen α : ZFClass.{u}),
              ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) ∧
              ∀ y' : (jensen α : ZFClass.{u}),
                ψ.Realize Empty.elim (Fin.cons y' (Fin.cons x q)) → y' = y := Iff.rfl

/-- Predicate asserting that $\pi : (M, \in) \to (N, \in)$ is a $\Sigma_1$-elementary embedding
between set structures $M, N : \mathrm{ZFSet}$. -/
@[expose] def IsSigma1SetEmbedding (M N : ZFSet.{u}) (π : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∃ hmap : ∀ x ∈ M, π x ∈ N,
    ∀ ⦃k : ℕ⦄ (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (M : ZFClass.{u})),
      (φ.IsDelta0 ∨ φ.IsLevySigma 1) →
      (φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : (N : ZFClass.{u}))))

/-- Definitional unfolding of `PaperLib.ZFSet.IsSigma1SetEmbedding`. -/
theorem isSigma1SetEmbedding_def (M N : ZFSet.{u}) (π : ZFSet.{u} → ZFSet.{u}) :
    IsSigma1SetEmbedding M N π =
      (∃ hmap : ∀ x ∈ M, π x ∈ N,
        ∀ ⦃k : ℕ⦄ (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (M : ZFClass.{u})),
          (φ.IsDelta0 ∨ φ.IsLevySigma 1) →
          (φ.Realize Empty.elim xs ↔
            φ.Realize Empty.elim
              (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : (N : ZFClass.{u}))))) := rfl

/-- Characterization equivalence for `PaperLib.ZFSet.IsSigma1SetEmbedding`. -/
@[grind =] theorem isSigma1SetEmbedding_iff {M N : ZFSet.{u}} {π : ZFSet.{u} → ZFSet.{u}} :
    IsSigma1SetEmbedding M N π ↔
      ∃ hmap : ∀ x ∈ M, π x ∈ N,
        ∀ ⦃k : ℕ⦄ (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (M : ZFClass.{u})),
          (φ.IsDelta0 ∨ φ.IsLevySigma 1) →
          (φ.Realize Empty.elim xs ↔
            φ.Realize Empty.elim
              (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : (N : ZFClass.{u})))) := Iff.rfl

/-- Fine-structural $\Sigma_n$ Skolem hull of $\rho \cup p$ inside $(J_\alpha, \in)$: the set of
elements $y \in J_\alpha$ uniquely definable over $(J_\alpha, \in)$ by a $\Sigma_n$ formula from
ordinals $< \rho$ and parameters in the finite list $p$. -/
@[expose] def jensenSigmaHull (α : Ordinal.{u}) (n : ℕ) (ρ : Ordinal.{u}) (p : List Ordinal.{u}) :
    Set ZFSet.{u} :=
  {y : ZFSet.{u} | ∃ hy : y ∈ jensen α,
    ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
      (ξ : Fin r → Ordinal.{u})
      (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
      (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α),
      (∀ i, ξ i < ρ) ∧ φ.IsLevySigma n ∧
      ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
        φ.Realize Empty.elim
          (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
            (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩)))}

/-- Definitional unfolding of `PaperLib.ZFSet.jensenSigmaHull`. -/
theorem jensenSigmaHull_def (α : Ordinal.{u}) (n : ℕ) (ρ : Ordinal.{u}) (p : List Ordinal.{u}) :
    jensenSigmaHull α n ρ p =
      {y : ZFSet.{u} | ∃ hy : y ∈ jensen α,
        ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
          (ξ : Fin r → Ordinal.{u})
          (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
          (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α),
          (∀ i, ξ i < ρ) ∧ φ.IsLevySigma n ∧
          ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
            φ.Realize Empty.elim
              (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
                (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
                (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩)))} := rfl

/-- Membership characterization for `PaperLib.ZFSet.jensenSigmaHull`. -/
theorem mem_jensenSigmaHull_iff {α : Ordinal.{u}} {n : ℕ} {ρ : Ordinal.{u}}
    {p : List Ordinal.{u}} {y : ZFSet.{u}} :
    y ∈ jensenSigmaHull α n ρ p ↔
      ∃ hy : y ∈ jensen α,
        ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
          (ξ : Fin r → Ordinal.{u})
          (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
          (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α),
          (∀ i, ξ i < ρ) ∧ φ.IsLevySigma n ∧
          ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
            φ.Realize Empty.elim
              (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
                (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
                (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩))) := Iff.rfl

/-- Predicate asserting that $p \in [\omega \cdot \alpha]^{<\omega}$ (strictly decreasing ordinal
list) generates all of $J_\alpha$ inside its $\Sigma_n$ Skolem hull over $\rho_n(J_\alpha)$. -/
@[expose] def IsJensenHullParam (α : Ordinal.{u}) (n : ℕ) (p : List Ordinal.{u}) : Prop :=
  p.Pairwise (· > ·) ∧ (∀ ξ ∈ p, ξ < Ordinal.omega0 * α) ∧
  ∀ y ∈ jensen α, y ∈ jensenSigmaHull α n (sigmaProjectum n (jensen α)) p

/-- Definitional unfolding of `PaperLib.ZFSet.IsJensenHullParam`. -/
theorem isJensenHullParam_def (α : Ordinal.{u}) (n : ℕ) (p : List Ordinal.{u}) :
    IsJensenHullParam α n p =
      (p.Pairwise (· > ·) ∧ (∀ ξ ∈ p, ξ < Ordinal.omega0 * α) ∧
      ∀ y ∈ jensen α, y ∈ jensenSigmaHull α n (sigmaProjectum n (jensen α)) p) := rfl

/-- Characterization equivalence for `PaperLib.ZFSet.IsJensenHullParam`. -/
@[grind =] theorem isJensenHullParam_iff {α : Ordinal.{u}} {n : ℕ} {p : List Ordinal.{u}} :
    IsJensenHullParam α n p ↔
      p.Pairwise (· > ·) ∧ (∀ ξ ∈ p, ξ < Ordinal.omega0 * α) ∧
      ∀ y ∈ jensen α, y ∈ jensenSigmaHull α n (sigmaProjectum n (jensen α)) p := Iff.rfl

/-- Jensen's standard parameter $p_n(J_\alpha)$: a valid $\Sigma_n$-hull parameter minimal under
the lexicographic order `List.Lex (· < ·)`. -/
@[expose] def IsStandardJensenParam (α : Ordinal.{u}) (n : ℕ) (p : List Ordinal.{u}) : Prop :=
  IsJensenHullParam α n p ∧
  ∀ q : List Ordinal.{u}, IsJensenHullParam α n q → ¬ List.Lex (· < ·) q p

/-- Definitional unfolding of `PaperLib.ZFSet.IsStandardJensenParam`. -/
theorem isStandardJensenParam_def (α : Ordinal.{u}) (n : ℕ) (p : List Ordinal.{u}) :
    IsStandardJensenParam α n p =
      (IsJensenHullParam α n p ∧
      ∀ q : List Ordinal.{u}, IsJensenHullParam α n q → ¬ List.Lex (· < ·) q p) := rfl

/-- Characterization equivalence for `PaperLib.ZFSet.IsStandardJensenParam`. -/
@[grind =] theorem isStandardJensenParam_iff {α : Ordinal.{u}} {n : ℕ} {p : List Ordinal.{u}} :
    IsStandardJensenParam α n p ↔
      IsJensenHullParam α n p ∧
      ∀ q : List Ordinal.{u}, IsJensenHullParam α n q → ¬ List.Lex (· < ·) q p := Iff.rfl

end FineStructurePredicates

/-! ### Basic Properties, Base Cases, and Sharpness -/

section BasicPropertiesAndWitnesses

/-- Over $J_0 = \emptyset$, every $\Sigma_n$ binary relation is vacuously uniformized by
itself. -/
@[simp] theorem hasSigmaUniformization_zero (n : ℕ) : HasSigmaUniformization.{u} 0 n :=
  fun k φ p hφ ↦ ⟨k, φ, p, hφ,
    fun x ↦ (notMem_empty x.1 (by simpa using x.2)).elim,
    fun x ↦ (notMem_empty x.1 (by simpa using x.2)).elim⟩

/-- A $\Sigma_1$-elementary set embedding `M → N` maps every element of `M` into `N`. -/
theorem IsSigma1SetEmbedding.mem {M N : ZFSet.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hπ : IsSigma1SetEmbedding M N π) {x : ZFSet.{u}} (hx : x ∈ M) : π x ∈ N :=
  hπ.1 x hx

/-- The identity map on any set `M` is a $\Sigma_1$-elementary self-embedding. -/
@[simp] theorem isSigma1SetEmbedding_id (M : ZFSet.{u}) : IsSigma1SetEmbedding M M id :=
  ⟨fun _ hx ↦ hx, fun _ _ _ _ ↦ Iff.rfl⟩

/-- Composition of $\Sigma_1$-elementary set embeddings is $\Sigma_1$-elementary. -/
theorem IsSigma1SetEmbedding.comp {M N P : ZFSet.{u}} {π₁ π₂ : ZFSet.{u} → ZFSet.{u}}
    (h₂ : IsSigma1SetEmbedding N P π₂) (h₁ : IsSigma1SetEmbedding M N π₁) :
    IsSigma1SetEmbedding M P (π₂ ∘ π₁) := by
  obtain ⟨hm₁, he₁⟩ := h₁
  obtain ⟨hm₂, he₂⟩ := h₂
  refine ⟨fun x hx ↦ hm₂ _ (hm₁ x hx), fun k φ xs hφ ↦ ?_⟩
  exact (he₁ φ xs hφ).trans (he₂ φ (fun i ↦ ⟨π₁ (xs i).1, hm₁ _ (xs i).2⟩) hφ)

/-- Sharpness witness: no map defines a $\Sigma_1$-elementary embedding from `({∅} : ZFSet.{u})`
into `∅`. -/
theorem not_isSigma1SetEmbedding_singleton_empty_empty (π : ZFSet.{u} → ZFSet.{u}) :
    ¬ IsSigma1SetEmbedding ({∅} : ZFSet.{u}) ∅ π :=
  fun ⟨hmap, _⟩ ↦ notMem_empty _ (hmap ∅ (mem_singleton.mpr rfl))

/-- Uniqueness in Jensen condensation: any set `M` equals `jensen β` for at most one ordinal `β`. -/
theorem jensen_condensation_unique {M : ZFSet.{u}} {β₁ β₂ : Ordinal.{u}}
    (h₁ : M = jensen β₁) (h₂ : M = jensen β₂) : β₁ = β₂ :=
  jensen_injective (h₁.symm.trans h₂)

/-- Every element of `jensenSigmaHull α n ρ p` belongs to `jensen α`. -/
theorem jensenSigmaHull_subset_jensen {α : Ordinal.{u}} {n : ℕ} {ρ : Ordinal.{u}}
    {p : List Ordinal.{u}} :
    jensenSigmaHull α n ρ p ⊆ (jensen α : _root_.Set ZFSet.{u}) :=
  fun _ ⟨hy, _⟩ ↦ hy

/-- Monotonicity of `jensenSigmaHull` in the ordinal bound `ρ`. -/
theorem jensenSigmaHull_mono_ord {α : Ordinal.{u}} {n : ℕ} {ρ₁ ρ₂ : Ordinal.{u}}
    {p : List Ordinal.{u}} (hρ : ρ₁ ≤ ρ₂) :
    jensenSigmaHull α n ρ₁ p ⊆ jensenSigmaHull α n ρ₂ p :=
  fun _ ⟨hy, r, φ, ξ, hξM, hpM, hξlt, hφ, huniq⟩ ↦
    ⟨hy, r, φ, ξ, hξM, hpM, fun i ↦ lt_of_lt_of_le (hξlt i) hρ, hφ, huniq⟩

/-- Base case: the empty list `[]` is a $\Sigma_n$ hull parameter at $J_0 = \emptyset$. -/
@[simp] theorem isJensenHullParam_zero_nil (n : ℕ) : IsJensenHullParam.{u} 0 n [] :=
  ⟨List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim,
    fun _ hy ↦ (notMem_empty _ (jensen_zero ▸ hy)).elim⟩

/-- Any standard parameter for `(α, n)` is a valid $\Sigma_n$ hull parameter. -/
theorem IsStandardJensenParam.isJensenHullParam {α : Ordinal.{u}} {n : ℕ} {p : List Ordinal.{u}}
    (hp : IsStandardJensenParam α n p) : IsJensenHullParam α n p :=
  hp.1

/-- Any standard parameter `p` is lexicographically minimal among $\Sigma_n$ hull parameters. -/
theorem IsStandardJensenParam.not_lex_lt {α : Ordinal.{u}} {n : ℕ} {p q : List Ordinal.{u}}
    (hp : IsStandardJensenParam α n p) (hq : IsJensenHullParam α n q) : ¬ List.Lex (· < ·) q p :=
  hp.2 q hq

/-- Base case: the empty list `[]` is a standard parameter for $J_0 = \emptyset$. -/
@[simp] theorem isStandardJensenParam_zero (n : ℕ) : IsStandardJensenParam.{u} 0 n [] :=
  ⟨isJensenHullParam_zero_nil n, fun _ _ hlex ↦ by cases hlex⟩

/-- For every ordinal `α`, the von Neumann ordinal `α.toZFSet ∈ constructibleClass` covers
`Set.Iio α` as a constructible set of ordinals of cardinality `α.card`. -/
theorem exists_constructibleClass_superset_Iio (α : Ordinal.{u}) :
    ∃ Y ∈ constructibleClass.{u},
      (∀ ξ ∈ _root_.Set.Iio α, ξ.toZFSet ∈ Y) ∧ (∀ y ∈ Y, y.IsOrdinal) ∧ Y.card = α.card :=
  ⟨α.toZFSet, toZFSet_mem_constructibleClass α,
    fun _ hξ ↦ Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ,
    fun _ hy ↦ (isOrdinal_toZFSet α).mem hy, Ordinal.card_toZFSet α⟩

end BasicPropertiesAndWitnesses

/-! ### Gödel's Constructible Universe and Jensen Fine-Structure Theorems -/

section FineStructureTheorems

/-- Equality of Gödel's and Jensen's constructible universes: $L = J$. -/
theorem constructibleClass_eq_jensenClass :
    constructibleClass.{u} = jensenClass.{u} :=
  constructibleClass_eq_jensenClass_aux

/-- Gödel's constructible universe $L$ is a transitive inner model of $\mathrm{ZFC}$. -/
theorem isInnerModelZFC_constructibleClass :
    constructibleClass.{u}.IsInnerModelZFC :=
  isInnerModelZFC_constructibleClass_aux

/-- Gödel's constructible universe $L$ satisfies the relativized Generalized Continuum Hypothesis
($L \models \mathrm{GCH}$). -/
theorem satisfiesGCH_constructibleClass :
    constructibleClass.{u}.SatisfiesGCH :=
  satisfiesGCH_constructibleClass_aux

/-- Parameter-free $\mathcal{L}_{\in}$-sentence characterizing $V = L$ across all inner models
of $\mathrm{ZFC}$, and satisfied by `constructibleClass`. -/
theorem exists_constructibility_sentence :
    ∃ axVL : Language.set.Sentence,
      (∀ M : ZFClass.{u}, M.IsInnerModelZFC →
        (M ⊨ axVL ↔ ∀ x ∈ M, x ∈ constructibleClass.{u})) ∧
      constructibleClass.{u} ⊨ axVL :=
  exists_axVL

/-- Gödel's constructible universe $L$ admits a parameter-free $\Sigma_1$-definable global
well-ordering $<_L$ in which every Jensen stage $J_\alpha$ is an initial segment, with order type
$\omega$ on $J_1 = V_\omega$ and order type $\kappa$ on $J_\kappa$ for every uncountable cardinal
$\kappa$. -/
theorem hasGlobalConstructibleWellOrder : HasGlobalConstructibleWellOrder.{u} :=
  ⟨fun α _ hx ↦ constructibleClass_eq_jensenClass_aux.symm ▸ mem_jensenClass_iff.mpr ⟨α, hx⟩,
    phiGlobalWL.{u}, isLevySigma_phiGlobalWL, isWellOrder_phiGlobalWL_constructibleClass,
    initSeg_jensen_phiGlobalWL, ordType_jensen_one_phiGlobalWL,
    fun _ hκ ↦ ordType_jensen_card_phiGlobalWL hκ⟩

/-- Jensen $\Sigma_n$ uniformization holds on $(J_\alpha, \in)$ for all $\alpha > 0$ and
$n \ge 1$. -/
theorem hasSigmaUniformization_jensen {α : Ordinal.{u}} {n : ℕ} (hα : 0 < α) (hn : 1 ≤ n) :
    HasSigmaUniformization α n :=
  hasSigmaUniformization_jensen_aux hα hn

/-- Every positive Jensen stage $J_\alpha$ admits a $\Sigma_n$ standard parameter $p_n(J_\alpha)$
for every $n \ge 1$. -/
theorem exists_isStandardJensenParam {α : Ordinal.{u}} {n : ℕ} (hα : 0 < α) (hn : 1 ≤ n) :
    ∃ p : List Ordinal.{u}, IsStandardJensenParam α n p :=
  exists_isStandardJensenParam_aux hα hn

/-- **Jensen Condensation Lemma**: every transitive set $M$ admitting a $\Sigma_1$-elementary
embedding into $J_\alpha$ ($\alpha > 0$) equals $J_\beta$ for a unique $\beta \le \alpha$. -/
theorem jensen_condensation {α : Ordinal.{u}} {M : ZFSet.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hα : 0 < α) (hM : M.IsTransitive) (hπ : IsSigma1SetEmbedding M (jensen α) π) :
    ∃! β : Ordinal.{u}, β ≤ α ∧ M = jensen β :=
  let ⟨hmap, helem⟩ := hπ
  jensen_condensation_aux hα hM hmap helem

end FineStructureTheorems

/-! ### Combinatorial and Cardinal-Arithmetic Consequences of $V = L$ -/

section ConstructibilityConsequences

/-- Under $V = L$, Jensen's stationary diamond principle $\Diamond_\kappa(S)$ holds for every
regular uncountable cardinal $\kappa$ and stationary subset $S \subseteq \kappa$. -/
theorem hasDiamondOn_of_constructibleClass_eq_univ
    (hVL : constructibleClass.{u} = _root_.Set.univ)
    {κ : Cardinal.{u}} {S : _root_.Set κ.ord.ToType} (hreg : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hS : IsStationary S) : Cardinal.HasDiamondOn κ S :=
  hasDiamondOn_of_constructibleClass_eq_univ_aux hVL hreg hunc hS

/-- Under $V = L$, Jensen's square principle $\Box_\kappa$ holds for every infinite cardinal
$\kappa$. -/
theorem hasSquare_of_constructibleClass_eq_univ
    (hVL : constructibleClass.{u} = _root_.Set.univ)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : Cardinal.HasSquare κ :=
  hasSquare_of_constructibleClass_eq_univ_aux hVL hκ

/-- Under $V = L$, the Generalized Continuum Hypothesis holds: $2^\kappa = \kappa^+$ for every
infinite cardinal $\kappa$. -/
theorem gch_of_constructibleClass_eq_univ
    (hVL : constructibleClass.{u} = _root_.Set.univ)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : (2 : Cardinal.{u}) ^ κ = Order.succ κ :=
  (ZFClass.satisfiesGCH_univ_iff.mp (hVL ▸ satisfiesGCH_constructibleClass.{u})) κ hκ

/-- Under $V = L$, the Continuum Hypothesis holds: $2^{\aleph_0} = \aleph_1$. -/
theorem continuum_eq_aleph_one_of_constructibleClass_eq_univ
    (hVL : constructibleClass.{u} = _root_.Set.univ) :
    (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = ℵ₁ := by
  simpa [Cardinal.succ_aleph0] using
    gch_of_constructibleClass_eq_univ.{u} hVL (le_refl (ℵ₀ : Cardinal.{u}))

end ConstructibilityConsequences

end PaperLib.ZFSet
