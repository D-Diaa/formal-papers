/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# Chromatic Symmetric Functions, Quasisymmetric Refinements, and Unicellular LLT Polynomials

For a finite vertex-ordered simple graph $G = (V, E)$, Stanley's chromatic symmetric polynomial
and Shareshian and Wachs's chromatic quasisymmetric polynomial refine proper vertex colorings by
ordered edge ascents, while the unicellular LLT polynomial sums the same ascent weight over all
vertex colorings. On natural unit-interval graphs, the chromatic quasisymmetric polynomial is
symmetric by the Shareshian–Wachs adjacent-color odd-run involution and defines a homogeneous
element of `TauCeti.SymmetricFunction R`. Every proof in this module relies strictly on standard
Lean axioms.

## Main declarations

- `SimpleGraph.coloringAscents`, `SimpleGraph.coloringMonomial`,
  `SimpleGraph.chromaticQuasisymPoly`, `SimpleGraph.chromaticSymPoly`,
  `SimpleGraph.unicellularLLTPoly`: ordered coloring ascents, monomial weights, and the chromatic
  quasisymmetric, chromatic symmetric, and unicellular LLT polynomials in $M$ variables.
- `SimpleGraph.IsNaturalUnitInterval`: natural unit-interval graphs, closed under `comap` by
  strictly monotone maps and induced subgraphs.
- `SimpleGraph.IsNaturalUnitInterval.chromaticQuasisymPoly_isSymmetric`,
  `SimpleGraph.chromaticSymPoly_isSymmetric`,
  `SimpleGraph.IsNaturalUnitInterval.chromaticStable`,
  `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun`,
  `SimpleGraph.IsNaturalUnitInterval.specialization_chromaticSymFun`: Shareshian–Wachs symmetry
  and the chromatic quasisymmetric function in `TauCeti.SymmetricFunction R`.
-/

public section

namespace SimpleGraph

open Finset MvPolynomial

/-! ### 1. Ordered coloring ascents, chromatic polynomials, and unicellular LLT polynomials -/

section OrderedColorings

/-- The number of **ordered coloring ascents** of $\kappa : V \to \alpha$ on $G$: edges $\{u, v\}$
with $u < v$ and $\kappa(u) < \kappa(v)$. -/
noncomputable def coloringAscents {V α : Type*} [Fintype V] [Preorder V] [Preorder α]
    (G : SimpleGraph V) (κ : V → α) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter
    fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ κ p.1 < κ p.2).card

private theorem coloringAscents_eq_filter {V α : Type*} [Fintype V] [Preorder V] [Preorder α]
    (G : SimpleGraph V) (κ : V → α)
    [DecidablePred fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ κ p.1 < κ p.2] :
    G.coloringAscents κ =
      ((Finset.univ ×ˢ Finset.univ).filter
        fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ κ p.1 < κ p.2).card := by
  unfold coloringAscents
  congr 1
  ext p
  simp only [Finset.mem_filter]

/-- Definitional expansion of `SimpleGraph.coloringAscents`. -/
theorem coloringAscents_def {V α : Type*} [Fintype V] [Preorder V] [Preorder α]
    (G : SimpleGraph V) (κ : V → α) :
    G.coloringAscents κ = by
      classical
      exact ((Finset.univ ×ˢ Finset.univ).filter
        fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ κ p.1 < κ p.2).card :=
  (rfl)

/-- The **monomial weight** $\prod_{v \in V} x_{\kappa(v)}$ of a coloring $\kappa : V \to
\mathrm{Fin}\,M$. -/
noncomputable def coloringMonomial {V : Type*} [Fintype V] (R : Type*) [CommSemiring R] {M : ℕ}
    (κ : V → Fin M) : MvPolynomial (Fin M) R :=
  ∏ v : V, MvPolynomial.X (κ v)

/-- Definitional expansion of `SimpleGraph.coloringMonomial`. -/
theorem coloringMonomial_def {V : Type*} [Fintype V] (R : Type*) [CommSemiring R] {M : ℕ}
    (κ : V → Fin M) : coloringMonomial R κ = ∏ v : V, MvPolynomial.X (κ v) :=
  (rfl)

/-- Color-multiplicity product expansion $x^\kappa = \prod_{c < M} x_c^{|\kappa^{-1}(c)|}$. -/
theorem coloringMonomial_eq_prod_pow {V : Type*} [Fintype V] (R : Type*) [CommSemiring R] {M : ℕ}
    (κ : V → Fin M) :
    coloringMonomial R κ =
      ∏ c : Fin M, (MvPolynomial.X c : MvPolynomial (Fin M) R) ^
        (Finset.univ.filter fun v : V ↦ κ v = c).card := by
  rw [coloringMonomial_def, ← Finset.prod_fiberwise_of_maps_to (g := κ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  calc
    ∏ v ∈ Finset.univ.filter (fun v : V ↦ κ v = c),
        (MvPolynomial.X (κ v) : MvPolynomial (Fin M) R)
      = ∏ _v ∈ Finset.univ.filter (fun v : V ↦ κ v = c),
          (MvPolynomial.X c : MvPolynomial (Fin M) R) :=
        Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    _ = (MvPolynomial.X c : MvPolynomial (Fin M) R) ^
          (Finset.univ.filter fun v : V ↦ κ v = c).card :=
        Finset.prod_const _

private theorem rename_coloringMonomial {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    {M N : ℕ} (f : Fin M → Fin N) (κ : V → Fin M) :
    MvPolynomial.rename f (coloringMonomial R κ) = coloringMonomial R (f ∘ κ) := by
  simp [coloringMonomial_def, map_prod]

private theorem map_coloringMonomial {V : Type*} [Fintype V] {R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) {M : ℕ} (κ : V → Fin M) :
    MvPolynomial.map f (coloringMonomial R κ) = coloringMonomial S κ := by
  simp [coloringMonomial_def, map_prod]

private theorem coloringMonomial_isHomogeneous {V : Type*} [Fintype V] (R : Type*)
    [CommSemiring R] {M : ℕ} (κ : V → Fin M) :
    (coloringMonomial R κ).IsHomogeneous (Fintype.card V) := by
  rw [coloringMonomial_def]
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset V)
    (fun v ↦ (MvPolynomial.X (κ v) : MvPolynomial (Fin M) R)) (fun _ ↦ 1)
    (fun v _ ↦ MvPolynomial.isHomogeneous_X R (κ v))
  simpa [Finset.sum_const, Finset.card_univ] using h

/-- Shareshian and Wachs's **chromatic quasisymmetric polynomial**
$X_G(x_0, \dots, x_{M-1}; q) = \sum_{\kappa\text{ proper}} q^{\mathrm{asc}(\kappa)} x^\kappa$. -/
noncomputable def chromaticQuasisymPoly {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) : MvPolynomial (Fin M) R := by
  classical
  exact ∑ κ ∈ (Finset.univ : Finset (V → Fin M)).filter
      (fun κ ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v),
    (q ^ G.coloringAscents κ) • coloringMonomial R κ

/-- Definitional expansion of `SimpleGraph.chromaticQuasisymPoly`. -/
theorem chromaticQuasisymPoly_def {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) :
    G.chromaticQuasisymPoly R q M = by
      classical
      exact ∑ κ ∈ (Finset.univ : Finset (V → Fin M)).filter
          (fun κ ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v),
        (q ^ G.coloringAscents κ) • coloringMonomial R κ :=
  (rfl)

private theorem chromaticQuasisymPoly_eq_sum {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) [Fintype (V → Fin M)]
    [DecidablePred fun κ : V → Fin M ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v] :
    G.chromaticQuasisymPoly R q M =
      ∑ κ ∈ (Finset.univ : Finset (V → Fin M)).filter
          (fun κ : V → Fin M ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v),
        (q ^ G.coloringAscents κ) • coloringMonomial R κ := by
  unfold chromaticQuasisymPoly
  congr 1
  ext κ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Stanley's **chromatic symmetric polynomial** $X_G(x_0, \dots, x_{M-1}) = X_G(x; 1)$. -/
noncomputable def chromaticSymPoly {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (G : SimpleGraph V) (M : ℕ) : MvPolynomial (Fin M) R :=
  G.chromaticQuasisymPoly R 1 M

/-- Definitional expansion of `SimpleGraph.chromaticSymPoly`. -/
theorem chromaticSymPoly_def {V : Type*} [Fintype V] [Preorder V] (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) (M : ℕ) : G.chromaticSymPoly R M = G.chromaticQuasisymPoly R 1 M :=
  (rfl)

/-- The **unicellular LLT polynomial** $L_G(x_0, \dots, x_{M-1}; q) =
\sum_{\kappa : V \to \mathrm{Fin}\,M} q^{\mathrm{asc}(\kappa)} x^\kappa$. -/
noncomputable def unicellularLLTPoly {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) : MvPolynomial (Fin M) R := by
  classical
  exact ∑ κ : V → Fin M, (q ^ G.coloringAscents κ) • coloringMonomial R κ

/-- Definitional expansion of `SimpleGraph.unicellularLLTPoly`. -/
theorem unicellularLLTPoly_def {V : Type*} [Fintype V] [Preorder V] (R : Type*) [CommSemiring R]
    (q : R) (G : SimpleGraph V) (M : ℕ) :
    G.unicellularLLTPoly R q M = by
      classical
      exact ∑ κ : V → Fin M, (q ^ G.coloringAscents κ) • coloringMonomial R κ :=
  (rfl)

private theorem unicellularLLTPoly_eq_sum {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) [Fintype (V → Fin M)] :
    G.unicellularLLTPoly R q M =
      ∑ κ ∈ (Finset.univ : Finset (V → Fin M)),
        (q ^ G.coloringAscents κ) • coloringMonomial R κ := by
  unfold unicellularLLTPoly
  congr 1
  ext κ
  simp only [Finset.mem_univ]

/-- Coefficient-ring functoriality of `SimpleGraph.chromaticQuasisymPoly`. -/
theorem map_chromaticQuasisymPoly {V : Type*} [Fintype V] [Preorder V] {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S) (q : R) (G : SimpleGraph V) (M : ℕ) :
    MvPolynomial.map f (G.chromaticQuasisymPoly R q M) = G.chromaticQuasisymPoly S (f q) M := by
  classical
  rw [chromaticQuasisymPoly_eq_sum R q G M, chromaticQuasisymPoly_eq_sum S (f q) G M, map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, map_pow,
    map_coloringMonomial]

/-- Coefficient-ring functoriality of `SimpleGraph.chromaticSymPoly`. -/
theorem map_chromaticSymPoly {V : Type*} [Fintype V] [Preorder V] {R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (G : SimpleGraph V) (M : ℕ) :
    MvPolynomial.map f (G.chromaticSymPoly R M) = G.chromaticSymPoly S M := by
  simpa [chromaticSymPoly_def] using G.map_chromaticQuasisymPoly f 1 M

/-- Coefficient-ring functoriality of `SimpleGraph.unicellularLLTPoly`. -/
theorem map_unicellularLLTPoly {V : Type*} [Fintype V] [Preorder V] {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S) (q : R) (G : SimpleGraph V) (M : ℕ) :
    MvPolynomial.map f (G.unicellularLLTPoly R q M) = G.unicellularLLTPoly S (f q) M := by
  classical
  rw [unicellularLLTPoly_eq_sum R q G M, unicellularLLTPoly_eq_sum S (f q) G M, map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, map_pow,
    map_coloringMonomial]

private theorem aeval_snoc_zero_coloringMonomial {V : Type*} [Fintype V] (R : Type*)
    [CommSemiring R] {M : ℕ} (κ : V → Fin (M + 1)) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R) 0)
        (coloringMonomial R κ) =
      if h : ∀ v, κ v ≠ Fin.last M then
        coloringMonomial R (fun v ↦ (κ v).castPred (h v))
      else 0 := by
  classical
  rw [coloringMonomial_def, map_prod]
  split_ifs with h
  · rw [coloringMonomial_def]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [MvPolynomial.aeval_X]
    conv_lhs => rw [← Fin.castSucc_castPred (κ v) (h v)]
    rw [Fin.snoc_castSucc]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hv, MvPolynomial.aeval_X, Fin.snoc_last])

private theorem coloringAscents_castSucc_comp {V : Type*} [Fintype V] [Preorder V]
    (G : SimpleGraph V) {M : ℕ} (κ : V → Fin M) :
    G.coloringAscents (Fin.castSucc ∘ κ) = G.coloringAscents κ := by
  classical
  rw [coloringAscents_eq_filter, coloringAscents_eq_filter]
  congr 1

private theorem aeval_snoc_zero_term_castSucc {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) {M : ℕ} (κ : V → Fin M) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R) 0)
        ((q ^ G.coloringAscents (Fin.castSucc ∘ κ)) • coloringMonomial R (Fin.castSucc ∘ κ)) =
      (q ^ G.coloringAscents κ) • coloringMonomial R κ := by
  have hnot : ∀ v, (Fin.castSucc ∘ κ) v ≠ Fin.last M := fun v ↦ Fin.castSucc_ne_last (κ v)
  rw [map_smul, aeval_snoc_zero_coloringMonomial, dite_eq_left_of_eq_true (eq_true hnot),
    coloringAscents_castSucc_comp]
  exact congrArg ((q ^ G.coloringAscents κ) • coloringMonomial R ·)
    (funext fun v ↦ Fin.castPred_castSucc _)

/-- Setting $x_M \mapsto 0$ specializes `chromaticQuasisymPoly` from $M + 1$ to $M$ variables. -/
theorem aeval_snoc_zero_chromaticQuasisymPoly {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R) 0)
        (G.chromaticQuasisymPoly R q (M + 1)) =
      G.chromaticQuasisymPoly R q M := by
  classical
  rw [chromaticQuasisymPoly_eq_sum R q G (M + 1), chromaticQuasisymPoly_eq_sum R q G M, map_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun κ _ _ ↦ Fin.castSucc ∘ κ) ?_ ?_ ?_ ?_
  · intro κ hκ _
    rw [Finset.mem_filter] at hκ ⊢
    exact ⟨Finset.mem_univ _, fun u v huv ↦ (Fin.castSucc_injective M).ne (hκ.2 huv)⟩
  · intro κ₁ _ _ κ₂ _ _ h
    funext v
    exact Fin.castSucc_injective M (congrFun h v)
  · intro κ' hκ' hne
    rw [Finset.mem_filter] at hκ'
    have hnot : ∀ v, κ' v ≠ Fin.last M := by
      by_contra hall
      refine hne ?_
      rw [map_smul, aeval_snoc_zero_coloringMonomial,
        dite_eq_right_of_eq_false (eq_false hall), smul_zero]
    let κ₀ : V → Fin M := fun v ↦ (κ' v).castPred (hnot v)
    have hcomp : Fin.castSucc ∘ κ₀ = κ' := funext fun v ↦ Fin.castSucc_castPred (κ' v) (hnot v)
    refine ⟨κ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, hcomp⟩
    · intro u v huv heq
      apply hκ'.2 huv
      rw [← hcomp]; exact congrArg Fin.castSucc heq
    · intro hzero
      refine hne ?_
      rw [← hcomp, aeval_snoc_zero_term_castSucc, hzero]
  · intro κ _ _
    exact (aeval_snoc_zero_term_castSucc R q G κ).symm

/-- Setting $x_M \mapsto 0$ specializes `chromaticSymPoly` from $M + 1$ to $M$ variables. -/
theorem aeval_snoc_zero_chromaticSymPoly {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (G : SimpleGraph V) (M : ℕ) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R) 0)
        (G.chromaticSymPoly R (M + 1)) =
      G.chromaticSymPoly R M :=
  G.aeval_snoc_zero_chromaticQuasisymPoly R 1 M

/-- Setting $x_M \mapsto 0$ specializes `unicellularLLTPoly` from $M + 1$ to $M$ variables. -/
theorem aeval_snoc_zero_unicellularLLTPoly {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin M → MvPolynomial (Fin M) R) 0)
        (G.unicellularLLTPoly R q (M + 1)) =
      G.unicellularLLTPoly R q M := by
  classical
  rw [unicellularLLTPoly_eq_sum R q G (M + 1), unicellularLLTPoly_eq_sum R q G M, map_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun κ _ _ ↦ Fin.castSucc ∘ κ) (fun _ _ _ ↦ Finset.mem_univ _)
    ?_ ?_ ?_
  · intro κ₁ _ _ κ₂ _ _ h
    funext v
    exact Fin.castSucc_injective M (congrFun h v)
  · intro κ' _ hne
    have hnot : ∀ v, κ' v ≠ Fin.last M := by
      by_contra hall
      refine hne ?_
      rw [map_smul, aeval_snoc_zero_coloringMonomial,
        dite_eq_right_of_eq_false (eq_false hall), smul_zero]
    let κ₀ : V → Fin M := fun v ↦ (κ' v).castPred (hnot v)
    have hcomp : Fin.castSucc ∘ κ₀ = κ' := funext fun v ↦ Fin.castSucc_castPred (κ' v) (hnot v)
    refine ⟨κ₀, Finset.mem_univ _, ?_, hcomp⟩
    intro hzero
    refine hne ?_
    rw [← hcomp, aeval_snoc_zero_term_castSucc, hzero]
  · intro κ _ _
    exact (aeval_snoc_zero_term_castSucc R q G κ).symm

/-- `chromaticQuasisymPoly` is homogeneous of degree $|V|$. -/
theorem chromaticQuasisymPoly_isHomogeneous {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) :
    (G.chromaticQuasisymPoly R q M).IsHomogeneous (Fintype.card V) := by
  classical
  rw [chromaticQuasisymPoly_eq_sum R q G M]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun κ _ ↦ ?_
  rw [← MvPolynomial.C_mul']
  simpa using (MvPolynomial.isHomogeneous_C (Fin M) (q ^ G.coloringAscents κ)).mul
    (coloringMonomial_isHomogeneous R κ)

/-- `chromaticSymPoly` is homogeneous of degree $|V|$. -/
theorem chromaticSymPoly_isHomogeneous {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (G : SimpleGraph V) (M : ℕ) :
    (G.chromaticSymPoly R M).IsHomogeneous (Fintype.card V) :=
  G.chromaticQuasisymPoly_isHomogeneous R 1 M

/-- `unicellularLLTPoly` is homogeneous of degree $|V|$. -/
theorem unicellularLLTPoly_isHomogeneous {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) :
    (G.unicellularLLTPoly R q M).IsHomogeneous (Fintype.card V) := by
  classical
  rw [unicellularLLTPoly_eq_sum R q G M]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun κ _ ↦ ?_
  rw [← MvPolynomial.C_mul']
  simpa using (MvPolynomial.isHomogeneous_C (Fin M) (q ^ G.coloringAscents κ)).mul
    (coloringMonomial_isHomogeneous R κ)

/-- In zero variables ($M = 0$), `chromaticQuasisymPoly` is $1$ on an empty graph and $0$ when
$V$ is nonempty. -/
theorem chromaticQuasisymPoly_zero_vars {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) :
    G.chromaticQuasisymPoly R q 0 = if Fintype.card V = 0 then 1 else 0 := by
  classical
  rw [chromaticQuasisymPoly_eq_sum R q G 0]
  split_ifs with hV
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    let κ₀ : V → Fin 0 := isEmptyElim
    have hasc : G.coloringAscents κ₀ = 0 := by
      rw [coloringAscents_eq_filter]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨u, _⟩ _ ↦
        isEmptyElim u)
    have hmon : coloringMonomial R κ₀ = 1 :=
      Finset.prod_eq_one fun v _ ↦ isEmptyElim v
    refine (Finset.sum_congr (s₂ := ({κ₀} : Finset (V → Fin 0))) (Finset.ext fun κ ↦ ?_)
      fun _ _ ↦ rfl).trans ?_
    · exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim κ κ₀),
        fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ isEmptyElim u⟩⟩
    · rw [Finset.sum_singleton, hasc, pow_zero, one_smul, hmon]
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
    exact Finset.sum_eq_zero fun κ _ ↦ Fin.elim0 (κ v₀)

/-- In zero variables ($M = 0$), `unicellularLLTPoly` is $1$ on an empty graph and $0$ when
$V$ is nonempty. -/
theorem unicellularLLTPoly_zero_vars {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (q : R) (G : SimpleGraph V) :
    G.unicellularLLTPoly R q 0 = if Fintype.card V = 0 then 1 else 0 := by
  classical
  rw [unicellularLLTPoly_eq_sum R q G 0]
  split_ifs with hV
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    let κ₀ : V → Fin 0 := isEmptyElim
    have hasc : G.coloringAscents κ₀ = 0 := by
      rw [coloringAscents_eq_filter]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨u, _⟩ _ ↦
        isEmptyElim u)
    have hmon : coloringMonomial R κ₀ = 1 :=
      Finset.prod_eq_one fun v _ ↦ isEmptyElim v
    refine (Finset.sum_congr (s₂ := ({κ₀} : Finset (V → Fin 0))) (Finset.ext fun κ ↦ ?_)
      fun _ _ ↦ rfl).trans ?_
    · exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim κ κ₀),
        fun _ ↦ Finset.mem_univ _⟩
    · rw [Finset.sum_singleton, hasc, pow_zero, one_smul, hmon]
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
    exact Finset.sum_eq_zero fun κ _ ↦ Fin.elim0 (κ v₀)

end OrderedColorings

/-! ### 2. Natural unit-interval graphs and Shareshian–Wachs symmetry -/

section NaturalUnitInterval

/-- A vertex-preordered graph $G$ is a **natural unit-interval graph** if whenever $u < v < w$ and
$u$ is adjacent to $w$, $v$ is adjacent to both $u$ and $w$. -/
def IsNaturalUnitInterval {V : Type*} [Preorder V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, u < v → v < w → G.Adj u w → G.Adj u v ∧ G.Adj v w

/-- Definitional expansion of `SimpleGraph.IsNaturalUnitInterval`. -/
theorem isNaturalUnitInterval_def {V : Type*} [Preorder V] (G : SimpleGraph V) :
    G.IsNaturalUnitInterval =
      ∀ ⦃u v w : V⦄, u < v → v < w → G.Adj u w → G.Adj u v ∧ G.Adj v w :=
  (rfl)

/-- Logical characterization of `SimpleGraph.IsNaturalUnitInterval`. -/
theorem isNaturalUnitInterval_iff {V : Type*} [Preorder V] {G : SimpleGraph V} :
    G.IsNaturalUnitInterval ↔
      ∀ ⦃u v w : V⦄, u < v → v < w → G.Adj u w → G.Adj u v ∧ G.Adj v w :=
  Iff.rfl

/-- Pulling back a natural unit-interval graph along a strictly monotone map preserves
`IsNaturalUnitInterval`. -/
theorem IsNaturalUnitInterval.comap {V W : Type*} [Preorder V] [Preorder W] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) {f : W → V} (hf : StrictMono f) :
    (G.comap f).IsNaturalUnitInterval :=
  fun _ _ _ huv hvw hadj ↦ hG (hf huv) (hf hvw) hadj

/-- Every induced subgraph of a natural unit-interval graph is a natural unit-interval graph. -/
theorem IsNaturalUnitInterval.induce {V : Type*} [Preorder V] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (s : Set V) :
    (G.induce s).IsNaturalUnitInterval :=
  fun _ _ _ huv hvw hadj ↦ hG huv hvw hadj

@[simp]
theorem isNaturalUnitInterval_bot (V : Type*) [Preorder V] :
    (⊥ : SimpleGraph V).IsNaturalUnitInterval :=
  fun _ _ _ _ _ h ↦ h.elim

@[simp]
theorem isNaturalUnitInterval_top (V : Type*) [Preorder V] :
    (⊤ : SimpleGraph V).IsNaturalUnitInterval :=
  fun _ _ _ huv hvw _ ↦ ⟨huv.ne, hvw.ne⟩

/-- Stanley's chromatic polynomial $X_G(x; 1)$ is symmetric for every finite simple graph $G$. -/
theorem chromaticSymPoly_isSymmetric {V : Type*} [Fintype V] [Preorder V] (R : Type*)
    [CommSemiring R] (G : SimpleGraph V) (M : ℕ) :
    (G.chromaticSymPoly R M).IsSymmetric := by
  classical
  intro σ
  rw [chromaticSymPoly_def, chromaticQuasisymPoly_eq_sum R 1 G M, map_sum]
  refine Finset.sum_bij (fun κ _ ↦ σ ∘ κ) ?_ ?_ ?_ ?_
  · intro κ hκ
    rw [Finset.mem_filter] at hκ ⊢
    exact ⟨Finset.mem_univ _, fun u v huv ↦ σ.injective.ne (hκ.2 huv)⟩
  · intro κ₁ _ κ₂ _ h
    funext v
    exact σ.injective (congrFun h v)
  · intro κ' hκ'
    rw [Finset.mem_filter] at hκ'
    exact ⟨σ.symm ∘ κ', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u v huv ↦ σ.symm.injective.ne (hκ'.2 huv)⟩, funext fun v ↦ σ.apply_symm_apply (κ' v)⟩
  · intro κ _
    simp [rename_coloringMonomial]

/-! #### Adjacent-color odd-run involution for Shareshian–Wachs symmetry -/

private noncomputable def idxOfMem {V : Type*} [LinearOrder V] (S : Finset V) {v : V}
    (hv : v ∈ S) : Fin S.card :=
  Classical.choose ((Finset.range_orderEmbOfFin S rfl).symm ▸ Finset.mem_coe.mpr hv)

private theorem orderEmb_idxOfMem {V : Type*} [LinearOrder V] (S : Finset V) {v : V}
    (hv : v ∈ S) : S.orderEmbOfFin rfl (idxOfMem S hv) = v :=
  Classical.choose_spec ((Finset.range_orderEmbOfFin S rfl).symm ▸ Finset.mem_coe.mpr hv)

private theorem idxOfMem_orderEmb {V : Type*} [LinearOrder V] (S : Finset V) (x : Fin S.card) :
    idxOfMem S (S.orderEmbOfFin_mem rfl x) = x :=
  (S.orderEmbOfFin rfl).injective (orderEmb_idxOfMem S (S.orderEmbOfFin_mem rfl x))

private def runConn {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ} (s : Fin r ↪o V)
    (x y : Fin r) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < r), min x.1 y.1 ≤ j → j < max x.1 y.1 →
    G.Adj (s ⟨j, Nat.lt_of_succ_lt hj⟩) (s ⟨j + 1, hj⟩)

private theorem runConn_refl {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) : runConn G s x x := by
  intro j _ h1 h2; omega

private theorem runConn_symm {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) {x y : Fin r} (h : runConn G s x y) : runConn G s y x :=
  fun j hj h1 h2 ↦ h j hj (by omega) (by omega)

private theorem runConn_trans {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) {x y z : Fin r} (hxy : runConn G s x y) (hyz : runConn G s y z) :
    runConn G s x z := by
  intro j hj h1 h2
  rcases (by omega : (min x.1 y.1 ≤ j ∧ j < max x.1 y.1) ∨
      (min y.1 z.1 ≤ j ∧ j < max y.1 z.1)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hxy j hj ha hb
  · exact hyz j hj ha hb

private noncomputable def runClass {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (runConn G s x)

private theorem mem_runClass_iff {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) {x y : Fin r} : y ∈ runClass G s x ↔ runConn G s x y := by
  classical
  simp [runClass]

private theorem mem_runClass_self {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) : x ∈ runClass G s x :=
  (mem_runClass_iff G s).mpr (runConn_refl G s x)

private theorem runClass_eq_of_conn {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) {x y : Fin r} (h : runConn G s x y) :
    runClass G s x = runClass G s y := by
  ext z
  simp only [mem_runClass_iff]
  exact ⟨runConn_trans G s (runConn_symm G s h), runConn_trans G s h⟩

private noncomputable def runMin {r : ℕ} (C : Finset (Fin r)) : ℕ :=
  if h : C.Nonempty then (C.min' h).1 else 0

private noncomputable def runMax {r : ℕ} (C : Finset (Fin r)) : ℕ :=
  if h : C.Nonempty then (C.max' h).1 else 0

private theorem runMin_eq_val_min' {r : ℕ} (C : Finset (Fin r)) (hne : C.Nonempty) :
    runMin C = (C.min' hne).1 := by
  simp [runMin, hne]

private theorem runMax_eq_val_max' {r : ℕ} (C : Finset (Fin r)) (hne : C.Nonempty) :
    runMax C = (C.max' hne).1 := by
  simp [runMax, hne]

private theorem runMax_lt {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) : runMax (runClass G s x) < r := by
  have hne : (runClass G s x).Nonempty := ⟨x, mem_runClass_self G s x⟩
  rw [runMax_eq_val_max' _ hne]
  exact ((runClass G s x).max' hne).2

private theorem runMin_le_runMax {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) : runMin (runClass G s x) ≤ runMax (runClass G s x) := by
  have hne : (runClass G s x).Nonempty := ⟨x, mem_runClass_self G s x⟩
  rw [runMin_eq_val_min' _ hne, runMax_eq_val_max' _ hne]
  exact Fin.le_iff_val_le_val.mp (le_trans ((runClass G s x).min'_le x (mem_runClass_self G s x))
    ((runClass G s x).le_max' x (mem_runClass_self G s x)))

private theorem runClass_eq_Icc {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) :
    runClass G s x = Finset.Icc
      ⟨runMin (runClass G s x), Nat.lt_of_le_of_lt (runMin_le_runMax G s x) (runMax_lt G s x)⟩
      ⟨runMax (runClass G s x), runMax_lt G s x⟩ := by
  have hne : (runClass G s x).Nonempty := ⟨x, mem_runClass_self G s x⟩
  let p := (runClass G s x).min' hne
  let q := (runClass G s x).max' hne
  have hp_lt : runMin (runClass G s x) < r :=
    Nat.lt_of_le_of_lt (runMin_le_runMax G s x) (runMax_lt G s x)
  have hp_eq : (⟨runMin (runClass G s x), hp_lt⟩ : Fin r) = p :=
    Fin.ext (runMin_eq_val_min' _ hne)
  have hq_eq : (⟨runMax (runClass G s x), runMax_lt G s x⟩ : Fin r) = q :=
    Fin.ext (runMax_eq_val_max' _ hne)
  rw [hp_eq, hq_eq]
  ext y
  rw [Finset.mem_Icc]
  refine ⟨fun hy ↦ ⟨(runClass G s x).min'_le y hy, (runClass G s x).le_max' y hy⟩,
    fun ⟨hpy, hyq⟩ ↦ ?_⟩
  have hp : runConn G s x p := (mem_runClass_iff G s).mp ((runClass G s x).min'_mem hne)
  have hq : runConn G s x q := (mem_runClass_iff G s).mp ((runClass G s x).max'_mem hne)
  have hpq : runConn G s p q := runConn_trans G s (runConn_symm G s hp) hq
  have hpy' : runConn G s p y := fun j hj h1 h2 ↦
    hpq j hj (by have := Fin.le_iff_val_le_val.mp hpy; omega)
      (by have := Fin.le_iff_val_le_val.mp hyq; omega)
  exact (mem_runClass_iff G s).mpr (runConn_trans G s hp hpy')

private theorem card_runClass {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) :
    (runClass G s x).card = runMax (runClass G s x) + 1 - runMin (runClass G s x) := by
  conv_lhs => rw [runClass_eq_Icc G s x]
  exact Fin.card_Icc _ _

private theorem mem_runClass_iff_le {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x y : Fin r) :
    y ∈ runClass G s x ↔ runMin (runClass G s x) ≤ y.1 ∧ y.1 ≤ runMax (runClass G s x) := by
  conv_lhs => rw [runClass_eq_Icc G s x]
  rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]

private theorem adj_on_runClass {V : Type*} [LinearOrder V] (G : SimpleGraph V) {r : ℕ}
    (s : Fin r ↪o V) (x : Fin r) {j : ℕ} (h1 : runMin (runClass G s x) ≤ j)
    (h2 : j < runMax (runClass G s x)) :
    G.Adj (s ⟨j, Nat.lt_trans h2 (runMax_lt G s x)⟩)
      (s ⟨j + 1, Nat.lt_of_le_of_lt h2 (runMax_lt G s x)⟩) := by
  let p_fin : Fin r :=
    ⟨runMin (runClass G s x), Nat.lt_of_le_of_lt (runMin_le_runMax G s x) (runMax_lt G s x)⟩
  let q_fin : Fin r := ⟨runMax (runClass G s x), runMax_lt G s x⟩
  have hp_mem : p_fin ∈ runClass G s x :=
    (mem_runClass_iff_le G s x p_fin).mpr ⟨le_rfl, runMin_le_runMax G s x⟩
  have hq_mem : q_fin ∈ runClass G s x :=
    (mem_runClass_iff_le G s x q_fin).mpr ⟨runMin_le_runMax G s x, le_rfl⟩
  have hp := (mem_runClass_iff G s).mp hp_mem
  have hq := (mem_runClass_iff G s).mp hq_mem
  have hp_val : p_fin.1 = runMin (runClass G s x) := rfl
  have hq_val : q_fin.1 = runMax (runClass G s x) := rfl
  exact runConn_trans G s (runConn_symm G s hp) hq j
    (Nat.lt_of_le_of_lt h2 (runMax_lt G s x)) (by omega) (by omega)

private noncomputable def twoColorSet {V : Type*} [Fintype V] {M : ℕ} (a b : Fin M)
    (κ : V → Fin M) : Finset V :=
  Finset.univ.filter fun v ↦ κ v = a ∨ κ v = b

private theorem mem_twoColorSet {V : Type*} [Fintype V] {M : ℕ} {a b : Fin M} {κ : V → Fin M}
    {v : V} : v ∈ twoColorSet a b κ ↔ κ v = a ∨ κ v = b := by
  simp [twoColorSet]

private noncomputable def swFlipOn {V : Type*} [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    {M : ℕ} (a b : Fin M) (κ : V → Fin M) (v : V) : Fin M := by
  classical
  exact if hv : v ∈ S then
    if (runClass G (S.orderEmbOfFin rfl) (idxOfMem S hv)).card % 2 = 1 then
      Equiv.swap a b (κ v)
    else κ v
  else κ v

private theorem swFlipOn_of_not_mem {V : Type*} [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    {M : ℕ} (a b : Fin M) (κ : V → Fin M) {v : V} (hv : v ∉ S) :
    swFlipOn G S a b κ v = κ v := by
  classical
  simp [swFlipOn, hv]

private theorem swFlipOn_orderEmb {V : Type*} [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    {M : ℕ} (a b : Fin M) (κ : V → Fin M) (x : Fin S.card) :
    swFlipOn G S a b κ (S.orderEmbOfFin rfl x) =
      if (runClass G (S.orderEmbOfFin rfl) x).card % 2 = 1 then
        Equiv.swap a b (κ (S.orderEmbOfFin rfl x))
      else κ (S.orderEmbOfFin rfl x) := by
  classical
  have hv : S.orderEmbOfFin rfl x ∈ S := S.orderEmbOfFin_mem rfl x
  simp only [swFlipOn, dite_eq_left_of_eq_true (eq_true hv), idxOfMem_orderEmb]

private theorem swFlipOn_swFlipOn {V : Type*} [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    {M : ℕ} (a b : Fin M) (κ : V → Fin M) :
    swFlipOn G S a b (swFlipOn G S a b κ) = κ := by
  classical
  funext v
  by_cases hv : v ∈ S
  · simp only [swFlipOn, dite_eq_left_of_eq_true (eq_true hv)]
    split_ifs <;> simp
  · simp [swFlipOn, hv]

private theorem twoColorSet_swFlipOn {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {M : ℕ} (a b : Fin M) (κ : V → Fin M) :
    twoColorSet a b (swFlipOn G (twoColorSet a b κ) a b κ) = twoColorSet a b κ := by
  classical
  ext v
  simp only [mem_twoColorSet]
  by_cases hv : v ∈ twoColorSet a b κ
  · have hmem := mem_twoColorSet.mp hv
    simp only [swFlipOn, dite_eq_left_of_eq_true (eq_true hv)]
    split_ifs
    · rcases hmem with h | h <;> simp [h]
    · exact ⟨fun _ ↦ hmem, fun _ ↦ hmem⟩
  · rw [swFlipOn_of_not_mem _ _ _ _ _ hv]

private theorem adj_consec_of_proper {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) {S : Finset V} {M : ℕ} {a b : Fin M} {κ : V → Fin M}
    (hS : ∀ v ∈ S, κ v = a ∨ κ v = b) (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v)
    (x y : Fin S.card) (hadj : G.Adj (S.orderEmbOfFin rfl x) (S.orderEmbOfFin rfl y))
    (hxy : x < y) : y.1 = x.1 + 1 := by
  set s := S.orderEmbOfFin rfl
  by_contra hne
  have hlt : x.1 + 1 < y.1 := by
    have := Fin.lt_def.mp hxy; omega
  let z : Fin S.card := ⟨x.1 + 1, Nat.lt_trans hlt y.2⟩
  have hxz : x < z := Fin.mk_lt_mk.mpr (Nat.lt_succ_self x.1)
  have hzy : z < y := Fin.mk_lt_mk.mpr hlt
  obtain ⟨h1, h2⟩ := hG (s.strictMono hxz) (s.strictMono hzy) hadj
  rcases hS _ (S.orderEmbOfFin_mem rfl x) with hxa | hxb <;>
    rcases hS _ (S.orderEmbOfFin_mem rfl z) with hza | hzb <;>
    rcases hS _ (S.orderEmbOfFin_mem rfl y) with hya | hyb
  · exact hκ h1 (hxa.trans hza.symm)
  · exact hκ h1 (hxa.trans hza.symm)
  · exact hκ hadj (hxa.trans hya.symm)
  · exact hκ h2 (hzb.trans hyb.symm)
  · exact hκ h2 (hza.trans hya.symm)
  · exact hκ hadj (hxb.trans hyb.symm)
  · exact hκ h1 (hxb.trans hzb.symm)
  · exact hκ h1 (hxb.trans hzb.symm)

private theorem runConn_of_adj_proper {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) {S : Finset V} {M : ℕ} {a b : Fin M} {κ : V → Fin M}
    (hS : ∀ v ∈ S, κ v = a ∨ κ v = b) (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v)
    {x y : Fin S.card} (hadj : G.Adj (S.orderEmbOfFin rfl x) (S.orderEmbOfFin rfl y)) :
    runConn G (S.orderEmbOfFin rfl) x y := by
  set s := S.orderEmbOfFin rfl
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hy : y.1 = x.1 + 1 := adj_consec_of_proper hG hS hκ x y hadj hlt
    intro j hj h1 h2
    have hjx : j = x.1 := by omega
    have h1eq : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin S.card) = x := Fin.ext hjx
    have h2eq : (⟨j + 1, hj⟩ : Fin S.card) = y := Fin.ext (by change j + 1 = y.1; omega)
    rwa [h1eq, h2eq]
  · exact (G.loopless.irrefl _ hadj).elim
  · refine runConn_symm G s ?_
    have hx : x.1 = y.1 + 1 := adj_consec_of_proper hG hS hκ y x hadj.symm hgt
    intro j hj h1 h2
    have hjy : j = y.1 := by omega
    have h1eq : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin S.card) = y := Fin.ext hjy
    have h2eq : (⟨j + 1, hj⟩ : Fin S.card) = x := Fin.ext (by change j + 1 = x.1; omega)
    rwa [h1eq, h2eq, adj_comm]

private theorem swFlipOn_proper {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) {M : ℕ} (a b : Fin M) {κ : V → Fin M}
    (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v) :
    ∀ ⦃u v : V⦄, G.Adj u v →
      swFlipOn G (twoColorSet a b κ) a b κ u ≠ swFlipOn G (twoColorSet a b κ) a b κ v := by
  set S := twoColorSet a b κ
  have hS : ∀ w ∈ S, κ w = a ∨ κ w = b := fun _ hw ↦ mem_twoColorSet.mp hw
  intro u v hadj
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [← orderEmb_idxOfMem S hu, ← orderEmb_idxOfMem S hv, swFlipOn_orderEmb, swFlipOn_orderEmb]
    have hadj' : G.Adj (S.orderEmbOfFin rfl (idxOfMem S hu))
        (S.orderEmbOfFin rfl (idxOfMem S hv)) := by
      rwa [orderEmb_idxOfMem, orderEmb_idxOfMem]
    rw [runClass_eq_of_conn G _ (runConn_of_adj_proper hG hS hκ hadj')]
    split_ifs
    · exact (Equiv.swap a b).injective.ne (hκ hadj')
    · exact hκ hadj'
  · intro heq
    have hmem : u ∈ twoColorSet a b (swFlipOn G S a b κ) := (twoColorSet_swFlipOn G a b κ).symm ▸ hu
    have hcol := mem_twoColorSet.mp hmem
    rw [swFlipOn_of_not_mem G S a b κ hv] at heq
    exact hv (mem_twoColorSet.mpr (heq ▸ hcol))
  · intro heq
    have hmem : v ∈ twoColorSet a b (swFlipOn G S a b κ) := (twoColorSet_swFlipOn G a b κ).symm ▸ hv
    have hcol := mem_twoColorSet.mp hmem
    rw [swFlipOn_of_not_mem G S a b κ hu] at heq
    exact hu (mem_twoColorSet.mpr (heq.symm ▸ hcol))
  · rw [swFlipOn_of_not_mem G S a b κ hu, swFlipOn_of_not_mem G S a b κ hv]
    exact hκ hadj

private theorem color_alt_on_run {V : Type*} [LinearOrder V] {G : SimpleGraph V} {S : Finset V}
    {M : ℕ} {a b : Fin M} {κ : V → Fin M} (hS : ∀ v ∈ S, κ v = a ∨ κ v = b)
    (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v) (x : Fin S.card) :
    let s := S.orderEmbOfFin rfl
    let C := runClass G s x
    let p₀ := runMin C
    let q₀ := runMax C
    have hp_lt : p₀ < S.card := Nat.lt_of_le_of_lt (runMin_le_runMax G s x) (runMax_lt G s x)
    ∀ (k : ℕ) (hk : p₀ + k ≤ q₀),
      κ (s ⟨p₀ + k, Nat.lt_of_le_of_lt hk (runMax_lt G s x)⟩) =
        if k % 2 = 0 then κ (s ⟨p₀, hp_lt⟩) else Equiv.swap a b (κ (s ⟨p₀, hp_lt⟩)) := by
  intro s C p₀ q₀ hp_lt k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : p₀ + k ≤ q₀ := by omega
    have hprev := ih hk'
    have hlt_q : p₀ + k < q₀ := by omega
    have hadj := adj_on_runClass G s x (Nat.le_add_right p₀ k) hlt_q
    have hne := hκ hadj
    have hp_mem := hS _ (S.orderEmbOfFin_mem rfl ⟨p₀, hp_lt⟩)
    have hsucc_lt : (p₀ + k) + 1 < S.card := Nat.lt_of_le_of_lt hlt_q (runMax_lt G s x)
    have hmem2 := hS _ (S.orderEmbOfFin_mem rfl ⟨(p₀ + k) + 1, hsucc_lt⟩)
    have hidx : (⟨p₀ + (k + 1), Nat.lt_of_le_of_lt hk (runMax_lt G s x)⟩ : Fin S.card) =
        ⟨(p₀ + k) + 1, hsucc_lt⟩ := Fin.ext (Nat.add_assoc p₀ k 1).symm
    rw [hidx]
    by_cases hev : k % 2 = 0
    · have hodd : ¬ (k + 1) % 2 = 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hprev
      rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim]
      rcases hp_mem with hpa | hpb <;> rcases hmem2 with h2a | h2b
      · exact (hne (hprev.trans (hpa.trans h2a.symm))).elim
      · rw [h2b, hpa, Equiv.swap_apply_left]
      · rw [h2a, hpb, Equiv.swap_apply_right]
      · exact (hne (hprev.trans (hpb.trans h2b.symm))).elim
    · have hev' : (k + 1) % 2 = 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim] at hprev
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev' h]
      rcases hp_mem with hpa | hpb <;> rcases hmem2 with h2a | h2b
      · rw [h2a, hpa]
      · exfalso; rw [hpa, Equiv.swap_apply_left] at hprev; exact hne (hprev.trans h2b.symm)
      · exfalso; rw [hpb, Equiv.swap_apply_right] at hprev; exact hne (hprev.trans h2a.symm)
      · rw [h2b, hpb]

private noncomputable def evenRunBuddy {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    {r : ℕ} (s : Fin r ↪o V) (x : Fin r) : Fin r :=
  if h : (runClass G s x).card % 2 = 0 then
    let p₀ := runMin (runClass G s x)
    let q₀ := runMax (runClass G s x)
    let k := x.1 - p₀
    let k' := if k % 2 = 0 then k + 1 else k - 1
    have hcard := card_runClass G s x
    have hbounds := (mem_runClass_iff_le G s x x).mp (mem_runClass_self G s x)
    have hk' : p₀ + k' ≤ q₀ := by
      dsimp only [p₀, q₀, k', k] at *; split_ifs <;> omega
    ⟨p₀ + k', Nat.lt_of_le_of_lt hk' (runMax_lt G s x)⟩
  else x

private theorem evenRunBuddy_spec {V : Type*} [LinearOrder V] {G : SimpleGraph V} {S : Finset V}
    {M : ℕ} {a b : Fin M} {κ : V → Fin M} (hS : ∀ v ∈ S, κ v = a ∨ κ v = b)
    (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v) (x : Fin S.card) :
    let s := S.orderEmbOfFin rfl
    evenRunBuddy G s (evenRunBuddy G s x) = x ∧
      swFlipOn G S a b κ (s (evenRunBuddy G s x)) = Equiv.swap a b (κ (s x)) := by
  let s := S.orderEmbOfFin rfl
  have hcard := card_runClass G s x
  have hbounds := (mem_runClass_iff_le G s x x).mp (mem_runClass_self G s x)
  by_cases hev : (runClass G s x).card % 2 = 0
  · let p₀ := runMin (runClass G s x)
    let q₀ := runMax (runClass G s x)
    let k := x.1 - p₀
    let k' := if k % 2 = 0 then k + 1 else k - 1
    have hk' : p₀ + k' ≤ q₀ := by dsimp only [p₀, q₀, k', k] at *; split_ifs <;> omega
    let y : Fin S.card := ⟨p₀ + k', Nat.lt_of_le_of_lt hk' (runMax_lt G s x)⟩
    have hbud : evenRunBuddy G s x = y := by
      simp [evenRunBuddy, hev, p₀, k, k', y]
    have hyC : y ∈ runClass G s x := (mem_runClass_iff_le G s x y).mpr
      ⟨by dsimp only [y, p₀]; omega, hk'⟩
    have hCy : runClass G s y = runClass G s x :=
      (runClass_eq_of_conn G s ((mem_runClass_iff G s).mp hyC)).symm
    have hbud_y : evenRunBuddy G s y = x := by
      unfold evenRunBuddy
      simp only [hCy, dite_eq_left_of_eq_true (eq_true hev)]
      refine Fin.ext ?_
      have hyp : y.1 - p₀ = k' := by change (p₀ + k') - p₀ = k'; omega
      change p₀ + (if (y.1 - p₀) % 2 = 0 then (y.1 - p₀) + 1 else (y.1 - p₀) - 1) = x.1
      rw [hyp]
      dsimp only [p₀, q₀, k', k] at *; split_ifs <;> omega
    refine ⟨by rw [hbud, hbud_y], ?_⟩
    rw [hbud, swFlipOn_orderEmb, hCy]
    have hnotodd : ¬ (runClass G s x).card % 2 = 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hnotodd h).elim]
    have hkx_le : runMin (runClass G (S.orderEmbOfFin rfl) x) + k ≤
        runMax (runClass G (S.orderEmbOfFin rfl) x) := by
      dsimp only [s, p₀, q₀, k] at *; omega
    have halt_x := color_alt_on_run hS hκ x k hkx_le
    have hx_eq :
        (⟨runMin (runClass G (S.orderEmbOfFin rfl) x) + k,
          Nat.lt_of_le_of_lt hkx_le (runMax_lt G (S.orderEmbOfFin rfl) x)⟩ : Fin S.card) = x :=
      Fin.ext (by change p₀ + k = x.1; dsimp only [p₀, q₀, k] at *; omega)
    rw [hx_eq] at halt_x
    have halt_y := color_alt_on_run hS hκ x k' hk'
    change κ (s y) = Equiv.swap a b (κ (s x))
    rw [halt_y, halt_x]
    by_cases hk0 : k % 2 = 0
    · have hk'0 : ¬ k' % 2 = 0 := by
        dsimp only [k']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h, ite_eq_right_iff.mpr fun h ↦ (hk'0 h).elim]
    · have hk'0 : k' % 2 = 0 := by
        dsimp only [k']; rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, ite_eq_left_iff.mpr fun h ↦ absurd hk'0 h,
        Equiv.swap_apply_self]
  · have hodd : (runClass G s x).card % 2 = 1 := by omega
    have hbud : evenRunBuddy G s x = x := by simp [evenRunBuddy, hev]
    refine ⟨by rw [hbud, hbud], ?_⟩
    rw [hbud, swFlipOn_orderEmb, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]

private theorem coloringMonomial_swFlipOn {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (R : Type*) [CommSemiring R] {M : ℕ} {a b : Fin M} {κ : V → Fin M}
    (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v) :
    coloringMonomial R (swFlipOn G (twoColorSet a b κ) a b κ) =
      MvPolynomial.rename (Equiv.swap a b) (coloringMonomial R κ) := by
  classical
  rw [rename_coloringMonomial, coloringMonomial_eq_prod_pow, coloringMonomial_eq_prod_pow]
  refine Finset.prod_congr rfl fun c _ ↦ congrArg _ ?_
  set S := twoColorSet a b κ
  have hS : ∀ v ∈ S, κ v = a ∨ κ v = b := fun _ hv ↦ mem_twoColorSet.mp hv
  set s := S.orderEmbOfFin rfl
  let f (v : V) : V :=
    if hv : v ∈ S then s (evenRunBuddy G s (idxOfMem S hv)) else v
  have hf_orderEmb (x : Fin S.card) : f (s x) = s (evenRunBuddy G s x) := by
    have hv : s x ∈ S := S.orderEmbOfFin_mem rfl x
    simp only [f, dite_eq_left_of_eq_true (eq_true hv), idxOfMem_orderEmb]
  have hf_invol (v : V) : f (f v) = v := by
    by_cases hv : v ∈ S
    · rw [← orderEmb_idxOfMem S hv, hf_orderEmb, hf_orderEmb,
        (evenRunBuddy_spec hS hκ (idxOfMem S hv)).1]
    · simp [f, hv]
  have hf_col (v : V) : swFlipOn G S a b κ (f v) = Equiv.swap a b (κ v) := by
    by_cases hv : v ∈ S
    · rw [← orderEmb_idxOfMem S hv, hf_orderEmb]
      exact (evenRunBuddy_spec hS hκ (idxOfMem S hv)).2
    · have hnot : κ v ≠ a ∧ κ v ≠ b := by simpa [S, mem_twoColorSet, not_or] using hv
      have hfnot : f v = v := by simp [f, hv]
      rw [hfnot, swFlipOn_of_not_mem G S a b κ hv, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
  symm
  refine Finset.card_bij (fun v _ ↦ f v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, (hf_col v).trans hv.2⟩
  · intro v₁ _ v₂ _ h
    rw [← hf_invol v₁, ← hf_invol v₂, h]
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨f w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hf_invol w⟩
    have hfw := hf_col (f w)
    rw [hf_invol, hw.2] at hfw
    simpa only [Function.comp_apply] using hfw.symm

private noncomputable def oddEdgeBuddy {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (S : Finset V) (e : V × V) : V × V := by
  classical
  let s := S.orderEmbOfFin rfl
  exact if h : e.1 ∈ S ∧ e.2 ∈ S then
    let x := idxOfMem S h.1
    let y := idxOfMem S h.2
    if y.1 = x.1 + 1 ∧ G.Adj (s x) (s y) then
      let C := runClass G s x
      let p₀ := runMin C
      let q₀ := runMax C
      if C.card % 2 = 1 then
        let k := x.1 - p₀
        let k' := if k % 2 = 0 then k + 1 else k - 1
        if hk' : p₀ + k' + 1 ≤ q₀ then
          (s ⟨p₀ + k', Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt hk' (runMax_lt G s x))⟩,
           s ⟨p₀ + k' + 1, Nat.lt_of_le_of_lt hk' (runMax_lt G s x)⟩)
        else e
      else e
    else e
  else e

private theorem oddEdgeBuddy_step {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) {S : Finset V} {m : ℕ} (i : Fin m) {κ : V → Fin (m + 1)}
    (hS_iff : ∀ v, v ∈ S ↔ κ v = i.castSucc ∨ κ v = i.succ)
    (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v) {e : V × V}
    (he1 : e.1 < e.2) (hadj : G.Adj e.1 e.2) (hasc : κ e.1 < κ e.2) :
    let e' := oddEdgeBuddy G S e
    e'.1 < e'.2 ∧ G.Adj e'.1 e'.2 ∧
      swFlipOn G S i.castSucc i.succ κ e'.1 < swFlipOn G S i.castSucc i.succ κ e'.2 ∧
      oddEdgeBuddy G S e' = e := by
  classical
  let a := i.castSucc
  let b := i.succ
  have hab_lt : a < b := Fin.castSucc_lt_succ
  have hab : a ≠ b := hab_lt.ne
  have hb_val : b.1 = a.1 + 1 := rfl
  have hS : ∀ v ∈ S, κ v = a ∨ κ v = b := fun v hv ↦ (hS_iff v).mp hv
  let s := S.orderEmbOfFin rfl
  by_cases hboth : e.1 ∈ S ∧ e.2 ∈ S
  · let x := idxOfMem S hboth.1
    let y := idxOfMem S hboth.2
    have hx_eq : s x = e.1 := orderEmb_idxOfMem S hboth.1
    have hy_eq : s y = e.2 := orderEmb_idxOfMem S hboth.2
    have hxy_lt : x < y := s.lt_iff_lt.mp (by rwa [hx_eq, hy_eq])
    have hadj_xy : G.Adj (s x) (s y) := by rwa [hx_eq, hy_eq]
    have hy_val : y.1 = x.1 + 1 := adj_consec_of_proper hG hS hκ x y hadj_xy hxy_lt
    have hconn_xy : runConn G s x y := runConn_of_adj_proper hG hS hκ hadj_xy
    have hcard := card_runClass G s x
    have hyC : y ∈ runClass G s x := (mem_runClass_iff G s).mpr hconn_xy
    by_cases hodd : (runClass G s x).card % 2 = 1
    · let p₀ := runMin (runClass G s x)
      let q₀ := runMax (runClass G s x)
      have hxp : p₀ ≤ x.1 := ((mem_runClass_iff_le G s x x).mp (mem_runClass_self G s x)).1
      have hyq : y.1 ≤ q₀ := ((mem_runClass_iff_le G s x y).mp hyC).2
      let k := x.1 - p₀
      let k' := if k % 2 = 0 then k + 1 else k - 1
      have hk' : p₀ + k' + 1 ≤ q₀ := by
        dsimp only [p₀, q₀, k', k] at *; split_ifs <;> omega
      let x' : Fin S.card :=
        ⟨p₀ + k', Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt hk' (runMax_lt G s x))⟩
      let y' : Fin S.card := ⟨p₀ + k' + 1, Nat.lt_of_le_of_lt hk' (runMax_lt G s x)⟩
      have he'_def : oddEdgeBuddy G S e = (s x', s y') := by
        simp [oddEdgeBuddy, s, hboth, x, y, hy_val, hadj_xy, p₀, q₀, hodd, k, k', hk', x', y']
      have hx'y'_lt : s x' < s y' := s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have hadj_x'y' : G.Adj (s x') (s y') :=
        adj_on_runClass G s x (Nat.le_add_right p₀ k') (by dsimp only [p₀, q₀] at *; omega)
      have hx'C : x' ∈ runClass G s x := (mem_runClass_iff_le G s x x').mpr
        ⟨by dsimp only [x', p₀]; omega, by dsimp only [x', p₀, q₀] at *; omega⟩
      have hy'C : y' ∈ runClass G s x := (mem_runClass_iff_le G s x y').mpr
        ⟨by dsimp only [y', p₀]; omega, hk'⟩
      have hCx' : runClass G s x' = runClass G s x :=
        (runClass_eq_of_conn G s ((mem_runClass_iff G s).mp hx'C)).symm
      have hCy' : runClass G s y' = runClass G s x :=
        (runClass_eq_of_conn G s ((mem_runClass_iff G s).mp hy'C)).symm
      have hx_col : κ (s x) = a := by
        have h1 := hS _ hboth.1; have h2 := hS _ hboth.2
        rw [← hx_eq] at h1 hasc; rw [← hy_eq] at h2 hasc
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1
        · exact h1
        · exfalso; rw [h1, h2] at hasc; exact lt_asymm hab_lt hasc
        · exfalso; rw [h1, h2] at hasc; exact lt_irrefl _ hasc
      have hkx_le : runMin (runClass G (S.orderEmbOfFin rfl) x) + k ≤
          runMax (runClass G (S.orderEmbOfFin rfl) x) := by
        dsimp only [s, p₀, q₀, k] at *; omega
      have halt_x := color_alt_on_run hS hκ x k hkx_le
      have hx_idx :
          (⟨runMin (runClass G (S.orderEmbOfFin rfl) x) + k,
            Nat.lt_of_le_of_lt hkx_le (runMax_lt G (S.orderEmbOfFin rfl) x)⟩ : Fin S.card) = x :=
        Fin.ext (by change p₀ + k = x.1; dsimp only [p₀, q₀, k] at *; omega)
      rw [hx_idx] at halt_x
      have hkx'_le : runMin (runClass G (S.orderEmbOfFin rfl) x) + k' ≤
          runMax (runClass G (S.orderEmbOfFin rfl) x) := by
        dsimp only [s, p₀, q₀, k', k] at *; split_ifs <;> omega
      have hky'_le : runMin (runClass G (S.orderEmbOfFin rfl) x) + (k' + 1) ≤
          runMax (runClass G (S.orderEmbOfFin rfl) x) := by
        dsimp only [s, p₀, q₀, k', k] at *; split_ifs <;> omega
      have halt_x' := color_alt_on_run hS hκ x k' hkx'_le
      have halt_y' := color_alt_on_run hS hκ x (k' + 1) hky'_le
      have hy'_idx :
          (⟨runMin (runClass G (S.orderEmbOfFin rfl) x) + (k' + 1),
            Nat.lt_of_le_of_lt hky'_le (runMax_lt G (S.orderEmbOfFin rfl) x)⟩ : Fin S.card) = y' :=
        Fin.ext (Nat.add_assoc p₀ k' 1).symm
      rw [hy'_idx] at halt_y'
      have hp_lt : p₀ < S.card := Nat.lt_of_le_of_lt (runMin_le_runMax G s x) (runMax_lt G s x)
      have hx'_col : κ (s x') = b := by
        change κ (s ⟨p₀ + k', _⟩) = b
        rw [halt_x']
        by_cases hk0 : k % 2 = 0
        · have hk'0 : ¬ k' % 2 = 0 := by
            dsimp only [k']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h] at halt_x
          rw [ite_eq_right_iff.mpr fun h ↦ (hk'0 h).elim, ← halt_x, hx_col, Equiv.swap_apply_left]
        · have hk'0 : k' % 2 = 0 := by
            dsimp only [k']; rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]; omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim] at halt_x
          have hkp : κ (s ⟨p₀, hp_lt⟩) = b := by
            rcases hS _ (S.orderEmbOfFin_mem rfl ⟨p₀, hp_lt⟩) with hpa | hpb
            · exfalso; rw [hpa, Equiv.swap_apply_left, hx_col] at halt_x; exact hab halt_x
            · exact hpb
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk'0 h, hkp]
      have hy'_col : κ (s y') = a := by
        rw [halt_y']
        by_cases hk0 : k % 2 = 0
        · have hk'1 : (k' + 1) % 2 = 0 := by
            dsimp only [k']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h] at halt_x
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk'1 h, ← halt_x, hx_col]
        · have hk'1 : ¬ (k' + 1) % 2 = 0 := by
            dsimp only [k']; rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]; omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim] at halt_x
          rw [ite_eq_right_iff.mpr fun h ↦ (hk'1 h).elim, ← halt_x, hx_col]
      have hasc_flip : swFlipOn G S a b κ (s x') < swFlipOn G S a b κ (s y') := by
        rw [swFlipOn_orderEmb, swFlipOn_orderEmb, hCx', hCy',
          ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
          ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
          hx'_col, hy'_col, Equiv.swap_apply_right, Equiv.swap_apply_left]
        exact hab_lt
      have hret : oddEdgeBuddy G S (s x', s y') = e := by
        have hboth' : s x' ∈ S ∧ s y' ∈ S :=
          ⟨S.orderEmbOfFin_mem rfl x', S.orderEmbOfFin_mem rfl y'⟩
        have hy'_val : y'.1 = x'.1 + 1 := rfl
        have hcond1 : y'.1 = x'.1 + 1 ∧ G.Adj (s x') (s y') := ⟨hy'_val, hadj_x'y'⟩
        unfold oddEdgeBuddy
        simp only [dite_eq_left_of_eq_true (eq_true hboth'), idxOfMem_orderEmb]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond1 h]
        have hCx'_odd : (runClass G s x').card % 2 = 1 := hCx'.symm ▸ hodd
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hCx'_odd h]
        have hp_eq : runMin (runClass G s x') = p₀ := congrArg runMin hCx'
        have hq_eq : runMax (runClass G s x') = q₀ := congrArg runMax hCx'
        have hx'p : x'.1 - p₀ = k' := by change (p₀ + k') - p₀ = k'; omega
        have hkk : (if (x'.1 - p₀) % 2 = 0 then (x'.1 - p₀) + 1 else (x'.1 - p₀) - 1) = k := by
          rw [hx'p]; dsimp only [p₀, q₀, k', k] at *; split_ifs <;> omega
        have hk_le : runMin (runClass G s x') +
            (if (x'.1 - runMin (runClass G s x')) % 2 = 0 then
              (x'.1 - runMin (runClass G s x')) + 1 else
              (x'.1 - runMin (runClass G s x')) - 1) + 1 ≤
            runMax (runClass G s x') := by
          rw [hp_eq, hq_eq, hkk]; dsimp only [p₀, q₀, k] at *; omega
        rw [dite_eq_left_of_eq_true (eq_true hk_le)]
        have h1_eq : (⟨runMin (runClass G s x') +
            (if (x'.1 - runMin (runClass G s x')) % 2 = 0 then
              (x'.1 - runMin (runClass G s x')) + 1 else
              (x'.1 - runMin (runClass G s x')) - 1),
            Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt hk_le (runMax_lt G s x'))⟩ : Fin S.card) = x := by
          refine Fin.ext ?_
          change runMin (runClass G s x') +
            (if (x'.1 - runMin (runClass G s x')) % 2 = 0 then
              (x'.1 - runMin (runClass G s x')) + 1 else
              (x'.1 - runMin (runClass G s x')) - 1) = x.1
          rw [hp_eq, hkk]; dsimp only [p₀, q₀, k] at *; omega
        have h2_eq : (⟨runMin (runClass G s x') +
            (if (x'.1 - runMin (runClass G s x')) % 2 = 0 then
              (x'.1 - runMin (runClass G s x')) + 1 else
              (x'.1 - runMin (runClass G s x')) - 1) + 1,
            Nat.lt_of_le_of_lt hk_le (runMax_lt G s x')⟩ : Fin S.card) = y := by
          refine Fin.ext ?_
          change runMin (runClass G s x') +
            (if (x'.1 - runMin (runClass G s x')) % 2 = 0 then
              (x'.1 - runMin (runClass G s x')) + 1 else
              (x'.1 - runMin (runClass G s x')) - 1) + 1 = y.1
          rw [hp_eq, hkk]; dsimp only [p₀, q₀, k] at *; omega
        rw [h1_eq, h2_eq, hx_eq, hy_eq]
      rw [he'_def]
      exact ⟨hx'y'_lt, hadj_x'y', hasc_flip, hret⟩
    · have he'_def : oddEdgeBuddy G S e = e := by
        simp [oddEdgeBuddy, s, hboth, x, y, hy_val, hadj_xy, hodd]
      have hCy : runClass G s y = runClass G s x := (runClass_eq_of_conn G s hconn_xy).symm
      have hasc_flip : swFlipOn G S a b κ e.1 < swFlipOn G S a b κ e.2 := by
        rw [← hx_eq, ← hy_eq, swFlipOn_orderEmb, swFlipOn_orderEmb, hCy,
          ite_eq_right_iff.mpr fun h ↦ (hodd h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hx_eq, hy_eq]
        exact hasc
      rw [he'_def]
      exact ⟨he1, hadj, hasc_flip, he'_def⟩
  · have he'_def : oddEdgeBuddy G S e = e := by simp [oddEdgeBuddy, hboth]
    have hasc_flip : swFlipOn G S a b κ e.1 < swFlipOn G S a b κ e.2 := by
      by_cases he1S : e.1 ∈ S
      · have he2S : e.2 ∉ S := fun h2 ↦ hboth ⟨he1S, h2⟩
        rw [swFlipOn_of_not_mem G S a b κ he2S]
        have h1mem : κ e.1 = a ∨ κ e.1 = b := (hS_iff e.1).mp he1S
        have h1flip : swFlipOn G S a b κ e.1 = a ∨ swFlipOn G S a b κ e.1 = b := by
          simp only [swFlipOn, dite_eq_left_of_eq_true (eq_true he1S)]
          split_ifs
          · rcases h1mem with h | h <;> simp [h]
          · exact h1mem
        have h2not : κ e.2 ≠ a ∧ κ e.2 ≠ b := by simpa [hS_iff, not_or] using he2S
        change (swFlipOn G S a b κ e.1).1 < (κ e.2).1
        have hasc' : (κ e.1).1 < (κ e.2).1 := hasc
        have h2ne1 : (κ e.2).1 ≠ a.1 := Fin.val_ne_of_ne h2not.1
        have h2ne2 : (κ e.2).1 ≠ b.1 := Fin.val_ne_of_ne h2not.2
        rcases h1mem with h1 | h1 <;> rcases h1flip with hf | hf <;>
          (rw [h1] at hasc'; rw [hf]; omega)
      · rw [swFlipOn_of_not_mem G S a b κ he1S]
        by_cases he2S : e.2 ∈ S
        · have h2mem : κ e.2 = a ∨ κ e.2 = b := (hS_iff e.2).mp he2S
          have h2flip : swFlipOn G S a b κ e.2 = a ∨ swFlipOn G S a b κ e.2 = b := by
            simp only [swFlipOn, dite_eq_left_of_eq_true (eq_true he2S)]
            split_ifs
            · rcases h2mem with h | h <;> simp [h]
            · exact h2mem
          have h1not : κ e.1 ≠ a ∧ κ e.1 ≠ b := by simpa [hS_iff, not_or] using he1S
          change (κ e.1).1 < (swFlipOn G S a b κ e.2).1
          have hasc' : (κ e.1).1 < (κ e.2).1 := hasc
          have h1ne1 : (κ e.1).1 ≠ a.1 := Fin.val_ne_of_ne h1not.1
          have h1ne2 : (κ e.1).1 ≠ b.1 := Fin.val_ne_of_ne h1not.2
          rcases h2mem with h2 | h2 <;> rcases h2flip with hf | hf <;>
            (rw [h2] at hasc'; rw [hf]; omega)
        · rw [swFlipOn_of_not_mem G S a b κ he2S]
          exact hasc
    rw [he'_def]
    exact ⟨he1, hadj, hasc_flip, he'_def⟩

private theorem coloringAscents_swFlipOn_adj {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) {m : ℕ} (i : Fin m) {κ : V → Fin (m + 1)}
    (hκ : ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v) :
    G.coloringAscents (swFlipOn G (twoColorSet i.castSucc i.succ κ) i.castSucc i.succ κ) =
      G.coloringAscents κ := by
  classical
  let a := i.castSucc
  let b := i.succ
  let S := twoColorSet a b κ
  let κ' := swFlipOn G S a b κ
  have hS_iff : ∀ v, v ∈ S ↔ κ v = a ∨ κ v = b := fun _ ↦ mem_twoColorSet
  have hS_iff' : ∀ v, v ∈ S ↔ κ' v = a ∨ κ' v = b := by
    intro v
    change v ∈ twoColorSet a b κ ↔ κ' v = a ∨ κ' v = b
    rw [← twoColorSet_swFlipOn G a b κ]
    exact mem_twoColorSet
  have hκ' : ∀ ⦃u v : V⦄, G.Adj u v → κ' u ≠ κ' v := swFlipOn_proper hG a b hκ
  have hinv_κ : swFlipOn G S a b κ' = κ := swFlipOn_swFlipOn G S a b κ
  rw [coloringAscents_eq_filter G κ', coloringAscents_eq_filter G κ]
  symm
  refine Finset.card_bij (fun e _ ↦ oddEdgeBuddy G S e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    obtain ⟨h1, h2, h3, _⟩ := oddEdgeBuddy_step hG i hS_iff hκ he.2.1 he.2.2.1 he.2.2.2
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1, h2, h3⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter] at he₁ he₂
    have hinv₁ := (oddEdgeBuddy_step hG i hS_iff hκ he₁.2.1 he₁.2.2.1 he₁.2.2.2).2.2.2
    have hinv₂ := (oddEdgeBuddy_step hG i hS_iff hκ he₂.2.1 he₂.2.2.1 he₂.2.2.2).2.2.2
    rw [← hinv₁, ← hinv₂, heq]
  · intro e' he'
    rw [Finset.mem_filter] at he'
    obtain ⟨h1, h2, h3, h4⟩ := oddEdgeBuddy_step hG i hS_iff' hκ' he'.2.1 he'.2.2.1 he'.2.2.2
    rw [hinv_κ] at h3
    exact ⟨oddEdgeBuddy G S e', Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1, h2, h3⟩, h4⟩

/-- **Shareshian–Wachs symmetry**: on a finite natural unit-interval graph $G$, the chromatic
quasisymmetric polynomial $X_G(x_0, \dots, x_{M-1}; q)$ is symmetric in $x_0, \dots, x_{M-1}$. -/
theorem IsNaturalUnitInterval.chromaticQuasisymPoly_isSymmetric {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (M : ℕ) :
    (G.chromaticQuasisymPoly R q M).IsSymmetric := by
  classical
  cases M with
  | zero =>
    intro σ
    rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, MvPolynomial.rename_id_apply]
  | succ m =>
    have hswap (i : Fin m) :
        MvPolynomial.rename (Equiv.swap i.castSucc i.succ)
          (G.chromaticQuasisymPoly R q (m + 1)) = G.chromaticQuasisymPoly R q (m + 1) := by
      let a := i.castSucc
      let b := i.succ
      let Φ (κ : V → Fin (m + 1)) : V → Fin (m + 1) := swFlipOn G (twoColorSet a b κ) a b κ
      have hΦ_invol (κ : V → Fin (m + 1)) : Φ (Φ κ) = κ := by
        dsimp only [Φ]
        rw [twoColorSet_swFlipOn G a b κ, swFlipOn_swFlipOn]
      rw [chromaticQuasisymPoly_eq_sum R q G (m + 1), map_sum]
      refine Finset.sum_bij (fun κ _ ↦ Φ κ) ?_ ?_ ?_ ?_
      · intro κ hκ
        rw [Finset.mem_filter] at hκ ⊢
        exact ⟨Finset.mem_univ _, swFlipOn_proper hG a b hκ.2⟩
      · intro κ₁ _ κ₂ _ h
        rw [← hΦ_invol κ₁, ← hΦ_invol κ₂, h]
      · intro κ' hκ'
        rw [Finset.mem_filter] at hκ'
        exact ⟨Φ κ', Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, swFlipOn_proper hG a b hκ'.2⟩, hΦ_invol κ'⟩
      · intro κ hκ
        rw [Finset.mem_filter] at hκ
        rw [map_smul, ← coloringMonomial_swFlipOn R hκ.2,
          coloringAscents_swFlipOn_adj hG i hκ.2]
    intro σ
    have hmem : σ ∈ (⊤ : Submonoid (Equiv.Perm (Fin (m + 1)))) := Submonoid.mem_top σ
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ m] at hmem
    refine Submonoid.closure_induction ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      exact hswap i
    · exact MvPolynomial.rename_id_apply _
    · intro τ₁ τ₂ _ _ h₁ h₂
      change MvPolynomial.rename (⇑τ₁ ∘ ⇑τ₂) _ = _
      rw [← MvPolynomial.rename_rename, h₂, h₁]

/-- The degree-$|V|$ compatible symmetric family $(X_G(x_0, \dots, x_{M-1}; q))_{M \ge 0}$ of a
finite natural unit-interval graph. -/
noncomputable def IsNaturalUnitInterval.chromaticStable {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) :
    TauCeti.stableSymmetricSubmodule R (Fintype.card V) :=
  ⟨fun M ↦ ⟨G.chromaticQuasisymPoly R q M, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
      ⟨hG.chromaticQuasisymPoly_isSymmetric R q M, G.chromaticQuasisymPoly_isHomogeneous R q M⟩⟩,
    TauCeti.mem_stableSymmetricSubmodule.mpr fun M ↦
      G.aeval_snoc_zero_chromaticQuasisymPoly R q M⟩

/-- Definitional expansion of `SimpleGraph.IsNaturalUnitInterval.chromaticStable`. -/
theorem IsNaturalUnitInterval.chromaticStable_def {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) :
    hG.chromaticStable R q =
      ⟨fun M ↦ ⟨G.chromaticQuasisymPoly R q M, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
          ⟨hG.chromaticQuasisymPoly_isSymmetric R q M,
            G.chromaticQuasisymPoly_isHomogeneous R q M⟩⟩,
        TauCeti.mem_stableSymmetricSubmodule.mpr fun M ↦
          G.aeval_snoc_zero_chromaticQuasisymPoly R q M⟩ :=
  (rfl)

@[simp, grind =]
theorem IsNaturalUnitInterval.coe_stableSymmetricProj_chromaticStable {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (M : ℕ) :
    (TauCeti.stableSymmetricProj R (Fintype.card V) M (hG.chromaticStable R q) :
        MvPolynomial (Fin M) R) = G.chromaticQuasisymPoly R q M := by
  rw [chromaticStable_def, TauCeti.stableSymmetricProj_mk]

/-- The **chromatic quasisymmetric function** $X_G(X; q) \in \Lambda_R$ of a finite natural
unit-interval graph $G$. -/
noncomputable def IsNaturalUnitInterval.chromaticSymFun {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) :
    TauCeti.SymmetricFunction R :=
  DirectSum.of _ (Fintype.card V) (hG.chromaticStable R q)

/-- Definitional expansion of `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun`. -/
theorem IsNaturalUnitInterval.chromaticSymFun_def {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) :
    hG.chromaticSymFun R q = DirectSum.of _ (Fintype.card V) (hG.chromaticStable R q) :=
  (rfl)

@[simp, grind =]
theorem IsNaturalUnitInterval.specialization_chromaticSymFun {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (M : ℕ) :
    TauCeti.SymmetricFunction.specialization R M (hG.chromaticSymFun R q) =
      G.chromaticQuasisymPoly R q M := by
  rw [chromaticSymFun_def, TauCeti.SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_chromaticStable]

end NaturalUnitInterval

end SimpleGraph
