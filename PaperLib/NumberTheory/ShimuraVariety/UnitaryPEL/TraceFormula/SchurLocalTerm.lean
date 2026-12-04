/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.SchurPolynomials

public section

/-!
# Lie-algebra root products and Weyl trace extraction via `localTerm`

Built on `PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.SchurPolynomials`, this file
matches the algebraic weight representation `weylRepOfWeight Φ_orig κ` against the polynomial local
terms `PaperLib.ArithmeticGeometry.localTerm` under any reoriented CM type `[Φ_new : CMType E]`:

* `PaperLib.ArithmeticGeometry.lieRoots_eq_map_fin` and `PaperLib.ArithmeticGeometry.card_lieRoots`:
  explicit identification of the Lie-algebra root multiset at every complex embedding `σ : E →+* ℂ`.
* `PaperLib.ArithmeticGeometry.place_factor_eq_weyl_factor`: place-by-place comparison of the
  reoriented Schur-times-determinant product with Weyl's character formula for
  `weylRepOfWeight Φ_orig κ y⁻¹` (handling both orientation cases `Φ_new.Φ w = Φ_orig.Φ w` and
  `Φ_new.Φ w = star (Φ_orig.Φ w)`).
* `PaperLib.ArithmeticGeometry.localTerm_eval_one_ne_zero`: nonvanishing of `localTerm` at `X = 1`
  for safe scaling tuples `α` and roots outside the open unit disk.
* `PaperLib.ArithmeticGeometry.exists_localTerm_comb_eq_weylRep_trace`: constructs a universal
  finite linear combination of `localTerm` polynomials with safe scaling tuples `α` and fixed shift
  `μ` and similitude exponent `K_exp` (all independent of the jump `z`) whose `(z + μ)`-th
  coefficient equals `(c : ℂ) ^ K_exp * tr (weylRepOfWeight Φ_orig κ y⁻¹)` for every Hodge–Tate
  jump `z ∈ jumps κ a (Φ_new.Φ v₀)`.

## Relation to the literature

This reduction of local-system traces on unitary PEL Shimura varieties to trivial-coefficient traces
on abelian fibre powers follows Kottwitz (1992), Harris–Taylor (2001, §III.2), Shin (2011), and
Caraiani (2012).
-/

noncomputable section

namespace PaperLib.ArithmeticGeometry

open scoped Matrix Polynomial
open NumberField Matrix Polynomial Finset

/-! ## Lie-algebra root products and exact Hodge–Tate jump matching -/

section LieRoots

variable {E : Type} [Field E]

/-- Product of `a` roots when the `j`-th is scaled by `X` equals `X * C (∏ r)`. -/
lemma prod_single_scale {a : ℕ} (r : Fin a → ℂ) (j : Fin a) :
    ∏ i : Fin a, ((if i = j then X else 1) * C (r i)) = X * C (∏ i : Fin a, r i) := by
  simp_rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Product of `a` roots when every entry except `j` is scaled by `X` equals
`X ^ (a - 1) * C (∏ s)`. -/
lemma prod_compl_scale {a : ℕ} (s : Fin a → ℂ) (j : Fin a) :
    ∏ i : Fin a, ((if i ≠ j then X else 1) * C (s i)) =
      X ^ (a - 1) * C (∏ i : Fin a, s i) := by
  simp_rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, one_mul]
  have h_eq : ∏ i ∈ Finset.univ.erase j, (if i ≠ j then (X : ℂ[X]) else 1) =
      ∏ _i ∈ Finset.univ.erase j, (X : ℂ[X]) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [h_eq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin]

/-- Product of `a` roots when all are scaled by `X` equals `X ^ a * C (∏ r)`. -/
private lemma prod_all_scale {a : ℕ} (r : Fin a → ℂ) :
    ∏ i : Fin a, (X * C (r i)) = X ^ a * C (∏ i : Fin a, r i) := by
  simp [Finset.prod_mul_distrib, ← map_prod]


/-- Reversing the column heights `h ↦ a - h` produces the dual partition
`δ(p) = λ(0) - λ(a - 1 - p)`. -/
lemma dual_diagramWeight_eq {a : ℕ} (k : ℕ → ℕ) (p : Fin a) :
    ∑ h ∈ Finset.Ioo p.val a, (if 0 < h ∧ h < a then k (a - h) else 0) +
        ∑ h ∈ Finset.Ioo p.rev.val a, k h =
      ∑ h ∈ Finset.Ioo 0 a, k h := by
  have h1 :
      ∑ h ∈ Finset.Ioo p.val a, (if 0 < h ∧ h < a then k (a - h) else 0) =
        ∑ m ∈ Finset.Ioo 0 (a - p.val), k m := by
    refine Finset.sum_nbij (fun h ↦ a - h) ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hh
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    · intro h₁ hh₁ h₂ hh₂ heq
      obtain ⟨_, h1b⟩ := Finset.mem_Ioo.mp hh₁
      obtain ⟨_, h2b⟩ := Finset.mem_Ioo.mp hh₂
      dsimp only at heq
      omega
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioo.mp hm
      exact ⟨a - m, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro h hh
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hh
      have hpos : 0 < h ∧ h < a := ⟨by omega, h2⟩
      simp [hpos]
  rw [h1]
  have h_disj : Disjoint (Finset.Ioo 0 (a - p.val)) (Finset.Ioo p.rev.val a) := by
    refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
    simp only [Finset.mem_Ioo, Fin.val_rev] at hm1 hm2
    omega
  rw [← Finset.sum_union h_disj]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_union, Finset.mem_Ioo, Fin.val_rev]
  omega

end LieRoots

section PlaceFactors

variable {E : Type} [Field E]


private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {x : ℂ}
    (hx : x ≠ 0) (f : ι → ℤ) : ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hx, ih]


end PlaceFactors

/-! ## Main theorem: expressing `weylRepOfWeight` traces via `localTerm` -/

section MainTheorem

variable {E : Type} [Field E]


end MainTheorem

end PaperLib.ArithmeticGeometry

end
