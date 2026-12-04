module

public import PaperLib.Algebra.Group.ForwardDifference
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weight-Lattice Difference Calculus and Euclidean Symbol Restriction

This module develops multi-increment discrete Leibniz calculus on commutative additive monoids,
centered second-order weight-lattice difference operators over symmetric nonnegative weight
families, Peetre's inhomogeneous weight inequality, iterated unit-cube Fundamental Theorem of
Calculus representations for `TauCeti.fwdDiffList`, and Euclidean-to-lattice symbol difference
bounds for general Hörmander symbols and radial multipliers of the shifted quadratic
Freudenthal–Casimir polynomial:

1. *Ordered substep slicing and higher-order discrete Leibniz rules*:
   Tail index slicing (`TauCeti.finTailSet`), ordered substep extraction (`TauCeti.finSubsteps`),
   finite-sum linearity (`TauCeti.fwdDiffList_sum`), additive subgroup restriction
   (`TauCeti.fwdDiffList_comp_subtype`), and higher-order discrete Leibniz product formulas
   (`TauCeti.fwdDiffList_ofFn_smul`, `TauCeti.fwdDiffList_smul`, `TauCeti.fwdDiffList_ofFn_mul`,
   `TauCeti.fwdDiffList_mul`).
2. *Centered second-order differences and symmetric weight families*:
   Centered second-order difference operators (`TauCeti.centeredDiff2`), symmetric nonnegative
   weight families (`TauCeti.IsSymmetricWeightFamily`) with positive and negative witnesses on `ℤ`,
   second-order forward-difference cancellation (`TauCeti.centeredDiff2_eq_sum_half_smul_fwdDiff`),
   norm bounds, and annihilation of additive homomorphisms and inner-product linear functionals.
3. *Peetre inequality, unit-cube integral representation, and Casimir symbol bounds*:
   Inhomogeneous Peetre weight bounds (`TauCeti.peetre_rpow_le`), iterated unit-cube
   integral formulas (`TauCeti.fwdDiffList_ofFn_eq_setIntegral_iteratedFDeriv`), lattice Hörmander
   symbol bounds (`TauCeti.norm_fwdDiffList_comp_subtype_le_of_iteratedFDeriv_le`), and radial
   symbol bounds for `TauCeti.shiftedCasimir`
   (`TauCeti.exists_norm_fwdDiffList_comp_shiftedCasimir_le`).

## Main declarations

* `TauCeti.finTailSet`, `TauCeti.finSubsteps`: tail index filtering and ordered substep selection
  from `Fin k → α` along `I : Finset (Fin k)`.
* `TauCeti.fwdDiffList_sum`, `TauCeti.fwdDiffList_comp_subtype`, `TauCeti.fwdDiffList_ofFn_mul`,
  `TauCeti.fwdDiffList_mul`: finite-sum linearity, subgroup restriction, and higher-order discrete
  Leibniz product formulas for `TauCeti.fwdDiffList`.
* `TauCeti.centeredDiff2`, `TauCeti.IsSymmetricWeightFamily`,
  `TauCeti.centeredDiff2_eq_sum_half_smul_fwdDiff`, `TauCeti.centeredDiff2_addMonoidHom`: centered
  second-order difference operators, symmetric nonnegative weight families, second-order
  cancellation, and annihilation of additive homomorphisms.
* `TauCeti.peetre_rpow_le`, `TauCeti.fwdDiffList_ofFn_eq_setIntegral_iteratedFDeriv`,
  `TauCeti.norm_fwdDiffList_comp_subtype_le_of_iteratedFDeriv_le`: Peetre inequality, unit-cube
  iterated Fundamental Theorem of Calculus formula, and Euclidean-to-lattice symbol restriction.
* `TauCeti.shiftedCasimir`, `TauCeti.exists_norm_iteratedFDeriv_comp_shiftedCasimir_le`,
  `TauCeti.exists_norm_fwdDiffList_comp_shiftedCasimir_le`: shifted quadratic Freudenthal–Casimir
  polynomial and lattice difference decay bounds for radial Casimir symbols.
-/

@[expose] public section

namespace TauCeti

open Finset MeasureTheory
open scoped fwdDiff ContDiff

section SubstepSelection

/-- Tail index subset `{j : Fin k | j.succ ∈ I}` of a subset `I : Finset (Fin (k + 1))`. -/
def finTailSet {k : ℕ} (I : Finset (Fin (k + 1))) : Finset (Fin k) :=
  univ.filter fun j ↦ j.succ ∈ I

/-- Definitional unfolding of `TauCeti.finTailSet`. -/
theorem finTailSet_def {k : ℕ} (I : Finset (Fin (k + 1))) :
    finTailSet I = univ.filter fun j ↦ j.succ ∈ I := rfl

/-- Membership characterization for `TauCeti.finTailSet`. -/
@[simp, grind =]
theorem mem_finTailSet {k : ℕ} {I : Finset (Fin (k + 1))} {j : Fin k} :
    j ∈ finTailSet I ↔ j.succ ∈ I := by simp [finTailSet]

/-- The tail index subset of `∅` is `∅`. -/
@[simp, grind =]
theorem finTailSet_empty {k : ℕ} : finTailSet (∅ : Finset (Fin (k + 1))) = ∅ := by ext; simp

/-- The tail index subset of `univ` is `univ`. -/
@[simp, grind =]
theorem finTailSet_univ {k : ℕ} : finTailSet (univ : Finset (Fin (k + 1))) = univ := by ext; simp

/-- `TauCeti.finTailSet` commutes with finite-set complementation. -/
@[simp, grind =]
theorem finTailSet_compl {k : ℕ} (I : Finset (Fin (k + 1))) :
    finTailSet Iᶜ = (finTailSet I)ᶜ := by ext; simp

/-- Inserting `0` into `I` does not change `TauCeti.finTailSet I`. -/
@[simp, grind =]
theorem finTailSet_insert_zero {k : ℕ} (I : Finset (Fin (k + 1))) :
    finTailSet (insert 0 I) = finTailSet I := by ext; simp

/-- `TauCeti.finTailSet` is left-inverse to mapping along `Fin.succEmb k`. -/
@[simp, grind =]
theorem finTailSet_map_succEmb {k : ℕ} (J : Finset (Fin k)) :
    finTailSet (J.map (Fin.succEmb k)) = J := by ext; simp

/-- Ordered sublist of step elements extracted from `τ : Fin k → α` in increasing index order
along `I : Finset (Fin k)`. -/
def finSubsteps {α : Type*} : {k : ℕ} → (Fin k → α) → Finset (Fin k) → List α
  | 0, _, _ => []
  | _ + 1, τ, I =>
    let rest := finSubsteps (fun j ↦ τ j.succ) (finTailSet I)
    if (0 : Fin (_ + 1)) ∈ I then τ 0 :: rest else rest

/-- On `Fin 0`, `TauCeti.finSubsteps` always returns the empty list. -/
@[simp, grind =]
theorem finSubsteps_zero {α : Type*} (τ : Fin 0 → α) (I : Finset (Fin 0)) :
    finSubsteps τ I = [] := rfl

/-- Recursive unfolding of `TauCeti.finSubsteps` at successor index `k + 1`. -/
theorem finSubsteps_succ {α : Type*} {k : ℕ} (τ : Fin (k + 1) → α) (I : Finset (Fin (k + 1))) :
    finSubsteps τ I =
      if (0 : Fin (k + 1)) ∈ I then τ 0 :: finSubsteps (fun j ↦ τ j.succ) (finTailSet I)
      else finSubsteps (fun j ↦ τ j.succ) (finTailSet I) := rfl

/-- Extracting substeps along the empty index set produces the empty list. -/
@[simp, grind =]
theorem finSubsteps_empty {α : Type*} {k : ℕ} (τ : Fin k → α) :
    finSubsteps τ ∅ = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finSubsteps_succ, ih]

/-- Extracting substeps along `univ` produces `List.ofFn τ`. -/
@[simp, grind =]
theorem finSubsteps_univ {α : Type*} {k : ℕ} (τ : Fin k → α) :
    finSubsteps τ univ = List.ofFn τ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finSubsteps_succ, List.ofFn_succ, ih]

/-- The length of `TauCeti.finSubsteps τ I` equals the cardinality `I.card`. -/
@[simp, grind =]
theorem length_finSubsteps {α : Type*} {k : ℕ} (τ : Fin k → α) (I : Finset (Fin k)) :
    (finSubsteps τ I).length = I.card := by
  induction k with
  | zero => simp [Subsingleton.elim I ∅]
  | succ k ih =>
    rw [finSubsteps_succ]
    have hmap : (finTailSet I).map (Fin.succEmb k) = I.erase 0 := by
      ext x
      simp only [mem_map, mem_finTailSet, mem_erase, Fin.succEmb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨hx ▸ Fin.succ_ne_zero j, hx ▸ hj⟩,
        fun ⟨hx0, hxI⟩ ↦ ⟨x.pred hx0, by simpa [Fin.succ_pred] using hxI, Fin.succ_pred x hx0⟩⟩
    have hJ : (finTailSet I).card = (I.erase 0).card := by rw [← hmap, card_map]
    split_ifs with h0
    · rw [List.length_cons, ih, hJ, card_erase_of_mem h0]
      have := card_pos.mpr ⟨0, h0⟩
      omega
    · rw [ih, hJ, erase_eq_of_notMem h0]

/-- Extracting substeps along a singleton `{i}` produces the singleton list `[τ i]`. -/
@[simp, grind =]
theorem finSubsteps_singleton {α : Type*} {k : ℕ} (τ : Fin k → α) (i : Fin k) :
    finSubsteps τ {i} = [τ i] := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [finSubsteps_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have htail : finTailSet ({0} : Finset (Fin (k + 1))) = ∅ := by ext x; simp [Fin.succ_ne_zero]
      simp [htail]
    · have htail : finTailSet ({j.succ} : Finset (Fin (k + 1))) = {j} := by
        ext x; simp [Fin.succ_inj]
      simp [(Fin.succ_ne_zero j).symm, htail, ih]

end SubstepSelection

section DiscreteLeibniz

/-- Multi-increment forward differences commute with finite sums in `M → G`. -/
@[simp, grind =]
theorem fwdDiffList_sum {ι M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (hs : List M) (s : Finset ι) (f : ι → M → G) :
    fwdDiffList hs (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiffList hs (f i) :=
  map_sum (GroupPolynomial.fwdDiffListLinearMap ℕ hs) f s

/-- Restricting `f : V → G` to an additive subgroup `Λ ≤ V` intertwines `TauCeti.fwdDiffList`
with `List.map Subtype.val`. -/
theorem fwdDiffList_comp_subtype {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    (Λ : AddSubgroup V) (τs : List Λ) (f : V → G) :
    fwdDiffList τs (f ∘ Subtype.val) = (fwdDiffList (τs.map Subtype.val) f) ∘ Subtype.val :=
  fwdDiffList_comp_addMonoidHom τs f Λ.subtype

/-- Pointwise evaluation of `TauCeti.fwdDiffList` on a function restricted to an additive subgroup
`Λ ≤ V`. -/
@[simp]
theorem fwdDiffList_comp_subtype_apply {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    (Λ : AddSubgroup V) (τs : List Λ) (f : V → G) (ξ : Λ) :
    fwdDiffList τs (fun η : Λ ↦ f η) ξ = fwdDiffList (τs.map Subtype.val) f ξ :=
  congr_fun (fwdDiffList_comp_subtype Λ τs f) ξ

/-- Single-step shifted discrete Leibniz rule for scalar multiplication of `u : M → R` on
`v : M → G`. -/
theorem fwdDiff_smul {M R G : Type*} [AddCommMonoid M] [Ring R] [AddCommGroup G] [Module R G]
    (τ : M) (u : M → R) (v : M → G) (ξ : M) :
    Δ_[τ] (u • v) ξ = Δ_[τ] u ξ • v ξ + u (ξ + τ) • Δ_[τ] v ξ := by
  change u (ξ + τ) • v (ξ + τ) - u ξ • v ξ =
    (u (ξ + τ) - u ξ) • v ξ + u (ξ + τ) • (v (ξ + τ) - v ξ)
  rw [sub_smul, smul_sub]
  abel

/-- Single-step shifted discrete Leibniz product rule on `M → R`. -/
theorem fwdDiff_mul {M R : Type*} [AddCommMonoid M] [Ring R]
    (τ : M) (u v : M → R) (ξ : M) :
    Δ_[τ] (u * v) ξ = Δ_[τ] u ξ * v ξ + u (ξ + τ) * Δ_[τ] v ξ :=
  fwdDiff_smul τ u v ξ

/-- Single-step unshifted discrete Leibniz product rule with quadratic interaction term on
`M → R`. -/
theorem fwdDiff_mul_eq_add_mul {M R : Type*} [AddCommMonoid M] [Ring R]
    (τ : M) (u v : M → R) (ξ : M) :
    Δ_[τ] (u * v) ξ = Δ_[τ] u ξ * v ξ + u ξ * Δ_[τ] v ξ + Δ_[τ] u ξ * Δ_[τ] v ξ := by
  simp only [fwdDiff, Pi.mul_apply, sub_mul, mul_sub]
  abel

/-- Higher-order discrete Leibniz rule for `TauCeti.fwdDiffList` along a tuple `τ : Fin k → M`
acting on a scalar product `u • v` (`u : M → R`, `v : M → G`). -/
theorem fwdDiffList_ofFn_smul {M R G : Type*} [AddCommMonoid M] [Ring R] [AddCommGroup G]
    [Module R G] {k : ℕ} (τ : Fin k → M) (u : M → R) (v : M → G) (ξ : M) :
    fwdDiffList (List.ofFn τ) (u • v) ξ =
      ∑ I : Finset (Fin k),
        fwdDiffList (finSubsteps τ I) u (ξ + ∑ j ∈ Iᶜ, τ j) •
          fwdDiffList (finSubsteps τ Iᶜ) v ξ := by
  induction k generalizing ξ with
  | zero =>
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext I; simp only [mem_univ, mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty I
    have hc : (∅ : Finset (Fin 0))ᶜ = ∅ := Finset.eq_empty_of_isEmpty _
    rw [List.ofFn_zero, fwdDiffList_nil, huniv, sum_singleton, hc, finSubsteps_empty, sum_empty,
      add_zero, fwdDiffList_nil, fwdDiffList_nil]
    rfl
  | succ k ih =>
    rw [List.ofFn_succ, fwdDiffList_cons]
    let τ' : Fin k → M := fun i ↦ τ i.succ
    have hfn : fwdDiffList (List.ofFn τ') (u • v) =
        ∑ J : Finset (Fin k),
          (fun η ↦ fwdDiffList (finSubsteps τ' J) u (η + ∑ j ∈ Jᶜ, τ' j)) •
            fwdDiffList (finSubsteps τ' Jᶜ) v := by
      ext η
      simpa [Finset.sum_apply] using ih τ' η
    rw [hfn, fwdDiff_finsetSum, Finset.sum_apply]
    let emb : Fin k ↪ Fin (k + 1) := Fin.succEmb k
    have hstep (J : Finset (Fin k)) :
        Δ_[τ 0]
            ((fun η ↦ fwdDiffList (finSubsteps τ' J) u (η + ∑ j ∈ Jᶜ, τ' j)) •
              fwdDiffList (finSubsteps τ' Jᶜ) v) ξ =
          fwdDiffList (τ 0 :: finSubsteps τ' J) u (ξ + ∑ j ∈ Jᶜ, τ' j) •
              fwdDiffList (finSubsteps τ' Jᶜ) v ξ +
            fwdDiffList (finSubsteps τ' J) u (ξ + (τ 0 + ∑ j ∈ Jᶜ, τ' j)) •
              fwdDiffList (τ 0 :: finSubsteps τ' Jᶜ) v ξ := by
      rw [fwdDiff_smul, fwdDiff_comp_add, add_assoc, fwdDiffList_cons, fwdDiffList_cons]
    simp_rw [hstep, sum_add_distrib]
    rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (k + 1))))
      (fun I : Finset (Fin (k + 1)) ↦ (0 : Fin (k + 1)) ∈ I)]
    congr 1
    · refine sum_bij (fun J _ ↦ insert 0 (J.map emb)) (fun _ _ ↦ by simp)
        (fun J₁ _ J₂ _ hJ ↦ by ext j; simpa [emb] using Finset.ext_iff.mp hJ j.succ)
        (fun I hI ↦ ⟨finTailSet I, mem_univ _, by
          ext x; exact Fin.cases (by simp [(mem_filter.mp hI).2, emb]) (fun _ ↦ by simp [emb]) x⟩)
        fun J _ ↦ ?_
      have hcompl_eq : (insert 0 (J.map emb))ᶜ = Jᶜ.map emb := by
        ext x; exact Fin.cases (by simp [emb]) (fun _ ↦ by simp [emb]) x
      simp only [finSubsteps_succ, mem_insert_self, ↓reduceIte, mem_compl, not_true_eq_false,
        finTailSet_compl, finTailSet_insert_zero, emb, finTailSet_map_succEmb]
      rw [hcompl_eq, sum_map]
      rfl
    · refine sum_bij (fun J _ ↦ J.map emb) (fun _ _ ↦ by simp [emb])
        (fun J₁ _ J₂ _ hJ ↦ by ext j; simpa [emb] using Finset.ext_iff.mp hJ j.succ)
        (fun I hI ↦ ⟨finTailSet I, mem_univ _, by
          ext x; exact Fin.cases (by simp [(mem_filter.mp hI).2, emb]) (fun _ ↦ by simp [emb]) x⟩)
        fun J _ ↦ ?_
      have hcompl_eq : (J.map emb)ᶜ = insert 0 (Jᶜ.map emb) := by
        ext x; exact Fin.cases (by simp [emb]) (fun _ ↦ by simp [emb]) x
      have h0_notMem : (0 : Fin (k + 1)) ∉ J.map emb := by simp [emb]
      have h0_mem_compl : (0 : Fin (k + 1)) ∈ (J.map emb)ᶜ := by simp [emb]
      have h0_notMem_c : (0 : Fin (k + 1)) ∉ Jᶜ.map emb := by simp [emb]
      simp only [finSubsteps_succ, h0_notMem, ↓reduceIte, h0_mem_compl, finTailSet_compl, emb,
        finTailSet_map_succEmb]
      rw [hcompl_eq, sum_insert h0_notMem_c, sum_map]
      rfl

/-- Higher-order discrete Leibniz rule for `TauCeti.fwdDiffList` along an arbitrary step list
`τs : List M` acting on a scalar product `u • v`. -/
theorem fwdDiffList_smul {M R G : Type*} [AddCommMonoid M] [Ring R] [AddCommGroup G] [Module R G]
    (τs : List M) (u : M → R) (v : M → G) (ξ : M) :
    fwdDiffList τs (u • v) ξ =
      ∑ I : Finset (Fin τs.length),
        fwdDiffList (finSubsteps τs.get I) u (ξ + ∑ j ∈ Iᶜ, τs.get j) •
          fwdDiffList (finSubsteps τs.get Iᶜ) v ξ := by
  simpa only [List.ofFn_get] using fwdDiffList_ofFn_smul τs.get u v ξ

/-- Higher-order discrete Leibniz product formula for `TauCeti.fwdDiffList` along a step tuple
`τ : Fin k → M` on `(M → R)`. -/
theorem fwdDiffList_ofFn_mul {M R : Type*} [AddCommMonoid M] [Ring R] {k : ℕ}
    (τ : Fin k → M) (u v : M → R) (ξ : M) :
    fwdDiffList (List.ofFn τ) (u * v) ξ =
      ∑ I : Finset (Fin k),
        fwdDiffList (finSubsteps τ I) u (ξ + ∑ j ∈ Iᶜ, τ j) *
          fwdDiffList (finSubsteps τ Iᶜ) v ξ :=
  fwdDiffList_ofFn_smul τ u v ξ

/-- Higher-order discrete Leibniz product formula for `TauCeti.fwdDiffList` along an arbitrary step
list `τs : List M` on `(M → R)`. -/
theorem fwdDiffList_mul {M R : Type*} [AddCommMonoid M] [Ring R]
    (τs : List M) (u v : M → R) (ξ : M) :
    fwdDiffList τs (u * v) ξ =
      ∑ I : Finset (Fin τs.length),
        fwdDiffList (finSubsteps τs.get I) u (ξ + ∑ j ∈ Iᶜ, τs.get j) *
          fwdDiffList (finSubsteps τs.get Iᶜ) v ξ :=
  fwdDiffList_smul τs u v ξ

end DiscreteLeibniz

section CenteredSecondDifference

variable {M E : Type*} [AddCommMonoid M] [AddCommGroup E] [Module ℝ E]

/-- Centered second-order difference operator
`centeredDiff2 S m u ξ := ∑ μ ∈ S, m μ • (u ξ - u (ξ + μ))` associated to a finite shift set
`S : Finset M` and multiplicity function `m : M → ℝ` on maps `u : M → E` into a real module `E`. -/
def centeredDiff2 (S : Finset M) (m : M → ℝ) (u : M → E) (ξ : M) : E :=
  ∑ μ ∈ S, m μ • (u ξ - u (ξ + μ))

/-- Definitional unfolding of `TauCeti.centeredDiff2`. -/
theorem centeredDiff2_def (S : Finset M) (m : M → ℝ) (u : M → E) :
    centeredDiff2 S m u = fun ξ ↦ ∑ μ ∈ S, m μ • (u ξ - u (ξ + μ)) := rfl

/-- Pointwise evaluation formula for `TauCeti.centeredDiff2`. -/
@[grind =]
theorem centeredDiff2_apply (S : Finset M) (m : M → ℝ) (u : M → E) (ξ : M) :
    centeredDiff2 S m u ξ = ∑ μ ∈ S, m μ • (u ξ - u (ξ + μ)) := rfl

/-- On an empty shift set `∅`, `TauCeti.centeredDiff2` vanishes identically. -/
@[simp, grind =]
theorem centeredDiff2_empty (m : M → ℝ) (u : M → E) (ξ : M) :
    centeredDiff2 ∅ m u ξ = 0 := by simp [centeredDiff2]

/-- With zero multiplicity function `0`, `TauCeti.centeredDiff2` vanishes identically. -/
@[simp, grind =]
theorem centeredDiff2_zero_left (S : Finset M) (u : M → E) (ξ : M) :
    centeredDiff2 S 0 u ξ = 0 := by simp [centeredDiff2]

/-- Applied to the zero function `0`, `TauCeti.centeredDiff2` vanishes identically. -/
@[simp, grind =]
theorem centeredDiff2_zero_right (S : Finset M) (m : M → ℝ) (ξ : M) :
    centeredDiff2 S m (0 : M → E) ξ = 0 := by simp [centeredDiff2]

/-- `TauCeti.centeredDiff2` annihilates constant functions on any commutative additive monoid. -/
@[simp]
theorem centeredDiff2_const (S : Finset M) (m : M → ℝ) (c : E) (ξ : M) :
    centeredDiff2 S m (fun _ ↦ c) ξ = 0 := by simp [centeredDiff2]

/-- Additivity of `TauCeti.centeredDiff2` in the target function. -/
theorem centeredDiff2_add (S : Finset M) (m : M → ℝ) (u v : M → E) (ξ : M) :
    centeredDiff2 S m (u + v) ξ = centeredDiff2 S m u ξ + centeredDiff2 S m v ξ := by
  simp only [centeredDiff2_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [← smul_add, add_sub_add_comm]

/-- Negation compatibility of `TauCeti.centeredDiff2` in the target function. -/
theorem centeredDiff2_neg (S : Finset M) (m : M → ℝ) (u : M → E) (ξ : M) :
    centeredDiff2 S m (-u) ξ = -centeredDiff2 S m u ξ := by
  simp only [centeredDiff2_apply, Pi.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [← smul_neg, neg_sub_neg, ← neg_sub, smul_neg]

/-- Subtraction compatibility of `TauCeti.centeredDiff2` in the target function. -/
theorem centeredDiff2_sub (S : Finset M) (m : M → ℝ) (u v : M → E) (ξ : M) :
    centeredDiff2 S m (u - v) ξ = centeredDiff2 S m u ξ - centeredDiff2 S m v ξ := by
  rw [sub_eq_add_neg, centeredDiff2_add, centeredDiff2_neg, ← sub_eq_add_neg]

/-- Real scalar homogeneity of `TauCeti.centeredDiff2` in the target function. -/
theorem centeredDiff2_smul (S : Finset M) (m : M → ℝ) (c : ℝ) (u : M → E) (ξ : M) :
    centeredDiff2 S m (c • u) ξ = c • centeredDiff2 S m u ξ := by
  simp only [centeredDiff2_apply, Pi.smul_apply, smul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [← smul_sub, smul_comm]

end CenteredSecondDifference

section SymmetricWeights

/-- A finite subset `S : Finset M` and multiplicity function `m : M → ℝ` on an additive commutative
group `M` form a *symmetric nonnegative weight family* if `S` is negation-closed and
`m (-μ) = m μ ≥ 0` for every `μ ∈ S`. -/
def IsSymmetricWeightFamily {M : Type*} [AddCommGroup M] (S : Finset M) (m : M → ℝ) : Prop :=
  ∀ μ ∈ S, -μ ∈ S ∧ m (-μ) = m μ ∧ 0 ≤ m μ

/-- Definitional characterization of `TauCeti.IsSymmetricWeightFamily`. -/
@[simp, grind =]
theorem isSymmetricWeightFamily_iff {M : Type*} [AddCommGroup M] {S : Finset M} {m : M → ℝ} :
    IsSymmetricWeightFamily S m ↔ ∀ μ ∈ S, -μ ∈ S ∧ m (-μ) = m μ ∧ 0 ≤ m μ := Iff.rfl

/-- Negation closure of the shift set `S` in a symmetric weight family. -/
theorem IsSymmetricWeightFamily.neg_mem {M : Type*} [AddCommGroup M] {S : Finset M} {m : M → ℝ}
    (hm : IsSymmetricWeightFamily S m) {μ : M} (hμ : μ ∈ S) : -μ ∈ S :=
  (hm μ hμ).1

/-- Evenness `m (-μ) = m μ` of the multiplicity function on `S` in a symmetric weight family. -/
theorem IsSymmetricWeightFamily.apply_neg {M : Type*} [AddCommGroup M] {S : Finset M} {m : M → ℝ}
    (hm : IsSymmetricWeightFamily S m) {μ : M} (hμ : μ ∈ S) : m (-μ) = m μ :=
  (hm μ hμ).2.1

/-- Nonnegativity `0 ≤ m μ` of the multiplicity function on `S` in a symmetric weight family. -/
theorem IsSymmetricWeightFamily.nonneg {M : Type*} [AddCommGroup M] {S : Finset M} {m : M → ℝ}
    (hm : IsSymmetricWeightFamily S m) {μ : M} (hμ : μ ∈ S) : 0 ≤ m μ :=
  (hm μ hμ).2.2

/-- The empty shift set `∅` forms a symmetric nonnegative weight family for any weight `m`. -/
theorem isSymmetricWeightFamily_empty {M : Type*} [AddCommGroup M] (m : M → ℝ) :
    IsSymmetricWeightFamily (∅ : Finset M) m := by simp

/-- Pointwise addition of multiplicities preserves `TauCeti.IsSymmetricWeightFamily`. -/
theorem IsSymmetricWeightFamily.add {M : Type*} [AddCommGroup M] {S : Finset M} {m₁ m₂ : M → ℝ}
    (hm₁ : IsSymmetricWeightFamily S m₁) (hm₂ : IsSymmetricWeightFamily S m₂) :
    IsSymmetricWeightFamily S (m₁ + m₂) := fun _ hμ ↦
  ⟨hm₁.neg_mem hμ, by simp [hm₁.apply_neg hμ, hm₂.apply_neg hμ],
    add_nonneg (hm₁.nonneg hμ) (hm₂.nonneg hμ)⟩

/-- Scaling by a nonnegative real scalar `0 ≤ c` preserves `TauCeti.IsSymmetricWeightFamily`. -/
theorem IsSymmetricWeightFamily.smul {M : Type*} [AddCommGroup M] {S : Finset M} {m : M → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hm : IsSymmetricWeightFamily S m) :
    IsSymmetricWeightFamily S (c • m) := fun _ hμ ↦
  ⟨hm.neg_mem hμ, by simp [hm.apply_neg hμ], mul_nonneg hc (hm.nonneg hμ)⟩

/-- Positive non-vacuity witness for `TauCeti.IsSymmetricWeightFamily` on `ℤ` with unit weights on
`{-1, 1}`. -/
theorem isSymmetricWeightFamily_int_pair :
    IsSymmetricWeightFamily ({-1, 1} : Finset ℤ) (fun _ ↦ 1) := by
  rw [isSymmetricWeightFamily_iff]
  intro μ hμ
  rcases mem_insert.mp hμ with rfl | h1
  · simp
  · rw [mem_singleton.mp h1]; simp

/-- Negative witness for `TauCeti.IsSymmetricWeightFamily` on `ℤ`: `{1}` is not closed under
negation. -/
theorem not_isSymmetricWeightFamily_int_singleton :
    ¬ IsSymmetricWeightFamily ({1} : Finset ℤ) (fun _ ↦ 1) := by
  intro h
  have hneg := h.neg_mem (mem_singleton_self 1)
  simp at hneg

/-- Second-order cancellation identity: for any symmetric nonnegative weight family `(S, m)`,
`TauCeti.centeredDiff2` decomposes into a sum of second-order forward differences
`(m μ / 2) • Δ_[-μ] (Δ_[μ] u) ξ`. -/
theorem centeredDiff2_eq_sum_half_smul_fwdDiff {M E : Type*} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {S : Finset M} {m : M → ℝ} (hm : IsSymmetricWeightFamily S m) (u : M → E)
    (ξ : M) :
    centeredDiff2 S m u ξ = ∑ μ ∈ S, (m μ / 2) • (Δ_[-μ] (Δ_[μ] u) ξ) := by
  have hneg : ∑ μ ∈ S, m μ • (u ξ - u (ξ + μ)) = ∑ μ ∈ S, m μ • (u ξ - u (ξ - μ)) := by
    refine sum_bij (fun μ _ ↦ -μ) (fun μ hμ ↦ hm.neg_mem hμ)
      (fun _ _ _ _ h ↦ neg_inj.mp h) (fun μ hμ ↦ ⟨-μ, hm.neg_mem hμ, neg_neg μ⟩) fun μ hμ ↦ ?_
    rw [hm.apply_neg hμ, sub_neg_eq_add]
  have hdouble : (2 : ℝ) • centeredDiff2 S m u ξ =
      ∑ μ ∈ S, m μ • (Δ_[-μ] (Δ_[μ] u) ξ) := by
    rw [two_smul, centeredDiff2]
    nth_rw 2 [hneg]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [fwdDiff, ← smul_add]
    congr 1
    rw [sub_eq_add_neg ξ μ, neg_add_cancel_right]
    abel
  have hhalf : centeredDiff2 S m u ξ = (1 / 2 : ℝ) • ((2 : ℝ) • centeredDiff2 S m u ξ) := by
    rw [smul_smul]; norm_num
  rw [hhalf, hdouble, smul_sum]
  exact sum_congr rfl fun μ _ ↦ by rw [smul_smul]; ring_nf

/-- Norm bound for `TauCeti.centeredDiff2` in terms of second-order forward differences
`Δ_[-μ] (Δ_[μ] u)` under `TauCeti.IsSymmetricWeightFamily`. -/
theorem norm_centeredDiff2_le {M E : Type*} [AddCommGroup M] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Finset M} {m : M → ℝ} (hm : IsSymmetricWeightFamily S m)
    {u : M → E} {ξ : M} {B : ℝ} (hu : ∀ μ ∈ S, ‖Δ_[-μ] (Δ_[μ] u) ξ‖ ≤ B) :
    ‖centeredDiff2 S m u ξ‖ ≤ (∑ μ ∈ S, m μ / 2) * B := by
  rw [centeredDiff2_eq_sum_half_smul_fwdDiff hm, sum_mul]
  refine (norm_sum_le S _).trans (sum_le_sum fun μ hμ ↦ ?_)
  have hm_nonneg : 0 ≤ m μ / 2 := div_nonneg (hm.nonneg hμ) zero_le_two
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm_nonneg]
  exact mul_le_mul_of_nonneg_left (hu μ hμ) hm_nonneg

/-- Under `TauCeti.IsSymmetricWeightFamily`, `TauCeti.centeredDiff2` annihilates every additive
homomorphism `φ : M → E`. -/
theorem centeredDiff2_addMonoidHom {M E F : Type*} [AddCommGroup M] [AddCommGroup E] [Module ℝ E]
    [FunLike F M E] [AddMonoidHomClass F M E] {S : Finset M} {m : M → ℝ}
    (hm : IsSymmetricWeightFamily S m) (φ : F) (ξ : M) :
    centeredDiff2 S m φ ξ = 0 := by
  rw [centeredDiff2_eq_sum_half_smul_fwdDiff hm]
  refine sum_eq_zero fun μ _ ↦ ?_
  have hz : Δ_[-μ] (Δ_[μ] (φ : M → E)) ξ = 0 := by
    simp only [fwdDiff, map_add, map_neg]; abel
  rw [hz, smul_zero]

/-- Under `TauCeti.IsSymmetricWeightFamily`, `TauCeti.centeredDiff2` annihilates every right-slot
inner-product linear functional `η ↦ inner ℝ v η`. -/
theorem centeredDiff2_inner_right {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Finset V} {m : V → ℝ} (hm : IsSymmetricWeightFamily S m) (v ξ : V) :
    centeredDiff2 S m (fun η : V ↦ inner ℝ v η) ξ = 0 :=
  centeredDiff2_addMonoidHom hm (innerSL ℝ v) ξ

/-- Under `TauCeti.IsSymmetricWeightFamily` on an additive subgroup `Λ ≤ V`,
`TauCeti.centeredDiff2` annihilates the restricted inner-product linear functional
`η ↦ inner ℝ v (η : V)`. -/
theorem centeredDiff2_subtype_inner_right {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Λ : AddSubgroup V) {S : Finset Λ} {m : Λ → ℝ}
    (hm : IsSymmetricWeightFamily S m) (v : V) (ξ : Λ) :
    centeredDiff2 S m (fun η : Λ ↦ inner ℝ v (η : V)) ξ = 0 :=
  centeredDiff2_addMonoidHom hm ((innerSL ℝ v).toLinearMap.toAddMonoidHom.comp Λ.subtype) ξ

end SymmetricWeights

section PeetreAndUnitCubeFTC

/-- Inhomogeneous Peetre inequality on any seminormed additive group `W`:
`(1 + ‖x + w‖) ^ s ≤ (1 + ‖w‖) ^ |s| * (1 + ‖x‖) ^ s` for all `x, w : W` and `s : ℝ`. -/
theorem peetre_rpow_le {W : Type*} [SeminormedAddGroup W] (x w : W) (s : ℝ) :
    (1 + ‖x + w‖) ^ s ≤ (1 + ‖w‖) ^ |s| * (1 + ‖x‖) ^ s := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hw : 0 < 1 + ‖w‖ := by positivity
  have hxw : 0 < 1 + ‖x + w‖ := by positivity
  have h1 : 1 + ‖x + w‖ ≤ (1 + ‖w‖) * (1 + ‖x‖) := by
    nlinarith [norm_add_le x w, norm_nonneg w, norm_nonneg x]
  have h2 : 1 + ‖x‖ ≤ (1 + ‖w‖) * (1 + ‖x + w‖) := by
    have htri := norm_add_le (x + w) (-w)
    rw [add_neg_cancel_right, norm_neg] at htri
    nlinarith [norm_nonneg w, norm_nonneg (x + w)]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← Real.mul_rpow hw.le hx.le]
    exact Real.rpow_le_rpow hxw.le h1 hs
  · rw [abs_of_neg hs]
    have hpow : (1 + ‖x‖) ^ (-s) ≤ (1 + ‖w‖) ^ (-s) * (1 + ‖x + w‖) ^ (-s) := by
      rw [← Real.mul_rpow hw.le hxw.le]
      exact Real.rpow_le_rpow hx.le h2 (by linarith)
    have hcx : (1 + ‖x‖) ^ (-s) * (1 + ‖x‖) ^ s = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    have hcxw : (1 + ‖x + w‖) ^ (-s) * (1 + ‖x + w‖) ^ s = 1 := by
      rw [← Real.rpow_add hxw, neg_add_cancel, Real.rpow_zero]
    calc (1 + ‖x + w‖) ^ s = (1 + ‖x‖) ^ (-s) * ((1 + ‖x‖) ^ s * (1 + ‖x + w‖) ^ s) := by
          rw [← mul_assoc, hcx, one_mul]
      _ ≤ ((1 + ‖w‖) ^ (-s) * (1 + ‖x + w‖) ^ (-s)) * ((1 + ‖x‖) ^ s * (1 + ‖x + w‖) ^ s) := by
          gcongr
      _ = (1 + ‖w‖) ^ (-s) * (1 + ‖x‖) ^ s := by
          linear_combination (1 + ‖w‖) ^ (-s) * (1 + ‖x‖) ^ s * hcxw

/-- First-order Fundamental Theorem of Calculus representation of `Δ_[v] g x` on `[0, 1]`. -/
theorem fwdDiff_eq_setIntegral_fderiv {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : V → F}
    (hg : ContDiff ℝ (1 : ℕ) g) (v x : V) :
    Δ_[v] g x = ∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ g (x + t • v) v := by
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (x := x) (y := v) (n := 0)
    (fun _ _ ↦ hg.contDiffAt)
  simp only [zero_add, range_one, sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedFDeriv_zero_apply, one_smul, pow_zero] at htaylor
  have hone (t : ℝ) : iteratedFDeriv ℝ (0 + 1) g (x + t • v) (fun _ ↦ v) =
      fderiv ℝ g (x + t • v) v := iteratedFDeriv_one_apply (fun _ ↦ v)
  simp_rw [hone] at htaylor
  rw [fwdDiff, htaylor, add_sub_cancel_left, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- Iterated Fundamental Theorem of Calculus representation of
`TauCeti.fwdDiffList (List.ofFn τ) f ξ` as an integral of `iteratedFDeriv ℝ k f` over `[0, 1]^k`. -/
theorem fwdDiffList_ofFn_eq_setIntegral_iteratedFDeriv {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}
    {f : V → F} (hf : ContDiff ℝ k f) (τ : Fin k → V) (ξ : V) :
    fwdDiffList (List.ofFn τ) f ξ =
      ∫ s in Set.Icc (0 : Fin k → ℝ) 1, iteratedFDeriv ℝ k f (ξ + ∑ i : Fin k, s i • τ i) τ := by
  induction k generalizing ξ with
  | zero => simp [List.ofFn_zero, Measure.real, Real.volume_Icc_pi]
  | succ k ih =>
    rw [List.ofFn_succ, fwdDiffList_cons]
    let τ' : Fin k → V := Fin.tail τ
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have htail : fwdDiffList (List.ofFn (fun i ↦ τ i.succ)) f = fun y ↦
        ∫ s' in Set.Icc (0 : Fin k → ℝ) 1, iteratedFDeriv ℝ k f (y + ∑ j, s' j • τ' j) τ' :=
      funext (ih hfk τ')
    rw [htail, fwdDiff]
    have hcd_iter : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ k f) :=
      hf.iteratedFDeriv_right (m := (1 : ℕ)) (i := k) (by exact_mod_cast (Nat.add_comm 1 k).le)
    have hint (y : V) : IntegrableOn
        (fun s' : Fin k → ℝ ↦ iteratedFDeriv ℝ k f (y + ∑ j : Fin k, s' j • τ' j) τ')
        (Set.Icc (0 : Fin k → ℝ) 1) volume := Continuous.integrableOn_Icc (by fun_prop)
    rw [← integral_sub (hint (ξ + τ 0)) (hint ξ)]
    let Φ : ℝ × (Fin k → ℝ) → F := fun p ↦
      iteratedFDeriv ℝ (k + 1) f (ξ + (p.1 • τ 0 + ∑ j : Fin k, p.2 j • τ' j)) τ
    have hstep (s' : Fin k → ℝ) :
        iteratedFDeriv ℝ k f ((ξ + τ 0) + ∑ j : Fin k, s' j • τ' j) τ' -
            iteratedFDeriv ℝ k f (ξ + ∑ j : Fin k, s' j • τ' j) τ' =
          ∫ s₀ in Set.Icc (0 : ℝ) 1, (fun q : (Fin k → ℝ) × ℝ ↦ Φ q.swap) (s', s₀) := by
      set w : V := ∑ j : Fin k, s' j • τ' j
      let g : V → F := (fun z ↦ iteratedFDeriv ℝ k f z τ') ∘ fun y ↦ id y + w
      have hg_cd : ContDiff ℝ (1 : ℕ) g :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ V) F τ').contDiff.comp hcd_iter).comp
          (contDiff_id.add contDiff_const)
      have hftc := fwdDiff_eq_setIntegral_fderiv hg_cd (τ 0) ξ
      have hfg (s₀ : ℝ) : fderiv ℝ g (ξ + s₀ • τ 0) (τ 0) =
          iteratedFDeriv ℝ (k + 1) f (ξ + (s₀ • τ 0 + w)) τ := by
        have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (id (ξ + s₀ • τ 0) + w) :=
          hcd_iter.differentiable (by simp) (id (ξ + s₀ • τ 0) + w)
        have hgd := (hdiff.continuousMultilinear_apply_const τ').hasFDerivAt.comp
          (ξ + s₀ • τ 0) ((hasFDerivAt_id (ξ + s₀ • τ 0)).add_const w)
        rw [hgd.fderiv, ContinuousLinearMap.comp_id]
        simpa only [id_eq, τ', add_assoc] using
          (hdiff.iteratedFDeriv_succ_apply_left' (m := τ)).symm
      simp_rw [hfg] at hftc
      simpa only [g, Function.comp_apply, id_eq, Φ, Prod.swap, fwdDiff] using hftc
    simp_rw [hstep]
    have hΦ_cont : Continuous Φ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) ↦ V) F τ).continuous.comp
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).comp (by fun_prop))
    have hΨ_int : IntegrableOn (fun q : (Fin k → ℝ) × ℝ ↦ Φ q.swap)
        (Set.Icc (0 : Fin k → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      (hΦ_cont.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [← setIntegral_prod _ hΨ_int, setIntegral_prod_swap (Set.Icc 0 1) (Set.Icc 0 1) Φ]
    let e : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have hpre : e ⁻¹' Set.Icc (0 : Fin (k + 1) → ℝ) 1 =
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin k → ℝ) 1 := by
      ext ⟨s₀, s'⟩
      simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_prod, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨by simpa using hlo 0, by simpa using hhi 0⟩,
          ⟨fun j ↦ by simpa using hlo j.succ, fun j ↦ by simpa using hhi j.succ⟩⟩,
        fun ⟨⟨h0lo, h0hi⟩, ⟨hslo, hshi⟩⟩ ↦
          ⟨Fin.cases (by simpa using h0lo) (fun j ↦ by simpa using hslo j),
            Fin.cases (by simpa using h0hi) (fun j ↦ by simpa using hshi j)⟩⟩
    rw [← hpre, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding]
    refine setIntegral_congr_fun (e.measurable measurableSet_Icc) fun p _ ↦ ?_
    simp [Φ, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ, τ', Fin.tail]

/-- Euclidean symbol difference bound for `TauCeti.fwdDiffList (List.ofFn τ) f` under the
Hörmander derivative estimate `‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖) ^ (m - k)`. -/
theorem norm_fwdDiffList_ofFn_le_of_iteratedFDeriv_le {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}
    {f : V → F} {m C : ℝ} (τ : Fin k → V) (hf : ContDiff ℝ k f)
    (hbound : ∀ x : V, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖) ^ (m - (k : ℝ))) (ξ : V) :
    ‖fwdDiffList (List.ofFn τ) f ξ‖ ≤
      C * (∏ i : Fin k, ‖τ i‖) *
        (1 + ∑ i : Fin k, ‖τ i‖) ^ |m - (k : ℝ)| * (1 + ‖ξ‖) ^ (m - (k : ℝ)) := by
  have hC : 0 ≤ C := by
    have h0 := hbound 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  rw [fwdDiffList_ofFn_eq_setIntegral_iteratedFDeriv hf τ ξ]
  have hvol_lt : volume (Set.Icc (0 : Fin k → ℝ) 1) < ⊤ := by rw [Real.volume_Icc_pi]; simp
  have hvol_one : volume.real (Set.Icc (0 : Fin k → ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  set B := C * (∏ i : Fin k, ‖τ i‖) *
    (1 + ∑ i : Fin k, ‖τ i‖) ^ |m - (k : ℝ)| * (1 + ‖ξ‖) ^ (m - (k : ℝ))
  refine (norm_setIntegral_le_of_norm_le_const (C := B) hvol_lt fun s hs ↦ ?_).trans ?_
  · set w : V := ∑ i : Fin k, s i • τ i
    have hw_le : ‖w‖ ≤ ∑ i : Fin k, ‖τ i‖ := by
      refine (norm_sum_le univ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hs.2 i)
    have hpeetre : (1 + ‖ξ + w‖) ^ (m - (k : ℝ)) ≤
        (1 + ∑ i : Fin k, ‖τ i‖) ^ |m - (k : ℝ)| * (1 + ‖ξ‖) ^ (m - (k : ℝ)) :=
      (peetre_rpow_le ξ w (m - (k : ℝ))).trans (by gcongr)
    calc ‖iteratedFDeriv ℝ k f (ξ + w) τ‖
        ≤ (C * (1 + ‖ξ + w‖) ^ (m - (k : ℝ))) * ∏ i : Fin k, ‖τ i‖ :=
          (ContinuousMultilinearMap.le_opNorm _ τ).trans
            (mul_le_mul_of_nonneg_right (hbound (ξ + w)) (prod_nonneg fun _ _ ↦ norm_nonneg _))
      _ ≤ C * (∏ i : Fin k, ‖τ i‖) *
          ((1 + ∑ i : Fin k, ‖τ i‖) ^ |m - (k : ℝ)| * (1 + ‖ξ‖) ^ (m - (k : ℝ))) := by
          rw [mul_right_comm]; gcongr
      _ = B := by ring
  · rw [hvol_one, mul_one]

/-- Euclidean-to-lattice Hörmander symbol restriction bound: restricting `f : V → F` satisfying
`‖iteratedFDeriv ℝ τs.length f x‖ ≤ C * (1 + ‖x‖) ^ (m - τs.length)` to an additive subgroup
`Λ ≤ V` bounds `‖fwdDiffList τs (fun η : Λ ↦ f η) ξ‖` by `(1 + ‖ξ‖) ^ (m - τs.length)`. -/
theorem norm_fwdDiffList_comp_subtype_le_of_iteratedFDeriv_le {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Λ : AddSubgroup V) {f : V → F} {m C : ℝ} (τs : List Λ) (hf : ContDiff ℝ τs.length f)
    (hbound : ∀ x : V, ‖iteratedFDeriv ℝ τs.length f x‖ ≤ C * (1 + ‖x‖) ^ (m - (τs.length : ℝ)))
    (ξ : Λ) :
    ‖fwdDiffList τs (fun η : Λ ↦ f η) ξ‖ ≤
      C * (∏ i : Fin τs.length, ‖(τs.get i : V)‖) *
        (1 + ∑ i : Fin τs.length, ‖(τs.get i : V)‖) ^ |m - (τs.length : ℝ)| *
          (1 + ‖(ξ : V)‖) ^ (m - (τs.length : ℝ)) := by
  rw [fwdDiffList_comp_subtype_apply]
  have hmap : τs.map Subtype.val = List.ofFn (fun i : Fin τs.length ↦ (τs.get i : V)) := by
    conv_lhs => rw [← List.ofFn_get τs, List.map_ofFn]
    rfl
  rw [hmap]
  exact norm_fwdDiffList_ofFn_le_of_iteratedFDeriv_le _ hf hbound (ξ : V)

end PeetreAndUnitCubeFTC

section ShiftedCasimir

/-- Shifted quadratic Freudenthal–Casimir polynomial `shiftedCasimir ρ x := ‖x + ρ‖ ^ 2 - ‖ρ‖ ^ 2`
on a seminormed additive commutative group `V`. -/
noncomputable def shiftedCasimir {V : Type*} [SeminormedAddCommGroup V] (ρ x : V) : ℝ :=
  ‖x + ρ‖ ^ 2 - ‖ρ‖ ^ 2

/-- Definitional unfolding of `TauCeti.shiftedCasimir`. -/
theorem shiftedCasimir_def {V : Type*} [SeminormedAddCommGroup V] (ρ : V) :
    shiftedCasimir ρ = fun x ↦ ‖x + ρ‖ ^ 2 - ‖ρ‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `TauCeti.shiftedCasimir`. -/
@[simp, grind =]
theorem shiftedCasimir_apply {V : Type*} [SeminormedAddCommGroup V] (ρ x : V) :
    shiftedCasimir ρ x = ‖x + ρ‖ ^ 2 - ‖ρ‖ ^ 2 := rfl

/-- At shift `ρ = 0`, `TauCeti.shiftedCasimir 0 x` equals `‖x‖ ^ 2`. -/
@[grind =]
theorem shiftedCasimir_zero_left {V : Type*} [SeminormedAddCommGroup V] (x : V) :
    shiftedCasimir 0 x = ‖x‖ ^ 2 := by simp

/-- For every shift `ρ`, `TauCeti.shiftedCasimir ρ` vanishes at `0`. -/
@[grind =]
theorem shiftedCasimir_zero_right {V : Type*} [SeminormedAddCommGroup V] (ρ : V) :
    shiftedCasimir ρ 0 = 0 := by simp

/-- Inner-product polarization identity `shiftedCasimir ρ x = ‖x‖ ^ 2 + 2 * inner ℝ ρ x` on a real
inner product space `V`. -/
theorem shiftedCasimir_eq_norm_sq_add_two_inner {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ x : V) :
    shiftedCasimir ρ x = ‖x‖ ^ 2 + 2 * inner ℝ ρ x := by
  rw [shiftedCasimir_apply, norm_add_sq_real, real_inner_comm]
  ring

/-- Smoothness of `TauCeti.shiftedCasimir ρ` of arbitrary order `n : ℕ∞ω` on a real inner product
space `V`. -/
theorem contDiff_shiftedCasimir {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ∞ω} (ρ : V) : ContDiff ℝ n (shiftedCasimir ρ) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)).sub contDiff_const

/-- Fréchet derivative `fderiv ℝ (shiftedCasimir ρ) x = 2 • innerSL ℝ (x + ρ)` on a real inner
product space `V`. -/
theorem fderiv_shiftedCasimir {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ x : V) : fderiv ℝ (shiftedCasimir ρ) x = 2 • innerSL ℝ (x + ρ) := by
  have heq : shiftedCasimir ρ = (fun y : V ↦ ‖y‖ ^ 2) + ⇑(2 • innerSL ℝ ρ) := by
    ext y
    rw [shiftedCasimir_eq_norm_sq_add_two_inner, Pi.add_apply]
    simp [innerSL_apply_apply ℝ]
  rw [heq, fderiv_add
    ((contDiff_norm_sq (𝕜 := ℝ) (E := V) (n := (1 : ℕ))).differentiable (by simp) x)
    (2 • innerSL ℝ ρ).differentiableAt, fderiv_norm_sq_apply, ContinuousLinearMap.fderiv]
  ext v
  simp [innerSL_apply_apply ℝ]

/-- Global operator-norm bound `‖iteratedFDeriv ℝ m (fderiv ℝ (shiftedCasimir ρ)) x‖ ≤
2 * (1 + ‖ρ‖) * (1 + ‖x‖) ^ (1 - m)` on a real inner product space `V`. -/
theorem norm_iteratedFDeriv_fderiv_shiftedCasimir_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ x : V) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fderiv ℝ (shiftedCasimir ρ)) x‖ ≤
      2 * (1 + ‖ρ‖) * (1 + ‖x‖) ^ (1 - (m : ℝ)) := by
  set T : V →L[ℝ] V →L[ℝ] ℝ := 2 • innerSL ℝ
  have hfun : fderiv ℝ (shiftedCasimir ρ) = fun y : V ↦ T y + T ρ := by
    ext y v; simp [T, fderiv_shiftedCasimir, innerSL_apply_apply ℝ]
  rw [hfun]
  have hT_norm : ‖T‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hval : ‖(T y) v‖ = 2 * |inner ℝ y v| := by simp [T, innerSL_apply_apply ℝ]
    rw [hval]
    linarith [abs_real_inner_le_norm y v]
  have hfderiv_aff : fderiv ℝ (fun y : V ↦ T y + T ρ) = fun _ : V ↦ T := by
    ext y v w; rw [(T.hasFDerivAt.add_const (T ρ)).fderiv]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, Real.rpow_one, norm_iteratedFDeriv_zero]
    have h1 : ‖T x + T ρ‖ ≤ 2 * (‖x‖ + ‖ρ‖) :=
      (norm_add_le _ _).trans ((add_le_add (T.le_opNorm x) (T.le_opNorm ρ)).trans
        (by nlinarith [hT_norm, norm_nonneg x, norm_nonneg ρ]))
    nlinarith [norm_nonneg x, norm_nonneg ρ]
  | succ m =>
    cases m with
    | zero =>
      rw [Nat.zero_add, norm_iteratedFDeriv_one, hfderiv_aff]
      simp only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
      linarith [norm_nonneg ρ]
    | succ m =>
      rw [← norm_iteratedFDeriv_fderiv, hfderiv_aff, iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply, norm_zero]
      positivity

/-- Global Euclidean iterated Fréchet-derivative bound for a radial Casimir multiplier
`g ∘ shiftedCasimir ρ` on any real inner product space `V`. -/
theorem exists_norm_iteratedFDeriv_comp_shiftedCasimir_le {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : V)
    (k : ℕ) {g : ℝ → F} (μ : ℝ) (C : ℕ → ℝ) (hg : ContDiff ℝ k g)
    (hbound : ∀ j ≤ k, ∀ t : ℝ, 0 ≤ t → ‖iteratedDeriv j g t‖ ≤ C j * (1 + |t|) ^ (μ - (j : ℝ))) :
    ∃ C' > 0, ∀ x : V,
      ‖iteratedFDeriv ℝ k (g ∘ shiftedCasimir ρ) x‖ ≤ C' * (1 + ‖x‖) ^ (2 * μ - (k : ℝ)) := by
  induction k using Nat.strongRecOn generalizing g μ C with
  | ind k ih =>
    cases k with
    | zero =>
      have hC0 : 0 ≤ C 0 := by
        have h0 := hbound 0 le_rfl 0 le_rfl
        simp only [Nat.cast_zero, sub_zero, abs_zero, add_zero, Real.one_rpow, mul_one] at h0
        exact (norm_nonneg _).trans h0
      set R : ℝ := max 1 (3 * ‖ρ‖ + 1)
      let M : ℝ := max ((2 : ℝ) ^ μ) ((1 / 6 : ℝ) ^ μ)
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (-‖ρ‖ ^ 2) ((R + ‖ρ‖) ^ 2)) hg.continuous.continuousOn
      let W : ℝ := max 1 ((1 + R) ^ (-(2 * μ)))
      let Klarge : ℝ := C 0 * M
      let Ksmall : ℝ := max 0 B * W
      refine ⟨max 1 (max Klarge Ksmall), by positivity, fun x ↦ ?_⟩
      simp only [Nat.cast_zero, sub_zero, norm_iteratedFDeriv_zero]
      rcases le_or_gt R ‖x‖ with hx | hx
      · have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
        have hxρ : 3 * ‖ρ‖ + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
        have htri_lo : (2 / 3 : ℝ) * ‖x‖ ≤ ‖x + ρ‖ := by
          have hsub := norm_add_le (x + ρ) (-ρ)
          rw [add_neg_cancel_right, norm_neg] at hsub; linarith
        have hcas_lo : (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ shiftedCasimir ρ x := by
          rw [shiftedCasimir]
          have := pow_le_pow_left₀ (by positivity) htri_lo 2
          have := pow_le_pow_left₀ (norm_nonneg ρ) (by linarith : ‖ρ‖ ≤ (1 / 3 : ℝ) * ‖x‖) 2
          linarith
        have hcas_nonneg : 0 ≤ shiftedCasimir ρ x := by linarith [hcas_lo, sq_nonneg ‖x‖]
        have hcas_hi : 1 + shiftedCasimir ρ x ≤ 2 * (1 + ‖x‖) ^ 2 := by
          rw [shiftedCasimir]
          have htri_hi : ‖x + ρ‖ ≤ (4 / 3 : ℝ) * ‖x‖ := by linarith [norm_add_le x ρ]
          have := pow_le_pow_left₀ (norm_nonneg _) htri_hi 2
          nlinarith [norm_nonneg ρ]
        have hcas_lower : (1 / 6 : ℝ) * (1 + ‖x‖) ^ 2 ≤ 1 + shiftedCasimir ρ x := by
          nlinarith [sq_nonneg (‖x‖ - 1)]
        have hbase_pos : 0 < 1 + ‖x‖ := by positivity
        have hsq_eq : ((1 + ‖x‖) ^ 2) ^ μ = (1 + ‖x‖) ^ (2 * μ) := by
          rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul hbase_pos.le]; norm_num
        have hrpow : (1 + |shiftedCasimir ρ x|) ^ μ ≤ M * (1 + ‖x‖) ^ (2 * μ) := by
          rw [abs_of_nonneg hcas_nonneg]
          rcases le_or_gt 0 μ with hμ | hμ
          · exact (Real.rpow_le_rpow (by positivity) hcas_hi hμ).trans
              (by rw [Real.mul_rpow zero_le_two (by positivity), hsq_eq]
                  gcongr; exact le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hcas_lower hμ.le).trans
              (by rw [Real.mul_rpow (by positivity) (by positivity), hsq_eq]
                  gcongr; exact le_max_right _ _)
        have hlarge : ‖g (shiftedCasimir ρ x)‖ ≤ Klarge * (1 + ‖x‖) ^ (2 * μ) :=
          (by simpa using hbound 0 le_rfl _ hcas_nonneg : ‖g (shiftedCasimir ρ x)‖ ≤ _).trans
            ((mul_le_mul_of_nonneg_left hrpow hC0).trans_eq (by ring))
        exact hlarge.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right 1 _))
      · have hmem : shiftedCasimir ρ x ∈ Set.Icc (-‖ρ‖ ^ 2) ((R + ‖ρ‖) ^ 2) := by
          rw [shiftedCasimir]
          have htri : ‖x + ρ‖ ≤ R + ‖ρ‖ := (norm_add_le x ρ).trans (by linarith [hx.le])
          exact ⟨by linarith [sq_nonneg ‖x + ρ‖],
            by linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg ‖ρ‖]⟩
        have hgx : ‖g (shiftedCasimir ρ x)‖ ≤ max 0 B := (hB _ hmem).trans (le_max_right 0 B)
        have h1 : 1 ≤ W * (1 + ‖x‖) ^ (2 * μ) := by
          rcases le_or_gt 0 (2 * μ) with hμ | hμ
          · exact (by simp : (1 : ℝ) = 1 * 1 ^ (2 * μ)).trans_le (mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow zero_le_one (by linarith [norm_nonneg x]) hμ)
              (by positivity) (by positivity))
          · have hc : (1 + R) ^ (-(2 * μ)) * (1 + R) ^ (2 * μ) = 1 := by
              have : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
              rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
            have : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
            exact hc.symm.trans_le (mul_le_mul (le_max_right _ _)
              (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hx.le]) hμ.le)
              (by positivity) (by positivity))
        have hsmall : ‖g (shiftedCasimir ρ x)‖ ≤ Ksmall * (1 + ‖x‖) ^ (2 * μ) :=
          calc ‖g (shiftedCasimir ρ x)‖ ≤ max 0 B * 1 := by rw [mul_one]; exact hgx
            _ ≤ max 0 B * (W * (1 + ‖x‖) ^ (2 * μ)) :=
                mul_le_mul_of_nonneg_left h1 (le_max_left 0 B)
            _ = Ksmall * (1 + ‖x‖) ^ (2 * μ) := by dsimp [Ksmall]; ring
        exact hsmall.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right 1 _))
    | succ k =>
      have hg_deriv : ContDiff ℝ k (deriv g) :=
        (by simpa only [Nat.cast_add, Nat.cast_one] using hg : ContDiff ℝ ((k : ℕ∞ω) + 1) g).deriv'
      have hb_deriv : ∀ i ≤ k, ∃ Ki > 0, ∀ x : V,
          ‖iteratedFDeriv ℝ i (deriv g ∘ shiftedCasimir ρ) x‖ ≤
            Ki * (1 + ‖x‖) ^ (2 * (μ - 1) - (i : ℝ)) := fun i hi ↦
        ih i (Nat.lt_succ_of_le hi) (μ - 1) (fun j ↦ C (j + 1))
          (hg_deriv.of_le (by exact_mod_cast hi)) fun j hj t ht ↦ by
            rw [← iteratedDeriv_succ']
            simpa [sub_sub, add_comm] using hbound (j + 1) (by omega) t ht
      choose K hK_pos hK_bound using fun i : Fin (k + 1) ↦ hb_deriv i (Nat.lt_succ_iff.mp i.2)
      let ιF : F ≃ₗᵢ[ℝ] (ℝ →L[ℝ] F) := ContinuousLinearMap.toSpanSingletonLIE ℝ F
      let f₁ : V → ℝ →L[ℝ] F := ιF ∘ (deriv g ∘ shiftedCasimir ρ)
      have hf₁_cd : ContDiff ℝ k f₁ :=
        ιF.contDiff.comp (hg_deriv.comp (contDiff_shiftedCasimir ρ))
      have hf₂_cd : ContDiff ℝ k (fderiv ℝ (shiftedCasimir ρ)) :=
        (contDiff_shiftedCasimir (n := ((k : ℕ∞ω) + 1)) ρ).fderiv_right
          (by simpa only [add_comm] using (le_rfl : (k : ℕ∞ω) + 1 ≤ (k : ℕ∞ω) + 1))
      refine ⟨max 1 (∑ i : Fin (k + 1), (k.choose i : ℝ) * K i * (2 * (1 + ‖ρ‖))),
        by positivity, fun x ↦ ?_⟩
      have hg1 : ContDiff ℝ (1 : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 k)
      have hfderiv_eq : fderiv ℝ (g ∘ shiftedCasimir ρ) =
          fun y : V ↦ ContinuousLinearMap.compL ℝ V ℝ F (f₁ y) (fderiv ℝ (shiftedCasimir ρ) y) := by
        ext y v
        have hg_diff := hg1.differentiable (by simp) (shiftedCasimir ρ y)
        have hc_diff := (contDiff_shiftedCasimir (n := (1 : ℕ)) ρ).differentiable (by simp) y
        rw [fderiv_comp y hg_diff hc_diff, hg_diff.hasDerivAt.hasFDerivAt.fderiv]
        simp [f₁, ιF, ContinuousLinearMap.toSpanSingletonLIE_apply]
      rw [← norm_iteratedFDeriv_fderiv, hfderiv_eq]
      have htot_le : ‖iteratedFDeriv ℝ k
          (fun y ↦ ContinuousLinearMap.compL ℝ V ℝ F (f₁ y) (fderiv ℝ (shiftedCasimir ρ) y)) x‖ ≤
          (∑ i : Fin (k + 1), (k.choose i : ℝ) * K i * (2 * (1 + ‖ρ‖))) *
            (1 + ‖x‖) ^ (2 * μ - ((k + 1 : ℕ) : ℝ)) := by
        refine ((ContinuousLinearMap.compL ℝ V ℝ F).norm_iteratedFDeriv_le_of_bilinear_of_le_one
          hf₁_cd hf₂_cd x le_rfl (ContinuousLinearMap.norm_compL_le ℝ V ℝ F)).trans ?_
        rw [← Fin.sum_univ_eq_sum_range, sum_mul]
        refine sum_le_sum fun i _ ↦ ?_
        have hik : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.2
        have hf₁_norm : ‖iteratedFDeriv ℝ i f₁ x‖ =
            ‖iteratedFDeriv ℝ i (deriv g ∘ shiftedCasimir ρ) x‖ :=
          ιF.norm_iteratedFDeriv_comp_left (deriv g ∘ shiftedCasimir ρ) x i
        rw [hf₁_norm]
        have hL := hK_bound i x
        have hR := norm_iteratedFDeriv_fderiv_shiftedCasimir_le ρ x (k - i)
        have hK_nn : 0 ≤ K i := (hK_pos i).le
        have hbase_pos : 0 < 1 + ‖x‖ := by positivity
        have hexp : (2 * (μ - 1) - ((i : ℕ) : ℝ)) + (1 - ((k - i : ℕ) : ℝ)) =
            2 * μ - ((k + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hik, Nat.cast_add, Nat.cast_one]; ring
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (deriv g ∘ shiftedCasimir ρ) x‖ *
              ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ (shiftedCasimir ρ)) x‖
            ≤ (k.choose i : ℝ) * (K i * (1 + ‖x‖) ^ (2 * (μ - 1) - ((i : ℕ) : ℝ))) *
                (2 * (1 + ‖ρ‖) * (1 + ‖x‖) ^ (1 - ((k - i : ℕ) : ℝ))) := by gcongr
          _ = (k.choose i : ℝ) * K i * (2 * (1 + ‖ρ‖)) *
                (1 + ‖x‖) ^ (2 * μ - ((k + 1 : ℕ) : ℝ)) := by
              rw [← hexp, Real.rpow_add hbase_pos]; ring
      exact htot_le.trans (by gcongr; exact le_max_right 1 _)

/-- Lattice restriction difference bound for a radial Casimir multiplier `g ∘ shiftedCasimir ρ`:
for `g ∈ C^k(ℝ, F)` satisfying `‖g^{(j)}(t)‖ ≤ C j * (1 + |t|) ^ (μ - j)` on `t ≥ 0` and any step
list `τ : List Λ` in `Λ ≤ V`, `‖fwdDiffList (τ.map Subtype.val) (g ∘ shiftedCasimir ρ) ξ‖` is
bounded by `C' * (1 + ‖(ξ : V)‖) ^ (2 * μ - τ.length)`. -/
theorem exists_norm_fwdDiffList_comp_shiftedCasimir_le {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Λ : AddSubgroup V) (ρ : V) (τ : List Λ) {g : ℝ → F} (μ : ℝ) (C : ℕ → ℝ)
    (hg : ContDiff ℝ τ.length g) (hbound : ∀ j ≤ τ.length, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv j g t‖ ≤ C j * (1 + |t|) ^ (μ - (j : ℝ))) :
    ∃ C' > 0, ∀ ξ : Λ,
      ‖fwdDiffList (τ.map Subtype.val) (g ∘ shiftedCasimir ρ) (ξ : V)‖ ≤
        C' * (1 + ‖(ξ : V)‖) ^ (2 * μ - (τ.length : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_comp_shiftedCasimir_le ρ τ.length μ C hg hbound
  let Bstep : ℝ := (∏ i : Fin τ.length, ‖(τ.get i : V)‖) *
    (1 + ∑ i : Fin τ.length, ‖(τ.get i : V)‖) ^ |2 * μ - (τ.length : ℝ)|
  refine ⟨max 1 (C₀ * Bstep), by positivity, fun ξ ↦ ?_⟩
  have hmain := norm_fwdDiffList_comp_subtype_le_of_iteratedFDeriv_le Λ τ
    (hg.comp (contDiff_shiftedCasimir ρ)) hC₀ ξ
  rw [fwdDiffList_comp_subtype_apply] at hmain
  exact (by simpa only [Bstep, mul_assoc] using hmain : _ ≤ (C₀ * Bstep) * _).trans
    (by gcongr; exact le_max_right 1 _)

/-- Subgroup-function form of `TauCeti.exists_norm_fwdDiffList_comp_shiftedCasimir_le`. -/
theorem exists_norm_fwdDiffList_subtype_comp_shiftedCasimir_le {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Λ : AddSubgroup V) (ρ : V) (τ : List Λ) {g : ℝ → F} (μ : ℝ) (C : ℕ → ℝ)
    (hg : ContDiff ℝ τ.length g) (hbound : ∀ j ≤ τ.length, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv j g t‖ ≤ C j * (1 + |t|) ^ (μ - (j : ℝ))) :
    ∃ C' > 0, ∀ ξ : Λ,
      ‖fwdDiffList τ (fun η : Λ ↦ g (shiftedCasimir ρ (η : V))) ξ‖ ≤
        C' * (1 + ‖(ξ : V)‖) ^ (2 * μ - (τ.length : ℝ)) := by
  obtain ⟨C', hC', hbd⟩ := exists_norm_fwdDiffList_comp_shiftedCasimir_le Λ ρ τ μ C hg hbound
  refine ⟨C', hC', fun ξ ↦ ?_⟩
  have heq : (fun η : Λ ↦ g (shiftedCasimir ρ (η : V))) =
      (g ∘ shiftedCasimir ρ) ∘ Subtype.val := rfl
  rw [heq, congr_fun (fwdDiffList_comp_subtype Λ τ (g ∘ shiftedCasimir ρ)) ξ]
  exact hbd ξ

end ShiftedCasimir

end TauCeti
