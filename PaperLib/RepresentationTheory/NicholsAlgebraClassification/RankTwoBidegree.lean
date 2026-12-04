module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AdjointReflection
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankOne
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Rank-Two Nichols Algebra Bidegree Grading, Swap Equivariance, and Bidegree `(2, 2)` Dimension

This module equips `FreeAlgebra R (Fin 2)` and `NicholsAlgebra q` with the natural
$\mathbb{N} \times \mathbb{N}$-bidegree decomposition, proves bidegree-homogeneity of
`nicholsRadical q`, establishes generator-swap equivariance `0 ↔ 1`, deduces finiteness of the
bidegree support, truncation order, and admissibility under `Module.Finite K (NicholsAlgebra q)`,
and computes `Module.finrank K (nicholsBidegSubmodule q (2, 2)) = 6` whenever the six nonvanishing
scalar factors are nonzero.

## Main declarations

- `NicholsAlgebra.wordBideg`, `NicholsAlgebra.freeBidegSubmodule`, `NicholsAlgebra.freeBidegProj`,
  `NicholsAlgebra.freeBidegProj_mem_nicholsRadical`.
- `NicholsAlgebra.nicholsBidegSubmodule`, `NicholsAlgebra.nicholsBidegProj`,
  `NicholsAlgebra.iSupIndep_nicholsBidegSubmodule`, `NicholsAlgebra.finite_bidegSupport_of_finite`,
  `NicholsAlgebra.quantumTruncOrder_zero_lt_top_of_finite`,
  `NicholsAlgebra.isAdmissibleAt_zero_one_of_finite`.
- `NicholsAlgebra.swapBraiding`, `NicholsAlgebra.nicholsSwapAlgEquiv`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_swapBraiding`,
  `NicholsAlgebra.finite_nicholsAlgebra_swapBraiding`.
- `NicholsAlgebra.finrank_nicholsBidegSubmodule_two_two`.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

/-! ### 1. Bidegree decomposition on `FreeAlgebra R (Fin 2)` -/

section BidegreeFreeAlgebra

/-- The $\mathbb{N} \times \mathbb{N}$-bidegree `(count 0, count 1)` of a word in
`FreeMonoid (Fin 2)`. -/
def wordBideg (w : FreeMonoid (Fin 2)) : ℕ × ℕ :=
  (w.toList.count 0, w.toList.count 1)

theorem wordBideg_def (w : FreeMonoid (Fin 2)) :
    wordBideg w = (w.toList.count 0, w.toList.count 1) := rfl

@[simp] theorem wordBideg_one : wordBideg (1 : FreeMonoid (Fin 2)) = (0, 0) := rfl

@[simp] theorem wordBideg_of_zero : wordBideg (FreeMonoid.of (0 : Fin 2)) = (1, 0) := rfl

@[simp] theorem wordBideg_of_one : wordBideg (FreeMonoid.of (1 : Fin 2)) = (0, 1) := rfl

@[simp] theorem wordBideg_mul (u v : FreeMonoid (Fin 2)) :
    wordBideg (u * v) = wordBideg u + wordBideg v := by
  simp [wordBideg, List.count_append, Prod.mk_add_mk]

/-- Every element of `Fin 2` is `0` or `1`. -/
theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem wordBideg_sum_eq_length (w : FreeMonoid (Fin 2)) :
    (wordBideg w).1 + (wordBideg w).2 = w.toList.length := by
  have h : ∀ l : List (Fin 2), l.count 0 + l.count 1 = l.length := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true, List.length_cons]
        omega
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, List.length_cons]
        omega
  exact h w.toList

/-- The bidegree-`d` homogeneous submodule of `FreeAlgebra R (Fin 2)`. -/
def freeBidegSubmodule (R : Type*) [CommSemiring R] (d : ℕ × ℕ) :
    Submodule R (FreeAlgebra R (Fin 2)) where
  carrier := {u | ∀ w : FreeMonoid (Fin 2), wordBideg w ≠ d → FreeAlgebra.coeff R w u = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hu hv w hw := by rw [map_add, hu w hw, hv w hw, add_zero]
  smul_mem' _ _ hu w hw := by rw [map_smul, hu w hw, smul_zero]

/-- The `R`-linear projection onto bidegree `d` on `FreeAlgebra R (Fin 2)`. -/
noncomputable def freeBidegProj (R : Type*) [CommSemiring R] (d : ℕ × ℕ) :
    FreeAlgebra R (Fin 2) →ₗ[R] FreeAlgebra R (Fin 2) :=
  (FreeAlgebra.basisFreeMonoid R (Fin 2)).constr R fun w ↦
    if wordBideg w = d then FreeAlgebra.basisFreeMonoid R (Fin 2) w else 0

variable {R : Type*} [CommSemiring R]

@[simp] theorem mem_freeBidegSubmodule_iff {d : ℕ × ℕ} {u : FreeAlgebra R (Fin 2)} :
    u ∈ freeBidegSubmodule R d ↔
      ∀ w : FreeMonoid (Fin 2), wordBideg w ≠ d → FreeAlgebra.coeff R w u = 0 := Iff.rfl

theorem basisFreeMonoid_mem_freeBidegSubmodule {w : FreeMonoid (Fin 2)} {d : ℕ × ℕ}
    (hw : wordBideg w = d) :
    FreeAlgebra.basisFreeMonoid R (Fin 2) w ∈ freeBidegSubmodule R d := fun _ hv ↦
  FreeAlgebra.coeff_basisFreeMonoid_of_ne (fun h ↦ hv (h ▸ hw))

theorem one_mem_freeBidegSubmodule : (1 : FreeAlgebra R (Fin 2)) ∈ freeBidegSubmodule R (0, 0) := by
  intro w hw
  rw [FreeAlgebra.coeff_one]
  split_ifs with h
  · exact absurd (by rw [wordBideg_def, h]; rfl) hw
  · rfl

theorem algebraMap_mem_freeBidegSubmodule (r : R) :
    algebraMap R (FreeAlgebra R (Fin 2)) r ∈ freeBidegSubmodule R (0, 0) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r one_mem_freeBidegSubmodule

theorem ι_zero_mem_freeBidegSubmodule :
    FreeAlgebra.ι R (0 : Fin 2) ∈ freeBidegSubmodule R (1, 0) := by
  simpa using basisFreeMonoid_mem_freeBidegSubmodule (R := R) wordBideg_of_zero

theorem ι_one_mem_freeBidegSubmodule :
    FreeAlgebra.ι R (1 : Fin 2) ∈ freeBidegSubmodule R (0, 1) := by
  simpa using basisFreeMonoid_mem_freeBidegSubmodule (R := R) wordBideg_of_one

theorem mul_mem_freeBidegSubmodule {d₁ d₂ : ℕ × ℕ} {u v : FreeAlgebra R (Fin 2)}
    (hu : u ∈ freeBidegSubmodule R d₁) (hv : v ∈ freeBidegSubmodule R d₂) :
    u * v ∈ freeBidegSubmodule R (d₁ + d₂) := by
  intro w hw
  rw [FreeAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : wordBideg (FreeMonoid.ofList (w.toList.take k)) = d₁
  · have h2 : wordBideg (FreeMonoid.ofList (w.toList.drop k)) ≠ d₂ := fun h2 ↦ by
      apply hw
      have hw_split :
          FreeMonoid.ofList (w.toList.take k) * FreeMonoid.ofList (w.toList.drop k) = w := by
        apply FreeMonoid.ext; simp [List.take_append_drop]
      rw [← hw_split, wordBideg_mul, h1, h2]
    rw [hv _ h2, mul_zero]
  · rw [hu _ h1, zero_mul]

theorem freeBidegSubmodule_le_homogeneousSubmodule (d : ℕ × ℕ) :
    freeBidegSubmodule R d ≤ FreeAlgebra.homogeneousSubmodule R (Fin 2) (d.1 + d.2) := by
  intro u hu
  rw [FreeAlgebra.mem_homogeneousSubmodule_iff_coeff]
  intro w hw
  exact hu w fun h ↦ hw (by rw [← wordBideg_sum_eq_length, h])

theorem freeBidegProj_basisFreeMonoid (d : ℕ × ℕ) (w : FreeMonoid (Fin 2)) :
    freeBidegProj R d (FreeAlgebra.basisFreeMonoid R (Fin 2) w) =
      if wordBideg w = d then FreeAlgebra.basisFreeMonoid R (Fin 2) w else 0 := by
  rw [freeBidegProj, Module.Basis.constr_basis]

@[simp] theorem coeff_freeBidegProj (d : ℕ × ℕ) (w : FreeMonoid (Fin 2))
    (u : FreeAlgebra R (Fin 2)) :
    FreeAlgebra.coeff R w (freeBidegProj R d u) =
      if wordBideg w = d then FreeAlgebra.coeff R w u else 0 := by
  by_cases hw : wordBideg w = d
  · simp only [hw, ↓reduceIte]
    refine LinearMap.congr_fun
      (f := (FreeAlgebra.coeff R w).comp (freeBidegProj R d))
      (g := FreeAlgebra.coeff R w)
      ((FreeAlgebra.basisFreeMonoid R (Fin 2)).ext fun v ↦ ?_) u
    simp only [LinearMap.comp_apply, freeBidegProj_basisFreeMonoid]
    by_cases hv : wordBideg v = d
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte, map_zero]
      have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
      exact (FreeAlgebra.coeff_basisFreeMonoid_of_ne hvw).symm
  · simp only [hw, ↓reduceIte]
    refine LinearMap.congr_fun
      (f := (FreeAlgebra.coeff R w).comp (freeBidegProj R d)) (g := 0)
      ((FreeAlgebra.basisFreeMonoid R (Fin 2)).ext fun v ↦ ?_) u
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, freeBidegProj_basisFreeMonoid]
    by_cases hv : wordBideg v = d
    · simp only [hv, ↓reduceIte]
      have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
      exact FreeAlgebra.coeff_basisFreeMonoid_of_ne hvw
    · simp only [hv, ↓reduceIte, map_zero]

theorem freeBidegProj_mem (d : ℕ × ℕ) (u : FreeAlgebra R (Fin 2)) :
    freeBidegProj R d u ∈ freeBidegSubmodule R d := fun w hw ↦ by
  simp only [coeff_freeBidegProj, hw, ↓reduceIte]

theorem freeBidegProj_eq_self_of_mem {d : ℕ × ℕ} {u : FreeAlgebra R (Fin 2)}
    (hu : u ∈ freeBidegSubmodule R d) : freeBidegProj R d u = u := by
  apply FreeAlgebra.ext_coeff; intro w
  rw [coeff_freeBidegProj]
  split_ifs with h
  · rfl
  · exact (hu w h).symm

theorem freeBidegProj_eq_zero_of_mem_ne {d₁ d₂ : ℕ × ℕ} (hne : d₁ ≠ d₂)
    {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R d₂) :
    freeBidegProj R d₁ u = 0 := by
  apply FreeAlgebra.ext_coeff; intro w
  rw [coeff_freeBidegProj, map_zero]
  split_ifs with h
  · exact hu w (by rw [h]; exact hne)
  · rfl

theorem sum_freeBidegProj_eq_self (u : FreeAlgebra R (Fin 2)) :
    ∃ s : Finset (ℕ × ℕ), ∑ d ∈ s, freeBidegProj R d u = u := by
  let supp := ((FreeAlgebra.basisFreeMonoid R (Fin 2)).repr u).support
  refine ⟨supp.image wordBideg, FreeAlgebra.ext_coeff fun w ↦ ?_⟩
  rw [map_sum]
  simp only [coeff_freeBidegProj]
  by_cases hw : w ∈ supp
  · rw [Finset.sum_eq_single (wordBideg w)]
    · simp only [↓reduceIte]
    · intro d _ hd; simp only [hd.symm, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_image_of_mem wordBideg hw) hnot
  · have hzero : FreeAlgebra.coeff R w u = 0 := by
      rw [← FreeAlgebra.repr_basisFreeMonoid_apply]
      exact Finsupp.notMem_support_iff.mp hw
    rw [hzero]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs <;> rfl

theorem rowTwist_mem_freeBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (i : Fin 2)
    {d : ℕ × ℕ} {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R d) :
    rowTwist q i u ∈ freeBidegSubmodule R d := fun w hw ↦ by
  rw [coeff_rowTwist, hu w hw, mul_zero]

theorem colTwist_mem_freeBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (k : Fin 2)
    {d : ℕ × ℕ} {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R d) :
    colTwist q k u ∈ freeBidegSubmodule R d := fun w hw ↦ by
  rw [coeff_colTwist, hu w hw, mul_zero]

theorem freeBideg_repr_sum (u : FreeAlgebra R (Fin 2)) :
    u = ∑ w ∈ ((FreeAlgebra.basisFreeMonoid R (Fin 2)).repr u).support,
      FreeAlgebra.coeff R w u • FreeAlgebra.basisFreeMonoid R (Fin 2) w := by
  have h := (FreeAlgebra.basisFreeMonoid R (Fin 2)).linearCombination_repr u
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  exact h.symm

theorem wordBideg_delete_pos (w : FreeMonoid (Fin 2)) (r : Fin w.toList.length)
    (k : Fin 2) (hr : w.toList[r] = k) :
    (wordBideg (FreeMonoid.ofList (w.toList.take r ++ w.toList.drop (r + 1)))).1 +
      (if k = 0 then 1 else 0) = (wordBideg w).1 ∧
    (wordBideg (FreeMonoid.ofList (w.toList.take r ++ w.toList.drop (r + 1)))).2 +
      (if k = 1 then 1 else 0) = (wordBideg w).2 := by
  have hsplit : w.toList = w.toList.take r ++ k :: w.toList.drop (r + 1) := by
    have h1 := List.take_append_drop r w.toList
    have h2 : w.toList.drop r = w.toList[r] :: w.toList.drop (r + 1) :=
      List.drop_eq_getElem_cons r.isLt
    rw [h2, hr] at h1
    exact h1.symm
  have h0 := congrArg (List.count (0 : Fin 2)) hsplit
  have h1 := congrArg (List.count (1 : Fin 2)) hsplit
  rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
      show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true] at h0 h1
    simp only [wordBideg_def, List.count_append, ↓reduceIte, Fin.zero_ne_one]
    exact ⟨by omega, by omega⟩
  · simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
      show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true] at h0 h1
    simp only [wordBideg_def, List.count_append, ↓reduceIte, Fin.zero_ne_one.symm]
    exact ⟨by omega, by omega⟩

private lemma wordBideg_eq_of_mem_support {d : ℕ × ℕ} {u : FreeAlgebra R (Fin 2)}
    (hu : u ∈ freeBidegSubmodule R d) {w : FreeMonoid (Fin 2)}
    (hw : w ∈ ((FreeAlgebra.basisFreeMonoid R (Fin 2)).repr u).support) :
    wordBideg w = d := by
  by_contra hne
  have hz := hu w hne
  rw [← FreeAlgebra.repr_basisFreeMonoid_apply] at hz
  exact Finsupp.mem_support_iff.mp hw hz

theorem skewDeriv_zero_mem_freeBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {a b : ℕ}
    {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R (a + 1, b)) :
    skewDeriv q 0 u ∈ freeBidegSubmodule R (a, b) := by
  rw [freeBideg_repr_sum u, map_sum]
  refine sum_mem fun w hw ↦ ?_
  have hwd : wordBideg w = (a + 1, b) := wordBideg_eq_of_mem_support hu hw
  rw [map_smul, skewDeriv_basisFreeMonoid]
  refine Submodule.smul_mem _ _ (sum_mem fun r _ ↦ ?_)
  split_ifs with hr
  · refine Submodule.smul_mem _ _ (basisFreeMonoid_mem_freeBidegSubmodule ?_)
    have hdel := wordBideg_delete_pos w r 0 hr
    rw [hwd] at hdel
    simp only [↓reduceIte, Fin.zero_ne_one] at hdel
    exact Prod.ext (by omega) (by omega)
  · exact zero_mem _

theorem skewDeriv_zero_eq_zero_of_mem_freeBidegSubmodule_zero (q : Matrix (Fin 2) (Fin 2) R)
    {b : ℕ} {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R (0, b)) :
    skewDeriv q 0 u = 0 := by
  rw [freeBideg_repr_sum u, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hwd : wordBideg w = (0, b) := wordBideg_eq_of_mem_support hu hw
  rw [map_smul, skewDeriv_basisFreeMonoid]
  have hzero : ∀ r : Fin w.toList.length, w.toList[r] ≠ (0 : Fin 2) := fun r hr ↦ by
    have hpos : 0 < w.toList.count 0 := List.count_pos_iff.mpr (hr ▸ List.getElem_mem r.isLt)
    have h0 : w.toList.count 0 = 0 := congrArg Prod.fst hwd
    omega
  simp only [hzero, ↓reduceIte, Finset.sum_const_zero, smul_zero]

theorem skewDeriv_one_mem_freeBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {a b : ℕ}
    {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R (a, b + 1)) :
    skewDeriv q 1 u ∈ freeBidegSubmodule R (a, b) := by
  rw [freeBideg_repr_sum u, map_sum]
  refine sum_mem fun w hw ↦ ?_
  have hwd : wordBideg w = (a, b + 1) := wordBideg_eq_of_mem_support hu hw
  rw [map_smul, skewDeriv_basisFreeMonoid]
  refine Submodule.smul_mem _ _ (sum_mem fun r _ ↦ ?_)
  split_ifs with hr
  · refine Submodule.smul_mem _ _ (basisFreeMonoid_mem_freeBidegSubmodule ?_)
    have hdel := wordBideg_delete_pos w r 1 hr
    rw [hwd] at hdel
    simp only [↓reduceIte, Fin.zero_ne_one.symm] at hdel
    exact Prod.ext (by omega) (by omega)
  · exact zero_mem _

theorem skewDeriv_one_eq_zero_of_mem_freeBidegSubmodule_zero (q : Matrix (Fin 2) (Fin 2) R)
    {a : ℕ} {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R (a, 0)) :
    skewDeriv q 1 u = 0 := by
  rw [freeBideg_repr_sum u, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hwd : wordBideg w = (a, 0) := wordBideg_eq_of_mem_support hu hw
  rw [map_smul, skewDeriv_basisFreeMonoid]
  have hzero : ∀ r : Fin w.toList.length, w.toList[r] ≠ (1 : Fin 2) := fun r hr ↦ by
    have hpos : 0 < w.toList.count 1 := List.count_pos_iff.mpr (hr ▸ List.getElem_mem r.isLt)
    have h1 : w.toList.count 1 = 0 := congrArg Prod.snd hwd
    omega
  simp only [hzero, ↓reduceIte, Finset.sum_const_zero, smul_zero]

theorem algebraMapInv_iteratedSkewDeriv_eq_zero_of_bideg_ne (q : Matrix (Fin 2) (Fin 2) R)
    (w : List (Fin 2)) {d : ℕ × ℕ} {u : FreeAlgebra R (Fin 2)}
    (hu : u ∈ freeBidegSubmodule R d) (hne : (w.count 0, w.count 1) ≠ d) :
    FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u) = 0 := by
  have hstep : ∀ (w : List (Fin 2)) (d : ℕ × ℕ) (u : FreeAlgebra R (Fin 2)),
      u ∈ freeBidegSubmodule R d →
      (w.count 0 ≤ d.1 ∧ w.count 1 ≤ d.2 ∧
        iteratedSkewDeriv q w u ∈ freeBidegSubmodule R (d.1 - w.count 0, d.2 - w.count 1)) ∨
      iteratedSkewDeriv q w u = 0 := by
    intro w
    induction w with
    | nil => intro d u hu; exact Or.inl ⟨Nat.zero_le _, Nat.zero_le _, by simpa using hu⟩
    | cons k rest ih =>
      intro d u hu
      rcases ih d u hu with ⟨h0, h1, hmem⟩ | hz
      · rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
            show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true, Nat.add_zero]
          by_cases hlt : rest.count 0 < d.1
          · refine Or.inl ⟨by omega, h1, ?_⟩
            have hmem' : iteratedSkewDeriv q rest u ∈
                freeBidegSubmodule R ((d.1 - (rest.count 0 + 1)) + 1, d.2 - rest.count 1) := by
              rwa [show d.1 - (rest.count 0 + 1) + 1 = d.1 - rest.count 0 by omega]
            exact skewDeriv_zero_mem_freeBidegSubmodule q hmem'
          · refine Or.inr ?_
            have heq : d.1 - rest.count 0 = 0 := by omega
            rw [heq] at hmem
            exact skewDeriv_zero_eq_zero_of_mem_freeBidegSubmodule_zero q hmem
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
            show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, Nat.add_zero]
          by_cases hlt : rest.count 1 < d.2
          · refine Or.inl ⟨h0, by omega, ?_⟩
            have hmem' : iteratedSkewDeriv q rest u ∈
                freeBidegSubmodule R (d.1 - rest.count 0, (d.2 - (rest.count 1 + 1)) + 1) := by
              rwa [show d.2 - (rest.count 1 + 1) + 1 = d.2 - rest.count 1 by omega]
            exact skewDeriv_one_mem_freeBidegSubmodule q hmem'
          · refine Or.inr ?_
            have heq : d.2 - rest.count 1 = 0 := by omega
            rw [heq] at hmem
            exact skewDeriv_one_eq_zero_of_mem_freeBidegSubmodule_zero q hmem
      · exact Or.inr (by simp [hz])
  rcases hstep w d u hu with ⟨h0, h1, hmem⟩ | hz
  · have hpos : (d.1 - w.count 0, d.2 - w.count 1) ≠ (0, 0) := by
      intro h00
      have ha := congrArg Prod.fst h00
      have hb := congrArg Prod.snd h00
      exact hne (Prod.ext (by omega) (by omega))
    rw [FreeAlgebra.algebraMapInv_eq_coeff_one]
    exact hmem 1 (by simpa [wordBideg_one] using hpos.symm)
  · rw [hz, map_zero]

end BidegreeFreeAlgebra

/-! ### 2. Bidegree decomposition on `NicholsAlgebra q` -/

section BidegreeNichols

variable {R : Type*} [CommRing R]

/-- `nicholsRadical q` is bidegree-homogeneous: projecting onto any bidegree `d` preserves
membership in `nicholsRadical q`. -/
theorem freeBidegProj_mem_nicholsRadical
    {q : Matrix (Fin 2) (Fin 2) R} (d : ℕ × ℕ) {u : FreeAlgebra R (Fin 2)}
    (hu : u ∈ nicholsRadical q) : freeBidegProj R d u ∈ nicholsRadical q := by
  intro w
  by_cases hwd : (w.count 0, w.count 1) = d
  · obtain ⟨s, hs⟩ := sum_freeBidegProj_eq_self u
    have htot : FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w (∑ d' ∈ s, freeBidegProj R d' u)) =
        0 := by rw [hs]; exact hu w
    rw [map_sum, map_sum] at htot
    by_cases hds : d ∈ s
    · rw [Finset.sum_eq_single d] at htot
      · exact htot
      · intro d' _ hne
        exact algebraMapInv_iteratedSkewDeriv_eq_zero_of_bideg_ne q w (freeBidegProj_mem d' u)
          (hwd.symm ▸ hne.symm)
      · intro hnot; exact absurd hds hnot
    · have hzero : freeBidegProj R d u = 0 := by
        have hproj := congrArg (freeBidegProj R d) hs.symm
        rw [map_sum] at hproj
        rw [hproj]
        refine Finset.sum_eq_zero fun d' hd' ↦
          freeBidegProj_eq_zero_of_mem_ne (fun h : d = d' ↦ hds (h ▸ hd')) (freeBidegProj_mem d' u)
      rw [hzero, map_zero, map_zero]
  · exact algebraMapInv_iteratedSkewDeriv_eq_zero_of_bideg_ne q w (freeBidegProj_mem d u) hwd

/-- The bidegree-`d` homogeneous component of a rank-`2` Nichols algebra `NicholsAlgebra q`. -/
noncomputable def nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (d : ℕ × ℕ) :
    Submodule R (NicholsAlgebra q) :=
  (freeBidegSubmodule R d).map (mk q).toLinearMap

@[simp] theorem mem_nicholsBidegSubmodule_iff {q : Matrix (Fin 2) (Fin 2) R} {d : ℕ × ℕ}
    {x : NicholsAlgebra q} :
    x ∈ nicholsBidegSubmodule q d ↔ ∃ u ∈ freeBidegSubmodule R d, mk q u = x :=
  Submodule.mem_map

theorem mk_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {d : ℕ × ℕ}
    {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R d) :
    mk q u ∈ nicholsBidegSubmodule q d :=
  mem_nicholsBidegSubmodule_iff.mpr ⟨u, hu, rfl⟩

theorem one_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) :
    (1 : NicholsAlgebra q) ∈ nicholsBidegSubmodule q (0, 0) :=
  mem_nicholsBidegSubmodule_iff.mpr ⟨1, one_mem_freeBidegSubmodule, map_one _⟩

theorem algebraMap_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (r : R) :
    algebraMap R (NicholsAlgebra q) r ∈ nicholsBidegSubmodule q (0, 0) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_nicholsBidegSubmodule q)

theorem ι_zero_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) :
    ι q 0 ∈ nicholsBidegSubmodule q (1, 0) :=
  mem_nicholsBidegSubmodule_iff.mpr ⟨FreeAlgebra.ι R 0, ι_zero_mem_freeBidegSubmodule, rfl⟩

theorem ι_one_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) :
    ι q 1 ∈ nicholsBidegSubmodule q (0, 1) :=
  mem_nicholsBidegSubmodule_iff.mpr ⟨FreeAlgebra.ι R 1, ι_one_mem_freeBidegSubmodule, rfl⟩

theorem mul_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {d₁ d₂ : ℕ × ℕ}
    {x y : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q d₁)
    (hy : y ∈ nicholsBidegSubmodule q d₂) :
    x * y ∈ nicholsBidegSubmodule q (d₁ + d₂) := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hy
  exact mem_nicholsBidegSubmodule_iff.mpr ⟨u * v, mul_mem_freeBidegSubmodule hu hv, map_mul _ u v⟩

theorem ι_zero_pow_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ι q 0 ^ n ∈ nicholsBidegSubmodule q (n, 0) := by
  induction n with
  | zero => simpa using one_mem_nicholsBidegSubmodule q
  | succ n ih =>
    rw [pow_succ]
    simpa [Prod.mk_add_mk] using
      mul_mem_nicholsBidegSubmodule q ih (ι_zero_mem_nicholsBidegSubmodule q)

theorem ι_one_pow_mem_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ι q 1 ^ n ∈ nicholsBidegSubmodule q (0, n) := by
  induction n with
  | zero => simpa using one_mem_nicholsBidegSubmodule q
  | succ n ih =>
    rw [pow_succ]
    simpa [Prod.mk_add_mk] using
      mul_mem_nicholsBidegSubmodule q ih (ι_one_mem_nicholsBidegSubmodule q)

theorem nicholsRowTwist_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (i : Fin 2)
    {d : ℕ × ℕ} {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q d) :
    nicholsRowTwist q i x ∈ nicholsBidegSubmodule q d := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  exact mk_mem_nicholsBidegSubmodule q (rowTwist_mem_freeBidegSubmodule q i hu)

theorem nicholsColTwist_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (k : Fin 2)
    {d : ℕ × ℕ} {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q d) :
    nicholsColTwist q k x ∈ nicholsBidegSubmodule q d := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  exact mk_mem_nicholsBidegSubmodule q (colTwist_mem_freeBidegSubmodule q k hu)

theorem nicholsSkewDeriv_zero_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {a b : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (a + 1, b)) :
    nicholsSkewDeriv q 0 x ∈ nicholsBidegSubmodule q (a, b) := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  exact mk_mem_nicholsBidegSubmodule q (skewDeriv_zero_mem_freeBidegSubmodule q hu)

theorem nicholsSkewDeriv_zero_eq_zero_of_mem_bideg_zero (q : Matrix (Fin 2) (Fin 2) R) {b : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (0, b)) :
    nicholsSkewDeriv q 0 x = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  rw [nicholsSkewDeriv_mk, skewDeriv_zero_eq_zero_of_mem_freeBidegSubmodule_zero q hu, map_zero]

theorem nicholsSkewDeriv_one_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {a b : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (a, b + 1)) :
    nicholsSkewDeriv q 1 x ∈ nicholsBidegSubmodule q (a, b) := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  exact mk_mem_nicholsBidegSubmodule q (skewDeriv_one_mem_freeBidegSubmodule q hu)

theorem nicholsSkewDeriv_one_eq_zero_of_mem_bideg_zero (q : Matrix (Fin 2) (Fin 2) R) {a : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (a, 0)) :
    nicholsSkewDeriv q 1 x = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  rw [nicholsSkewDeriv_mk, skewDeriv_one_eq_zero_of_mem_freeBidegSubmodule_zero q hu, map_zero]

theorem nicholsRootVector_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    nicholsRootVector q 0 1 m ∈ nicholsBidegSubmodule q (m, 1) := by
  induction m with
  | zero => exact ι_one_mem_nicholsBidegSubmodule q
  | succ m ih =>
    rw [nicholsRootVector_succ, nicholsBraidedAdjoint_apply]
    refine Submodule.sub_mem _ ?_ ?_
    · have h := mul_mem_nicholsBidegSubmodule q (ι_zero_mem_nicholsBidegSubmodule q) ih
      rwa [show (1, 0) + (m, 1) = (m + 1, 1) from Prod.ext (by dsimp; omega) (by dsimp)] at h
    · have h := mul_mem_nicholsBidegSubmodule q (nicholsRowTwist_mem_bidegSubmodule q 0 ih)
        (ι_zero_mem_nicholsBidegSubmodule q)
      rwa [show (m, 1) + (1, 0) = (m + 1, 1) from Prod.ext (by dsimp) (by dsimp)] at h

/-- Descended `R`-linear projection onto bidegree `d` on `NicholsAlgebra q`. -/
noncomputable def nicholsBidegProj (q : Matrix (Fin 2) (Fin 2) R) (d : ℕ × ℕ) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q where
  toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup
    ((mk q).toLinearMap.comp (freeBidegProj R d)).toAddMonoidHom fun _ hu ↦
      mk_eq_zero_iff.mpr (freeBidegProj_mem_nicholsRadical d hu)
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := mk_surjective q x
    change mk q (freeBidegProj R d (r • u)) = r • mk q (freeBidegProj R d u)
    rw [map_smul, map_smul]

@[simp] theorem nicholsBidegProj_mk (q : Matrix (Fin 2) (Fin 2) R) (d : ℕ × ℕ)
    (u : FreeAlgebra R (Fin 2)) :
    nicholsBidegProj q d (mk q u) = mk q (freeBidegProj R d u) := rfl

theorem nicholsBidegProj_mem (q : Matrix (Fin 2) (Fin 2) R) (d : ℕ × ℕ) (x : NicholsAlgebra q) :
    nicholsBidegProj q d x ∈ nicholsBidegSubmodule q d := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  exact mk_mem_nicholsBidegSubmodule q (freeBidegProj_mem d u)

theorem nicholsBidegProj_eq_self_of_mem (q : Matrix (Fin 2) (Fin 2) R) {d : ℕ × ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q d) :
    nicholsBidegProj q d x = x := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  rw [nicholsBidegProj_mk, freeBidegProj_eq_self_of_mem hu]

theorem nicholsBidegProj_eq_zero_of_mem_ne (q : Matrix (Fin 2) (Fin 2) R) {d₁ d₂ : ℕ × ℕ}
    (hne : d₁ ≠ d₂) {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q d₂) :
    nicholsBidegProj q d₁ x = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  rw [nicholsBidegProj_mk, freeBidegProj_eq_zero_of_mem_ne hne hu, map_zero]

theorem sum_nicholsBidegProj_eq_self (q : Matrix (Fin 2) (Fin 2) R) (x : NicholsAlgebra q) :
    ∃ s : Finset (ℕ × ℕ), ∑ d ∈ s, nicholsBidegProj q d x = x := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  obtain ⟨s, hs⟩ := sum_freeBidegProj_eq_self u
  exact ⟨s, by simp only [nicholsBidegProj_mk, ← map_sum, hs]⟩

theorem iSupIndep_nicholsBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) :
    iSupIndep (nicholsBidegSubmodule q) := by
  rw [iSupIndep_def]
  intro d
  rw [Submodule.disjoint_def]
  intro x hxd hxne
  have hle : (⨆ (d' : ℕ × ℕ) (_ : d' ≠ d), nicholsBidegSubmodule q d') ≤
      LinearMap.ker (nicholsBidegProj q d) :=
    iSup₂_le fun d' hne _ hy ↦ nicholsBidegProj_eq_zero_of_mem_ne q hne.symm hy
  have hzero : nicholsBidegProj q d x = 0 := hle hxne
  rwa [nicholsBidegProj_eq_self_of_mem q hxd] at hzero

theorem nicholsBidegSubmodule_zero_zero_eq_range (q : Matrix (Fin 2) (Fin 2) R) :
    nicholsBidegSubmodule q (0, 0) = nicholsHomogeneousSubmodule q 0 := by
  ext x
  rw [mem_nicholsBidegSubmodule_iff, mem_nicholsHomogeneousSubmodule_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, freeBidegSubmodule_le_homogeneousSubmodule (0, 0) hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rw [FreeAlgebra.homogeneousSubmodule_zero, Submodule.mem_one] at hu
    obtain ⟨r, rfl⟩ := hu
    exact ⟨algebraMap R _ r, algebraMap_mem_freeBidegSubmodule r, rfl⟩

/-- Over a field `K`, the bidegree support of a finite-dimensional rank-`2` Nichols algebra is
finite. -/
theorem finite_bidegSupport_of_finite {K : Type*} [Field K] (q : Matrix (Fin 2) (Fin 2) K)
    [Module.Finite K (NicholsAlgebra q)] :
    {d : ℕ × ℕ | nicholsBidegSubmodule q d ≠ ⊥}.Finite := by
  classical
  by_contra hinf
  have hinf' : Set.Infinite {d : ℕ × ℕ | nicholsBidegSubmodule q d ≠ ⊥} := hinf
  obtain ⟨t, ht_sub, ht_card⟩ :=
    hinf'.exists_subset_card_eq (Module.finrank K (NicholsAlgebra q) + 1)
  have hex : ∀ d : t, ∃ x : NicholsAlgebra q, x ∈ nicholsBidegSubmodule q d.1 ∧ x ≠ 0 := fun d ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (ht_sub d.2)
  choose v hv_mem hv_ne using hex
  have hli : LinearIndependent K v := by
    intro l₁ l₂ hsum
    have hsub : Finsupp.linearCombination K v (l₁ - l₂) = 0 := by
      rw [map_sub, hsum, sub_self]
    have hzero : l₁ - l₂ = 0 := by
      ext d
      have hproj := congrArg (nicholsBidegProj q d.1) hsub
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at hproj
      by_cases hd : d ∈ (l₁ - l₂).support
      · rw [Finset.sum_eq_single d] at hproj
        · rw [map_smul, nicholsBidegProj_eq_self_of_mem q (hv_mem d)] at hproj
          exact (smul_eq_zero.mp hproj).resolve_right (hv_ne d)
        · intro d' _ hne
          have hne' : d.1 ≠ d'.1 := fun h ↦ hne (Subtype.ext h.symm)
          rw [map_smul, nicholsBidegProj_eq_zero_of_mem_ne q hne' (hv_mem d'), smul_zero]
        · intro hnot; exact absurd hd hnot
      · exact Finsupp.notMem_support_iff.mp hd
    exact sub_eq_zero.mp hzero
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, ht_card] at hle
  omega

/-- Over a field `K`, finite-dimensionality of `NicholsAlgebra q` forces
`quantumTruncOrder (q 0 0) < ⊤`. -/
theorem quantumTruncOrder_zero_lt_top_of_finite {K : Type*} [Field K]
    (q : Matrix (Fin 2) (Fin 2) K) [Module.Finite K (NicholsAlgebra q)] :
    quantumTruncOrder (q 0 0) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hfin := finite_bidegSupport_of_finite q
  have hsub : Set.range (fun n : ℕ ↦ (n, 0)) ⊆ {d : ℕ × ℕ | nicholsBidegSubmodule q d ≠ ⊥} := by
    rintro _ ⟨n, rfl⟩
    intro hbot
    have hmem : ι q 0 ^ n ∈ nicholsBidegSubmodule q (n, 0) :=
      ι_zero_pow_mem_nicholsBidegSubmodule q n
    rw [hbot, Submodule.mem_bot] at hmem
    exact qFactorial_ne_zero_of_quantumTruncOrder_eq_top htop n
      ((ι_pow_eq_zero_iff q 0 n).mp hmem)
  have hinf : (Set.range (fun n : ℕ ↦ (n, 0))).Infinite :=
    Set.infinite_range_of_injective fun _ _ h ↦ congrArg Prod.fst h
  exact hinf (hfin.subset hsub)

/-- Over a field `K`, finite-dimensionality of `NicholsAlgebra q` forces `IsAdmissibleAt q 0 1`. -/
theorem isAdmissibleAt_zero_one_of_finite {K : Type*} [Field K]
    (q : Matrix (Fin 2) (Fin 2) K) [Module.Finite K (NicholsAlgebra q)] :
    IsAdmissibleAt q 0 1 := by
  by_contra hnot
  have hfin := finite_bidegSupport_of_finite q
  have hsub : Set.range (fun m : ℕ ↦ (m + 1, 1)) ⊆
      {d : ℕ × ℕ | nicholsBidegSubmodule q d ≠ ⊥} := by
    rintro _ ⟨m, rfl⟩
    intro hbot
    have hmem : nicholsRootVector q 0 1 (m + 1) ∈ nicholsBidegSubmodule q (m + 1, 1) :=
      nicholsRootVector_mem_bidegSubmodule q (m + 1)
    rw [hbot, Submodule.mem_bot, nicholsRootVector_succ_eq_zero_iff q Fin.zero_ne_one m,
      serreProd_def, Finset.prod_eq_zero_iff] at hmem
    obtain ⟨s, _, hs⟩ := hmem
    exact hnot (Or.inr ⟨s, hs⟩)
  have hinf : (Set.range (fun m : ℕ ↦ (m + 1, 1))).Infinite :=
    Set.infinite_range_of_injective fun _ _ h ↦ Nat.succ.inj (congrArg Prod.fst h)
  exact hinf (hfin.subset hsub)

end BidegreeNichols

/-! ### 3. Generator-swap isomorphism `0 ↔ 1` -/

section SwapEquiv

/-- Swapping vertices `0` and `1` of a `2 × 2` braiding matrix. -/
def swapBraiding {M : Type*} (q : Matrix (Fin 2) (Fin 2) M) : Matrix (Fin 2) (Fin 2) M :=
  Matrix.of fun i j ↦ q (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)

@[simp] theorem swapBraiding_apply {M : Type*} (q : Matrix (Fin 2) (Fin 2) M) (i j : Fin 2) :
    swapBraiding q i j = q (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := rfl

@[simp] theorem swapBraiding_swapBraiding {M : Type*} (q : Matrix (Fin 2) (Fin 2) M) :
    swapBraiding (swapBraiding q) = q := by
  ext i j; simp

theorem valMatrix_swapBraiding {M : Type*} [CommSemiring M] (q : Matrix (Fin 2) (Fin 2) Mˣ) :
    valMatrix (swapBraiding q) = swapBraiding (valMatrix q) := by
  ext i j; rfl

/-- The `R`-algebra involution of `FreeAlgebra R (Fin 2)` swapping `ι 0 ↔ ι 1`. -/
noncomputable def freeSwapAlgEquiv (R : Type*) [CommRing R] :
    FreeAlgebra R (Fin 2) ≃ₐ[R] FreeAlgebra R (Fin 2) :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift R fun a : Fin 2 ↦ FreeAlgebra.ι R (Equiv.swap 0 1 a))
    (FreeAlgebra.lift R fun a : Fin 2 ↦ FreeAlgebra.ι R (Equiv.swap 0 1 a))
    (by ext a; simp) (by ext a; simp)

variable {R : Type*} [CommRing R]

@[simp] theorem freeSwapAlgEquiv_ι (a : Fin 2) :
    freeSwapAlgEquiv R (FreeAlgebra.ι R a) = FreeAlgebra.ι R (Equiv.swap 0 1 a) := by
  simp [freeSwapAlgEquiv]

@[simp] theorem freeSwapAlgEquiv_symm : (freeSwapAlgEquiv R).symm = freeSwapAlgEquiv R := rfl

theorem freeSwapAlgEquiv_colTwist (q : Matrix (Fin 2) (Fin 2) R) (k : Fin 2)
    (u : FreeAlgebra R (Fin 2)) :
    freeSwapAlgEquiv R (colTwist q k u) =
      colTwist (swapBraiding q) (Equiv.swap 0 1 k) (freeSwapAlgEquiv R u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => simp [colTwist_ι]
  | mul u v ihu ihv => simp [map_mul, ihu, ihv]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

theorem freeSwapAlgEquiv_skewDeriv (q : Matrix (Fin 2) (Fin 2) R) (k : Fin 2)
    (u : FreeAlgebra R (Fin 2)) :
    freeSwapAlgEquiv R (skewDeriv q k u) =
      skewDeriv (swapBraiding q) (Equiv.swap 0 1 k) (freeSwapAlgEquiv R u) := by
  let D : FreeAlgebra R (Fin 2) →ₗ[R] FreeAlgebra R (Fin 2) :=
    (freeSwapAlgEquiv R).toLinearMap ∘ₗ skewDeriv q k ∘ₗ (freeSwapAlgEquiv R).toLinearMap
  have hD : D = skewDeriv (swapBraiding q) (Equiv.swap 0 1 k) := by
    refine skewDeriv_unique (swapBraiding q) (Equiv.swap 0 1 k) D ?_ ?_ ?_ ?_
    · simp [D]
    · simp [D]
    · intro a ha
      have hne : Equiv.swap 0 1 a ≠ k := fun h ↦ ha (by rw [← h]; simp)
      simp [D, skewDeriv_ι_of_ne q hne]
    · intro x y
      simp only [D, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, skewDeriv_mul,
        map_add, freeSwapAlgEquiv_colTwist]
      have hinv : ∀ z : FreeAlgebra R (Fin 2), freeSwapAlgEquiv R (freeSwapAlgEquiv R z) = z :=
        fun z ↦ by simpa using (freeSwapAlgEquiv R).apply_symm_apply z
      rw [hinv x, hinv y]
  have heq := LinearMap.congr_fun hD (freeSwapAlgEquiv R u)
  have hinv : freeSwapAlgEquiv R (freeSwapAlgEquiv R u) = u := by
    simpa using (freeSwapAlgEquiv R).apply_symm_apply u
  simpa [D, hinv] using heq

theorem freeSwapAlgEquiv_mem_nicholsRadical_iff (q : Matrix (Fin 2) (Fin 2) R)
    (u : FreeAlgebra R (Fin 2)) :
    freeSwapAlgEquiv R u ∈ nicholsRadical (swapBraiding q) ↔ u ∈ nicholsRadical q := by
  have hiter : ∀ (w : List (Fin 2)) (v : FreeAlgebra R (Fin 2)),
      iteratedSkewDeriv (swapBraiding q) (w.map (Equiv.swap 0 1)) (freeSwapAlgEquiv R v) =
        freeSwapAlgEquiv R (iteratedSkewDeriv q w v) := fun w ↦ by
    induction w with
    | nil => intro v; rfl
    | cons k rest ih =>
      intro v
      simp only [List.map_cons, iteratedSkewDeriv_cons_apply, ih, freeSwapAlgEquiv_skewDeriv]
  have hinv_eps : ∀ v : FreeAlgebra R (Fin 2),
      FreeAlgebra.algebraMapInv (freeSwapAlgEquiv R v) = FreeAlgebra.algebraMapInv v := fun v ↦
    AlgHom.congr_fun
      (φ₁ := FreeAlgebra.algebraMapInv.comp (freeSwapAlgEquiv R).toAlgHom)
      (φ₂ := FreeAlgebra.algebraMapInv)
      (FreeAlgebra.hom_ext <| funext fun a ↦ by simp [FreeAlgebra.algebraMapInv]) v
  constructor
  · intro hu w
    have hw := hu (w.map (Equiv.swap 0 1))
    rwa [hiter w u, hinv_eps] at hw
  · intro hu w
    have hw_eq : w = (w.map (Equiv.swap 0 1)).map (Equiv.swap 0 1) := by
      simp [List.map_map, Function.comp_def]
    rw [hw_eq, hiter (w.map (Equiv.swap 0 1)) u, hinv_eps]
    exact hu (w.map (Equiv.swap 0 1))

theorem freeSwapAlgEquiv_mem_freeBidegSubmodule {a b : ℕ} {u : FreeAlgebra R (Fin 2)}
    (hu : u ∈ freeBidegSubmodule R (a, b)) :
    freeSwapAlgEquiv R u ∈ freeBidegSubmodule R (b, a) := by
  rw [freeBideg_repr_sum u, map_sum]
  refine sum_mem fun w hw ↦ ?_
  have hwd : wordBideg w = (a, b) := by
    by_contra hne
    have hz := hu w hne
    rw [← FreeAlgebra.repr_basisFreeMonoid_apply] at hz
    exact Finsupp.mem_support_iff.mp hw hz
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hbw : freeSwapAlgEquiv R (FreeAlgebra.basisFreeMonoid R (Fin 2) w) =
      FreeAlgebra.basisFreeMonoid R (Fin 2)
        (FreeMonoid.ofList (w.toList.map (Equiv.swap 0 1))) := by
    simp only [TauCeti.basisFreeMonoid_apply, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun a _ ↦ freeSwapAlgEquiv_ι a
  rw [hbw]
  refine basisFreeMonoid_mem_freeBidegSubmodule ?_
  have hcnt : ∀ l : List (Fin 2),
      (l.map (Equiv.swap 0 1)).count 0 = l.count 1 ∧
      (l.map (Equiv.swap 0 1)).count 1 = l.count 0 := fun l ↦ by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons c l ih =>
      rcases fin2_eq_zero_or_one c with rfl | rfl
      · simp [ih]
      · simp [ih]
  have hc := hcnt w.toList
  rw [wordBideg_def] at hwd ⊢
  exact Prod.ext (hc.1.trans (congrArg Prod.snd hwd)) (hc.2.trans (congrArg Prod.fst hwd))

/-- Generator-swap `R`-algebra equivalence
`NicholsAlgebra q ≃ₐ[R] NicholsAlgebra (swapBraiding q)`. -/
noncomputable def nicholsSwapAlgEquiv (q : Matrix (Fin 2) (Fin 2) R) :
    NicholsAlgebra q ≃ₐ[R] NicholsAlgebra (swapBraiding q) :=
  AlgEquiv.ofAlgHom
    (lift q ((mk (swapBraiding q)).comp (freeSwapAlgEquiv R).toAlgHom) fun _ hu ↦
      mk_eq_zero_iff.mpr ((freeSwapAlgEquiv_mem_nicholsRadical_iff q _).mpr hu))
    (lift (swapBraiding q) ((mk q).comp (freeSwapAlgEquiv R).toAlgHom) fun _ hu ↦
      mk_eq_zero_iff.mpr (by
        have h := (freeSwapAlgEquiv_mem_nicholsRadical_iff (swapBraiding q) _).mpr hu
        rwa [swapBraiding_swapBraiding] at h))
    (by
      apply algHom_ext; ext a
      change mk (swapBraiding q)
        (freeSwapAlgEquiv R (freeSwapAlgEquiv R (FreeAlgebra.ι R a))) =
        mk (swapBraiding q) (FreeAlgebra.ι R a)
      simp only [freeSwapAlgEquiv_ι, Equiv.swap_apply_self])
    (by
      apply algHom_ext; ext a
      change mk q (freeSwapAlgEquiv R (freeSwapAlgEquiv R (FreeAlgebra.ι R a))) =
        mk q (FreeAlgebra.ι R a)
      simp only [freeSwapAlgEquiv_ι, Equiv.swap_apply_self])

@[simp] theorem nicholsSwapAlgEquiv_mk (q : Matrix (Fin 2) (Fin 2) R) (u : FreeAlgebra R (Fin 2)) :
    nicholsSwapAlgEquiv q (mk q u) = mk (swapBraiding q) (freeSwapAlgEquiv R u) := rfl

@[simp] theorem nicholsSwapAlgEquiv_symm_mk (q : Matrix (Fin 2) (Fin 2) R)
    (u : FreeAlgebra R (Fin 2)) :
    (nicholsSwapAlgEquiv q).symm (mk (swapBraiding q) u) = mk q (freeSwapAlgEquiv R u) := rfl

theorem finrank_nicholsBidegSubmodule_swapBraiding {K : Type*} [Field K]
    (q : Matrix (Fin 2) (Fin 2) K) (a b : ℕ) :
    Module.finrank K (nicholsBidegSubmodule (swapBraiding q) (a, b)) =
      Module.finrank K (nicholsBidegSubmodule q (b, a)) := by
  let e : nicholsBidegSubmodule q (b, a) ≃ₗ[K] nicholsBidegSubmodule (swapBraiding q) (a, b) :=
    LinearEquiv.ofLinearMap
      (((nicholsSwapAlgEquiv q).toLinearMap.domRestrict
        (nicholsBidegSubmodule q (b, a))).codRestrict
        (nicholsBidegSubmodule (swapBraiding q) (a, b)) fun ⟨x, hx⟩ ↦ by
          obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
          exact mk_mem_nicholsBidegSubmodule _ (freeSwapAlgEquiv_mem_freeBidegSubmodule hu))
      ((((nicholsSwapAlgEquiv q).symm.toLinearMap).domRestrict
        (nicholsBidegSubmodule (swapBraiding q) (a, b))).codRestrict
        (nicholsBidegSubmodule q (b, a)) fun ⟨x, hx⟩ ↦ by
          obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
          exact mk_mem_nicholsBidegSubmodule _ (freeSwapAlgEquiv_mem_freeBidegSubmodule hu))
      (by ext ⟨x, hx⟩; exact (nicholsSwapAlgEquiv q).apply_symm_apply x)
      (by ext ⟨x, hx⟩; exact (nicholsSwapAlgEquiv q).symm_apply_apply x)
  exact e.finrank_eq.symm

theorem finite_nicholsAlgebra_swapBraiding {K : Type*} [Field K]
    (q : Matrix (Fin 2) (Fin 2) K) [Module.Finite K (NicholsAlgebra q)] :
    Module.Finite K (NicholsAlgebra (swapBraiding q)) :=
  Module.Finite.equiv (nicholsSwapAlgEquiv q).toLinearEquiv

end SwapEquiv

/-! ### 4. Exact bidegree-`(2, 2)` dimension under the six nonvanishing conditions -/

section BidegreeTwoTwo

private def wordsTwoTwo : Fin 6 → FreeMonoid (Fin 2)
  | 0 => FreeMonoid.ofList [0, 0, 1, 1]
  | 1 => FreeMonoid.ofList [0, 1, 0, 1]
  | 2 => FreeMonoid.ofList [0, 1, 1, 0]
  | 3 => FreeMonoid.ofList [1, 0, 0, 1]
  | 4 => FreeMonoid.ofList [1, 0, 1, 0]
  | 5 => FreeMonoid.ofList [1, 1, 0, 0]

private theorem wordBideg_wordsTwoTwo (i : Fin 6) : wordBideg (wordsTwoTwo i) = (2, 2) := by
  fin_cases i <;> decide

private theorem wordsTwoTwo_injective : Function.Injective wordsTwoTwo := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; exact absurd (congrArg FreeMonoid.toList hij) (by decide))

private theorem exists_wordsTwoTwo_of_wordBideg_eq {w : FreeMonoid (Fin 2)}
    (hw : wordBideg w = (2, 2)) : ∃ i : Fin 6, wordsTwoTwo i = w := by
  have hlen : w.toList.length = 4 := by
    have := wordBideg_sum_eq_length w
    rw [hw] at this
    omega
  rcases hlist : w.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    simp only [hlist, List.length_nil, List.length_cons] at hlen <;> try omega
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [wordBideg_def, hlist, List.count_cons, List.count_nil] at hw
  · exfalso; exact absurd hw (by decide)
  · exfalso; exact absurd hw (by decide)
  · exfalso; exact absurd hw (by decide)
  · exact ⟨0, FreeMonoid.ext (by simpa [wordsTwoTwo] using hlist.symm)⟩
  · exfalso; exact absurd hw (by decide)
  · exact ⟨1, FreeMonoid.ext (by simpa [wordsTwoTwo] using hlist.symm)⟩
  · exact ⟨2, FreeMonoid.ext (by simpa [wordsTwoTwo] using hlist.symm)⟩
  · exfalso; exact absurd hw (by decide)
  · exfalso; exact absurd hw (by decide)
  · exact ⟨3, FreeMonoid.ext (by simpa [wordsTwoTwo] using hlist.symm)⟩
  · exact ⟨4, FreeMonoid.ext (by simpa [wordsTwoTwo] using hlist.symm)⟩
  · exfalso; exact absurd hw (by decide)
  · exact ⟨5, FreeMonoid.ext (by simpa [wordsTwoTwo] using hlist.symm)⟩
  · exfalso; exact absurd hw (by decide)
  · exfalso; exact absurd hw (by decide)
  · exfalso; exact absurd hw (by decide)

theorem finrank_freeBidegSubmodule_two_two (K : Type*) [Field K] :
    Module.finrank K (freeBidegSubmodule K (2, 2)) = 6 := by
  let b : Module.Basis (Fin 6) K (freeBidegSubmodule K (2, 2)) :=
    Module.Basis.mk (v := fun i ↦
      ⟨FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo i),
        basisFreeMonoid_mem_freeBidegSubmodule (wordBideg_wordsTwoTwo i)⟩)
      (by
        refine Fintype.linearIndependent_iff.mpr fun g hsum i ↦ ?_
        have hc := congrArg (FreeAlgebra.coeff K (wordsTwoTwo i) ∘ Subtype.val) hsum
        simp only [Function.comp_apply, Submodule.coe_sum, SetLike.val_smul,
          map_sum, map_smul, ZeroMemClass.coe_zero, map_zero, smul_eq_mul] at hc
        rw [Finset.sum_eq_single i] at hc
        · rw [FreeAlgebra.coeff_basisFreeMonoid_self, mul_one] at hc; exact hc
        · intro j _ hji
          rw [FreeAlgebra.coeff_basisFreeMonoid_of_ne (wordsTwoTwo_injective.ne hji), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot)
      (by
        rintro ⟨u, hu⟩ _
        have hrepr : u = ∑ i : Fin 6, FreeAlgebra.coeff K (wordsTwoTwo i) u •
            FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo i) := by
          apply FreeAlgebra.ext_coeff; intro w
          rw [map_sum]
          by_cases hw : wordBideg w = (2, 2)
          · obtain ⟨i, rfl⟩ := exists_wordsTwoTwo_of_wordBideg_eq hw
            rw [Finset.sum_eq_single i]
            · rw [map_smul, smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_self, mul_one]
            · intro j _ hji
              rw [map_smul, smul_eq_mul,
                FreeAlgebra.coeff_basisFreeMonoid_of_ne (wordsTwoTwo_injective.ne hji), mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          · rw [hu w hw]
            symm
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : wordsTwoTwo i ≠ w := fun h ↦ hw (h ▸ wordBideg_wordsTwoTwo i)
            rw [map_smul, smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne, mul_zero]
        have hsub : (⟨u, hu⟩ : freeBidegSubmodule K (2, 2)) =
            ∑ i : Fin 6, FreeAlgebra.coeff K (wordsTwoTwo i) u •
              ⟨FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo i),
                basisFreeMonoid_mem_freeBidegSubmodule (wordBideg_wordsTwoTwo i)⟩ := by
          ext; simpa using hrepr
        rw [hsub]
        exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  simpa using Module.finrank_eq_card_basis b

variable {K : Type*} [Field K]

private def coeffSkewDerivList (q : Matrix (Fin 2) (Fin 2) K) (k : Fin 2) :
    List (Fin 2) → List (Fin 2) → K
  | [], _ => 0
  | a :: l, v =>
      (if a = k ∧ l = v then 1 else 0) +
        q a k * (match v with
          | [] => 0
          | b :: v' => if a = b then coeffSkewDerivList q k l v' else 0)

private theorem coeff_ι_mul (a : Fin 2) (v : List (Fin 2)) (u : FreeAlgebra K (Fin 2)) :
    FreeAlgebra.coeff K (FreeMonoid.ofList v) (FreeAlgebra.ι K a * u) =
      match v with
      | [] => 0
      | b :: v' => if a = b then FreeAlgebra.coeff K (FreeMonoid.ofList v') u else 0 := by
  rw [freeBideg_repr_sum u, Finset.mul_sum, map_sum]
  cases v with
  | nil =>
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
    have hmul : FreeAlgebra.ι K a * FreeAlgebra.basisFreeMonoid K (Fin 2) w =
        FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList (a :: w.toList)) := by
      simp [TauCeti.basisFreeMonoid_apply]
    have hne : FreeMonoid.ofList (a :: w.toList) ≠ FreeMonoid.ofList [] := fun h ↦
      List.cons_ne_nil a w.toList (congrArg FreeMonoid.toList h)
    rw [hmul, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne, mul_zero]
  | cons b v' =>
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Algebra.mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hmul : FreeAlgebra.ι K a * FreeAlgebra.basisFreeMonoid K (Fin 2) w =
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList (a :: w.toList)) := by
        simp [TauCeti.basisFreeMonoid_apply]
      rw [hmul]
      by_cases hw : w.toList = v'
      · have hw1 : FreeMonoid.ofList (a :: w.toList) = FreeMonoid.ofList (a :: v') := by rw [hw]
        have hw2 : w = FreeMonoid.ofList v' := FreeMonoid.ext hw
        rw [hw1, hw2, FreeAlgebra.coeff_basisFreeMonoid_self,
          FreeAlgebra.coeff_basisFreeMonoid_self]
      · have hne1 : FreeMonoid.ofList (a :: w.toList) ≠ FreeMonoid.ofList (a :: v') := fun h ↦
          hw (List.cons.inj (congrArg FreeMonoid.toList h)).2
        have hne2 : w ≠ FreeMonoid.ofList v' := fun h ↦ hw (congrArg FreeMonoid.toList h)
        rw [FreeAlgebra.coeff_basisFreeMonoid_of_ne hne1,
          FreeAlgebra.coeff_basisFreeMonoid_of_ne hne2]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      have hmul : FreeAlgebra.ι K a * FreeAlgebra.basisFreeMonoid K (Fin 2) w =
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList (a :: w.toList)) := by
        simp [TauCeti.basisFreeMonoid_apply]
      have hne : FreeMonoid.ofList (a :: w.toList) ≠ FreeMonoid.ofList (b :: v') := fun h ↦
        hab (List.cons.inj (congrArg FreeMonoid.toList h)).1
      rw [hmul, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne, mul_zero]

private theorem coeff_skewDeriv_basisFreeMonoid {q : Matrix (Fin 2) (Fin 2) K}
    (k : Fin 2) (w v : List (Fin 2)) :
    FreeAlgebra.coeff K (FreeMonoid.ofList v)
        (skewDeriv q k (FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList w))) =
      coeffSkewDerivList q k w v := by
  induction w generalizing v with
  | nil =>
    have h1 : FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList []) = 1 := by
      simp [TauCeti.basisFreeMonoid_apply]
    rw [h1, skewDeriv_one, map_zero]
    rfl
  | cons a l ih =>
    have hmul : FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList (a :: l)) =
        FreeAlgebra.ι K a * FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList l) := by
      simp [TauCeti.basisFreeMonoid_apply]
    rw [hmul, skewDeriv_mul, colTwist_ι, Algebra.smul_mul_assoc, map_add, map_smul, smul_eq_mul,
      coeff_ι_mul]
    simp only [coeffSkewDerivList]
    congr 1
    · by_cases hak : a = k
      · subst hak
        rw [skewDeriv_ι_self, one_mul]
        by_cases hlv : l = v
        · subst hlv
          simp only [and_self, ↓reduceIte, FreeAlgebra.coeff_basisFreeMonoid_self]
        · have hne : FreeMonoid.ofList l ≠ FreeMonoid.ofList v := fun h ↦
            hlv (congrArg FreeMonoid.toList h)
          simp only [hlv, and_false, ↓reduceIte, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne]
      · rw [skewDeriv_ι_of_ne q hak, zero_mul, map_zero]
        simp only [hak, false_and, ↓reduceIte]
    · congr 1
      cases v with
      | nil => rfl
      | cons b v' =>
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte, ih]
        · simp only [hab, ↓reduceIte]

private theorem freeBideg_one_one_eq_sum {u : FreeAlgebra K (Fin 2)}
    (hu : u ∈ freeBidegSubmodule K (1, 1)) :
    u = FreeAlgebra.coeff K (FreeMonoid.ofList [0, 1]) u •
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0, 1]) +
        FreeAlgebra.coeff K (FreeMonoid.ofList [1, 0]) u •
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [1, 0]) := by
  apply FreeAlgebra.ext_coeff; intro w
  have hne01 : FreeMonoid.ofList ([0, 1] : List (Fin 2)) ≠ FreeMonoid.ofList [1, 0] := fun h ↦
    absurd (congrArg FreeMonoid.toList h) (by decide)
  by_cases hw : wordBideg w = (1, 1)
  · have hlen : w.toList.length = 2 := by
      have := wordBideg_sum_eq_length w; rw [hw] at this; omega
    rcases hlist : w.toList with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      simp only [hlist, List.length_nil, List.length_cons] at hlen <;> try omega
    rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      simp only [wordBideg_def, hlist, List.count_cons, List.count_nil] at hw
    · exfalso; exact absurd hw (by decide)
    · have hw_eq : w = FreeMonoid.ofList [0, 1] := FreeMonoid.ext hlist
      rw [hw_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        FreeAlgebra.coeff_basisFreeMonoid_self, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne01.symm,
        mul_one, mul_zero, add_zero]
    · have hw_eq : w = FreeMonoid.ofList [1, 0] := FreeMonoid.ext hlist
      rw [hw_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        FreeAlgebra.coeff_basisFreeMonoid_self, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne01,
        mul_one, mul_zero, zero_add]
    · exfalso; exact absurd hw (by decide)
  · have h1 : FreeMonoid.ofList ([0, 1] : List (Fin 2)) ≠ w :=
      fun h ↦ hw (h ▸ (by decide : wordBideg (FreeMonoid.ofList [0, 1]) = (1, 1)))
    have h2 : FreeMonoid.ofList ([1, 0] : List (Fin 2)) ≠ w :=
      fun h ↦ hw (h ▸ (by decide : wordBideg (FreeMonoid.ofList [1, 0]) = (1, 1)))
    rw [hu w hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      FreeAlgebra.coeff_basisFreeMonoid_of_ne h1, FreeAlgebra.coeff_basisFreeMonoid_of_ne h2,
      mul_zero, mul_zero, add_zero]

private theorem freeBideg_two_one_eq_sum {u : FreeAlgebra K (Fin 2)}
    (hu : u ∈ freeBidegSubmodule K (2, 1)) :
    u = FreeAlgebra.coeff K (FreeMonoid.ofList [0, 0, 1]) u •
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0, 0, 1]) +
        FreeAlgebra.coeff K (FreeMonoid.ofList [0, 1, 0]) u •
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0, 1, 0]) +
        FreeAlgebra.coeff K (FreeMonoid.ofList [1, 0, 0]) u •
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [1, 0, 0]) := by
  apply FreeAlgebra.ext_coeff; intro w
  have h12 : FreeMonoid.ofList ([0, 0, 1] : List (Fin 2)) ≠ FreeMonoid.ofList [0, 1, 0] := fun h ↦
    absurd (congrArg FreeMonoid.toList h) (by decide)
  have h13 : FreeMonoid.ofList ([0, 0, 1] : List (Fin 2)) ≠ FreeMonoid.ofList [1, 0, 0] := fun h ↦
    absurd (congrArg FreeMonoid.toList h) (by decide)
  have h23 : FreeMonoid.ofList ([0, 1, 0] : List (Fin 2)) ≠ FreeMonoid.ofList [1, 0, 0] := fun h ↦
    absurd (congrArg FreeMonoid.toList h) (by decide)
  by_cases hw : wordBideg w = (2, 1)
  · have hlen : w.toList.length = 3 := by
      have := wordBideg_sum_eq_length w; rw [hw] at this; omega
    rcases hlist : w.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
      simp only [hlist, List.length_nil, List.length_cons] at hlen <;> try omega
    rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      rcases fin2_eq_zero_or_one c with rfl | rfl <;>
      simp only [wordBideg_def, hlist, List.count_cons, List.count_nil] at hw
    · exfalso; exact absurd hw (by decide)
    · have hw_eq : w = FreeMonoid.ofList [0, 0, 1] := FreeMonoid.ext hlist
      rw [hw_eq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_self,
        FreeAlgebra.coeff_basisFreeMonoid_of_ne h12.symm,
        FreeAlgebra.coeff_basisFreeMonoid_of_ne h13.symm, mul_one, mul_zero, mul_zero, add_zero,
        add_zero]
    · have hw_eq : w = FreeMonoid.ofList [0, 1, 0] := FreeMonoid.ext hlist
      rw [hw_eq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_self,
        FreeAlgebra.coeff_basisFreeMonoid_of_ne h12,
        FreeAlgebra.coeff_basisFreeMonoid_of_ne h23.symm, mul_one, mul_zero, mul_zero, zero_add,
        add_zero]
    · exfalso; exact absurd hw (by decide)
    · have hw_eq : w = FreeMonoid.ofList [1, 0, 0] := FreeMonoid.ext hlist
      rw [hw_eq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_self,
        FreeAlgebra.coeff_basisFreeMonoid_of_ne h13,
        FreeAlgebra.coeff_basisFreeMonoid_of_ne h23, mul_one, mul_zero, mul_zero, add_zero,
        zero_add]
    · exfalso; exact absurd hw (by decide)
    · exfalso; exact absurd hw (by decide)
    · exfalso; exact absurd hw (by decide)
  · have h1 : FreeMonoid.ofList ([0, 0, 1] : List (Fin 2)) ≠ w :=
      fun h ↦ hw (h ▸ (by decide : wordBideg (FreeMonoid.ofList [0, 0, 1]) = (2, 1)))
    have h2 : FreeMonoid.ofList ([0, 1, 0] : List (Fin 2)) ≠ w :=
      fun h ↦ hw (h ▸ (by decide : wordBideg (FreeMonoid.ofList [0, 1, 0]) = (2, 1)))
    have h3 : FreeMonoid.ofList ([1, 0, 0] : List (Fin 2)) ≠ w :=
      fun h ↦ hw (h ▸ (by decide : wordBideg (FreeMonoid.ofList [1, 0, 0]) = (2, 1)))
    rw [hu w hw, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_of_ne h1,
      FreeAlgebra.coeff_basisFreeMonoid_of_ne h2, FreeAlgebra.coeff_basisFreeMonoid_of_ne h3,
      mul_zero, mul_zero, mul_zero, add_zero, add_zero]

private theorem nicholsRadical_inter_freeBideg_one_one {q : Matrix (Fin 2) (Fin 2) K}
    (hr : 1 - q 0 1 * q 1 0 ≠ 0) {u : FreeAlgebra K (Fin 2)}
    (hu_rad : u ∈ nicholsRadical q) (hu_deg : u ∈ freeBidegSubmodule K (1, 1)) : u = 0 := by
  have hd0 : skewDeriv q 0 u = 0 := by
    have h1 : skewDeriv q 0 u ∈ FreeAlgebra.homogeneousSubmodule K (Fin 2) 1 ⊓ nicholsRadical q :=
      ⟨freeBidegSubmodule_le_homogeneousSubmodule (0, 1)
        (skewDeriv_zero_mem_freeBidegSubmodule q hu_deg),
        skewDeriv_mem_nicholsRadical 0 hu_rad⟩
    rwa [homogeneousSubmodule_one_inf_nicholsRadical, Submodule.mem_bot] at h1
  have hd1 : skewDeriv q 1 u = 0 := by
    have h1 : skewDeriv q 1 u ∈ FreeAlgebra.homogeneousSubmodule K (Fin 2) 1 ⊓ nicholsRadical q :=
      ⟨freeBidegSubmodule_le_homogeneousSubmodule (1, 0)
        (skewDeriv_one_mem_freeBidegSubmodule q hu_deg),
        skewDeriv_mem_nicholsRadical 1 hu_rad⟩
    rwa [homogeneousSubmodule_one_inf_nicholsRadical, Submodule.mem_bot] at h1
  let a := FreeAlgebra.coeff K (FreeMonoid.ofList [0, 1]) u
  let b := FreeAlgebra.coeff K (FreeMonoid.ofList [1, 0]) u
  have hu_eq : u = a • FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0, 1]) +
      b • FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [1, 0]) :=
    freeBideg_one_one_eq_sum hu_deg
  have eq0 : a + q 1 0 * b = 0 := by
    have h := congrArg (FreeAlgebra.coeff K (FreeMonoid.ofList [1])) hd0
    rw [hu_eq] at h
    simp only [map_add, map_smul, map_zero, smul_eq_mul, coeff_skewDeriv_basisFreeMonoid,
      coeffSkewDerivList] at h
    norm_num at h
    linear_combination h
  have eq1 : q 0 1 * a + b = 0 := by
    have h := congrArg (FreeAlgebra.coeff K (FreeMonoid.ofList [0])) hd1
    rw [hu_eq] at h
    simp only [map_add, map_smul, map_zero, smul_eq_mul, coeff_skewDeriv_basisFreeMonoid,
      coeffSkewDerivList] at h
    norm_num at h
    linear_combination h
  have hb0 : b = 0 := (mul_eq_zero.mp (show (1 - q 0 1 * q 1 0) * b = 0 by
    linear_combination eq1 - q 0 1 * eq0)).resolve_left hr
  have ha0 : a = 0 := by linear_combination eq0 - q 1 0 * hb0
  rw [hu_eq, ha0, hb0, zero_smul, zero_smul, add_zero]

private theorem nicholsRadical_inter_freeBideg_two_zero {q : Matrix (Fin 2) (Fin 2) K}
    (h1q0 : 1 + q 0 0 ≠ 0) {u : FreeAlgebra K (Fin 2)}
    (hu_rad : u ∈ nicholsRadical q) (hu_deg : u ∈ freeBidegSubmodule K (2, 0)) : u = 0 := by
  have hu_eq : u = FreeAlgebra.coeff K (FreeMonoid.ofList [0, 0]) u • (FreeAlgebra.ι K 0 ^ 2) := by
    apply FreeAlgebra.ext_coeff; intro w
    have hpow : (FreeAlgebra.ι K (0 : Fin 2) ^ 2 : FreeAlgebra K (Fin 2)) =
        FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0, 0]) := by
      simp [TauCeti.basisFreeMonoid_apply, sq]
    rw [hpow, map_smul, smul_eq_mul]
    by_cases hw : wordBideg w = (2, 0)
    · have hlen : w.toList.length = 2 := by
        have := wordBideg_sum_eq_length w; rw [hw] at this; omega
      rcases hlist : w.toList with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        simp only [hlist, List.length_nil, List.length_cons] at hlen <;> try omega
      rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        rcases fin2_eq_zero_or_one b with rfl | rfl <;>
        simp only [wordBideg_def, hlist, List.count_cons, List.count_nil] at hw
      · have hw_eq : w = FreeMonoid.ofList [0, 0] := FreeMonoid.ext hlist
        rw [hw_eq, FreeAlgebra.coeff_basisFreeMonoid_self, mul_one]
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide)
    · have hne : FreeMonoid.ofList ([0, 0] : List (Fin 2)) ≠ w :=
        fun h ↦ hw (h ▸ (by decide : wordBideg (FreeMonoid.ofList [0, 0]) = (2, 0)))
      rw [hu_deg w hw, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne, mul_zero]
  have hmem : FreeAlgebra.coeff K (FreeMonoid.ofList [0, 0]) u • (FreeAlgebra.ι K 0 ^ 2) ∈
      nicholsRadical q := hu_eq ▸ hu_rad
  have hval := hmem [0, 0]
  rw [map_smul, map_smul, show ([0, 0] : List (Fin 2)) = List.replicate 2 0 from rfl,
    algebraMapInv_iteratedSkewDeriv_replicate_ι_pow, smul_eq_mul, QAnalogue.qFactorial_succ,
    QAnalogue.qFactorial_one_right, one_mul, QAnalogue.qInt_succ, QAnalogue.qInt_one_right,
    pow_one] at hval
  have hc0 : FreeAlgebra.coeff K (FreeMonoid.ofList [0, 0]) u = 0 :=
    (mul_eq_zero.mp hval).resolve_right h1q0
  rw [hu_eq, hc0, zero_smul]

private theorem nicholsRadical_inter_freeBideg_two_one {q : Matrix (Fin 2) (Fin 2) K}
    (hr : 1 - q 0 1 * q 1 0 ≠ 0) (h1q0 : 1 + q 0 0 ≠ 0)
    (h1q0r : 1 - q 0 0 * (q 0 1 * q 1 0) ≠ 0) {u : FreeAlgebra K (Fin 2)}
    (hu_rad : u ∈ nicholsRadical q) (hu_deg : u ∈ freeBidegSubmodule K (2, 1)) : u = 0 := by
  have hd0 : skewDeriv q 0 u = 0 :=
    nicholsRadical_inter_freeBideg_one_one hr (skewDeriv_mem_nicholsRadical 0 hu_rad)
      (skewDeriv_zero_mem_freeBidegSubmodule q hu_deg)
  have hd1 : skewDeriv q 1 u = 0 :=
    nicholsRadical_inter_freeBideg_two_zero h1q0 (skewDeriv_mem_nicholsRadical 1 hu_rad)
      (skewDeriv_one_mem_freeBidegSubmodule q hu_deg)
  let a := FreeAlgebra.coeff K (FreeMonoid.ofList [0, 0, 1]) u
  let b := FreeAlgebra.coeff K (FreeMonoid.ofList [0, 1, 0]) u
  let c := FreeAlgebra.coeff K (FreeMonoid.ofList [1, 0, 0]) u
  have hu_eq : u = a • FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0, 0, 1]) +
      b • FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0, 1, 0]) +
      c • FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [1, 0, 0]) :=
    freeBideg_two_one_eq_sum hu_deg
  have eq1 : (1 + q 0 0) * a + q 0 0 * q 1 0 * b = 0 := by
    have h := congrArg (FreeAlgebra.coeff K (FreeMonoid.ofList [0, 1])) hd0
    rw [hu_eq] at h
    simp only [map_add, map_smul, map_zero, smul_eq_mul, coeff_skewDeriv_basisFreeMonoid,
      coeffSkewDerivList] at h
    norm_num at h
    linear_combination h
  have eq2 : b + q 1 0 * (1 + q 0 0) * c = 0 := by
    have h := congrArg (FreeAlgebra.coeff K (FreeMonoid.ofList [1, 0])) hd0
    rw [hu_eq] at h
    simp only [map_add, map_smul, map_zero, smul_eq_mul, coeff_skewDeriv_basisFreeMonoid,
      coeffSkewDerivList] at h
    norm_num at h
    linear_combination h
  have eq3 : q 0 1 ^ 2 * a + q 0 1 * b + c = 0 := by
    have h := congrArg (FreeAlgebra.coeff K (FreeMonoid.ofList [0, 0])) hd1
    rw [hu_eq] at h
    simp only [map_add, map_smul, map_zero, smul_eq_mul, coeff_skewDeriv_basisFreeMonoid,
      coeffSkewDerivList] at h
    norm_num at h
    linear_combination h
  have ha_rel : (1 + q 0 0) * (a - q 0 0 * q 1 0 ^ 2 * c) = 0 := by
    linear_combination eq1 - q 0 0 * q 1 0 * eq2
  have ha_eq : a = q 0 0 * q 1 0 ^ 2 * c :=
    sub_eq_zero.mp ((mul_eq_zero.mp ha_rel).resolve_left h1q0)
  have hc_rel : (1 - q 0 1 * q 1 0) * (1 - q 0 0 * (q 0 1 * q 1 0)) * c = 0 := by
    linear_combination eq3 - q 0 1 * eq2 - q 0 1 ^ 2 * ha_eq
  have hc0 : c = 0 := (mul_eq_zero.mp hc_rel).resolve_left (mul_ne_zero hr h1q0r)
  have hb0 : b = 0 := by linear_combination eq2 - q 1 0 * (1 + q 0 0) * hc0
  have ha0 : a = 0 := by rw [ha_eq, hc0, mul_zero]
  rw [hu_eq, ha0, hb0, hc0, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

private theorem nicholsRadical_inter_freeBideg_one_two {q : Matrix (Fin 2) (Fin 2) K}
    (hr : 1 - q 0 1 * q 1 0 ≠ 0) (h1q1 : 1 + q 1 1 ≠ 0)
    (h1q1r : 1 - q 1 1 * (q 0 1 * q 1 0) ≠ 0) {u : FreeAlgebra K (Fin 2)}
    (hu_rad : u ∈ nicholsRadical q) (hu_deg : u ∈ freeBidegSubmodule K (1, 2)) : u = 0 := by
  have hswap_rad : freeSwapAlgEquiv K u ∈ nicholsRadical (swapBraiding q) :=
    (freeSwapAlgEquiv_mem_nicholsRadical_iff q u).mpr hu_rad
  have hswap_deg : freeSwapAlgEquiv K u ∈ freeBidegSubmodule K (2, 1) :=
    freeSwapAlgEquiv_mem_freeBidegSubmodule hu_deg
  have hzero : freeSwapAlgEquiv K u = 0 :=
    nicholsRadical_inter_freeBideg_two_one
      (by simpa [swapBraiding, mul_comm] using hr)
      (by simpa [swapBraiding] using h1q1)
      (by simpa [swapBraiding, mul_comm] using h1q1r)
      hswap_rad hswap_deg
  exact (freeSwapAlgEquiv K).injective (hzero.trans (map_zero _).symm)

/-- Under the six nonvanishing scalar conditions, `nicholsRadical q ∩ Free_{(2, 2)} = 0`, so
`Module.finrank K (nicholsBidegSubmodule q (2, 2)) = 6`. -/
theorem finrank_nicholsBidegSubmodule_two_two {q : Matrix (Fin 2) (Fin 2) K}
    (hr : 1 - q 0 1 * q 1 0 ≠ 0) (h1q0 : 1 + q 0 0 ≠ 0) (h1q1 : 1 + q 1 1 ≠ 0)
    (h1q0r : 1 - q 0 0 * (q 0 1 * q 1 0) ≠ 0) (h1q1r : 1 - q 1 1 * (q 0 1 * q 1 0) ≠ 0)
    (h22 : 1 + q 0 0 * q 1 1 * (q 0 1 * q 1 0) ^ 2 ≠ 0) :
    Module.finrank K (nicholsBidegSubmodule q (2, 2)) = 6 := by
  have hinj : ∀ u ∈ freeBidegSubmodule K (2, 2), u ∈ nicholsRadical q → u = 0 := by
    intro u hu_deg hu_rad
    have hd0 : skewDeriv q 0 u = 0 :=
      nicholsRadical_inter_freeBideg_one_two hr h1q1 h1q1r
        (skewDeriv_mem_nicholsRadical 0 hu_rad) (skewDeriv_zero_mem_freeBidegSubmodule q hu_deg)
    have hd1 : skewDeriv q 1 u = 0 :=
      nicholsRadical_inter_freeBideg_two_one hr h1q0 h1q0r
        (skewDeriv_mem_nicholsRadical 1 hu_rad) (skewDeriv_one_mem_freeBidegSubmodule q hu_deg)
    let a1 := FreeAlgebra.coeff K (wordsTwoTwo 0) u
    let a2 := FreeAlgebra.coeff K (wordsTwoTwo 1) u
    let a3 := FreeAlgebra.coeff K (wordsTwoTwo 2) u
    let a4 := FreeAlgebra.coeff K (wordsTwoTwo 3) u
    let a5 := FreeAlgebra.coeff K (wordsTwoTwo 4) u
    let a6 := FreeAlgebra.coeff K (wordsTwoTwo 5) u
    have hu_eq : u =
        a1 • FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo 0) +
        a2 • FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo 1) +
        a3 • FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo 2) +
        a4 • FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo 3) +
        a5 • FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo 4) +
        a6 • FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo 5) := by
      have hsum : u = ∑ i : Fin 6, FreeAlgebra.coeff K (wordsTwoTwo i) u •
          FreeAlgebra.basisFreeMonoid K (Fin 2) (wordsTwoTwo i) := by
        apply FreeAlgebra.ext_coeff; intro w
        rw [map_sum]
        by_cases hw : wordBideg w = (2, 2)
        · obtain ⟨i, rfl⟩ := exists_wordsTwoTwo_of_wordBideg_eq hw
          rw [Finset.sum_eq_single i]
          · rw [map_smul, smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_self, mul_one]
          · intro j _ hji
            rw [map_smul, smul_eq_mul,
              FreeAlgebra.coeff_basisFreeMonoid_of_ne (wordsTwoTwo_injective.ne hji), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        · rw [hu_deg w hw]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : wordsTwoTwo i ≠ w := fun h ↦ hw (h ▸ wordBideg_wordsTwoTwo i)
          rw [map_smul, smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_of_ne hne, mul_zero]
      rw [hsum, Fin.sum_univ_six]
    have hcoeff : ∀ {k : Fin 2}, skewDeriv q k u = 0 → ∀ v : List (Fin 2),
        a1 * coeffSkewDerivList q k [0, 0, 1, 1] v + a2 * coeffSkewDerivList q k [0, 1, 0, 1] v +
          a3 * coeffSkewDerivList q k [0, 1, 1, 0] v + a4 * coeffSkewDerivList q k [1, 0, 0, 1] v +
          a5 * coeffSkewDerivList q k [1, 0, 1, 0] v +
          a6 * coeffSkewDerivList q k [1, 1, 0, 0] v = 0 := by
      intro k hd v
      have h := congrArg (FreeAlgebra.coeff K (FreeMonoid.ofList v)) hd
      rw [hu_eq] at h
      simpa only [map_add, map_smul, map_zero, smul_eq_mul, wordsTwoTwo,
        coeff_skewDeriv_basisFreeMonoid] using h
    have e1 : (1 + q 0 0) * a1 + q 0 0 * q 1 0 * a2 + q 0 0 * q 1 0 ^ 2 * a3 = 0 := by
      have h := hcoeff hd0 [0, 1, 1]
      simp only [coeffSkewDerivList] at h; norm_num at h; linear_combination h
    have e2 : a2 + q 1 0 * (1 + q 0 0) * a4 + q 0 0 * q 1 0 ^ 2 * a5 = 0 := by
      have h := hcoeff hd0 [1, 0, 1]
      simp only [coeffSkewDerivList] at h; norm_num at h; linear_combination h
    have e3 : a3 + q 1 0 * a5 + q 1 0 ^ 2 * (1 + q 0 0) * a6 = 0 := by
      have h := hcoeff hd0 [1, 1, 0]
      simp only [coeffSkewDerivList] at h; norm_num at h; linear_combination h
    have e4 : q 0 1 ^ 2 * (1 + q 1 1) * a1 + q 0 1 * a2 + a4 = 0 := by
      have h := hcoeff hd1 [0, 0, 1]
      simp only [coeffSkewDerivList] at h; norm_num at h; linear_combination h
    have e5 : q 0 1 ^ 2 * q 1 1 * a2 + q 0 1 * (1 + q 1 1) * a3 + a5 = 0 := by
      have h := hcoeff hd1 [0, 1, 0]
      simp only [coeffSkewDerivList] at h; norm_num at h; linear_combination h
    have e6 : q 0 1 ^ 2 * q 1 1 * a4 + q 0 1 * q 1 1 * a5 + (1 + q 1 1) * a6 = 0 := by
      have h := hcoeff hd1 [1, 0, 0]
      simp only [coeffSkewDerivList] at h; norm_num at h; linear_combination h
    have ha4 : a4 = -(q 0 1 ^ 2 * (1 + q 1 1) * a1 + q 0 1 * a2) := by linear_combination e4
    have ha5 : a5 = -(q 0 1 ^ 2 * q 1 1 * a2 + q 0 1 * (1 + q 1 1) * a3) := by linear_combination e5
    have ha6_fac : (1 + q 1 1) * (a6 - q 0 1 ^ 2 * q 1 1 * (q 0 1 ^ 2 * a1 + q 0 1 * a2 + a3)) =
        0 := by linear_combination e6 - q 0 1 ^ 2 * q 1 1 * e4 - q 0 1 * q 1 1 * e5
    have ha6 : a6 = q 0 1 ^ 2 * q 1 1 * (q 0 1 ^ 2 * a1 + q 0 1 * a2 + a3) :=
      sub_eq_zero.mp ((mul_eq_zero.mp ha6_fac).resolve_left h1q1)
    let r := q 0 1 * q 1 0
    let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1 + q 0 0
      | 0, 1 => q 0 0 * q 1 0
      | 0, 2 => q 0 0 * q 1 0 ^ 2
      | 1, 0 => -(1 + q 0 0) * (1 + q 1 1) * q 0 1 * r
      | 1, 1 => 1 - (1 + q 0 0) * r - q 0 0 * q 1 1 * r ^ 2
      | 1, 2 => -q 0 0 * q 1 0 * (1 + q 1 1) * r
      | 2, 0 => (1 + q 0 0) * q 0 1 ^ 2 * q 1 1 * r ^ 2
      | 2, 1 => q 0 1 * q 1 1 * r * ((1 + q 0 0) * r - 1)
      | 2, 2 => 1 - (1 + q 1 1) * r + (1 + q 0 0) * q 1 1 * r ^ 2
    let v : Fin 3 → K := fun i ↦ match i with | 0 => a1 | 1 => a2 | 2 => a3
    have hMv : M.mulVec v = 0 := by
      ext i; fin_cases i
      · simp only [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Pi.zero_apply]
        linear_combination e1
      · simp only [M, v, r, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Pi.zero_apply]
        linear_combination e2 - q 1 0 * (1 + q 0 0) * e4 - q 0 0 * q 1 0 ^ 2 * e5
      · simp only [M, v, r, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Pi.zero_apply]
        linear_combination e3 - q 1 0 * e5 - q 1 0 ^ 2 * (1 + q 0 0) * ha6
    have hdet : M.det = (1 + q 0 0) * (1 - r) ^ 2 * (1 - q 0 0 * r) * (1 - q 1 1 * r) *
        (1 + q 0 0 * q 1 1 * r ^ 2) := by
      rw [Matrix.det_fin_three]
      simp only [M, r, Matrix.of_apply]
      ring
    have hdet_ne : M.det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1q0 (pow_ne_zero 2 hr)) h1q0r)
        h1q1r) h22
    have hv0 : v = 0 := by
      have hmul := congrArg (Matrix.mulVec M.adjugate) hMv
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hmul
      exact (smul_eq_zero.mp hmul).resolve_left hdet_ne
    have ha1 : a1 = 0 := congrFun hv0 0
    have ha2 : a2 = 0 := congrFun hv0 1
    have ha3 : a3 = 0 := congrFun hv0 2
    have ha4' : a4 = 0 := by rw [ha4, ha1, ha2]; ring
    have ha5' : a5 = 0 := by rw [ha5, ha2, ha3]; ring
    have ha6' : a6 = 0 := by rw [ha6, ha1, ha2, ha3]; ring
    rw [hu_eq, ha1, ha2, ha3, ha4', ha5', ha6']
    simp
  let e : freeBidegSubmodule K (2, 2) ≃ₗ[K] nicholsBidegSubmodule q (2, 2) :=
    LinearEquiv.ofBijective
      (((mk q).toLinearMap.domRestrict (freeBidegSubmodule K (2, 2))).codRestrict
        (nicholsBidegSubmodule q (2, 2)) fun u ↦ mk_mem_nicholsBidegSubmodule q u.2)
      ⟨fun u v huv ↦ Subtype.ext <| by
        have hsub : u.1 - v.1 ∈ nicholsRadical q := by
          rw [← mk_eq_zero_iff, map_sub, sub_eq_zero]
          exact congrArg Subtype.val huv
        exact sub_eq_zero.mp (hinj (u.1 - v.1) (Submodule.sub_mem _ u.2 v.2) hsub),
       fun ⟨x, hx⟩ ↦ by
        obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
        exact ⟨⟨u, hu⟩, rfl⟩⟩
  rw [← e.finrank_eq, finrank_freeBidegSubmodule_two_two]

end BidegreeTwoTwo

end NicholsAlgebra
