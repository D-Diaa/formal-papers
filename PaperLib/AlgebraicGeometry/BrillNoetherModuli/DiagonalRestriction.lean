module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.GrassmannAlgebra

import Mathlib.Tactic

/-!
# Point Restriction, Diagonal Contraction, and Poincaré Duality on $H_g^{\otimes n}$

This module constructs the top-degree functional `topCoeff`, the point restriction ring
homomorphism `resPoint`, and the diagonal contraction ring homomorphism `resDiag` on the even
formal curve-power cohomology algebra `EvenCohom g n`, together with Poincaré duality and explicit
evaluation on point, Künneth, and diagonal classes.

## Main declarations

- `topCoeff`: top-degree coefficient functional `EvenCohom g n →ₗ[ℚ] ℚ` extracting the coefficient
  of `topWord g n`.
- `resPointVal`, `resPoint`: point restriction ring homomorphism
  `EvenCohom g (n + 1) →+* EvenCohom g n` evaluating factor `i` at `BasisH.one`, with
  `topCoeff_mul_xClass : topCoeff g (n + 1) (xClass i * α) = topCoeff g n (resPoint i α)` and
  evaluation formulas on `xClass`, `gammaClass`, and `diagClass`.
- `leftIdx`, `contractIdx`, `insertPair`, `diagMoveExp`, `diagMoveSign`, `resDiagVal`,
  `diagWordCoeff`, `resDiag`: diagonal contraction ring homomorphism
  `EvenCohom g (n + 1) →+* EvenCohom g n` (for `i < j`) multiplying factor `j` into factor `i`,
  with Poincaré duality
  `topCoeff_mul_diagClass : topCoeff g (n + 1) (diagClass i j * α) = topCoeff g n (resDiag hij α)`
  and self-intersection formula
  `resDiag_diagClass_ij : resDiag hij (diagClass i j) = (2 - 2 * g : ℚ) • xClass (leftIdx hij)`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli

open scoped BigOperators

namespace CurvePowerCohom

variable {g n : ℕ}

/-! ### Top-Degree Coefficient Functional -/

/-- Top-degree coefficient extraction $\mathrm{top}_n : \mathrm{EvenCohom}(g, n) \to \mathbb{Q}$. -/
def topCoeff (g n : ℕ) : EvenCohom g n →ₗ[ℚ] ℚ where
  toFun α := α.val.coeff (topWord g n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `topCoeff g n` at `α` returns the coefficient of `topWord g n` in `α.val`. -/
@[simp] lemma topCoeff_apply (α : EvenCohom g n) :
    topCoeff g n α = α.val.coeff (topWord g n) := rfl

/-- For `n = 0`, `topCoeff g 0 α` equals the coefficient of `oneWord g 0` in `α.val`. -/
lemma topCoeff_zero_n (α : EvenCohom g 0) : topCoeff g 0 α = α.val.coeff (oneWord g 0) := by
  have : topWord g 0 = oneWord g 0 := Subsingleton.elim _ _
  rw [topCoeff_apply, this]

/-- The top-degree coefficient of `1 : EvenCohom g 0` is `1`. -/
lemma topCoeff_one_zero : topCoeff g 0 1 = 1 := by
  rw [topCoeff_zero_n]
  simp [one_coeff]

/-- Every element of `CurvePowerCohom g n` expands as the finite sum over all basis words
`u : Fin n → BasisH g`. -/
lemma eq_sum_basis (α : CurvePowerCohom g n) :
    α = ∑ u : Fin n → BasisH g, α.coeff u • basis u := by
  ext w
  rw [sum_coeff]
  rw [Finset.sum_eq_single w]
  · simp [basis_coeff]
  · intro u _ hu; simp [basis_coeff, hu.symm]
  · intro h; exact absurd (Finset.mem_univ w) h

/-! ### Point Restriction `resPoint` and Poincaré Duality for `xClass` -/

/-- Raw point restriction map `resPointVal i : CurvePowerCohom g (n + 1) → CurvePowerCohom g n`,
evaluating factor `i` at `BasisH.one`. -/
def resPointVal (i : Fin (n + 1)) (α : CurvePowerCohom g (n + 1)) : CurvePowerCohom g n :=
  ⟨fun w ↦ α.coeff (i.insertNth BasisH.one w)⟩

/-- Inserting a basis element `b` at position `i` adds `b.deg` to the total word degree. -/
lemma wordDeg_insertNth (i : Fin (n + 1)) (b : BasisH g) (w : Fin n → BasisH g) :
    wordDeg (i.insertNth b w) = b.deg + wordDeg w := by
  simp only [wordDeg_def]
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Inserting `BasisH.one` at the same position `i` into two words leaves their Koszul sign
exponent unchanged. -/
lemma koszulExp_insertNth_one (i : Fin (n + 1)) (u v : Fin n → BasisH g) :
    koszulExp (i.insertNth BasisH.one u) (i.insertNth BasisH.one v) = koszulExp u v := by
  simp only [koszulExp_def]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, BasisH.deg_one, zero_mul, ite_self, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, BasisH.deg_one, mul_zero, ite_self, zero_add,
    Fin.insertNth_apply_succAbove]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hlt : i.succAbove b < i.succAbove a ↔ b < a := Fin.succAbove_lt_succAbove_iff
  simp [hlt]

/-- The word multiplication coefficient at `i.insertNth BasisH.one w` equals the restricted
coefficient when `u i = BasisH.one` and `v i = BasisH.one`, and `0` otherwise. -/
lemma wordMulCoeff_insertNth_one (i : Fin (n + 1)) (u v : Fin (n + 1) → BasisH g)
    (w : Fin n → BasisH g) :
    wordMulCoeff u v (i.insertNth BasisH.one w) =
      if u i = BasisH.one ∧ v i = BasisH.one then
        wordMulCoeff (u ∘ i.succAbove) (v ∘ i.succAbove) w
      else 0 := by
  by_cases h : u i = BasisH.one ∧ v i = BasisH.one
  · rw [ite_eq_left h]
    have hu : u = i.insertNth BasisH.one (u ∘ i.succAbove) := by
      ext k
      refine Fin.succAboveCases i ?_ ?_ k
      · simp [h.1]
      · intro a; simp
    have hv : v = i.insertNth BasisH.one (v ∘ i.succAbove) := by
      ext k
      refine Fin.succAboveCases i ?_ ?_ k
      · simp [h.2]
      · intro a; simp
    conv_lhs => rw [hu, hv]
    simp only [wordMulCoeff_def, koszulSign_def]
    rw [koszulExp_insertNth_one, Fin.prod_univ_succAbove _ i]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  · rw [ite_eq_right h]
    simp only [wordMulCoeff_def]
    have hzero : BasisH.mulCoeff (u i) (v i)
        ((i.insertNth (α := fun _ ↦ BasisH g) BasisH.one w) i) = 0 := by
      rw [Fin.insertNth_apply_same]
      cases hui : u i <;> cases hvi : v i
      · exact absurd ⟨hui, hvi⟩ h
      all_goals simp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

/-- The raw point restriction `resPointVal i` preserves multiplication on
`CurvePowerCohom g (n + 1)`. -/
lemma resPointVal_mul (i : Fin (n + 1)) (α β : CurvePowerCohom g (n + 1)) :
    resPointVal i (α * β) = resPointVal i α * resPointVal i β := by
  ext w
  simp only [resPointVal, mul_coeff, wordMulCoeff_insertNth_one]
  let e : (Fin (n + 1) → BasisH g) ≃ BasisH g × (Fin n → BasisH g) :=
    { toFun := fun u ↦ (u i, u ∘ i.succAbove)
      invFun := fun p ↦ i.insertNth p.1 p.2
      left_inv := fun u ↦ by ext k; refine Fin.succAboveCases i ?_ ?_ k <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p ↦ ∑ v, α.coeff (i.insertNth p.1 p.2) * β.coeff v *
      if p.1 = BasisH.one ∧ v i = BasisH.one then
        wordMulCoeff p.2 (v ∘ i.succAbove) w else 0) (fun u ↦ by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hu : i.insertNth (u i) (u ∘ i.succAbove) = u := e.left_inv u
    simp [e, hu])]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single BasisH.one]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [true_and]
    have hinner :
        (∑ v : Fin (n + 1) → BasisH g,
          α.coeff (i.insertNth BasisH.one u) * β.coeff v *
            if v i = BasisH.one then wordMulCoeff u (v ∘ i.succAbove) w else 0) =
        ∑ q : BasisH g × (Fin n → BasisH g),
          α.coeff (i.insertNth BasisH.one u) * β.coeff (i.insertNth q.1 q.2) *
            if q.1 = BasisH.one then wordMulCoeff u q.2 w else 0 :=
      Fintype.sum_equiv e _ _ (fun v ↦ by
        have hv : i.insertNth (v i) (v ∘ i.succAbove) = v := e.left_inv v
        simp [e, hv])
    rw [hinner, Fintype.sum_prod_type, Finset.sum_eq_single BasisH.one]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Point restriction ring homomorphism `resPoint i : EvenCohom g (n + 1) →+* EvenCohom g n`. -/
def resPoint (i : Fin (n + 1)) : EvenCohom g (n + 1) →+* EvenCohom g n where
  toFun α := ⟨resPointVal i α.val, fun w hw ↦ α.even (i.insertNth BasisH.one w) (by
    rw [wordDeg_insertNth]; simpa using hw)⟩
  map_one' := by
    ext w
    change (1 : CurvePowerCohom g (n + 1)).coeff (i.insertNth BasisH.one w) =
      (1 : CurvePowerCohom g n).coeff w
    simp only [one_coeff]
    have hiff : i.insertNth BasisH.one w = oneWord g (n + 1) ↔ w = oneWord g n := by
      constructor
      · intro h; ext a
        have := congrFun h (i.succAbove a)
        simpa [Fin.insertNth_apply_succAbove] using this
      · rintro rfl; ext k
        refine Fin.succAboveCases i ?_ ?_ k <;> simp
    simp [hiff]
  map_mul' α β := EvenCohom.ext (resPointVal_mul i α.val β.val)
  map_zero' := by ext w; rfl
  map_add' _ _ := by ext w; rfl

/-- Poincaré duality for a point class $x_i$:
$\mathrm{top}_{n+1}(x_i \cdot \alpha) = \mathrm{top}_n(\mathrm{resPoint}_i(\alpha))$. -/
lemma topCoeff_mul_xClass (i : Fin (n + 1)) (α : EvenCohom g (n + 1)) :
    topCoeff g (n + 1) (xClass i * α) = topCoeff g n (resPoint i α) := by
  simp only [topCoeff_apply, EvenCohom.mul_val, mul_coeff, xClass_val_def, singleElem_def,
    basis_coeff,
    resPoint, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, resPointVal]
  let topI : Fin (n + 1) → BasisH g := i.insertNth BasisH.one (topWord g n)
  rw [Finset.sum_eq_single (singleWord i BasisH.top)]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single topI]
    · have hmul : wordMulCoeff (singleWord i BasisH.top) topI (topWord g (n + 1)) = 1 := by
        simp only [wordMulCoeff_def, koszulSign_def, koszulExp_def]
        have heven : Even (∑ r : Fin (n + 1), ∑ s : Fin (n + 1), if s < r then
            (singleWord i (BasisH.top : BasisH g) r).deg * (topI s).deg else 0) := by
          refine Finset.even_sum _ fun r _ ↦ Finset.even_sum _ fun s _ ↦ ?_
          split_ifs
          · by_cases hri : r = i
            · subst hri; simp
            · simp [singleWord_def, Function.update_of_ne hri]
          · exact ⟨0, rfl⟩
        rw [heven.neg_one_pow, one_mul]
        refine Finset.prod_eq_one fun k _ ↦ ?_
        refine Fin.succAboveCases i ?_ ?_ k
        · simp [topI]
        · intro a
          simp [topI, Fin.succAbove_ne i a]
      rw [hmul, mul_one]
    · intro v _ hv
      suffices h0 : wordMulCoeff (singleWord i BasisH.top) v (topWord g (n + 1)) = 0 by
        rw [h0, mul_zero]
      have hne : ∃ k, v k ≠ topI k := Function.ne_iff.mp hv
      obtain ⟨k, hk⟩ := hne
      simp only [wordMulCoeff_def]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
      revert hk
      refine Fin.succAboveCases i ?_ ?_ k
      · intro hk
        simp only [topI, Fin.insertNth_apply_same] at hk
        simp only [singleWord_def, Function.update_self, topWord_apply]
        cases hvi : v i <;> simp [hvi] at hk ⊢
      · intro a hk
        simp only [topI, Fin.insertNth_apply_succAbove, topWord_apply] at hk
        simp only [singleWord_def, oneWord_apply, Function.update_of_ne (Fin.succAbove_ne i a),
          topWord_apply,
          BasisH.mulCoeff_one_left, ite_eq_right hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Restricting `singleElem i b` at coordinate `i` vanishes whenever `b ≠ BasisH.one`. -/
lemma resPointVal_singleElem_self (i : Fin (n + 1)) (b : BasisH g) (hb : b ≠ BasisH.one) :
    resPointVal i (singleElem i b) = 0 := by
  ext w
  change (singleElem i b).coeff (i.insertNth BasisH.one w) = 0
  rw [singleElem_def, basis_coeff, ite_eq_right]
  intro h
  have := congrFun h i
  simp at this
  exact hb this.symm

/-- Restricting `singleElem (i.succAbove a) b` at coordinate `i` yields `singleElem a b`. -/
lemma resPointVal_singleElem_succAbove (i : Fin (n + 1)) (a : Fin n) (b : BasisH g) :
    resPointVal i (singleElem (i.succAbove a) b) = singleElem a b := by
  ext w
  change (singleElem (i.succAbove a) b).coeff (i.insertNth BasisH.one w) = (singleElem a b).coeff w
  simp only [singleElem_def, basis_coeff]
  have hiff : i.insertNth BasisH.one w = singleWord (i.succAbove a) b ↔ w = singleWord a b := by
    constructor
    · intro h; ext c
      have := congrFun h (i.succAbove c)
      by_cases hca : c = a
      · subst hca; simpa [singleWord_def] using this
      · have hne : i.succAbove c ≠ i.succAbove a := fun e ↦ hca (Fin.succAbove_right_injective e)
        simpa [singleWord_def, Function.update_of_ne hca, Function.update_of_ne hne] using this
    · rintro rfl; ext k
      refine Fin.succAboveCases i ?_ ?_ k
      · simp [singleWord_def]
      · intro c
        by_cases hca : c = a
        · subst hca; simp [singleWord_def]
        · have hne : i.succAbove c ≠ i.succAbove a := fun e ↦ hca (Fin.succAbove_right_injective e)
          simp [singleWord_def, Function.update_of_ne hca, Function.update_of_ne hne]
  simp [hiff]

/-- Restricting the point class `xClass i` at its own coordinate `i` yields `0`. -/
lemma resPoint_xClass_self (i : Fin (n + 1)) :
    resPoint (g := g) i (xClass i) = 0 :=
  EvenCohom.ext (resPointVal_singleElem_self i BasisH.top (by simp))

/-- Restricting `xClass (i.succAbove a)` at coordinate `i` yields `xClass a`. -/
lemma resPoint_xClass_succAbove (i : Fin (n + 1)) (a : Fin n) :
    resPoint (g := g) i (xClass (i.succAbove a)) = xClass a :=
  EvenCohom.ext (resPointVal_singleElem_succAbove i a BasisH.top)

/-- The raw point restriction `resPointVal i` commutes with finite sums. -/
lemma resPointVal_sum {ι : Type*} (i : Fin (n + 1)) (s : Finset ι)
    (f : ι → CurvePowerCohom g (n + 1)) :
    resPointVal i (∑ a ∈ s, f a) = ∑ a ∈ s, resPointVal i (f a) := by
  ext w; simp [resPointVal, sum_coeff]

/-- Restricting the Künneth class `gammaClass i j` at its first index `i` yields `0`. -/
lemma resPoint_gammaClass_self_left (i j : Fin (n + 1)) :
    resPoint (g := g) i (gammaClass i j) = 0 := by
  by_cases h : i = j
  · subst h; simp [gammaClass_self]
  · apply EvenCohom.ext
    change resPointVal i (gammaVal i j) = 0
    rw [gammaVal_def, ite_eq_right h, resPointVal_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hadd : ∀ x y : CurvePowerCohom g (n + 1),
        resPointVal i (-x + y) = -resPointVal i x + resPointVal i y := fun _ _ ↦ rfl
    rw [hadd, resPointVal_mul, resPointVal_mul,
      resPointVal_singleElem_self i (BasisH.e a) (by simp),
      resPointVal_singleElem_self i (BasisH.f a) (by simp)]
    simp

/-- Restricting the Künneth class `gammaClass j i` at its second index `i` yields `0`. -/
lemma resPoint_gammaClass_self_right (i j : Fin (n + 1)) :
    resPoint (g := g) i (gammaClass j i) = 0 := by
  rw [gammaClass_symm]
  exact resPoint_gammaClass_self_left i j

/-- Restricting `gammaClass (i.succAbove a) (i.succAbove b)` at coordinate `i` yields
`gammaClass a b`. -/
lemma resPoint_gammaClass_succAbove (i : Fin (n + 1)) (a b : Fin n) :
    resPoint (g := g) i (gammaClass (i.succAbove a) (i.succAbove b)) = gammaClass a b := by
  by_cases h : a = b
  · subst h; simp [gammaClass_self]
  · have hne : i.succAbove a ≠ i.succAbove b := fun e ↦ h (Fin.succAbove_right_injective e)
    apply EvenCohom.ext
    change resPointVal i (gammaVal (i.succAbove a) (i.succAbove b)) = gammaVal a b
    rw [gammaVal_def, ite_eq_right hne, gammaVal_def, ite_eq_right h, resPointVal_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hadd : ∀ x y : CurvePowerCohom g (n + 1),
        resPointVal i (-x + y) = -resPointVal i x + resPointVal i y := fun _ _ ↦ rfl
    rw [hadd, resPointVal_mul, resPointVal_mul,
      resPointVal_singleElem_succAbove, resPointVal_singleElem_succAbove,
      resPointVal_singleElem_succAbove, resPointVal_singleElem_succAbove]

/-- Restricting the diagonal class `diagClass i (i.succAbove a)` at coordinate `i` yields
`xClass a`. -/
lemma resPoint_diagClass_self_left (i : Fin (n + 1)) (a : Fin n) :
    resPoint (g := g) i (diagClass i (i.succAbove a)) = xClass a := by
  simp [diagClass_def, resPoint_xClass_self, resPoint_xClass_succAbove,
    resPoint_gammaClass_self_left]

/-- Restricting the diagonal class `diagClass (i.succAbove a) i` at coordinate `i` yields
`xClass a`. -/
lemma resPoint_diagClass_self_right (i : Fin (n + 1)) (a : Fin n) :
    resPoint (g := g) i (diagClass (i.succAbove a) i) = xClass a := by
  rw [diagClass_symm]
  exact resPoint_diagClass_self_left i a

/-- Restricting `diagClass (i.succAbove a) (i.succAbove b)` at coordinate `i` yields
`diagClass a b`. -/
lemma resPoint_diagClass_succAbove (i : Fin (n + 1)) (a b : Fin n) :
    resPoint (g := g) i (diagClass (i.succAbove a) (i.succAbove b)) = diagClass a b := by
  simp [diagClass_def, resPoint_xClass_succAbove, resPoint_gammaClass_succAbove]

/-! ### Diagonal Contraction `resDiag` and Poincaré Duality for `diagClass` -/

/-- Index `i'` in `Fin n` such that `j.succAbove i' = i` for `i < j`. -/
def leftIdx {i j : Fin (n + 1)} (hij : i < j) : Fin n :=
  ⟨i.val, by omega⟩

/-- Applying `j.succAbove` to `leftIdx hij` recovers `i`. -/
lemma succAbove_leftIdx {i j : Fin (n + 1)} (hij : i < j) :
    j.succAbove (leftIdx hij) = i := by
  ext
  simp [Fin.succAbove, leftIdx, hij]

/-- Index contraction map sending both `i` and `j` to `leftIdx hij` and `j.succAbove k` to `k`. -/
def contractIdx {i j : Fin (n + 1)} (hij : i < j) (r : Fin (n + 1)) : Fin n :=
  Fin.succAboveCases j (leftIdx hij) id r

/-- The index contraction `contractIdx hij` maps `j` to `leftIdx hij`. -/
@[simp] lemma contractIdx_j {i j : Fin (n + 1)} (hij : i < j) :
    contractIdx hij j = leftIdx hij := by
  simp [contractIdx]

/-- The index contraction `contractIdx hij` maps `j.succAbove k` to `k`. -/
@[simp] lemma contractIdx_succAbove {i j : Fin (n + 1)} (hij : i < j) (k : Fin n) :
    contractIdx hij (j.succAbove k) = k := by
  simp [contractIdx]

/-- The index contraction `contractIdx hij` maps `i` to `leftIdx hij`. -/
@[simp] lemma contractIdx_i {i j : Fin (n + 1)} (hij : i < j) :
    contractIdx hij i = leftIdx hij :=
  (congrArg (contractIdx hij) (succAbove_leftIdx hij)).symm.trans
    (contractIdx_succAbove hij (leftIdx hij))

/-- Insert `a` at position `i` and `b` at position `j` (with `i < j`) into a word `w` on `Fin n`,
replacing `w (leftIdx hij)` with `a` and inserting `b` at `j`. -/
def insertPair {i j : Fin (n + 1)} (hij : i < j) (a b : BasisH g) (w : Fin n → BasisH g) :
    Fin (n + 1) → BasisH g :=
  j.insertNth b (Function.update w (leftIdx hij) a)

/-- Evaluating `insertPair hij a b w` at position `i` returns `a`. -/
lemma insertPair_apply_i {i j : Fin (n + 1)} (hij : i < j) (a b : BasisH g)
    (w : Fin n → BasisH g) : insertPair hij a b w i = a :=
  (congrArg (insertPair hij a b w) (succAbove_leftIdx hij)).symm.trans (by
    rw [insertPair, Fin.insertNth_apply_succAbove, Function.update_self])

/-- Evaluating `insertPair hij a b w` at position `j` returns `b`. -/
lemma insertPair_apply_j {i j : Fin (n + 1)} (hij : i < j) (a b : BasisH g)
    (w : Fin n → BasisH g) : insertPair hij a b w j = b := by
  rw [insertPair, Fin.insertNth_apply_same]

/-- Evaluating `insertPair hij a b w` at `j.succAbove k` for `k ≠ leftIdx hij` returns `w k`. -/
lemma insertPair_apply_other {i j : Fin (n + 1)} (hij : i < j) (a b : BasisH g)
    (w : Fin n → BasisH g) {k : Fin n} (hk : k ≠ leftIdx hij) :
    insertPair hij a b w (j.succAbove k) = w k := by
  rw [insertPair, Fin.insertNth_apply_succAbove, Function.update_of_ne hk]

/-- Koszul sign exponent for moving the factor at `j` left across positions strictly between
`i` and `j` so it sits immediately after position `i`. -/
def diagMoveExp {i j : Fin (n + 1)} (_hij : i < j) (u : Fin (n + 1) → BasisH g) : ℕ :=
  (u j).deg * ∑ k : Fin (n + 1), if i < k ∧ k < j then (u k).deg else 0

/-- Koszul sign $(-1)^{\mathrm{diagMoveExp}}$ for diagonal contraction `i < j`. -/
def diagMoveSign {i j : Fin (n + 1)} (hij : i < j) (u : Fin (n + 1) → BasisH g) : ℚ :=
  (-1 : ℚ) ^ diagMoveExp hij u

/-- Raw diagonal contraction `resDiagVal hij : CurvePowerCohom g (n + 1) → CurvePowerCohom g n`,
multiplying factor `j` into factor `i` (for `i < j`). -/
def resDiagVal {i j : Fin (n + 1)} (hij : i < j) (α : CurvePowerCohom g (n + 1)) :
    CurvePowerCohom g n :=
  ⟨fun w ↦ ∑ a : BasisH g, ∑ b : BasisH g,
    α.coeff (insertPair hij a b w) * diagMoveSign hij (insertPair hij a b w) *
      BasisH.mulCoeff a b (w (leftIdx hij))⟩

/-- Contraction of a single word `u : Fin (n + 1) → BasisH g` along `i < j` into target word `w`. -/
def diagWordCoeff {i j : Fin (n + 1)} (hij : i < j)
    (u : Fin (n + 1) → BasisH g) (w : Fin n → BasisH g) : ℚ :=
  if (∀ k : Fin n, k ≠ leftIdx hij → u (j.succAbove k) = w k) then
    diagMoveSign hij u * BasisH.mulCoeff (u i) (u j) (w (leftIdx hij))
  else 0

/-- The raw diagonal contraction `resDiagVal hij` preserves addition. -/
lemma resDiagVal_add {i j : Fin (n + 1)} (hij : i < j) (α β : CurvePowerCohom g (n + 1)) :
    resDiagVal hij (α + β) = resDiagVal hij α + resDiagVal hij β := by
  ext w
  simp only [resDiagVal, add_coeff, add_mul, Finset.sum_add_distrib]

/-- The raw diagonal contraction `resDiagVal hij` preserves negation. -/
lemma resDiagVal_neg {i j : Fin (n + 1)} (hij : i < j) (α : CurvePowerCohom g (n + 1)) :
    resDiagVal hij (-α) = -resDiagVal hij α := by
  ext w
  simp only [resDiagVal, neg_coeff, neg_mul, Finset.sum_neg_distrib]

/-- The raw diagonal contraction `resDiagVal hij` preserves rational scalar multiplication. -/
lemma resDiagVal_smul {i j : Fin (n + 1)} (hij : i < j) (q : ℚ) (α : CurvePowerCohom g (n + 1)) :
    resDiagVal hij (q • α) = q • resDiagVal hij α := by
  ext w
  simp only [resDiagVal, smul_coeff, mul_assoc, Finset.mul_sum]

/-- The raw diagonal contraction `resDiagVal hij` commutes with finite sums. -/
lemma resDiagVal_sum {ι : Type*} {i j : Fin (n + 1)} (hij : i < j) (s : Finset ι)
    (f : ι → CurvePowerCohom g (n + 1)) :
    resDiagVal hij (∑ a ∈ s, f a) = ∑ a ∈ s, resDiagVal hij (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext w; simp [resDiagVal]
  | insert a s ha ih => rw [Finset.sum_insert ha, resDiagVal_add, ih, Finset.sum_insert ha]

/-- Expresses the `w`-coefficient of `resDiagVal hij α` as a sum over all words `u` weighted by
`diagWordCoeff hij u w`. -/
lemma resDiagVal_coeff_eq_sum {i j : Fin (n + 1)} (hij : i < j)
    (α : CurvePowerCohom g (n + 1)) (w : Fin n → BasisH g) :
    (resDiagVal hij α).coeff w =
      ∑ u : Fin (n + 1) → BasisH g, α.coeff u * diagWordCoeff hij u w := by
  let e : (Fin (n + 1) → BasisH g) ≃
      BasisH g × BasisH g × ({k : Fin n // k ≠ leftIdx hij} → BasisH g) :=
    { toFun := fun u ↦ (u i, u j, fun k ↦ u (j.succAbove k.1))
      invFun := fun p ↦ j.insertNth p.2.1 (fun k ↦
        if h : k = leftIdx hij then p.1 else p.2.2 ⟨k, h⟩)
      left_inv := fun u ↦ by
        ext r
        refine Fin.succAboveCases j ?_ ?_ r
        · simp
        · intro k
          simp only [Fin.insertNth_apply_succAbove]
          split_ifs with hk
          · rw [hk, succAbove_leftIdx hij]
          · rfl
      right_inv := fun p ↦ by
        rcases p with ⟨a, b, f⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact (congrArg (j.insertNth (α := fun _ ↦ BasisH g) b fun k ↦
            if h : k = leftIdx hij then a else f ⟨k, h⟩) (succAbove_leftIdx hij)).symm.trans
            (by simp)
        · simp
        · ext ⟨k, hk⟩; simp [hk] }
  dsimp only [resDiagVal]
  rw [Fintype.sum_equiv e _ (fun p ↦ α.coeff (e.symm p) * diagWordCoeff hij (e.symm p) w)
    (fun u ↦ by rw [e.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let f₀ : {k : Fin n // k ≠ leftIdx hij} → BasisH g := fun k ↦ w k.1
  rw [Finset.sum_eq_single f₀]
  · have heq : e.symm (a, b, f₀) = insertPair hij a b w := by
      ext r
      refine Fin.succAboveCases j ?_ ?_ r
      · simp [e, insertPair]
      · intro k
        simp only [e, insertPair, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_succAbove]
        split_ifs with hk
        · rw [hk, Function.update_self]
        · simp [f₀, Function.update_of_ne hk]
    rw [heq, diagWordCoeff, ite_eq_left (fun k hk ↦ insertPair_apply_other hij a b w hk),
      insertPair_apply_i, insertPair_apply_j, mul_assoc]
  · intro f _ hf
    have hnot : ¬ ∀ k : Fin n, k ≠ leftIdx hij → (e.symm (a, b, f)) (j.succAbove k) = w k := by
      intro hall
      apply hf
      ext ⟨k, hk⟩
      have := hall k hk
      simpa [e, f₀, hk] using this
    simp [diagWordCoeff, hnot]
  · intro h; exact absurd (Finset.mem_univ f₀) h

/-- The `w`-coefficient of `resDiagVal hij (basis u)` equals `diagWordCoeff hij u w`. -/
lemma resDiagVal_basis_coeff {i j : Fin (n + 1)} (hij : i < j)
    (u : Fin (n + 1) → BasisH g) (w : Fin n → BasisH g) :
    (resDiagVal hij (basis u)).coeff w = diagWordCoeff hij u w := by
  rw [resDiagVal_coeff_eq_sum]
  simp [basis_coeff]

/-- If `diagWordCoeff hij u w ≠ 0`, then `u` and `w` have the same total word degree. -/
lemma diagWordCoeff_ne_zero_wordDeg {i j : Fin (n + 1)} (hij : i < j)
    {u : Fin (n + 1) → BasisH g} {w : Fin n → BasisH g}
    (h : diagWordCoeff hij u w ≠ 0) : wordDeg u = wordDeg w := by
  simp only [diagWordCoeff] at h
  split_ifs at h with hall
  · have hmul : BasisH.mulCoeff (u i) (u j) (w (leftIdx hij)) ≠ 0 := right_ne_zero_of_mul h
    have hdeg := BasisH.mulCoeff_ne_zero_deg hmul
    simp only [wordDeg_def]
    rw [Fin.sum_univ_succAbove _ j]
    have hsplit : ∑ k : Fin n, (u (j.succAbove k)).deg =
        (u (j.succAbove (leftIdx hij))).deg +
          ∑ k ∈ Finset.univ.erase (leftIdx hij), (u (j.succAbove k)).deg :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hsplitw : ∑ k : Fin n, (w k).deg =
        (w (leftIdx hij)).deg + ∑ k ∈ Finset.univ.erase (leftIdx hij), (w k).deg :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    rw [hsplit, hsplitw, succAbove_leftIdx hij]
    have hrest : ∑ k ∈ Finset.univ.erase (leftIdx hij), (u (j.succAbove k)).deg =
        ∑ k ∈ Finset.univ.erase (leftIdx hij), (w k).deg := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hall k (Finset.ne_of_mem_erase hk)]
    rw [hrest]
    omega
  · exact absurd rfl h

/-- Graded-commutative four-factor interchange identity on `BasisH` structure constants:
$(a \cdot c)(b \cdot d) = (-1)^{|b| |c|} (a \cdot b)(c \cdot d)$. -/
lemma sum_mulCoeff_quad (a b c d z : BasisH g) :
    ∑ p : BasisH g, ∑ q : BasisH g,
      BasisH.mulCoeff a c p * BasisH.mulCoeff b d q * BasisH.mulCoeff p q z =
    (-1 : ℚ) ^ (b.deg * c.deg) *
      ∑ p : BasisH g, ∑ q : BasisH g,
        BasisH.mulCoeff a b p * BasisH.mulCoeff c d q * BasisH.mulCoeff p q z := by
  have hassoc : ∀ x y p : BasisH g,
      ∑ q : BasisH g, BasisH.mulCoeff a x p * BasisH.mulCoeff y d q * BasisH.mulCoeff p q z =
      ∑ t : BasisH g, BasisH.mulCoeff a x p * BasisH.mulCoeff p y t * BasisH.mulCoeff t d z := by
    intro x y p
    calc ∑ q : BasisH g, BasisH.mulCoeff a x p * BasisH.mulCoeff y d q * BasisH.mulCoeff p q z
        = BasisH.mulCoeff a x p *
            ∑ q : BasisH g, BasisH.mulCoeff p q z * BasisH.mulCoeff y d q := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ = BasisH.mulCoeff a x p *
            ∑ t : BasisH g, BasisH.mulCoeff p y t * BasisH.mulCoeff t d z := by
          rw [BasisH.sum_mulCoeff_assoc p y d z]
      _ = ∑ t : BasisH g,
            BasisH.mulCoeff a x p * BasisH.mulCoeff p y t * BasisH.mulCoeff t d z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hassoc c b, hassoc b c]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ p : BasisH g, BasisH.mulCoeff a c p * BasisH.mulCoeff p b t * BasisH.mulCoeff t d z
      = (∑ p : BasisH g, BasisH.mulCoeff a c p * BasisH.mulCoeff p b t) *
          BasisH.mulCoeff t d z := by
        rw [Finset.sum_mul]
    _ = (∑ s : BasisH g, BasisH.mulCoeff a s t * BasisH.mulCoeff c b s) *
          BasisH.mulCoeff t d z := by
        rw [BasisH.sum_mulCoeff_assoc a c b t]
    _ = (∑ s : BasisH g, BasisH.mulCoeff a s t *
          ((-1 : ℚ) ^ (c.deg * b.deg) * BasisH.mulCoeff b c s)) * BasisH.mulCoeff t d z := by
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ by rw [BasisH.mulCoeff_comm c b s]
    _ = (-1 : ℚ) ^ (b.deg * c.deg) *
          ((∑ s : BasisH g, BasisH.mulCoeff a s t * BasisH.mulCoeff b c s) *
            BasisH.mulCoeff t d z) := by
        rw [mul_comm c.deg b.deg, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = (-1 : ℚ) ^ (b.deg * c.deg) *
          ((∑ p : BasisH g, BasisH.mulCoeff a b p * BasisH.mulCoeff p c t) *
            BasisH.mulCoeff t d z) := by
        rw [BasisH.sum_mulCoeff_assoc a b c t]
    _ = ∑ p : BasisH g, (-1 : ℚ) ^ (b.deg * c.deg) *
          (BasisH.mulCoeff a b p * BasisH.mulCoeff p c t * BasisH.mulCoeff t d z) := by
        rw [Finset.sum_mul, Finset.mul_sum]

/-- Parity identity ensuring `resDiagVal hij` is multiplicative on `CurvePowerCohom`. -/
lemma koszulExp_resDiag_parity {i j : Fin (n + 1)} (hij : i < j)
    (u v : Fin (n + 1) → BasisH g) (w₁ w₂ : Fin n → BasisH g)
    (hu_other : ∀ k : Fin n, k ≠ leftIdx hij → u (j.succAbove k) = w₁ k)
    (hv_other : ∀ k : Fin n, k ≠ leftIdx hij → v (j.succAbove k) = w₂ k)
    (hu_deg : (u i).deg + (u j).deg = (w₁ (leftIdx hij)).deg)
    (hv_deg : (v i).deg + (v j).deg = (w₂ (leftIdx hij)).deg) :
    (koszulExp u v + ((u j).deg + (v j).deg) *
        ∑ k : Fin (n + 1), if i < k ∧ k < j then ((u k).deg + (v k).deg) else 0) % 2 =
    (koszulExp w₁ w₂ + diagMoveExp hij u + diagMoveExp hij v + (u j).deg * (v i).deg) % 2 := by
  have hdeg_u : ∀ k : Fin n, k ≠ leftIdx hij → (u (j.succAbove k)).deg = (w₁ k).deg :=
    fun k hk ↦ congrArg BasisH.deg (hu_other k hk)
  have hdeg_v : ∀ k : Fin n, k ≠ leftIdx hij → (v (j.succAbove k)).deg = (w₂ k).deg :=
    fun k hk ↦ congrArg BasisH.deg (hv_other k hk)
  have hkuv : koszulExp u v =
      (∑ b : Fin n, if j.succAbove b < j then (u j).deg * (v (j.succAbove b)).deg else 0) +
      (∑ a : Fin n, if j < j.succAbove a then (u (j.succAbove a)).deg * (v j).deg else 0) +
      (∑ a : Fin n, ∑ b : Fin n, if b < a then
        (u (j.succAbove a)).deg * (v (j.succAbove b)).deg else 0) := by
    simp only [koszulExp_def]
    rw [Fin.sum_univ_succAbove _ j]
    have h1 : (∑ s : Fin (n + 1), if s < j then (u j).deg * (v s).deg else 0) =
        ∑ b : Fin n, if j.succAbove b < j then (u j).deg * (v (j.succAbove b)).deg else 0 := by
      rw [Fin.sum_univ_succAbove _ j]; simp
    have h2 : (∑ a : Fin n, ∑ s : Fin (n + 1),
        if s < j.succAbove a then (u (j.succAbove a)).deg * (v s).deg else 0) =
        (∑ a : Fin n, if j < j.succAbove a then (u (j.succAbove a)).deg * (v j).deg else 0) +
        (∑ a : Fin n, ∑ b : Fin n, if b < a then
          (u (j.succAbove a)).deg * (v (j.succAbove b)).deg else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_succAbove _ j]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Fin.succAbove_lt_succAbove_iff]
    rw [h1, h2, add_assoc]
  have hmid :
      koszulExp w₁ w₂ =
      (∑ a : Fin n, ∑ b : Fin n, if b < a then
        (u (j.succAbove a)).deg * (v (j.succAbove b)).deg else 0) +
      (∑ b : Fin n, if b < leftIdx hij then (u j).deg * (v (j.succAbove b)).deg else 0) +
      (∑ a : Fin n, if leftIdx hij < a then (u (j.succAbove a)).deg * (v j).deg else 0) := by
    simp only [koszulExp_def]
    have hw1 : ∀ a : Fin n, (w₁ a).deg =
        (u (j.succAbove a)).deg + if a = leftIdx hij then (u j).deg else 0 := by
      intro a
      by_cases ha : a = leftIdx hij
      · subst ha; rw [ite_eq_left rfl, succAbove_leftIdx hij, hu_deg]
      · rw [ite_eq_right ha, add_zero, hdeg_u a ha]
    have hw2 : ∀ b : Fin n, (w₂ b).deg =
        (v (j.succAbove b)).deg + if b = leftIdx hij then (v j).deg else 0 := by
      intro b
      by_cases hb : b = leftIdx hij
      · subst hb; rw [ite_eq_left rfl, succAbove_leftIdx hij, hv_deg]
      · rw [ite_eq_right hb, add_zero, hdeg_v b hb]
    have hexpand : ∀ a b : Fin n,
        (if b < a then (w₁ a).deg * (w₂ b).deg else 0) =
        (if b < a then (u (j.succAbove a)).deg * (v (j.succAbove b)).deg else 0) +
        (if a = leftIdx hij ∧ b < leftIdx hij then (u j).deg * (v (j.succAbove b)).deg else 0) +
        (if b = leftIdx hij ∧ leftIdx hij < a then (u (j.succAbove a)).deg * (v j).deg else 0) := by
      intro a b
      rw [hw1 a, hw2 b]
      by_cases hba : b < a
      · rw [ite_eq_left hba, ite_eq_left hba]
        by_cases ha : a = leftIdx hij
        · subst ha
          have hne : b ≠ leftIdx hij := ne_of_lt hba
          simp [hne, hba, add_mul]
        · by_cases hb : b = leftIdx hij
          · subst hb
            simp [ha, hba, mul_add]
          · simp [ha, hb]
      · rw [ite_eq_right hba, ite_eq_right hba]
        have h1 : ¬ (a = leftIdx hij ∧ b < leftIdx hij) := by rintro ⟨rfl, h⟩; exact hba h
        have h2 : ¬ (b = leftIdx hij ∧ leftIdx hij < a) := by rintro ⟨rfl, h⟩; exact hba h
        simp [h1, h2]
    simp_rw [hexpand, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_eq_single (leftIdx hij)]
      · refine Finset.sum_congr rfl fun b _ ↦ by simp
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (leftIdx hij)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_between_u :
      (∑ k : Fin (n + 1), if i < k ∧ k < j then (u k).deg else 0) =
      ∑ a : Fin n, if leftIdx hij < a ∧ j.succAbove a < j then (u (j.succAbove a)).deg else 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [lt_self_iff_false, and_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hiff : (i < j.succAbove a) ↔ (leftIdx hij < a) := by
      rw [← Fin.succAbove_lt_succAbove_iff (p := j), succAbove_leftIdx hij]
    simp only [hiff]
  have hsum_between_v :
      (∑ k : Fin (n + 1), if i < k ∧ k < j then (v k).deg else 0) =
      ∑ b : Fin n, if leftIdx hij < b ∧ j.succAbove b < j then (v (j.succAbove b)).deg else 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [lt_self_iff_false, and_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hiff : (i < j.succAbove b) ↔ (leftIdx hij < b) := by
      rw [← Fin.succAbove_lt_succAbove_iff (p := j), succAbove_leftIdx hij]
    simp only [hiff]
  have hsplit_vj :
      (∑ b : Fin n, if j.succAbove b < j then (u j).deg * (v (j.succAbove b)).deg else 0) =
      (∑ b : Fin n, if b < leftIdx hij then (u j).deg * (v (j.succAbove b)).deg else 0) +
      (u j).deg * (v i).deg +
      (u j).deg * (∑ b : Fin n, if leftIdx hij < b ∧ j.succAbove b < j then
        (v (j.succAbove b)).deg else 0) := by
    rw [Finset.mul_sum]
    have hdiag_term : (u j).deg * (v i).deg =
        ∑ b : Fin n, if b = leftIdx hij then (u j).deg * (v (j.succAbove b)).deg else 0 := by
      rw [Finset.sum_eq_single (leftIdx hij)]
      · simp [succAbove_leftIdx hij]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag_term, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy b (leftIdx hij) with hlt | rfl | hgt
    · have hbj : j.succAbove b < j := lt_trans (by
        rw [← succAbove_leftIdx hij]; exact Fin.succAbove_lt_succAbove_iff.mpr hlt) hij
      simp [hbj, hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [succAbove_leftIdx hij, hij]
    · by_cases hbj : j.succAbove b < j
      · simp [hbj, hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
      · simp [hbj, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
  have hsplit_ua :
      (∑ a : Fin n, if leftIdx hij < a then (u (j.succAbove a)).deg * (v j).deg else 0) =
      (∑ a : Fin n, if j < j.succAbove a then (u (j.succAbove a)).deg * (v j).deg else 0) +
      (v j).deg * (∑ a : Fin n, if leftIdx hij < a ∧ j.succAbove a < j then
        (u (j.succAbove a)).deg else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases lt_trichotomy (j.succAbove a) j with hlt | heq | hgt
    · by_cases ha : leftIdx hij < a
      · simp [ha, hlt, not_lt.mpr (le_of_lt hlt), mul_comm]
      · simp [ha, not_lt.mpr (le_of_lt hlt)]
    · exact absurd heq (Fin.succAbove_ne j a)
    · have ha : leftIdx hij < a := by
        rw [← Fin.succAbove_lt_succAbove_iff (p := j), succAbove_leftIdx hij]
        exact lt_trans hij hgt
      simp [ha, hgt, not_lt.mpr (le_of_lt hgt)]
  have h4 :
      ((u j).deg + (v j).deg) *
        (∑ k : Fin (n + 1), if i < k ∧ k < j then ((u k).deg + (v k).deg) else 0) =
      diagMoveExp hij u + diagMoveExp hij v +
      (u j).deg * (∑ k : Fin (n + 1), if i < k ∧ k < j then (v k).deg else 0) +
      (v j).deg * (∑ k : Fin (n + 1), if i < k ∧ k < j then (u k).deg else 0) := by
    have hsum_add : (∑ k : Fin (n + 1), if i < k ∧ k < j then ((u k).deg + (v k).deg) else 0) =
        (∑ k : Fin (n + 1), if i < k ∧ k < j then (u k).deg else 0) +
        (∑ k : Fin (n + 1), if i < k ∧ k < j then (v k).deg else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hsum_add, diagMoveExp, diagMoveExp]
    ring
  rw [h4, hkuv, hmid, hsplit_vj, hsplit_ua, hsum_between_u, hsum_between_v]
  omega

/-- Powers of `(-1 : ℚ)` agree whenever their natural exponents have the same parity. -/
lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul]
  simp [h]

/-- The raw diagonal contraction `resDiagVal hij` preserves products of basis words. -/
lemma resDiagVal_basis_mul_basis {i j : Fin (n + 1)} (hij : i < j)
    (u v : Fin (n + 1) → BasisH g) :
    resDiagVal hij (basis u * basis v) = resDiagVal hij (basis u) * resDiagVal hij (basis v) := by
  ext w
  let P_other : ℚ := ∏ k ∈ Finset.univ.erase (leftIdx hij),
    BasisH.mulCoeff (u (j.succAbove k)) (v (j.succAbove k)) (w k)
  let E_L : ℕ := koszulExp u v + ((u j).deg + (v j).deg) *
    ∑ k : Fin (n + 1), if i < k ∧ k < j then ((u k).deg + (v k).deg) else 0
  -- Evaluate LHS
  have hLHS : (resDiagVal hij (basis u * basis v)).coeff w =
      (-1 : ℚ) ^ E_L * P_other *
        ∑ a : BasisH g, ∑ b : BasisH g,
          BasisH.mulCoeff (u i) (v i) a * BasisH.mulCoeff (u j) (v j) b *
            BasisH.mulCoeff a b (w (leftIdx hij)) := by
    simp only [resDiagVal, basis_mul_coeff]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hprod : (∏ r : Fin (n + 1), BasisH.mulCoeff (u r) (v r) (insertPair hij a b w r)) =
        BasisH.mulCoeff (u i) (v i) a * BasisH.mulCoeff (u j) (v j) b * P_other := by
      rw [Fin.prod_univ_succAbove _ j, insertPair_apply_j]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (leftIdx hij)),
        succAbove_leftIdx hij, insertPair_apply_i]
      have hrest : ∏ k ∈ Finset.univ.erase (leftIdx hij),
          BasisH.mulCoeff (u (j.succAbove k)) (v (j.succAbove k))
            (insertPair hij a b w (j.succAbove k)) = P_other := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [insertPair_apply_other hij a b w (Finset.ne_of_mem_erase hk)]
      rw [hrest]
      ring
    simp only [wordMulCoeff_def, koszulSign_def, hprod]
    by_cases hnz : BasisH.mulCoeff (u j) (v j) b * P_other = 0
    · have hL0 : (-1 : ℚ) ^ koszulExp u v *
          (BasisH.mulCoeff (u i) (v i) a * BasisH.mulCoeff (u j) (v j) b * P_other) *
          diagMoveSign hij (insertPair hij a b w) * BasisH.mulCoeff a b (w (leftIdx hij)) = 0 := by
        have : BasisH.mulCoeff (u i) (v i) a * BasisH.mulCoeff (u j) (v j) b * P_other = 0 := by
          calc _ = BasisH.mulCoeff (u i) (v i) a *
                (BasisH.mulCoeff (u j) (v j) b * P_other) := by ring
            _ = 0 := by rw [hnz, mul_zero]
        rw [this, mul_zero, zero_mul, zero_mul]
      have hR0 : (-1 : ℚ) ^ E_L * P_other *
          (BasisH.mulCoeff (u i) (v i) a * BasisH.mulCoeff (u j) (v j) b *
            BasisH.mulCoeff a b (w (leftIdx hij))) = 0 := by
        calc _ = (-1 : ℚ) ^ E_L * BasisH.mulCoeff (u i) (v i) a *
              (BasisH.mulCoeff (u j) (v j) b * P_other) *
              BasisH.mulCoeff a b (w (leftIdx hij)) := by ring
          _ = 0 := by rw [hnz, mul_zero, zero_mul]
      rw [hL0, hR0]
    · have hbj : BasisH.mulCoeff (u j) (v j) b ≠ 0 := left_ne_zero_of_mul hnz
      have hP : P_other ≠ 0 := right_ne_zero_of_mul hnz
      have hdeg_b : b.deg = (u j).deg + (v j).deg := (BasisH.mulCoeff_ne_zero_deg hbj).symm
      have hdeg_k : ∀ k : Fin (n + 1), i < k ∧ k < j →
          (insertPair hij a b w k).deg = (u k).deg + (v k).deg := by
        intro k ⟨hik, hkj⟩
        rcases Fin.exists_succAbove_eq (ne_of_lt hkj) with ⟨m, rfl⟩
        have hmne : m ≠ leftIdx hij := by
          intro h; subst h; rw [succAbove_leftIdx hij] at hik; exact lt_irrefl i hik
        rw [insertPair_apply_other hij a b w hmne]
        have hmem : m ∈ Finset.univ.erase (leftIdx hij) :=
          Finset.mem_erase.mpr ⟨hmne, Finset.mem_univ m⟩
        have hm_nz : BasisH.mulCoeff (u (j.succAbove m)) (v (j.succAbove m)) (w m) ≠ 0 := by
          intro h0
          exact hP (Finset.prod_eq_zero hmem h0)
        exact (BasisH.mulCoeff_ne_zero_deg hm_nz).symm
      have hdme : diagMoveExp hij (insertPair hij a b w) =
          ((u j).deg + (v j).deg) *
            ∑ k : Fin (n + 1), if i < k ∧ k < j then ((u k).deg + (v k).deg) else 0 := by
        rw [diagMoveExp, insertPair_apply_j, hdeg_b]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h
        · exact hdeg_k k h
        · rfl
      rw [diagMoveSign, hdme]
      have hpow : (-1 : ℚ) ^ E_L = (-1 : ℚ) ^ koszulExp u v *
          (-1 : ℚ) ^ (((u j).deg + (v j).deg) *
            ∑ k : Fin (n + 1), if i < k ∧ k < j then ((u k).deg + (v k).deg) else 0) := by
        exact pow_add (-1 : ℚ) _ _
      rw [hpow]
      ring
  -- Evaluate RHS
  have hRHS : (resDiagVal hij (basis u) * resDiagVal hij (basis v)).coeff w =
      (-1 : ℚ) ^ E_L * P_other * (-1 : ℚ) ^ ((u j).deg * (v i).deg) *
        ∑ p : BasisH g, ∑ q : BasisH g,
          BasisH.mulCoeff (u i) (u j) p * BasisH.mulCoeff (v i) (v j) q *
            BasisH.mulCoeff p q (w (leftIdx hij)) := by
    simp only [mul_coeff, resDiagVal_basis_coeff]
    let splitW : (Fin n → BasisH g) ≃ BasisH g × ({k : Fin n // k ≠ leftIdx hij} → BasisH g) :=
      { toFun := fun f ↦ (f (leftIdx hij), fun k ↦ f k.1)
        invFun := fun p k ↦ if h : k = leftIdx hij then p.1 else p.2 ⟨k, h⟩
        left_inv := fun f ↦ by ext k; dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun p ↦ by
          rcases p with ⟨c, g⟩
          refine Prod.ext (by simp) (by ext ⟨k, hk⟩; simp [hk]) }
    let uRest : {k : Fin n // k ≠ leftIdx hij} → BasisH g := fun k ↦ u (j.succAbove k.1)
    let vRest : {k : Fin n // k ≠ leftIdx hij} → BasisH g := fun k ↦ v (j.succAbove k.1)
    rw [Fintype.sum_equiv splitW _ (fun x ↦ ∑ w₂,
      diagWordCoeff hij u (splitW.symm x) * diagWordCoeff hij v w₂ *
        wordMulCoeff (splitW.symm x) w₂ w) (fun w₁ ↦ by rw [splitW.symm_apply_apply])]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single uRest]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.sum_equiv splitW _ (fun y ↦
        diagWordCoeff hij u (splitW.symm (p, uRest)) *
        diagWordCoeff hij v (splitW.symm y) *
        wordMulCoeff (splitW.symm (p, uRest)) (splitW.symm y) w)
        (fun w₂ ↦ by rw [splitW.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single vRest]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        let w₁ := splitW.symm (p, uRest)
        let w₂ := splitW.symm (q, vRest)
        have hw₁_at : w₁ (leftIdx hij) = p := by simp [w₁, splitW]
        have hw₂_at : w₂ (leftIdx hij) = q := by simp [w₂, splitW]
        have hw₁_other : ∀ k : Fin n, k ≠ leftIdx hij → u (j.succAbove k) = w₁ k := by
          intro k hk; simp [w₁, splitW, uRest, hk]
        have hw₂_other : ∀ k : Fin n, k ≠ leftIdx hij → v (j.succAbove k) = w₂ k := by
          intro k hk; simp [w₂, splitW, vRest, hk]
        have hd1 : diagWordCoeff hij u w₁ = diagMoveSign hij u * BasisH.mulCoeff (u i) (u j) p := by
          rw [diagWordCoeff, ite_eq_left hw₁_other, hw₁_at]
        have hd2 : diagWordCoeff hij v w₂ = diagMoveSign hij v * BasisH.mulCoeff (v i) (v j) q := by
          rw [diagWordCoeff, ite_eq_left hw₂_other, hw₂_at]
        have hwm : wordMulCoeff w₁ w₂ w =
            koszulSign w₁ w₂ * (BasisH.mulCoeff p q (w (leftIdx hij)) * P_other) := by
          simp only [wordMulCoeff_def]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (leftIdx hij)), hw₁_at, hw₂_at]
          congr 2
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [← hw₁_other k (Finset.ne_of_mem_erase hk), ← hw₂_other k (Finset.ne_of_mem_erase hk)]
        change diagWordCoeff hij u w₁ * diagWordCoeff hij v w₂ * wordMulCoeff w₁ w₂ w = _
        rw [hd1, hd2, hwm]
        by_cases hnz : BasisH.mulCoeff (u i) (u j) p * BasisH.mulCoeff (v i) (v j) q = 0
        · have hL0 : diagMoveSign hij u * BasisH.mulCoeff (u i) (u j) p *
              (diagMoveSign hij v * BasisH.mulCoeff (v i) (v j) q) *
              (koszulSign w₁ w₂ * (BasisH.mulCoeff p q (w (leftIdx hij)) * P_other)) = 0 := by
            calc _ = diagMoveSign hij u * diagMoveSign hij v * koszulSign w₁ w₂ *
                  (BasisH.mulCoeff (u i) (u j) p * BasisH.mulCoeff (v i) (v j) q) *
                  (BasisH.mulCoeff p q (w (leftIdx hij)) * P_other) := by ring
              _ = 0 := by rw [hnz, mul_zero, zero_mul]
          have hR0 : (-1 : ℚ) ^ E_L * P_other * (-1 : ℚ) ^ ((u j).deg * (v i).deg) *
              (BasisH.mulCoeff (u i) (u j) p * BasisH.mulCoeff (v i) (v j) q *
                BasisH.mulCoeff p q (w (leftIdx hij))) = 0 := by
            calc _ = (-1 : ℚ) ^ E_L * P_other * (-1 : ℚ) ^ ((u j).deg * (v i).deg) *
                  (BasisH.mulCoeff (u i) (u j) p * BasisH.mulCoeff (v i) (v j) q) *
                  BasisH.mulCoeff p q (w (leftIdx hij)) := by ring
              _ = 0 := by rw [hnz, mul_zero, zero_mul]
          rw [hL0, hR0]
        · have hp_deg : (u i).deg + (u j).deg = (w₁ (leftIdx hij)).deg := by
            rw [hw₁_at]
            exact BasisH.mulCoeff_ne_zero_deg (left_ne_zero_of_mul hnz)
          have hq_deg : (v i).deg + (v j).deg = (w₂ (leftIdx hij)).deg := by
            rw [hw₂_at]
            exact BasisH.mulCoeff_ne_zero_deg (right_ne_zero_of_mul hnz)
          have hpar := koszulExp_resDiag_parity hij u v w₁ w₂ hw₁_other hw₂_other hp_deg hq_deg
          have hsign : (-1 : ℚ) ^ E_L =
              (-1 : ℚ) ^ (koszulExp w₁ w₂ + diagMoveExp hij u + diagMoveExp hij v +
                (u j).deg * (v i).deg) :=
            neg_one_pow_eq_of_mod_two hpar
          have hsq : ((-1 : ℚ) ^ ((u j).deg * (v i).deg)) *
              ((-1 : ℚ) ^ ((u j).deg * (v i).deg)) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hsign2 : diagMoveSign hij u * diagMoveSign hij v * koszulSign w₁ w₂ =
              (-1 : ℚ) ^ E_L * (-1 : ℚ) ^ ((u j).deg * (v i).deg) := by
            rw [hsign, diagMoveSign, diagMoveSign, koszulSign_def,
              pow_add, pow_add, pow_add]
            calc (-1 : ℚ) ^ diagMoveExp hij u * (-1 : ℚ) ^ diagMoveExp hij v *
                  (-1 : ℚ) ^ koszulExp w₁ w₂
                = (-1 : ℚ) ^ koszulExp w₁ w₂ * (-1 : ℚ) ^ diagMoveExp hij u *
                    (-1 : ℚ) ^ diagMoveExp hij v * 1 := by ring
              _ = (-1 : ℚ) ^ koszulExp w₁ w₂ * (-1 : ℚ) ^ diagMoveExp hij u *
                    (-1 : ℚ) ^ diagMoveExp hij v *
                    ((-1 : ℚ) ^ ((u j).deg * (v i).deg) *
                      (-1 : ℚ) ^ ((u j).deg * (v i).deg)) := by rw [hsq]
              _ = _ := by ring
          calc diagMoveSign hij u * BasisH.mulCoeff (u i) (u j) p *
                (diagMoveSign hij v * BasisH.mulCoeff (v i) (v j) q) *
                (koszulSign w₁ w₂ * (BasisH.mulCoeff p q (w (leftIdx hij)) * P_other))
              = (diagMoveSign hij u * diagMoveSign hij v * koszulSign w₁ w₂) * P_other *
                  (BasisH.mulCoeff (u i) (u j) p * BasisH.mulCoeff (v i) (v j) q *
                    BasisH.mulCoeff p q (w (leftIdx hij))) := by ring
            _ = _ := by rw [hsign2]; ring
      · intro r _ hr
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hnot : ¬ ∀ k : Fin n, k ≠ leftIdx hij →
            v (j.succAbove k) = (splitW.symm (q, r)) k := by
          intro hall
          apply hr
          ext ⟨k, hk⟩
          have := hall k hk
          simpa [splitW, vRest, hk] using this.symm
        simp [diagWordCoeff, hnot]
      · intro h; exact absurd (Finset.mem_univ vRest) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun w₂ _ ↦ ?_
      have hnot : ¬ ∀ k : Fin n, k ≠ leftIdx hij →
          u (j.succAbove k) = (splitW.symm (p, r)) k := by
        intro hall
        apply hr
        ext ⟨k, hk⟩
        have := hall k hk
        simpa [splitW, uRest, hk] using this.symm
      simp [diagWordCoeff, hnot]
    · intro h; exact absurd (Finset.mem_univ uRest) h
  rw [hLHS, hRHS, sum_mulCoeff_quad (u i) (u j) (v i) (v j) (w (leftIdx hij))]
  ring

/-- The raw diagonal contraction `resDiagVal hij` preserves multiplication on
`CurvePowerCohom g (n + 1)`. -/
lemma resDiagVal_mul {i j : Fin (n + 1)} (hij : i < j) (α β : CurvePowerCohom g (n + 1)) :
    resDiagVal hij (α * β) = resDiagVal hij α * resDiagVal hij β := by
  conv_lhs => rw [eq_sum_basis α, eq_sum_basis β]
  conv_rhs => rw [eq_sum_basis α, eq_sum_basis β]
  simp only [Finset.sum_mul, Finset.mul_sum, resDiagVal_sum, smul_mul_assoc, mul_smul_comm,
    resDiagVal_smul]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [resDiagVal_basis_mul_basis]

/-- The raw diagonal contraction `resDiagVal hij` maps `1` to `1`. -/
lemma resDiagVal_one {i j : Fin (n + 1)} (hij : i < j) :
    resDiagVal hij (1 : CurvePowerCohom g (n + 1)) = 1 := by
  ext w
  change (resDiagVal hij (basis (oneWord g (n + 1)))).coeff w = (basis (oneWord g n)).coeff w
  rw [resDiagVal_basis_coeff, diagWordCoeff, basis_coeff]
  have hdme : diagMoveExp hij (oneWord g (n + 1)) = 0 := by simp [diagMoveExp]
  simp only [diagMoveSign, hdme, pow_zero, one_mul, oneWord_apply, BasisH.mulCoeff_one_left]
  by_cases hw : w = oneWord g n
  · subst hw; simp
  · rw [ite_eq_right hw]
    split_ifs with h1 h2
    · exfalso; apply hw; ext k
      by_cases hk : k = leftIdx hij
      · subst hk; exact h2.symm
      · exact (h1 k hk).symm
    · rfl
    · rfl

/-- Diagonal contraction ring homomorphism `resDiag hij : EvenCohom g (n + 1) →+* EvenCohom g n`. -/
def resDiag {i j : Fin (n + 1)} (hij : i < j) : EvenCohom g (n + 1) →+* EvenCohom g n where
  toFun α := ⟨resDiagVal hij α.val, fun w hw ↦ by
    rw [resDiagVal_coeff_eq_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hdw : diagWordCoeff hij u w = 0
    · rw [hdw, mul_zero]
    · have hdeg := diagWordCoeff_ne_zero_wordDeg hij hdw
      rw [α.even u (hdeg.symm ▸ hw), zero_mul]⟩
  map_one' := EvenCohom.ext (resDiagVal_one hij)
  map_mul' α β := EvenCohom.ext (resDiagVal_mul hij α.val β.val)
  map_zero' := by ext w; simp [resDiagVal]
  map_add' α β := EvenCohom.ext (resDiagVal_add hij α.val β.val)

/-- Contracting `singleElem r b` along `i < j` yields `singleElem (contractIdx hij r) b`. -/
lemma resDiagVal_singleElem {i j : Fin (n + 1)} (hij : i < j) (r : Fin (n + 1)) (b : BasisH g) :
    resDiagVal hij (singleElem r b) = singleElem (contractIdx hij r) b := by
  ext w
  rw [singleElem_def, resDiagVal_basis_coeff, singleElem_def, basis_coeff, diagWordCoeff]
  have hdme : diagMoveExp hij (singleWord r b) = 0 := by
    rw [diagMoveExp]
    by_cases hrj : r = j
    · rw [hrj]
      have h0 :
          (∑ k : Fin (n + 1), if i < k ∧ k < j then (singleWord j b k).deg else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · simp [singleWord_def, Function.update_of_ne (ne_of_lt hk.2)]
        · rfl
      rw [h0, mul_zero]
    · simp [singleWord_def, Function.update_of_ne (Ne.symm hrj)]
  rw [diagMoveSign, hdme, pow_zero, one_mul]
  refine Fin.succAboveCases j ?_ ?_ r
  · simp only [contractIdx_j]
    have hmul : BasisH.mulCoeff (singleWord j b i) (singleWord j b j) (w (leftIdx hij)) =
        if b = w (leftIdx hij) then 1 else 0 := by
      simp [singleWord_def, Function.update_of_ne (ne_of_lt hij)]
    rw [hmul]
    by_cases hw : w = singleWord (leftIdx hij) b
    · subst hw
      rw [ite_eq_left (fun k hk ↦ by
        simp [singleWord_def, Function.update_of_ne hk])]
      simp [singleWord_def]
    · rw [ite_eq_right hw]
      split_ifs with h1 h2
      · exfalso; apply hw; ext k
        by_cases hk : k = leftIdx hij
        · subst hk; simp [h2]
        · have := h1 k hk
          simpa [singleWord_def, Function.update_of_ne (Fin.succAbove_ne j k),
            Function.update_of_ne hk] using this.symm
      · rfl
      · rfl
  · intro m
    simp only [contractIdx_succAbove]
    by_cases hm : m = leftIdx hij
    · subst hm
      rw [succAbove_leftIdx hij]
      have hmul : BasisH.mulCoeff (singleWord i b i) (singleWord i b j) (w (leftIdx hij)) =
          if b = w (leftIdx hij) then 1 else 0 := by
        simp [singleWord_def, Function.update_of_ne (ne_of_gt hij)]
      rw [hmul]
      by_cases hw : w = singleWord (leftIdx hij) b
      · subst hw
        rw [ite_eq_left (fun k hk ↦ by
          have hne : j.succAbove k ≠ i := by
            rw [← succAbove_leftIdx hij]
            exact fun e ↦ hk (Fin.succAbove_right_injective e)
          simp [singleWord_def, Function.update_of_ne hne, Function.update_of_ne hk])]
        simp [singleWord_def]
      · rw [ite_eq_right hw]
        split_ifs with h1 h2
        · exfalso; apply hw; ext k
          by_cases hk : k = leftIdx hij
          · subst hk; simp [h2]
          · have hne : j.succAbove k ≠ i := by
              rw [← succAbove_leftIdx hij]
              exact fun e ↦ hk (Fin.succAbove_right_injective e)
            have := h1 k hk
            simpa [singleWord_def, Function.update_of_ne hne,
              Function.update_of_ne hk] using this.symm
        · rfl
        · rfl
    · have hne_i : j.succAbove m ≠ i := by
        rw [← succAbove_leftIdx hij]
        exact fun e ↦ hm (Fin.succAbove_right_injective e)
      have hmul : BasisH.mulCoeff (singleWord (j.succAbove m) b i)
          (singleWord (j.succAbove m) b j) (w (leftIdx hij)) =
          if BasisH.one = w (leftIdx hij) then 1 else 0 := by
        simp [singleWord_def, Function.update_of_ne hne_i.symm]
      rw [hmul]
      by_cases hw : w = singleWord m b
      · subst hw
        rw [ite_eq_left (fun k _ ↦ by
          by_cases hkm : k = m
          · subst hkm; simp
          · have hne : j.succAbove k ≠ j.succAbove m :=
              fun e ↦ hkm (Fin.succAbove_right_injective e)
            simp [singleWord_def, Function.update_of_ne hne, Function.update_of_ne hkm])]
        simp [singleWord_def, Function.update_of_ne (Ne.symm hm)]
      · rw [ite_eq_right hw]
        split_ifs with h1 h2
        · exfalso; apply hw; ext k
          by_cases hk : k = leftIdx hij
          · subst hk
            simp [singleWord_def, Function.update_of_ne (Ne.symm hm), h2.symm]
          · have := h1 k hk
            by_cases hkm : k = m
            · subst hkm; simpa [singleWord_def] using this.symm
            · have hne : j.succAbove k ≠ j.succAbove m :=
                fun e ↦ hkm (Fin.succAbove_right_injective e)
              simpa [singleWord_def, Function.update_of_ne hne,
                Function.update_of_ne hkm] using this.symm
        · rfl
        · rfl

/-- Contracting `xClass r` along `i < j` yields `xClass (contractIdx hij r)`. -/
lemma resDiag_xClass {i j : Fin (n + 1)} (hij : i < j) (r : Fin (n + 1)) :
    resDiag (g := g) hij (xClass r) = xClass (contractIdx hij r) :=
  EvenCohom.ext (resDiagVal_singleElem hij r BasisH.top)

/-- Contracting `gammaClass i j` along `i < j` yields `(-2 * (g : ℚ)) • xClass (leftIdx hij)`. -/
lemma resDiag_gammaClass_ij {i j : Fin (n + 1)} (hij : i < j) :
    resDiag (g := g) hij (gammaClass i j) = (-2 * (g : ℚ)) • xClass (leftIdx hij) := by
  apply EvenCohom.ext
  change resDiagVal hij (gammaVal i j) = (-2 * (g : ℚ)) • (xClass (leftIdx hij)).val
  rw [gammaVal_def, ite_eq_right (ne_of_lt hij), resDiagVal_sum]
  have hterm : ∀ a : Fin g,
      resDiagVal hij (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
        singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) =
      (-2 : ℚ) • (xClass (leftIdx hij)).val := by
    intro a
    rw [resDiagVal_add, resDiagVal_neg, resDiagVal_mul, resDiagVal_mul,
      resDiagVal_singleElem, resDiagVal_singleElem, resDiagVal_singleElem, resDiagVal_singleElem,
      contractIdx_i, contractIdx_j,
      singleElem_e_mul_f_same, singleElem_f_mul_e_same, ite_eq_left rfl, ite_eq_left rfl]
    ext w
    simp
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  ext w
  simp only [smul_coeff]
  ring

/-- Contracting `gammaClass r s` along `i < j` yields
`gammaClass (contractIdx hij r) (contractIdx hij s)` whenever
`contractIdx hij r ≠ contractIdx hij s`. -/
lemma resDiag_gammaClass_of_contractIdx_ne {i j : Fin (n + 1)} (hij : i < j)
    {r s : Fin (n + 1)} (h : contractIdx hij r ≠ contractIdx hij s) :
    resDiag (g := g) hij (gammaClass r s) = gammaClass (contractIdx hij r) (contractIdx hij s) := by
  have hrs : r ≠ s := fun e ↦ h (congrArg _ e)
  apply EvenCohom.ext
  change resDiagVal hij (gammaVal r s) = gammaVal (contractIdx hij r) (contractIdx hij s)
  rw [gammaVal_def, ite_eq_right hrs, gammaVal_def, ite_eq_right h, resDiagVal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [resDiagVal_add, resDiagVal_neg, resDiagVal_mul, resDiagVal_mul,
    resDiagVal_singleElem, resDiagVal_singleElem, resDiagVal_singleElem, resDiagVal_singleElem]

/-- Contracting `diagClass i j` along `i < j` yields `(2 - 2 * (g : ℚ)) • xClass (leftIdx hij)`,
matching the self-intersection Euler characteristic of the diagonal on a genus-$g$ curve. -/
lemma resDiag_diagClass_ij {i j : Fin (n + 1)} (hij : i < j) :
    resDiag (g := g) hij (diagClass i j) = (2 - 2 * (g : ℚ)) • xClass (leftIdx hij) := by
  rw [diagClass_def, map_add, map_add, resDiag_xClass, resDiag_xClass,
    contractIdx_i, contractIdx_j, resDiag_gammaClass_ij]
  ext w
  simp [EvenCohom.add_val, EvenCohom.smul_val]
  ring

/-- Contracting `diagClass r s` along `i < j` yields
`diagClass (contractIdx hij r) (contractIdx hij s)` whenever
`contractIdx hij r ≠ contractIdx hij s`. -/
lemma resDiag_diagClass_of_contractIdx_ne {i j : Fin (n + 1)} (hij : i < j)
    {r s : Fin (n + 1)} (h : contractIdx hij r ≠ contractIdx hij s) :
    resDiag (g := g) hij (diagClass r s) = diagClass (contractIdx hij r) (contractIdx hij s) := by
  rw [diagClass_def, map_add, map_add, resDiag_xClass, resDiag_xClass,
    resDiag_gammaClass_of_contractIdx_ne hij h, diagClass_def]

/-! ### Poincaré Duality for `diagClass` -/

/-- For `i < j`, the product `singleElem i a * singleElem j b` equals the basis element
`basis (pairWord i j a b)`. -/
lemma singleElem_mul_singleElem_lt {i j : Fin n} (hij : i < j) (a b : BasisH g) :
    singleElem i a * singleElem j b = basis (pairWord i j a b) := by
  ext w
  rw [singleElem_def, singleElem_def, basis_mul_coeff, basis_coeff]
  simp only [wordMulCoeff_def, koszulSign_def, koszulExp_def]
  have hks : (∑ r : Fin n, ∑ s : Fin n, if s < r then
      (singleWord i a r).deg * (singleWord j b s).deg else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hsr
    · by_cases hri : r = i
      · subst hri
        have hsj : s ≠ j := ne_of_lt (lt_trans hsr hij)
        simp [singleWord_def, Function.update_of_ne hsj]
      · simp [singleWord_def, Function.update_of_ne hri]
    · rfl
  rw [hks, pow_zero, one_mul]
  by_cases hw : w = pairWord i j a b
  · subst hw
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      simp [singleWord_def, pairWord_def, Function.update_of_ne (ne_of_gt hij)]
    · by_cases hki : k = i
      · subst hki
        simp [singleWord_def, pairWord_def, Function.update_of_ne (ne_of_lt hij)]
      · simp [singleWord_def, pairWord_def, Function.update_of_ne hki, Function.update_of_ne hkj]
  · rw [ite_eq_right hw]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_cases hkj : k = j
    · subst hkj
      simp only [pairWord_def, Function.update_self] at hk
      simp [singleWord_def, Function.update_of_ne (ne_of_gt hij), hk.symm]
    · by_cases hki : k = i
      · subst hki
        simp only [pairWord_def, Function.update_of_ne (ne_of_lt hij), Function.update_self] at hk
        simp [singleWord_def, Function.update_of_ne (ne_of_lt hij), hk.symm]
      · simp only [pairWord_def, oneWord_apply, Function.update_of_ne hkj,
          Function.update_of_ne hki] at hk
        simp [singleWord_def, Function.update_of_ne hki, Function.update_of_ne hkj, hk.symm]

/-- Evaluates the top-word multiplication coefficient `wordMulCoeff (pairWord i j a b) u` for
`i < j`: it vanishes unless `u k = BasisH.top` for all `k ∉ {i, j}`, in which case it equals
`(-1) ^ (b.deg * (u i).deg) * mulCoeff a (u i) top * mulCoeff b (u j) top`. -/
lemma pairWord_mul_topWord_coeff {i j : Fin (n + 1)} (hij : i < j)
    (a b : BasisH g) (u : Fin (n + 1) → BasisH g) :
    wordMulCoeff (pairWord i j a b) u (topWord g (n + 1)) =
      if (∀ k : Fin (n + 1), k ≠ i → k ≠ j → u k = BasisH.top) then
        (-1 : ℚ) ^ (b.deg * (u i).deg) *
          BasisH.mulCoeff a (u i) BasisH.top * BasisH.mulCoeff b (u j) BasisH.top
      else 0 := by
  by_cases hall : ∀ k : Fin (n + 1), k ≠ i → k ≠ j → u k = BasisH.top
  · rw [ite_eq_left hall]
    simp only [wordMulCoeff_def, koszulSign_def]
    have hpar : koszulExp (pairWord i j a b) u % 2 = (b.deg * (u i).deg) % 2 := by
      simp only [koszulExp_def]
      have hterm : ∀ r : Fin (n + 1),
          (∑ s : Fin (n + 1), if s < r then (pairWord i j a b r).deg * (u s).deg else 0) % 2 =
          (if r = j then b.deg * (u i).deg else 0) % 2 := by
        intro r
        by_cases hrj : r = j
        · rw [hrj, ite_eq_left rfl]
          have hsplit : (∑ s : Fin (n + 1),
              if s < j then (pairWord i j a b j).deg * (u s).deg else 0) =
              b.deg * (u i).deg + ∑ s ∈ Finset.univ.erase i,
                (if s < j then b.deg * (u s).deg else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left hij]
            simp only [pairWord_def, Function.update_self]
          rw [hsplit]
          have hev : Even (∑ s ∈ Finset.univ.erase i, if s < j then b.deg * (u s).deg else 0) := by
            refine Finset.even_sum _ fun s hs ↦ ?_
            split_ifs with hsj
            · rw [hall s (Finset.ne_of_mem_erase hs) (ne_of_lt hsj), BasisH.deg_top]
              exact even_two.mul_left _
            · exact ⟨0, rfl⟩
          obtain ⟨m, hm⟩ := hev
          omega
        · rw [ite_eq_right hrj]
          by_cases hri : r = i
          · rw [hri]
            have hev : Even (∑ s : Fin (n + 1),
                if s < i then (pairWord i j a b i).deg * (u s).deg else 0) := by
              refine Finset.even_sum _ fun s _ ↦ ?_
              split_ifs with hsi
              · rw [hall s (ne_of_lt hsi) (ne_of_lt (lt_trans hsi hij)), BasisH.deg_top]
                exact even_two.mul_left _
              · exact ⟨0, rfl⟩
            obtain ⟨m, hm⟩ := hev
            omega
          · have h0 : (∑ s : Fin (n + 1),
                if s < r then (pairWord i j a b r).deg * (u s).deg else 0) = 0 := by
              refine Finset.sum_eq_zero fun s _ ↦ ?_
              simp [pairWord_def, Function.update_of_ne hrj, Function.update_of_ne hri]
            rw [h0]
      have hsum_mod : ∀ (s : Finset (Fin (n + 1))) (f g : Fin (n + 1) → ℕ),
          (∀ r ∈ s, f r % 2 = g r % 2) → (∑ r ∈ s, f r) % 2 = (∑ r ∈ s, g r) % 2 := by
        intro s f g hfg
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          have h1 := hfg x (Finset.mem_insert_self x s)
          have h2 := ih (fun r hr ↦ hfg r (Finset.mem_insert_of_mem hr))
          omega
      rw [hsum_mod Finset.univ _ _ (fun r _ ↦ hterm r)]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [neg_one_pow_eq_of_mod_two hpar]
    have hprod :
        (∏ k : Fin (n + 1), BasisH.mulCoeff (pairWord i j a b k) (u k) (topWord g (n + 1) k)) =
        BasisH.mulCoeff a (u i) BasisH.top * BasisH.mulCoeff b (u j) BasisH.top := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ne_of_lt hij, Finset.mem_univ i⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase j).erase i,
          BasisH.mulCoeff (pairWord i j a b k) (u k) (topWord g (n + 1) k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [hall k hki hkj]
        simp [pairWord_def, Function.update_of_ne hkj, Function.update_of_ne hki]
      rw [hrest, mul_one]
      simp [pairWord_def, Function.update_of_ne (ne_of_lt hij)]
      ring
    rw [hprod, mul_assoc]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨k, hki, hkj, huk⟩ := hall
    simp only [wordMulCoeff_def]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
    simp [pairWord_def, Function.update_of_ne hkj, Function.update_of_ne hki, huk]

/-- Poincaré duality for a diagonal class $\Delta_{i,j}$ ($i < j$):
$\mathrm{top}_{n+1}(\Delta_{i,j} \cdot \alpha) = \mathrm{top}_n(\mathrm{resDiag}_{i<j}(\alpha))$. -/
lemma topCoeff_mul_diagClass {i j : Fin (n + 1)} (hij : i < j) (α : EvenCohom g (n + 1)) :
    topCoeff g (n + 1) (diagClass i j * α) = topCoeff g n (resDiag hij α) := by
  have hval : (diagClass i j * α).val =
      (basis (pairWord i j BasisH.top BasisH.one) +
        basis (pairWord i j BasisH.one BasisH.top) +
        ∑ a : Fin g, (-basis (pairWord i j (BasisH.e a) (BasisH.f a)) +
          basis (pairWord i j (BasisH.f a) (BasisH.e a)))) * α.val := by
    rw [EvenCohom.mul_val]
    congr 1
    change (xClass i).val + (xClass j).val + gammaVal i j = _
    have hxi : (xClass (g := g) i).val = basis (pairWord i j BasisH.top BasisH.one) := by
      change basis (singleWord i BasisH.top) = _
      congr 1; ext k
      by_cases hkj : k = j
      · subst hkj; simp [singleWord_def, pairWord_def, Function.update_of_ne (ne_of_gt hij)]
      · by_cases hki : k = i
        · subst hki; simp [pairWord_def, Function.update_of_ne (ne_of_lt hij)]
        · simp [singleWord_def, pairWord_def, Function.update_of_ne hki, Function.update_of_ne hkj]
    have hxj : (xClass (g := g) j).val = basis (pairWord i j BasisH.one BasisH.top) := by
      change basis (singleWord j BasisH.top) = _
      congr 1; ext k
      by_cases hkj : k = j
      · subst hkj; simp [pairWord_def]
      · by_cases hki : k = i
        · subst hki; simp [singleWord_def, pairWord_def, Function.update_of_ne (ne_of_lt hij)]
        · simp [singleWord_def, pairWord_def, Function.update_of_ne hki, Function.update_of_ne hkj]
    rw [hxi, hxj, gammaVal_def, ite_eq_right (ne_of_lt hij)]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [singleElem_mul_singleElem_lt hij, singleElem_mul_singleElem_lt hij]
  rw [topCoeff_apply, hval, topCoeff_apply]
  change _ = (resDiagVal hij α.val).coeff (topWord g n)
  rw [resDiagVal_coeff_eq_sum]
  have hmul_basis : ∀ (w : Fin (n + 1) → BasisH g),
      (basis w * α.val).coeff (topWord g (n + 1)) =
        ∑ u : Fin (n + 1) → BasisH g, α.val.coeff u * wordMulCoeff w u (topWord g (n + 1)) := by
    intro w
    rw [mul_coeff, Finset.sum_eq_single w]
    · simp [basis_coeff]
    · intro x _ hx; simp [basis_coeff, hx]
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [add_mul, add_mul, Finset.sum_mul, add_coeff, add_coeff, sum_coeff]
  simp_rw [add_mul, neg_mul, add_coeff, neg_coeff, hmul_basis]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfac :
      α.val.coeff u * wordMulCoeff (pairWord i j BasisH.top BasisH.one) u (topWord g (n + 1)) +
      α.val.coeff u * wordMulCoeff (pairWord i j BasisH.one BasisH.top) u (topWord g (n + 1)) +
      ∑ a : Fin g,
        (-(α.val.coeff u *
            wordMulCoeff (pairWord i j (BasisH.e a) (BasisH.f a)) u (topWord g (n + 1))) +
          α.val.coeff u *
            wordMulCoeff (pairWord i j (BasisH.f a) (BasisH.e a)) u (topWord g (n + 1))) =
      α.val.coeff u *
        (wordMulCoeff (pairWord i j BasisH.top BasisH.one) u (topWord g (n + 1)) +
         wordMulCoeff (pairWord i j BasisH.one BasisH.top) u (topWord g (n + 1)) +
         ∑ a : Fin g,
           (-wordMulCoeff (pairWord i j (BasisH.e a) (BasisH.f a)) u (topWord g (n + 1)) +
            wordMulCoeff (pairWord i j (BasisH.f a) (BasisH.e a)) u (topWord g (n + 1)))) := by
    rw [mul_add, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfac]
  congr 1
  simp_rw [pairWord_mul_topWord_coeff hij]
  have hcond : (∀ k : Fin (n + 1), k ≠ i → k ≠ j → u k = BasisH.top) ↔
      (∀ k : Fin n, k ≠ leftIdx hij → u (j.succAbove k) = topWord g n k) := by
    constructor
    · intro h k hk
      have hne_i : j.succAbove k ≠ i := by
        rw [← succAbove_leftIdx hij]; exact fun e ↦ hk (Fin.succAbove_right_injective e)
      exact h (j.succAbove k) hne_i (Fin.succAbove_ne j k)
    · intro h r hri hrj
      rcases Fin.exists_succAbove_eq hrj with ⟨k, rfl⟩
      have hk : k ≠ leftIdx hij := by
        intro e; subst e; exact hri (succAbove_leftIdx hij)
      exact h k hk
  rw [diagWordCoeff]
  by_cases hall : ∀ k : Fin (n + 1), k ≠ i → k ≠ j → u k = BasisH.top
  · simp_rw [ite_eq_left hall, ite_eq_left (hcond.mp hall)]
    have hdms : diagMoveSign hij u = 1 := by
      rw [diagMoveSign]
      have hev : Even (diagMoveExp hij u) := by
        rw [diagMoveExp]
        refine Even.mul_left ?_ _
        refine Finset.even_sum _ fun k _ ↦ ?_
        split_ifs with hk
        · rw [hall k (ne_of_gt hk.1) (ne_of_lt hk.2), BasisH.deg_top]
          exact even_two
        · exact ⟨0, rfl⟩
      exact hev.neg_one_pow
    rw [hdms, one_mul, topWord_apply]
    cases hui : u i with
    | one =>
      cases huj : u j <;> simp
    | top =>
      cases huj : u j <;> simp; norm_num
    | e b =>
      cases huj : u j with
      | one | top | e _ => simp
      | f c =>
        simp only [BasisH.mulCoeff_e_f_top, BasisH.mulCoeff_f_e_top, BasisH.mulCoeff_e_e,
          BasisH.mulCoeff_f_f, BasisH.mulCoeff_one_left, BasisH.mulCoeff_top_e,
          BasisH.mulCoeff_top_f, BasisH.deg_one, BasisH.deg_top,
          BasisH.deg_e, BasisH.deg_f, zero_mul, pow_zero, mul_one, mul_zero, zero_add]
        by_cases hbc : b = c
        · subst hbc; rw [Finset.sum_eq_single b] <;> simp_all
        · rw [ite_eq_right hbc]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases hab : a = b <;> simp_all
    | f b =>
      cases huj : u j with
      | one | top | f _ => simp
      | e c =>
        simp only [BasisH.mulCoeff_e_f_top, BasisH.mulCoeff_f_e_top, BasisH.mulCoeff_e_e,
          BasisH.mulCoeff_f_f, BasisH.mulCoeff_one_left, BasisH.mulCoeff_top_e,
          BasisH.mulCoeff_top_f, BasisH.deg_one, BasisH.deg_top,
          BasisH.deg_e, BasisH.deg_f, zero_mul, pow_zero, mul_one, mul_zero, zero_add]
        by_cases hbc : b = c
        · subst hbc; rw [Finset.sum_eq_single b] <;> simp_all
        · rw [ite_eq_right hbc]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases hab : a = b <;> simp_all
  · simp_rw [ite_eq_right hall, ite_eq_right (mt hcond.mpr hall)]
    simp

end CurvePowerCohom

end AlgebraicGeometry.BrillNoetherModuli
