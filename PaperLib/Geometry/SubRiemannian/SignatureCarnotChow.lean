module

public import PaperLib.Geometry.SubRiemannian.SignatureCarnotGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Constructive Rashevsky–Chow Factorization, Ball–Box Bounds, and Horizontal Frame

This module develops the constructive algebraic Rashevsky–Chow factorization, uniform bounded
generation, homogeneous Ball–Box scaling, left-invariant horizontal orthonormal frame, and
horizontal ODE invariance on `TruncatedTensor ℝ ι N` and `shuffleUnitsSubgroup ℝ ι N`:

1. **Homogeneous left-nested bracket span of `freeNilpotentLie ℝ ι N`**:
   proves via the Jacobi identity that left-nested Lie brackets of standard level-`1` basis vectors
   span `freeNilpotentLie ℝ ι N` homogeneously at every degree `1 ≤ m ≤ N`.
2. **Constructive elementary Rashevsky–Chow and Ball–Box bounds**:
   using only the nilpotent BCH congruences from `NilpotentExp.lean`, Carnot dilations
   `TruncatedTensor.carnotDilate`, and a finite homogeneous bracket basis, proves uniform bounded
   exponential factorization on closed balls
   (`TruncatedTensor.exists_bounded_list_exp_eq_of_mem_closedBall`), qualitative Rashevsky–Chow
   factorization (`TruncatedTensor.exists_list_exp_eq_of_hasShuffleRelations`), and homogeneous
   Ball–Box scaling (`TruncatedTensor.exists_scaled_list_exp_eq_of_hasShuffleRelations`).
3. **Left-invariant horizontal frame and ODE invariance**:
   defines `TruncatedTensor.sigFrameField` and `TruncatedTensor.sigHorizSubmodule`, proving linear
   expansion (`TruncatedTensor.sum_smul_sigFrameField_eq`), injectivity at units
   (`TruncatedTensor.inj_mul_inclEuclideanCLM`), linear independence, unit-point Frobenius
   orthonormality, left-invariance, and shuffle-locus invariance along horizontal differentiable
   curves (`TruncatedTensor.hasShuffleRelations_of_hasDerivAt_mul_inclEuclideanCLM`).
4. **Concrete non-vacuity and non-abelian witnesses**:
   constructs `TruncatedTensor.reeWitnessReal` in `TruncatedTensor ℝ (Fin 2) 2`, verifying
   membership in `shuffleUnitsSubgroup ℝ (Fin 2) 2`, nontrivial Carnot scaling, and orthonormal
   horizontal frame vectors with non-vanishing commutator.

## Main declarations

- `TruncatedTensor.exists_bounded_list_exp_eq_of_mem_closedBall`,
  `TruncatedTensor.exists_list_exp_eq_of_hasShuffleRelations`,
  `TruncatedTensor.exists_list_exp_eq_of_mem_shuffleUnitsSubgroup`,
  `TruncatedTensor.exists_scaled_list_exp_eq_of_hasShuffleRelations`.
- `TruncatedTensor.sigFrameField`, `TruncatedTensor.sigFrameField_def`,
  `TruncatedTensor.sigFrameField_mul_left`, `TruncatedTensor.sum_smul_sigFrameField_eq`,
  `TruncatedTensor.inj_mul_inclEuclideanCLM`, `TruncatedTensor.linearIndependent_sigFrameField`,
  `TruncatedTensor.inner_sigFrameField_one`, `TruncatedTensor.norm_sigFrameField_one`,
  `TruncatedTensor.contDiff_sigFrameField`, `TruncatedTensor.sigHorizSubmodule`,
  `TruncatedTensor.mem_sigHorizSubmodule_iff`,
  `TruncatedTensor.sigHorizSubmodule_eq_span_sigFrameField`,
  `TruncatedTensor.hasShuffleRelations_of_hasDerivAt_mul_inclEuclideanCLM`.
- `TruncatedTensor.reeWitnessReal`, `TruncatedTensor.hasShuffleRelations_reeWitnessReal`,
  `TruncatedTensor.reeWitnessReal_mem_shuffleUnits_and_carnotDilate_ne`,
  `TruncatedTensor.sigFrameField_one_orthonormal_witness`.
-/

@[expose] public section

namespace TruncatedTensor

open scoped ContDiff InnerProductSpace

/-! ### 1. Homogeneous left-nested bracket span of `freeNilpotentLie` -/

section LeftBracketSpan

attribute [local instance 100] LieRing.ofAssociativeRing

private def homogSubmodule (ι : Type*) (N m : ℕ) : Submodule ℝ (TruncatedTensor ℝ ι N) where
  carrier := { X | ∀ j : Fin (N + 1), j.val ≠ m → X.coeff j = 0 }
  zero_mem' _ _ := rfl
  add_mem' hX hY j hj := by ext w; simp [hX j hj, hY j hj]
  smul_mem' c X hX j hj := by ext w; simp [hX j hj]

private lemma mul_mem_homogSubmodule {ι : Type*} {N r s : ℕ} {X Y : TruncatedTensor ℝ ι N}
    (hX : X ∈ homogSubmodule ι N r) (hY : Y ∈ homogSubmodule ι N s) :
    X * Y ∈ homogSubmodule ι N (r + s) := by
  intro j hj
  ext w
  rw [coeff_mul, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases har : a.val = r
  · have hjs : j.val - a.val ≠ s := by omega
    have hy0 := congrFun (hY ⟨j.val - a.val, by omega⟩ hjs)
      (Fin.subword a.val (j.val - a.val) (by omega) w)
    simp [hy0]
  · have hx0 := congrFun (hX ⟨a.val, by omega⟩ har) (Fin.take a.val (by omega) w)
    simp [hx0]

private lemma lie_mem_homogSubmodule {ι : Type*} {N r s : ℕ} {X Y : TruncatedTensor ℝ ι N}
    (hX : X ∈ homogSubmodule ι N r) (hY : Y ∈ homogSubmodule ι N s) :
    ⁅X, Y⁆ ∈ homogSubmodule ι N (r + s) := by
  rw [LieRing.of_associative_ring_bracket]
  exact (homogSubmodule ι N (r + s)).sub_mem (mul_mem_homogSubmodule hX hY)
    (by rw [add_comm]; exact mul_mem_homogSubmodule hY hX)

private lemma inclLinearMap_mem_homogSubmodule {ι : Type*} {N : ℕ} (v : ι → ℝ) :
    inclLinearMap ℝ ι N v ∈ homogSubmodule ι N 1 := by
  intro j hj
  ext w
  simp [coeff_inclLinearMap, hj]

private lemma homogSubmodule_le_truncTailIdeal {ι : Type*} {N m : ℕ} :
    (homogSubmodule ι N m : Set (TruncatedTensor ℝ ι N)) ⊆
      (truncTailIdeal ℝ ι N m : Set (TruncatedTensor ℝ ι N)) :=
  fun _ hX j hj ↦ hX j (by omega)

private lemma levelPart_eq_self_of_mem_homogSubmodule {ι : Type*} {N m : ℕ}
    {X : TruncatedTensor ℝ ι N} (hX : X ∈ homogSubmodule ι N m) :
    levelPart m X = X := by
  ext j w
  by_cases hj : j.val = m
  · simp [hj]
  · rw [coeff_levelPart, ite_eq_right (fun h ↦ absurd h hj), congrFun (hX j hj) w, Pi.zero_apply]

private lemma levelPart_eq_zero_of_mem_homogSubmodule {ι : Type*} {N m d : ℕ} (hmd : m ≠ d)
    {X : TruncatedTensor ℝ ι N} (hX : X ∈ homogSubmodule ι N d) :
    levelPart m X = 0 := by
  ext j w
  by_cases hj : j.val = m
  · rw [coeff_levelPart, ite_eq_left hj, congrFun (hX j (by omega)) w, coeff_zero, Pi.zero_apply]
  · simp [hj]

private lemma carnotDilate_eq_smul_of_mem_homogSubmodule {ι : Type*} {N m : ℕ} (r : ℝ)
    {X : TruncatedTensor ℝ ι N} (hX : X ∈ homogSubmodule ι N m) :
    carnotDilate r X = r ^ m • X := by
  ext j w
  by_cases hj : j.val = m
  · subst hj; simp
  · rw [coeff_carnotDilate, coeff_smul, smul_eq_mul, congrFun (hX j hj) w, Pi.zero_apply,
      mul_zero, mul_zero]

private noncomputable def basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (i : ι) :
    TruncatedTensor ℝ ι N :=
  inclEuclideanCLM ι N (EuclideanSpace.single i 1)

private lemma basisVec_mem_freeNilpotentLie {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) :
    basisVec N i ∈ freeNilpotentLie ℝ ι N :=
  inclLinearMap_mem_freeNilpotentLie _

private lemma basisVec_mem_homogSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) :
    basisVec N i ∈ homogSubmodule ι N 1 :=
  inclLinearMap_mem_homogSubmodule _

private noncomputable def leftBracketAux {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) : List ι → TruncatedTensor ℝ ι N
  | [] => X
  | b :: w => leftBracketAux ⁅X, basisVec N b⁆ w

private noncomputable def leftBracket {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) :
    List ι → TruncatedTensor ℝ ι N
  | [] => 0
  | a :: w => leftBracketAux (basisVec N a) w

private lemma leftBracketAux_append {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) (w₁ w₂ : List ι) :
    leftBracketAux X (w₁ ++ w₂) = leftBracketAux (leftBracketAux X w₁) w₂ := by
  induction w₁ generalizing X with
  | nil => rfl
  | cons b w₁ ih => simpa [leftBracketAux] using ih ⁅X, basisVec N b⁆

private lemma leftBracketAux_bracket_basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (X : TruncatedTensor ℝ ι N) (w : List ι) (a : ι) :
    ⁅leftBracketAux X w, basisVec N a⁆ = leftBracketAux X (w ++ [a]) := by
  rw [leftBracketAux_append, leftBracketAux, leftBracketAux]

private lemma leftBracket_append_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {w : List ι} (hw : w ≠ []) (a : ι) :
    leftBracket N (w ++ [a]) = ⁅leftBracket N w, basisVec N a⁆ := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w' =>
    rw [List.cons_append, leftBracket, leftBracket, leftBracketAux_bracket_basisVec]

private lemma leftBracketAux_mem_homogSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {r : ℕ} {X : TruncatedTensor ℝ ι N} (hX : X ∈ homogSubmodule ι N r) (w : List ι) :
    leftBracketAux X w ∈ homogSubmodule ι N (r + w.length) := by
  induction w generalizing r X with
  | nil => simpa [leftBracketAux] using hX
  | cons b w ih =>
    simpa [leftBracketAux, Nat.add_assoc, Nat.add_comm 1 w.length] using
      ih (lie_mem_homogSubmodule hX (basisVec_mem_homogSubmodule b))

private lemma leftBracket_mem_homogSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (w : List ι) :
    leftBracket N w ∈ homogSubmodule ι N w.length := by
  cases w with
  | nil => exact (homogSubmodule ι N 0).zero_mem
  | cons a w' =>
    simpa [leftBracket, Nat.add_comm 1 w'.length] using
      leftBracketAux_mem_homogSubmodule (basisVec_mem_homogSubmodule a) w'

private lemma leftBracketAux_mem_freeNilpotentLie {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {X : TruncatedTensor ℝ ι N} (hX : X ∈ freeNilpotentLie ℝ ι N) (w : List ι) :
    leftBracketAux X w ∈ freeNilpotentLie ℝ ι N := by
  induction w generalizing X with
  | nil => exact hX
  | cons b w ih =>
    rw [leftBracketAux]
    exact ih ((freeNilpotentLie ℝ ι N).lie_mem hX (basisVec_mem_freeNilpotentLie b))

private lemma leftBracket_mem_freeNilpotentLie {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (w : List ι) :
    leftBracket N w ∈ freeNilpotentLie ℝ ι N := by
  cases w with
  | nil => exact (freeNilpotentLie ℝ ι N).zero_mem
  | cons a w' => exact leftBracketAux_mem_freeNilpotentLie (basisVec_mem_freeNilpotentLie a) w'

private lemma leftBracket_span_eq_freeNilpotentLie (ι : Type*) [Fintype ι] [DecidableEq ι]
    (N : ℕ) :
    Submodule.span ℝ (Set.range (leftBracket (ι := ι) N)) =
      (freeNilpotentLie ℝ ι N).toSubmodule := by
  let L := Submodule.span ℝ (Set.range (leftBracket (ι := ι) N))
  have hlie : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L := by
    intro X hX Y hY
    induction hX using Submodule.span_induction generalizing Y with
    | mem x hx =>
      rcases hx with ⟨u, rfl⟩
      induction hY using Submodule.span_induction generalizing u with
      | mem y hy =>
        rcases hy with ⟨v, rfl⟩
        induction hu : u.length using Nat.strong_induction_on generalizing u v with
        | ind n ih =>
          cases u with
          | nil => simp [leftBracket, L.zero_mem]
          | cons a u' =>
            cases hu_empty : u' with
            | nil =>
              cases v with
              | nil => simp [leftBracket, L.zero_mem]
              | cons b v' =>
                rw [← lie_skew, show leftBracket N [a] = basisVec N a from rfl,
                  leftBracket, leftBracketAux_bracket_basisVec]
                exact L.neg_mem (Submodule.subset_span ⟨b :: (v' ++ [a]), rfl⟩)
            | cons c u'' =>
              have hne : (a :: c :: u'').dropLast ≠ [] := by simp
              have heq : leftBracket N (a :: c :: u'') =
                  ⁅leftBracket N ((a :: c :: u'').dropLast),
                    basisVec N ((a :: c :: u'').getLast (List.cons_ne_nil _ _))⁆ := by
                have hdrop := List.dropLast_append_getLast (List.cons_ne_nil a (c :: u''))
                conv_lhs => rw [← hdrop]
                exact leftBracket_append_singleton hne _
              rw [heq]
              have hjac : ⁅⁅leftBracket N ((a :: c :: u'').dropLast),
                    basisVec N ((a :: c :: u'').getLast (List.cons_ne_nil _ _))⁆,
                    leftBracket N v⁆ =
                  ⁅leftBracket N ((a :: c :: u'').dropLast),
                    ⁅basisVec N ((a :: c :: u'').getLast (List.cons_ne_nil _ _)),
                      leftBracket N v⁆⁆ -
                  ⁅basisVec N ((a :: c :: u'').getLast (List.cons_ne_nil _ _)),
                    ⁅leftBracket N ((a :: c :: u'').dropLast), leftBracket N v⁆⁆ := by
                rw [lie_lie]
              rw [hjac]
              have hlen1 : ((a :: c :: u'').dropLast).length < n := by
                simp only [← hu, hu_empty, List.length_dropLast, List.length_cons]
                omega
              have hbr1 : ⁅basisVec N ((a :: c :: u'').getLast (List.cons_ne_nil _ _)),
                  leftBracket N v⁆ ∈ L := by
                cases v with
                | nil => simp [leftBracket, L.zero_mem]
                | cons b v' =>
                  rw [← lie_skew, leftBracket, leftBracketAux_bracket_basisVec]
                  exact L.neg_mem (Submodule.subset_span ⟨b :: (v' ++ [_]), rfl⟩)
              have hbr2 : ⁅leftBracket N ((a :: c :: u'').dropLast), leftBracket N v⁆ ∈ L :=
                ih _ hlen1 ((a :: c :: u'').dropLast) v rfl
              have hA : ∀ z ∈ L, ⁅leftBracket N ((a :: c :: u'').dropLast), z⁆ ∈ L := by
                intro z hz
                induction hz using Submodule.span_induction with
                | mem w' hw' =>
                  rcases hw' with ⟨w'', rfl⟩
                  exact ih _ hlen1 ((a :: c :: u'').dropLast) w'' rfl
                | zero => simp [L.zero_mem]
                | add z₁ z₂ _ _ hz₁ hz₂ => rw [lie_add]; exact L.add_mem hz₁ hz₂
                | smul r z₁ _ hz₁ => rw [lie_smul]; exact L.smul_mem r hz₁
              have hB : ∀ z ∈ L,
                  ⁅basisVec N ((a :: c :: u'').getLast (List.cons_ne_nil _ _)), z⁆ ∈ L := by
                intro z hz
                induction hz using Submodule.span_induction with
                | mem w' hw' =>
                  rcases hw' with ⟨w'', rfl⟩
                  cases w'' with
                  | nil => simp [leftBracket, L.zero_mem]
                  | cons b w''' =>
                    rw [← lie_skew, leftBracket, leftBracketAux_bracket_basisVec]
                    exact L.neg_mem (Submodule.subset_span ⟨b :: (w''' ++ [_]), rfl⟩)
                | zero => simp [L.zero_mem]
                | add z₁ z₂ _ _ hz₁ hz₂ => rw [lie_add]; exact L.add_mem hz₁ hz₂
                | smul r z₁ _ hz₁ => rw [lie_smul]; exact L.smul_mem r hz₁
              exact L.sub_mem (hA _ hbr1) (hB _ hbr2)
      | zero => simp [L.zero_mem]
      | add y₁ y₂ _ _ hy₁ hy₂ =>
        rw [lie_add]
        exact L.add_mem (hy₁ u) (hy₂ u)
      | smul r y₁ _ hy₁ =>
        rw [lie_smul]
        exact L.smul_mem r (hy₁ u)
    | zero => simp [L.zero_mem]
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_lie]; exact L.add_mem (hx₁ Y hY) (hx₂ Y hY)
    | smul r x₁ _ hx₁ => rw [smul_lie]; exact L.smul_mem r (hx₁ Y hY)
  let K : LieSubalgebra ℝ (TruncatedTensor ℝ ι N) :=
    { L with lie_mem' := fun hx hy ↦ hlie _ hx _ hy }
  have hle1 : freeNilpotentLie ℝ ι N ≤ K := by
    rw [freeNilpotentLie_le]
    intro v
    have hv : inclLinearMap ℝ ι N v = ∑ i : ι, v i • basisVec N i := by
      ext j w
      by_cases hj : j.val = 1
      · simp only [coeff_inclLinearMap, hj, ↓reduceDIte, coeff_sum, coeff_smul, smul_eq_mul,
          basisVec, inclEuclideanCLM_apply]
        rw [Finset.sum_eq_single (w ⟨0, by omega⟩)]
        · simp
        · intro i _ hi
          simp [hi.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [coeff_inclLinearMap, hj, ↓reduceDIte, coeff_sum, coeff_smul, smul_eq_mul,
          basisVec, inclEuclideanCLM_apply]
        symm
        exact Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hv]
    exact K.sum_mem fun i _ ↦ K.smul_mem (v i) (Submodule.subset_span ⟨[i], rfl⟩)
  have hle2 : L ≤ (freeNilpotentLie ℝ ι N).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact leftBracket_mem_freeNilpotentLie N w
  exact le_antisymm hle2 hle1

private lemma levelPart_mem_span_leftBracket_of_mem_freeNilpotentLie
    {ι : Type*} [Fintype ι] [DecidableEq ι] (N m : ℕ)
    {X : TruncatedTensor ℝ ι N} (hX : X ∈ freeNilpotentLie ℝ ι N) :
    levelPart m X ∈
      Submodule.span ℝ (Set.range fun u : Fin m → ι ↦ leftBracket N (List.ofFn u)) := by
  let V := Submodule.span ℝ (Set.range fun u : Fin m → ι ↦ leftBracket N (List.ofFn u))
  have hX_span : X ∈ Submodule.span ℝ (Set.range (leftBracket (ι := ι) N)) := by
    rw [leftBracket_span_eq_freeNilpotentLie]
    exact hX
  clear hX
  induction hX_span using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, rfl⟩
    by_cases hw : w.length = m
    · rw [levelPart_eq_self_of_mem_homogSubmodule (hw ▸ leftBracket_mem_homogSubmodule N w)]
      exact Submodule.subset_span
        ⟨fun r : Fin m ↦ w[r.val]'(by omega), by
          dsimp only
          congr 1
          refine List.ext_getElem (by simp [hw]) fun i hi1 hi2 ↦ ?_
          simp only [List.getElem_ofFn]⟩
    · rw [levelPart_eq_zero_of_mem_homogSubmodule (Ne.symm hw) (leftBracket_mem_homogSubmodule N w)]
      exact V.zero_mem
  | zero =>
    rw [show levelPart m (0 : TruncatedTensor ℝ ι N) = 0 by ext j w; simp]
    exact V.zero_mem
  | add _ _ _ _ hx hy =>
    rw [levelPart_add]
    exact V.add_mem hx hy
  | smul c _ _ hx =>
    rw [levelPart_smul]
    exact V.smul_mem c hx

end LeftBracketSpan

/-! ### 2. Constructive elementary Rashevsky–Chow and uniform Ball–Box bounds -/

section ConstructiveChow

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def prodExp {ι : Type*} [Fintype ι] {N : ℕ}
    (vs : List (EuclideanSpace ℝ ι)) : TruncatedTensor ℝ ι N :=
  (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod

private lemma prodExp_cons {ι : Type*} [Fintype ι] {N : ℕ} (v : EuclideanSpace ℝ ι)
    (vs : List (EuclideanSpace ℝ ι)) :
    prodExp (N := N) (v :: vs) = IsNilpotent.exp (inclEuclideanCLM ι N v) * prodExp vs := by
  simp [prodExp]

private lemma prodExp_append {ι : Type*} [Fintype ι] {N : ℕ}
    (vs₁ vs₂ : List (EuclideanSpace ℝ ι)) :
    prodExp (ι := ι) (N := N) (vs₁ ++ vs₂) = prodExp vs₁ * prodExp vs₂ := by
  simp [prodExp]

private lemma hasShuffleRelations_prodExp {ι : Type*} [Fintype ι] {N : ℕ}
    (vs : List (EuclideanSpace ℝ ι)) :
    (prodExp (ι := ι) (N := N) vs).HasShuffleRelations := by
  induction vs with
  | nil => exact hasShuffleRelations_one
  | cons v vs ih =>
    rw [prodExp_cons]
    exact (hasShuffleRelations_exp_inclLinearMap _).mul ih

private def revNeg {ι : Type*} (vs : List (EuclideanSpace ℝ ι)) : List (EuclideanSpace ℝ ι) :=
  (vs.map Neg.neg).reverse

private lemma revNeg_length {ι : Type*} (vs : List (EuclideanSpace ℝ ι)) :
    (revNeg vs).length = vs.length := by
  simp [revNeg]

private lemma revNeg_sum_norm {ι : Type*} [Fintype ι] (vs : List (EuclideanSpace ℝ ι)) :
    ((revNeg vs).map norm).sum = (vs.map norm).sum := by
  simp [revNeg, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]

private lemma revNeg_append {ι : Type*} (vs₁ vs₂ : List (EuclideanSpace ℝ ι)) :
    revNeg (vs₁ ++ vs₂) = revNeg vs₂ ++ revNeg vs₁ := by
  simp [revNeg]

private lemma prodExp_mul_revNeg {ι : Type*} [Fintype ι] {N : ℕ}
    (vs : List (EuclideanSpace ℝ ι)) :
    prodExp (ι := ι) (N := N) vs * prodExp (revNeg vs) = 1 := by
  induction vs with
  | nil => simp [revNeg, prodExp]
  | cons v vs ih =>
    rw [prodExp_cons, show revNeg (v :: vs) = revNeg vs ++ [-v] by simp [revNeg],
      prodExp_append, ← mul_assoc, mul_assoc (IsNilpotent.exp _), ih, mul_one]
    simp only [prodExp, List.map_singleton, List.prod_singleton, map_neg]
    exact exp_mul_exp_neg (inclLinearMap_mem_augIdeal _)

private lemma prodExp_revNeg_mul {ι : Type*} [Fintype ι] {N : ℕ}
    (vs : List (EuclideanSpace ℝ ι)) :
    prodExp (ι := ι) (N := N) (revNeg vs) * prodExp vs = 1 := by
  induction vs with
  | nil => simp [revNeg, prodExp]
  | cons v vs ih =>
    rw [prodExp_cons, show revNeg (v :: vs) = revNeg vs ++ [-v] by simp [revNeg],
      prodExp_append, mul_assoc, ← mul_assoc (prodExp [-v])]
    have h1 : prodExp (ι := ι) (N := N) [-v] * IsNilpotent.exp (inclEuclideanCLM ι N v) = 1 := by
      simp only [prodExp, List.map_singleton, List.prod_singleton, map_neg]
      exact exp_neg_mul_exp (inclLinearMap_mem_augIdeal _)
    rw [h1, one_mul, ih]

private lemma carnotDilate_prodExp {ι : Type*} [Fintype ι] {N : ℕ} (r : ℝ)
    (vs : List (EuclideanSpace ℝ ι)) :
    carnotDilate r (prodExp (ι := ι) (N := N) vs) = prodExp (vs.map (r • ·)) := by
  induction vs with
  | nil => simp [prodExp]
  | cons v vs ih =>
    have hv_aug : inclEuclideanCLM ι N v ∈ augIdeal ℝ ι N := inclLinearMap_mem_augIdeal _
    rw [prodExp_cons, carnotDilate_mul, carnotDilate_exp r hv_aug,
      carnotDilate_inclEuclideanCLM, ih, List.map_cons, prodExp_cons]

private lemma commutator_prod_mem_truncTailIdeal {ι : Type*} [Fintype ι] {N r : ℕ}
    (hr : 1 ≤ r) {X P Q : TruncatedTensor ℝ ι N} {w : EuclideanSpace ℝ ι}
    (hX : X ∈ truncTailIdeal ℝ ι N r)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hPA : P - IsNilpotent.exp X ∈ truncTailIdeal ℝ ι N (r + 1)) :
    P * IsNilpotent.exp (inclEuclideanCLM ι N w) * Q *
        IsNilpotent.exp (inclEuclideanCLM ι N (-w)) -
      IsNilpotent.exp (X * inclEuclideanCLM ι N w - inclEuclideanCLM ι N w * X) ∈
      truncTailIdeal ℝ ι N (r + 2) := by
  set Y := inclEuclideanCLM ι N w
  have hY : Y ∈ truncTailIdeal ℝ ι N 1 := inclLinearMap_mem_augIdeal _
  have hX_aug : X ∈ augIdeal ℝ ι N := truncTailIdeal_mono hr hX
  set A := IsNilpotent.exp X
  set A_inv := IsNilpotent.exp (-X)
  set B := IsNilpotent.exp Y
  set B_inv := IsNilpotent.exp (-Y)
  have hAA : A * A_inv = 1 := exp_mul_exp_neg hX_aug
  have hQA : Q - A_inv ∈ truncTailIdeal ℝ ι N (r + 1) := by
    have heq : Q - A_inv = Q * (-(P - A)) * A_inv := by
      calc
        Q - A_inv = Q * (A * A_inv) - (Q * P) * A_inv := by rw [hAA, mul_one, hQP, one_mul]
        _ = (Q * A - Q * P) * A_inv := by rw [sub_mul, mul_assoc, mul_assoc]
        _ = Q * (A - P) * A_inv := by rw [mul_sub]
        _ = Q * (-(P - A)) * A_inv := by rw [neg_sub]
    rw [heq]
    exact Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ ((truncTailIdeal ℝ ι N (r + 1)).neg_mem hPA))
  have hB1 : B - 1 ∈ truncTailIdeal ℝ ι N 1 := exp_sub_one_mem_augIdeal hY
  have hPBQ : P * B * Q - A * B * A_inv ∈ truncTailIdeal ℝ ι N (r + 2) := by
    have heq : P * B * Q - A * B * A_inv =
        (P - A) * (B - 1) * Q + A * ((B - 1) * (Q - A_inv)) := by
      calc
        P * B * Q - A * B * A_inv
            = (P * B * Q - P * Q) - (A * B * A_inv - A * A_inv) := by
          rw [hPQ, hAA]
          abel
        _ = P * (B - 1) * Q - A * (B - 1) * A_inv := by
          simp only [mul_sub, sub_mul, mul_one]
        _ = (P - A) * (B - 1) * Q + A * ((B - 1) * (Q - A_inv)) := by
          simp only [sub_mul, mul_sub, mul_assoc]
          abel
    rw [heq]
    have ht1 : (P - A) * (B - 1) * Q ∈ truncTailIdeal ℝ ι N (r + 2) := by
      refine Ideal.mul_mem_right _ _ ?_
      rw [show r + 2 = (r + 1) + 1 by omega]
      exact mul_mem_truncTailIdeal hPA hB1
    have ht2 : A * ((B - 1) * (Q - A_inv)) ∈ truncTailIdeal ℝ ι N (r + 2) := by
      refine Ideal.mul_mem_left _ _ ?_
      rw [show r + 2 = 1 + (r + 1) by omega]
      exact mul_mem_truncTailIdeal hB1 hQA
    exact (truncTailIdeal ℝ ι N (r + 2)).add_mem ht1 ht2
  have hPBQB : P * B * Q * B_inv - A * B * A_inv * B_inv ∈ truncTailIdeal ℝ ι N (r + 2) := by
    have heq : P * B * Q * B_inv - A * B * A_inv * B_inv = (P * B * Q - A * B * A_inv) * B_inv :=
      (sub_mul _ _ _).symm
    rw [heq]
    exact Ideal.mul_mem_right _ _ hPBQ
  have hcomm := exp_commutator_mem_truncTailIdeal hr (le_refl 1) hX hY
  rw [show r + 1 + 1 = r + 2 by omega] at hcomm
  have hquad := truncTailIdeal_mono (by omega : r + 2 ≤ 2 * (r + 1))
    (exp_sub_one_add_mem_truncTailIdeal (by omega : 1 ≤ r + 1)
      (commutator_mem_truncTailIdeal hX hY))
  have htotal : P * B * Q * B_inv - IsNilpotent.exp (X * Y - Y * X) =
      (P * B * Q * B_inv - A * B * A_inv * B_inv) +
        (A * B * A_inv * B_inv - (1 + (X * Y - Y * X))) -
        (IsNilpotent.exp (X * Y - Y * X) - (1 + (X * Y - Y * X))) := by
    abel
  have hnegY : inclEuclideanCLM ι N (-w) = -Y := map_neg _ _
  rw [hnegY]
  change P * B * Q * B_inv - IsNilpotent.exp (X * Y - Y * X) ∈ truncTailIdeal ℝ ι N (r + 2)
  rw [htotal]
  exact (truncTailIdeal ℝ ι N (r + 2)).sub_mem
    ((truncTailIdeal ℝ ι N (r + 2)).add_mem hPBQB hcomm) hquad

private lemma exists_list_approx_leftBracket_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} :
    ∀ (k : ℕ) (u : Fin (k + 1) → ι) {c : ℝ}, |c| ≤ 1 →
      ∃ vs : List (EuclideanSpace ℝ ι),
        vs.length ≤ 4 ^ (k + 1) ∧
        (∀ v ∈ vs, ‖v‖ ≤ 1) ∧
        prodExp vs - IsNilpotent.exp (c • leftBracket N (List.ofFn u)) ∈
          truncTailIdeal ℝ ι N (k + 2)
  | 0, u, c, hc => by
    refine ⟨[c • EuclideanSpace.single (u 0) 1], by simp, fun v hv ↦ ?_, ?_⟩
    · simp only [List.mem_singleton] at hv
      subst hv
      rw [norm_smul, Real.norm_eq_abs,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)).norm_eq_one, mul_one]
      exact hc
    · have hbr : leftBracket N (List.ofFn u) = basisVec N (u 0) := by
        rw [List.ofFn_succ, List.ofFn_zero, leftBracket, leftBracketAux]
      rw [hbr, basisVec, ← map_smul]
      simp [prodExp]
  | k + 1, u, c, hc => by
    let u' : Fin (k + 1) → ι := fun i ↦ u i.castSucc
    let a : ι := u (Fin.last (k + 1))
    obtain ⟨vs', hlen', hnorm', hdiff'⟩ := exists_list_approx_leftBracket_of_abs_le_one k u' hc
    let e_a : EuclideanSpace ℝ ι := EuclideanSpace.single a 1
    let vs : List (EuclideanSpace ℝ ι) := vs' ++ [e_a] ++ revNeg vs' ++ [-e_a]
    refine ⟨vs, ?_, ?_, ?_⟩
    · simp only [vs, List.length_append, List.length_singleton, revNeg_length]
      have hpow : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      have hpos : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    · intro v hv
      simp only [vs, List.mem_append, List.mem_singleton, revNeg, List.mem_reverse,
        List.mem_map] at hv
      rcases hv with (((hv' | rfl) | ⟨w, hw, rfl⟩) | rfl)
      · exact hnorm' v hv'
      · simp [e_a, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)).norm_eq_one]
      · simpa [norm_neg] using hnorm' w hw
      · simp [e_a, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)).norm_eq_one]
    · have hofFn : List.ofFn u = List.ofFn u' ++ [a] := by
        rw [List.ofFn_succ', List.concat_eq_append]
      have hbr : leftBracket N (List.ofFn u) =
          ⁅leftBracket N (List.ofFn u'), basisVec N a⁆ := by
        rw [hofFn]
        exact leftBracket_append_singleton (by simp) a
      have hX_mem : c • leftBracket N (List.ofFn u') ∈ truncTailIdeal ℝ ι N (k + 1) := by
        refine smul_mem_truncTailIdeal c (homogSubmodule_le_truncTailIdeal ?_)
        simpa [List.length_ofFn] using leftBracket_mem_homogSubmodule N (List.ofFn u')
      have hcomm := commutator_prod_mem_truncTailIdeal (r := k + 1) (N := N) (by omega)
        (w := e_a) hX_mem (prodExp_mul_revNeg vs') (prodExp_revNeg_mul vs') hdiff'
      have hprod : prodExp (N := N) vs =
          prodExp vs' * IsNilpotent.exp (inclEuclideanCLM ι N e_a) * prodExp (revNeg vs') *
            IsNilpotent.exp (inclEuclideanCLM ι N (-e_a)) := by
        dsimp only [vs]
        rw [prodExp_append, prodExp_append, prodExp_append]
        simp only [prodExp, List.map_singleton, List.prod_singleton]
      have hlie : c • leftBracket N (List.ofFn u) =
          (c • leftBracket N (List.ofFn u')) * inclEuclideanCLM ι N e_a -
            inclEuclideanCLM ι N e_a * (c • leftBracket N (List.ofFn u')) := by
        rw [hbr, LieRing.of_associative_ring_bracket, smul_sub, smul_mul_assoc,
          Algebra.mul_smul_comm]
        rfl
      rwa [← hprod, ← hlie] at hcomm

private lemma exists_list_approx_leftBracket {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (k : ℕ) (u : Fin (k + 1) → ι) (c : ℝ) :
    ∃ vs : List (EuclideanSpace ℝ ι),
      vs.length ≤ 4 ^ (k + 1) ∧
      (∀ v ∈ vs, ‖v‖ ≤ |c| ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ∧
      prodExp vs - IsNilpotent.exp (c • leftBracket N (List.ofFn u)) ∈
        truncTailIdeal ℝ ι N (k + 2) := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨[], by simp, fun _ h ↦ by simp at h, by simp [prodExp]⟩
  · let s : ℝ := if 0 < c then 1 else -1
    let r : ℝ := |c| ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
    have hs_abs : |s| ≤ 1 := by
      dsimp [s]; split_ifs <;> norm_num
    have hsr : s * r ^ (k + 1) = c := by
      have hr_pow : r ^ (k + 1) = |c| := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
          one_div_mul_cancel (by positivity), Real.rpow_one]
      rw [hr_pow]
      dsimp [s]
      split_ifs with hpos
      · rw [abs_of_pos hpos, one_mul]
      · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
        rw [abs_of_neg hneg]; ring
    obtain ⟨vs₁, hlen₁, hnorm₁, hdiff₁⟩ := exists_list_approx_leftBracket_of_abs_le_one (N := N)
      k u hs_abs
    refine ⟨vs₁.map (r • ·), by simpa using hlen₁, ?_, ?_⟩
    · intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨v₁, hv₁, rfl⟩
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
      exact mul_le_of_le_one_right hr0 (hnorm₁ v₁ hv₁)
    · have hdil := carnotDilate_mem_truncTailIdeal r hdiff₁
      have hX_aug : s • leftBracket N (List.ofFn u) ∈ augIdeal ℝ ι N :=
        smul_mem_truncTailIdeal s (mem_augIdeal_of_mem_freeNilpotentLie
          (leftBracket_mem_freeNilpotentLie N _))
      have hX_dil : carnotDilate r (s • leftBracket N (List.ofFn u)) =
          c • leftBracket N (List.ofFn u) := by
        have hhom : leftBracket N (List.ofFn u) ∈ homogSubmodule ι N (k + 1) := by
          simpa [List.length_ofFn] using leftBracket_mem_homogSubmodule N (List.ofFn u)
        rw [carnotDilate_smul, carnotDilate_eq_smul_of_mem_homogSubmodule r hhom, smul_smul, hsr]
      rw [carnotDilate_sub, carnotDilate_prodExp, carnotDilate_exp r hX_aug, hX_dil] at hdil
      exact hdil

private lemma list_sum_mem_truncTailIdeal {ι : Type*} {N m : ℕ}
    (L : List (TruncatedTensor ℝ ι N)) (hL : ∀ x ∈ L, x ∈ truncTailIdeal ℝ ι N m) :
    L.sum ∈ truncTailIdeal ℝ ι N m := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (truncTailIdeal ℝ ι N m).add_mem (hL x List.mem_cons_self)
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

private lemma prodExp_sum_approx {ι : Type*} [Fintype ι] {N m : ℕ} (hm : 1 ≤ m)
    (L : List (TruncatedTensor ℝ ι N × List (EuclideanSpace ℝ ι)))
    (hL : ∀ p ∈ L, p.1 ∈ truncTailIdeal ℝ ι N m ∧
      prodExp p.2 - IsNilpotent.exp p.1 ∈ truncTailIdeal ℝ ι N (m + 1)) :
    prodExp (L.flatMap Prod.snd) - IsNilpotent.exp (L.map Prod.fst).sum ∈
      truncTailIdeal ℝ ι N (m + 1) := by
  induction L with
  | nil => simp [prodExp]
  | cons p L' ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ∀ q ∈ L', q.1 ∈ truncTailIdeal ℝ ι N m ∧
        prodExp q.2 - IsNilpotent.exp q.1 ∈ truncTailIdeal ℝ ι N (m + 1) :=
      fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    have ih' := ih hL'
    have hY_mem : (L'.map Prod.fst).sum ∈ truncTailIdeal ℝ ι N m := by
      refine list_sum_mem_truncTailIdeal _ fun x hx ↦ ?_
      rw [List.mem_map] at hx
      rcases hx with ⟨q, hq, rfl⟩
      exact (hL' q hq).1
    rw [List.flatMap_cons, prodExp_append, List.map_cons, List.sum_cons]
    set P_X := prodExp (ι := ι) (N := N) p.2
    set P_Y := prodExp (ι := ι) (N := N) (L'.flatMap Prod.snd)
    set E_X := IsNilpotent.exp p.1
    set E_Y := IsNilpotent.exp (L'.map Prod.fst).sum
    have hmul : E_X * E_Y - IsNilpotent.exp (p.1 + (L'.map Prod.fst).sum) ∈
        truncTailIdeal ℝ ι N (m + 1) :=
      truncTailIdeal_mono (by omega : m + 1 ≤ m + m)
        (exp_mul_exp_sub_exp_add_mem_truncTailIdeal hm hm hp.1 hY_mem)
    have halg : P_X * P_Y - IsNilpotent.exp (p.1 + (L'.map Prod.fst).sum) =
        (P_X - E_X) * P_Y + E_X * (P_Y - E_Y) +
          (E_X * E_Y - IsNilpotent.exp (p.1 + (L'.map Prod.fst).sum)) := by
      simp only [sub_mul, mul_sub]
      abel
    rw [halg]
    exact (truncTailIdeal ℝ ι N (m + 1)).add_mem
      ((truncTailIdeal ℝ ι N (m + 1)).add_mem
        (Ideal.mul_mem_right _ _ hp.2) (Ideal.mul_mem_left _ _ ih'))
      hmul

private lemma norm_pow_le_trunc {ι : Type*} [Fintype ι] {N : ℕ} (X : TruncatedTensor ℝ ι N)
    (j : ℕ) :
    ‖X ^ j‖ ≤ (Real.sqrt (N + 1 : ℝ) * ‖X‖) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    refine (norm_mul_le (X ^ j) X).trans ?_
    calc
      Real.sqrt (N + 1 : ℝ) * ‖X ^ j‖ * ‖X‖
          = (Real.sqrt (N + 1 : ℝ) * ‖X‖) * ‖X ^ j‖ := by ring
      _ ≤ (Real.sqrt (N + 1 : ℝ) * ‖X‖) * (Real.sqrt (N + 1 : ℝ) * ‖X‖) ^ j :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (Real.sqrt (N + 1 : ℝ) * ‖X‖) ^ j * (Real.sqrt (N + 1 : ℝ) * ‖X‖) := by ring

private lemma norm_exp_le_of_mem_augIdeal {ι : Type*} [Fintype ι] {N : ℕ}
    {X : TruncatedTensor ℝ ι N} (hX : X ∈ augIdeal ℝ ι N) :
    ‖IsNilpotent.exp X‖ ≤
      ∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * ‖X‖) ^ j := by
  rw [← expPoly_eq_exp_of_mem_augIdeal hX, expPoly_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_trunc X j) (by positivity)

private lemma norm_log_le_of_levelZero_eq_one {ι : Type*} [Fintype ι] {N : ℕ}
    {S : TruncatedTensor ℝ ι N} (hS : S.levelZero = 1) :
    ‖IsNilpotent.log S‖ ≤
      ∑ j ∈ Finset.Ico 1 (N + 1), (j : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * (‖S‖ + 1)) ^ j := by
  rw [← logPoly_eq_log_of_levelZero_eq_one hS, logPoly_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg j), one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_pow_le_trunc (S - 1) j).trans ?_
  gcongr
  exact (norm_sub_le S 1).trans (by rw [norm_one_eq_one])

private lemma list_map_sum_le_real {α : Type*} (L : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ x ∈ L, f x ≤ B) : (L.map f).sum ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    exact (add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))).trans_eq (add_comm _ _)

private lemma norm_prodExp_le {ι : Type*} [Fintype ι] {N : ℕ} (vs : List (EuclideanSpace ℝ ι))
    {B : ℝ} (_hB : 0 ≤ B) (hv : ∀ v ∈ vs, ‖v‖ ≤ B) :
    ‖prodExp (ι := ι) (N := N) vs‖ ≤
      (max 1 (Real.sqrt (N + 1 : ℝ) *
        ∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * B) ^ j)) ^
        vs.length := by
  set C_exp := ∑ j ∈ Finset.range (N + 1),
    (j.factorial : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * B) ^ j
  set K := max 1 (Real.sqrt (N + 1 : ℝ) * C_exp)
  induction vs with
  | nil => simp [prodExp]
  | cons v vs ih =>
    rw [prodExp_cons, List.length_cons, pow_succ']
    have hv_norm : ‖v‖ ≤ B := hv v List.mem_cons_self
    have hnv : ‖inclEuclideanCLM ι N v‖ ≤ B := by
      have hle : ‖inclEuclideanCLM ι N v‖ ≤ ‖v‖ := by
        by_cases hN : 1 ≤ N
        · rw [norm_inclEuclideanCLM_eq hN]
        · have hN0 : N = 0 := by omega
          subst hN0
          have h0 : inclEuclideanCLM ι 0 v = 0 := by
            ext j w
            simp only [inclEuclideanCLM_apply, coeff_inclLinearMap, coeff_zero]
            rw [dite_eq_right (by omega)]
          rw [h0, norm_zero]
          exact norm_nonneg v
      exact hle.trans hv_norm
    have hexp : ‖IsNilpotent.exp (inclEuclideanCLM ι N v)‖ ≤ C_exp := by
      refine (norm_exp_le_of_mem_augIdeal (inclLinearMap_mem_augIdeal _)).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnv (by positivity)) j)
        (by positivity)
    have ih' := ih fun w hw ↦ hv w (List.mem_cons_of_mem v hw)
    refine (norm_mul_le _ _).trans ?_
    calc
      Real.sqrt (N + 1 : ℝ) * ‖IsNilpotent.exp (inclEuclideanCLM ι N v)‖ * ‖prodExp vs‖
          ≤ (Real.sqrt (N + 1 : ℝ) * C_exp) * K ^ vs.length := by
            exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left hexp (by positivity)) ih'
              (by positivity) (by positivity)
      _ ≤ K * K ^ vs.length := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma exists_bounded_stage {ι : Type*} [Fintype ι] {N : ℕ} :
    ∀ (m : ℕ), m ≤ N → ∀ (R : ℝ), 0 ≤ R →
      ∃ (M : ℕ) (C R' : ℝ), 0 ≤ C ∧ 0 ≤ R' ∧
        ∀ S : TruncatedTensor ℝ ι N,
          S.HasShuffleRelations → ‖IsNilpotent.log S‖ ≤ R →
          ∃ vs : List (EuclideanSpace ℝ ι),
            vs.length ≤ M ∧ (vs.map norm).sum ≤ C ∧
            IsNilpotent.log (prodExp (revNeg vs) * S) ∈ truncTailIdeal ℝ ι N (m + 1) ∧
            ‖IsNilpotent.log (prodExp (revNeg vs) * S)‖ ≤ R'
  | 0, _, R, hR => by
    refine ⟨0, 0, R, le_rfl, hR, fun S hS hnorm ↦ ?_⟩
    refine ⟨[], by simp, by simp, ?_, ?_⟩
    · rw [revNeg, List.map_nil, List.reverse_nil, show prodExp (N := N) [] = 1 from rfl, one_mul]
      exact log_mem_augIdeal hS.1
    · rw [revNeg, List.map_nil, List.reverse_nil, show prodExp (N := N) [] = 1 from rfl, one_mul]
      exact hnorm
  | m + 1, hmN, R, hR => by
    classical
    obtain ⟨M₀, C₀, R₀, hC₀, hR₀, ih⟩ :=
      exists_bounded_stage (ι := ι) (N := N) m (by omega) R hR
    let v : (Fin (m + 1) → ι) → TruncatedTensor ℝ ι N :=
      fun u ↦ leftBracket N (List.ofFn u)
    obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ v
    have hfinκ : Finite κ := Finite.of_injective a ha_inj
    let _ := Fintype.ofFinite κ
    let V := Submodule.span ℝ (Set.range (v ∘ a))
    let B : Module.Basis κ ℝ V := Module.Basis.span hli
    let coordCLM (k : κ) : V →L[ℝ] ℝ :=
      ⟨B.coord k, (B.coord k).continuous_of_finiteDimensional⟩
    let K_coord : ℝ := ∑ k : κ, ‖coordCLM k‖ + 1
    let B_norm : ℝ := (K_coord * R₀) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
    let M₁ : ℕ := Fintype.card κ * 4 ^ (m + 1)
    let C₁ : ℝ := (M₁ : ℝ) * B_norm
    let K_exp : ℝ := max 1 (Real.sqrt (N + 1 : ℝ) *
      ∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * B_norm) ^ j)
    let C_T : ℝ := ∑ j ∈ Finset.range (N + 1),
      (j.factorial : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * R₀) ^ j
    let B_T : ℝ := Real.sqrt (N + 1 : ℝ) * (K_exp ^ M₁) * C_T
    let R' : ℝ := ∑ j ∈ Finset.Ico 1 (N + 1),
      (j : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ) * (B_T + 1)) ^ j
    refine ⟨M₀ + M₁, C₀ + C₁, R', by positivity, by positivity, fun S hS hnorm ↦ ?_⟩
    obtain ⟨vs₀, hlen₀, hsum₀, hmem₀, hnorm₀⟩ := ih S hS hnorm
    set T := prodExp (ι := ι) (N := N) (revNeg vs₀) * S
    have hT_shuf : T.HasShuffleRelations :=
      (hasShuffleRelations_prodExp (revNeg vs₀)).mul hS
    set L := IsNilpotent.log T
    have hL_lie : L ∈ freeNilpotentLie ℝ ι N :=
      (log_mem_freeNilpotentLie_iff_hasShuffleRelations hT_shuf.1).mpr hT_shuf
    have hZ_mem : levelPart (m + 1) L ∈ V := by
      dsimp only [V]
      rw [hspan]
      exact levelPart_mem_span_leftBracket_of_mem_freeNilpotentLie N (m + 1) hL_lie
    let z : V := ⟨levelPart (m + 1) L, hZ_mem⟩
    let c : κ → ℝ := fun k ↦ B.repr z k
    have hc_bound : ∀ k : κ, |c k| ≤ K_coord * R₀ := by
      intro k
      have h1 : |c k| = ‖coordCLM k z‖ := rfl
      have h2 : ‖coordCLM k z‖ ≤ ‖coordCLM k‖ * ‖z‖ := (coordCLM k).le_opNorm z
      have hk_le : ‖coordCLM k‖ ≤ K_coord := by
        dsimp [K_coord]
        exact (Finset.single_le_sum (f := fun j ↦ ‖coordCLM j‖)
          (fun j _ ↦ ContinuousLinearMap.opNorm_nonneg (coordCLM j))
          (Finset.mem_univ k)).trans (le_add_of_nonneg_right zero_le_one)
      have hz_le : ‖z‖ ≤ R₀ := (norm_levelPart_le (m + 1) L).trans hnorm₀
      calc
        |c k| = ‖coordCLM k z‖ := h1
        _ ≤ ‖coordCLM k‖ * ‖z‖ := h2
        _ ≤ K_coord * R₀ := mul_le_mul hk_le hz_le (norm_nonneg _) (by positivity)
    have happrox : ∀ k : κ, ∃ ws : List (EuclideanSpace ℝ ι),
        ws.length ≤ 4 ^ (m + 1) ∧ (∀ w ∈ ws, ‖w‖ ≤ B_norm) ∧
        prodExp (N := N) ws - IsNilpotent.exp (c k • leftBracket N (List.ofFn (a k))) ∈
          truncTailIdeal ℝ ι N (m + 2) := by
      intro k
      obtain ⟨ws, hlen, hwn, hdiff⟩ := exists_list_approx_leftBracket (N := N) m (a k) (c k)
      refine ⟨ws, hlen, fun w hw ↦ (hwn w hw).trans ?_, hdiff⟩
      exact Real.rpow_le_rpow (abs_nonneg _) (hc_bound k) (by positivity)
    choose ws hws_len hws_norm hws_diff using happrox
    let eκ := Fintype.equivFin κ
    let L_pairs : List (TruncatedTensor ℝ ι N × List (EuclideanSpace ℝ ι)) :=
      List.ofFn fun i : Fin (Fintype.card κ) ↦
        (c (eκ.symm i) • leftBracket N (List.ofFn (a (eκ.symm i))), ws (eκ.symm i))
    let vs₁ : List (EuclideanSpace ℝ ι) := L_pairs.flatMap Prod.snd
    have hlen₁ : vs₁.length ≤ M₁ := by
      dsimp [vs₁, L_pairs, M₁]
      rw [List.length_flatMap, List.map_ofFn]
      have hrec : ∀ {n : ℕ} (f : Fin n → ℕ), (∀ i, f i ≤ 4 ^ (m + 1)) →
          (List.ofFn f).sum ≤ n * 4 ^ (m + 1) := by
        intro n
        induction n with
        | zero => intro _ _; simp
        | succ n ihn =>
          intro f hf
          rw [List.ofFn_succ, List.sum_cons, Nat.succ_mul]
          exact (Nat.add_le_add (hf 0)
            (ihn (fun i ↦ f i.succ) fun i ↦ hf i.succ)).trans_eq (Nat.add_comm _ _)
      exact hrec (fun i ↦ (ws (eκ.symm i)).length) fun i ↦ hws_len (eκ.symm i)
    have hnorm₁ : ∀ w ∈ vs₁, ‖w‖ ≤ B_norm := by
      intro w hw
      simp only [vs₁, List.mem_flatMap, L_pairs, List.mem_ofFn, Prod.exists] at hw
      rcases hw with ⟨_, _, ⟨i, hi⟩, hw'⟩
      cases hi
      exact hws_norm (eκ.symm i) w hw'
    have hsum₁ : (vs₁.map norm).sum ≤ C₁ :=
      (list_map_sum_le_real vs₁ norm B_norm hnorm₁).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen₁) (by positivity))
    have hZ_sum : (L_pairs.map Prod.fst).sum = levelPart (m + 1) L := by
      have hlist : (L_pairs.map Prod.fst).sum =
          ∑ i : Fin (Fintype.card κ),
            c (eκ.symm i) • leftBracket N (List.ofFn (a (eκ.symm i))) := by
        dsimp only [L_pairs]
        rw [List.map_ofFn, List.sum_ofFn]
        rfl
      rw [hlist, eκ.symm.sum_comp (fun k ↦ c k • leftBracket N (List.ofFn (a k)))]
      have hrepr := congrArg (Subtype.val : V → TruncatedTensor ℝ ι N) (B.sum_repr z)
      rw [Submodule.coe_sum] at hrepr
      have hterm : ∀ k : κ,
          ((B.repr z k • B k : V) : TruncatedTensor ℝ ι N) =
            c k • leftBracket N (List.ofFn (a k)) := by
        intro k
        dsimp only [c, B]
        rw [SetLike.val_smul, Module.Basis.span_apply]
        rfl
      simp_rw [hterm] at hrepr
      exact hrepr
    have hQ_diff : prodExp (N := N) vs₁ - IsNilpotent.exp (levelPart (m + 1) L) ∈
        truncTailIdeal ℝ ι N (m + 2) := by
      rw [← hZ_sum]
      refine prodExp_sum_approx (by omega : 1 ≤ m + 1) L_pairs fun p hp ↦ ?_
      simp only [L_pairs, List.mem_ofFn] at hp
      rcases hp with ⟨i, rfl⟩
      refine ⟨smul_mem_truncTailIdeal _ (homogSubmodule_le_truncTailIdeal ?_), hws_diff (eκ.symm i)⟩
      simpa [List.length_ofFn] using leftBracket_mem_homogSubmodule N (List.ofFn (a (eκ.symm i)))
    have hL_diff : levelPart (m + 1) L - L ∈ truncTailIdeal ℝ ι N (m + 2) := by
      intro j hj
      ext w
      by_cases hj' : j.val = m + 1
      · simp [hj']
      · have hjlt : j.val < m + 1 := by omega
        have hL0 := coeff_eq_zero_of_mem_truncTailIdeal hmem₀ hjlt w
        simp [hj', hL0]
    have hE_diff : IsNilpotent.exp (levelPart (m + 1) L) - T ∈ truncTailIdeal ℝ ι N (m + 2) := by
      have hT_exp : IsNilpotent.exp L = T := exp_log_of_levelZero_eq_one hT_shuf.1
      rw [← hT_exp]
      have hpart_aug : levelPart (m + 1) L ∈ augIdeal ℝ ι N := by
        rw [mem_augIdeal_iff, levelZero_def, coeff_levelPart, ite_eq_right (by simp)]
      exact exp_sub_exp_mem_truncTailIdeal hpart_aug (log_mem_augIdeal hT_shuf.1) hL_diff
    have hQT_diff : prodExp (N := N) vs₁ - T ∈ truncTailIdeal ℝ ι N (m + 2) := by
      have heq : prodExp (N := N) vs₁ - T =
          (prodExp (N := N) vs₁ - IsNilpotent.exp (levelPart (m + 1) L)) +
            (IsNilpotent.exp (levelPart (m + 1) L) - T) := by abel
      rw [heq]
      exact (truncTailIdeal ℝ ι N (m + 2)).add_mem hQ_diff hE_diff
    let vs := vs₀ ++ vs₁
    refine ⟨vs, ?_, ?_, ?_, ?_⟩
    · simp only [vs, List.length_append]
      exact Nat.add_le_add hlen₀ hlen₁
    · simp only [vs, List.map_append, List.sum_append]
      exact add_le_add hsum₀ hsum₁
    · have hprod_eq : prodExp (N := N) (revNeg vs) * S = prodExp (revNeg vs₁) * T := by
        simp only [vs, revNeg_append, prodExp_append, mul_assoc, T]
      rw [hprod_eq]
      set T_next := prodExp (N := N) (revNeg vs₁) * T
      have hT_next_sub : T_next - 1 ∈ truncTailIdeal ℝ ι N (m + 2) := by
        have heq : T_next - 1 = prodExp (N := N) (revNeg vs₁) * (-(prodExp vs₁ - T)) := by
          rw [neg_sub, mul_sub, prodExp_revNeg_mul]
        rw [heq]
        exact Ideal.mul_mem_left _ _ ((truncTailIdeal ℝ ι N (m + 2)).neg_mem hQT_diff)
      have hT_next_zero : T_next.levelZero = 1 :=
        ((hasShuffleRelations_prodExp (revNeg vs₁)).mul hT_shuf).1
      rw [← logPoly_eq_log_of_levelZero_eq_one hT_next_zero, logPoly_def]
      refine (truncTailIdeal ℝ ι N (m + 2)).sum_mem fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      refine smul_mem_truncTailIdeal _ ?_
      exact truncTailIdeal_mono (by nlinarith : m + 2 ≤ j * (m + 2))
        (pow_mem_truncTailIdeal hT_next_sub j)
    · have hprod_eq : prodExp (N := N) (revNeg vs) * S = prodExp (revNeg vs₁) * T := by
        simp only [vs, revNeg_append, prodExp_append, mul_assoc, T]
      rw [hprod_eq]
      set T_next := prodExp (N := N) (revNeg vs₁) * T
      have hT_next_zero : T_next.levelZero = 1 :=
        ((hasShuffleRelations_prodExp (revNeg vs₁)).mul hT_shuf).1
      have hrev_norm : ‖prodExp (N := N) (revNeg vs₁)‖ ≤ K_exp ^ M₁ := by
        have h1 := norm_prodExp_le (N := N) (revNeg vs₁) (B := B_norm) (by positivity)
          fun w hw ↦ by
            simp only [revNeg, List.mem_reverse, List.mem_map] at hw
            rcases hw with ⟨u, hu, rfl⟩
            simpa [norm_neg] using hnorm₁ u hu
        refine h1.trans ?_
        have hK1 : 1 ≤ K_exp := le_max_left _ _
        rw [revNeg_length]
        exact pow_le_pow_right₀ hK1 hlen₁
      have hT_norm : ‖T‖ ≤ C_T := by
        have hT_exp : T = IsNilpotent.exp L := (exp_log_of_levelZero_eq_one hT_shuf.1).symm
        rw [hT_exp]
        refine (norm_exp_le_of_mem_augIdeal (log_mem_augIdeal hT_shuf.1)).trans ?_
        refine Finset.sum_le_sum fun j _ ↦ ?_
        gcongr
      have hTn_norm : ‖T_next‖ ≤ B_T := by
        refine (norm_mul_le _ _).trans ?_
        dsimp [B_T]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrev_norm (by positivity)) hT_norm
          (norm_nonneg _) (by positivity)
      refine (norm_log_le_of_levelZero_eq_one hT_next_zero).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      gcongr

/-- **Uniform Bounded Rashevsky–Chow Factorization**: for every radius `R : ℝ`, there exist a
uniform word length `M : ℕ` and total Euclidean path length `C ≥ 0` (depending only on `ι`, `N`,
and `R`) such that every `S : TruncatedTensor ℝ ι N` satisfying Ree's shuffle relations with
`‖IsNilpotent.log S‖ ≤ R` factorizes as `∏ exp(inclEuclideanCLM ι N v_k)` for a list `vs` of
length at most `M` and Euclidean norm sum at most `C`. -/
theorem exists_bounded_list_exp_eq_of_mem_closedBall
    {ι : Type*} [Fintype ι] {N : ℕ} (R : ℝ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ S : TruncatedTensor ℝ ι N,
        S.HasShuffleRelations → ‖IsNilpotent.log S‖ ≤ R →
        ∃ vs : List (EuclideanSpace ℝ ι),
          vs.length ≤ M ∧ (vs.map norm).sum ≤ C ∧
          S = (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod := by
  by_cases hR : 0 ≤ R
  · obtain ⟨M, C, _, hC, _, hstage⟩ := exists_bounded_stage (ι := ι) (N := N) N le_rfl R hR
    refine ⟨M, C, hC, fun S hS hnorm ↦ ?_⟩
    obtain ⟨vs, hlen, hsum, hmem, _⟩ := hstage S hS hnorm
    refine ⟨vs, hlen, hsum, ?_⟩
    have hbot : IsNilpotent.log (prodExp (N := N) (revNeg vs) * S) = 0 := by
      have h1 := hmem
      rwa [truncTailIdeal_eq_bot_of_lt (Nat.lt_succ_self N), Submodule.mem_bot] at h1
    have hprod_one : prodExp (N := N) (revNeg vs) * S = 1 := by
      have hz : (prodExp (N := N) (revNeg vs) * S).levelZero = 1 :=
        ((hasShuffleRelations_prodExp (revNeg vs)).mul hS).1
      rw [← exp_log_of_levelZero_eq_one hz, hbot, IsNilpotent.exp_zero]
    calc
      S = (prodExp (N := N) vs * prodExp (revNeg vs)) * S := by rw [prodExp_mul_revNeg, one_mul]
      _ = prodExp (N := N) vs * (prodExp (revNeg vs) * S) := by rw [mul_assoc]
      _ = prodExp (N := N) vs := by rw [hprod_one, mul_one]
  · refine ⟨0, 0, le_rfl, fun S _ hnorm ↦ ?_⟩
    exact absurd (le_trans (norm_nonneg _) hnorm) hR

/-- **Elementary Rashevsky–Chow Theorem**: for any finite alphabet `ι` and any
`S : TruncatedTensor ℝ ι N` satisfying Ree's shuffle relations, there exists a finite list
`vs : List (EuclideanSpace ℝ ι)` such that
`S = (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod`. -/
theorem exists_list_exp_eq_of_hasShuffleRelations
    {ι : Type*} [Fintype ι] {N : ℕ} {S : TruncatedTensor ℝ ι N}
    (hS : S.HasShuffleRelations) :
    ∃ vs : List (EuclideanSpace ℝ ι),
      S = (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod := by
  obtain ⟨_, _, _, h⟩ := exists_bounded_list_exp_eq_of_mem_closedBall (ι := ι) (N := N)
    ‖IsNilpotent.log S‖
  obtain ⟨vs, _, _, hEq⟩ := h S hS le_rfl
  exact ⟨vs, hEq⟩

/-- **Unit-group Rashevsky–Chow Factorization**: every element of `shuffleUnitsSubgroup ℝ ι N`
factorizes as a finite product of exponentials of level-`1` Euclidean vectors. -/
theorem exists_list_exp_eq_of_mem_shuffleUnitsSubgroup
    {ι : Type*} [Fintype ι] {N : ℕ} {u : (TruncatedTensor ℝ ι N)ˣ}
    (hu : u ∈ shuffleUnitsSubgroup ℝ ι N) :
    ∃ vs : List (EuclideanSpace ℝ ι),
      (u : TruncatedTensor ℝ ι N) =
        (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod :=
  exists_list_exp_eq_of_hasShuffleRelations hu

/-- **Homogeneous Ball–Box Rashevsky–Chow Bound**: there exist uniform constants `M : ℕ` and
`C ≥ 0` (depending only on `ι` and `N`) such that every `S : TruncatedTensor ℝ ι N` with
`S.HasShuffleRelations` factorizes as `∏ exp(inclEuclideanCLM ι N v_k)` with `vs.length ≤ M` and
`(vs.map norm).sum ≤ C * carnotBoxGauge (IsNilpotent.log S)`. -/
theorem exists_scaled_list_exp_eq_of_hasShuffleRelations
    (ι : Type*) [Fintype ι] (N : ℕ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ S : TruncatedTensor ℝ ι N, S.HasShuffleRelations →
        ∃ vs : List (EuclideanSpace ℝ ι),
          vs.length ≤ M ∧ (vs.map norm).sum ≤ C * carnotBoxGauge (IsNilpotent.log S) ∧
          S = (vs.map fun v ↦ IsNilpotent.exp (inclEuclideanCLM ι N v)).prod := by
  obtain ⟨M, C, hC, hball⟩ :=
    exists_bounded_list_exp_eq_of_mem_closedBall (ι := ι) (N := N) (Real.sqrt N)
  refine ⟨M, C, hC, fun S hS ↦ ?_⟩
  set X := IsNilpotent.log S
  set r := carnotBoxGauge X
  by_cases hr : r = 0
  · have hX0 : X = 0 := by
      have haug : X ∈ augIdeal ℝ ι N := log_mem_augIdeal hS.1
      have hsq : ‖X‖ ^ 2 = 0 := by
        rw [norm_sq_eq_sum_levelPart haug]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hle := rpow_norm_levelPart_le_carnotBoxGauge X hm1 hmN
        change ‖levelPart m X‖ ^ ((1 : ℝ) / m) ≤ r at hle
        rw [hr] at hle
        have hrp0 : ‖levelPart m X‖ ^ ((1 : ℝ) / m) = 0 :=
          le_antisymm hle (by positivity)
        have hnpow : ‖levelPart m X‖ = 0 := by
          have := congrArg (fun x : ℝ ↦ x ^ m) hrp0
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            one_div_mul_cancel (by positivity), Real.rpow_one,
            zero_pow (by omega)] at this
          exact this
        simp [hnpow]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hS1 : S = 1 := by
      rw [← exp_log_of_levelZero_eq_one hS.1, show IsNilpotent.log S = X from rfl, hX0,
        IsNilpotent.exp_zero]
    refine ⟨[], by simp, by simp [hr], hS1⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne (carnotBoxGauge_nonneg X) (Ne.symm hr)
    let S' := carnotDilate r⁻¹ S
    have hS' : S'.HasShuffleRelations := carnotDilate_hasShuffleRelations r⁻¹ hS
    have hlog' : IsNilpotent.log S' = carnotDilate r⁻¹ X := (carnotDilate_log r⁻¹ hS.1).symm
    have hnorm' : ‖IsNilpotent.log S'‖ ≤ Real.sqrt N := by
      have hsq : ‖IsNilpotent.log S'‖ ^ 2 ≤ N := by
        rw [hlog', norm_sq_eq_sum_levelPart (carnotDilate_mem_augIdeal r⁻¹ (log_mem_augIdeal hS.1))]
        calc
          ∑ m ∈ Finset.Icc 1 N, ‖levelPart m (carnotDilate r⁻¹ X)‖ ^ 2
              ≤ ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
                have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
                have hle : ‖levelPart m (carnotDilate r⁻¹ X)‖ ≤ 1 := by
                  rw [levelPart_carnotDilate, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv,
                    abs_of_pos hr_pos]
                  have h1 : ‖levelPart m X‖ ≤ r ^ m := by
                    have hrp := rpow_norm_levelPart_le_carnotBoxGauge X hm1 hmN
                    have hpow := pow_le_pow_left₀ (by positivity) hrp m
                    rw [← Real.rpow_natCast (‖levelPart m X‖ ^ ((1 : ℝ) / m)),
                      ← Real.rpow_mul (norm_nonneg _),
                      one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
                    exact hpow
                  rw [inv_pow]
                  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
                    (inv_mul_cancel₀ (pow_ne_zero m hr_pos.ne'))
                simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (by simpa using hle)
          _ = (N : ℝ) := by simp
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    obtain ⟨vs', hlen', hsum', hEq'⟩ := hball S' hS' hnorm'
    refine ⟨vs'.map (r • ·), by simpa using hlen', ?_, ?_⟩
    · have hmap : ((vs'.map (r • ·)).map norm).sum = r * (vs'.map norm).sum := by
        clear hlen' hsum' hEq'
        induction vs' with
        | nil => simp
        | cons v vs' ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
            norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_add]
      rw [hmap, mul_comm C r]
      exact mul_le_mul_of_nonneg_left hsum' hr_pos.le
    · change S = prodExp (vs'.map (r • ·))
      rw [← carnotDilate_prodExp, ← show S' = prodExp vs' from hEq',
        ← carnotDilate_mul_param, mul_inv_cancel₀ hr_pos.ne', carnotDilate_one]

end ConstructiveChow

/-! ### 3. Left-invariant horizontal frame and ODE invariance -/

section HorizontalFrame

/-- Left-invariant horizontal frame vector field `U_i(ξ) = ξ * inclEuclideanCLM ι N (single i 1)`
on `TruncatedTensor ℝ ι N`. -/
noncomputable def sigFrameField {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) (ξ : TruncatedTensor ℝ ι N) : TruncatedTensor ℝ ι N :=
  ξ * inclEuclideanCLM ι N (EuclideanSpace.single i 1)

/-- Definitional unfolding of `TruncatedTensor.sigFrameField i ξ`. -/
lemma sigFrameField_def {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) (ξ : TruncatedTensor ℝ ι N) :
    sigFrameField i ξ = ξ * inclEuclideanCLM ι N (EuclideanSpace.single i 1) :=
  rfl

/-- Left translation equivariance of `TruncatedTensor.sigFrameField`. -/
@[simp]
theorem sigFrameField_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) (g ξ : TruncatedTensor ℝ ι N) :
    sigFrameField i (g * ξ) = g * sigFrameField i ξ := by
  simp only [sigFrameField_def, mul_assoc]

/-- Expansion of `ξ * inclEuclideanCLM ι N a` in the horizontal frame `sigFrameField`:
`∑ i : ι, a i • sigFrameField i ξ = ξ * inclEuclideanCLM ι N a`. -/
theorem sum_smul_sigFrameField_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (a : EuclideanSpace ℝ ι) (ξ : TruncatedTensor ℝ ι N) :
    ∑ i : ι, a i • sigFrameField i ξ = ξ * inclEuclideanCLM ι N a := by
  have ha : a = ∑ i : ι, a i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [ha, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Algebra.mul_smul_comm, sigFrameField_def]

/-- When `1 ≤ N` and `ξ` is a unit, the horizontal tangent map `v ↦ ξ * inclEuclideanCLM ι N v`
is injective. -/
theorem inj_mul_inclEuclideanCLM {ι : Type*} [Fintype ι] {N : ℕ} (hN : 1 ≤ N)
    {ξ : TruncatedTensor ℝ ι N} (hξ : IsUnit ξ) :
    Function.Injective (fun v : EuclideanSpace ℝ ι ↦ ξ * inclEuclideanCLM ι N v) := by
  intro v₁ v₂ hv
  have hmul : inclEuclideanCLM ι N v₁ = inclEuclideanCLM ι N v₂ :=
    hξ.mul_right_injective hv
  exact (isometry_inclEuclideanCLM hN).injective hmul

/-- When `1 ≤ N` and `ξ` is a unit, `(sigFrameField i ξ)_{i : ι}` is `ℝ`-linearly independent. -/
theorem linearIndependent_sigFrameField {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 1 ≤ N) {ξ : TruncatedTensor ℝ ι N} (hξ : IsUnit ξ) :
    LinearIndependent ℝ (fun i : ι ↦ sigFrameField i ξ) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hsum : ξ * inclEuclideanCLM ι N (WithLp.toLp 2 a) = 0 := by
    rw [← sum_smul_sigFrameField_eq (WithLp.toLp 2 a) ξ]
    exact ha
  have hinj := inj_mul_inclEuclideanCLM hN hξ
  have h0 : WithLp.toLp 2 a = 0 := hinj (by simpa using hsum)
  exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h0

/-- At the identity `1`, the horizontal frame vectors `sigFrameField i 1` are Frobenius-orthonormal
whenever `1 ≤ N`. -/
theorem inner_sigFrameField_one {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 1 ≤ N)
    (i j : ι) :
    ⟪sigFrameField i (1 : TruncatedTensor ℝ ι N),
      sigFrameField j (1 : TruncatedTensor ℝ ι N)⟫_ℝ = if i = j then 1 else 0 := by
  simp only [sigFrameField_def, one_mul]
  let f : EuclideanSpace ℝ ι →ₗᵢ[ℝ] TruncatedTensor ℝ ι N :=
    { toLinearMap := (inclEuclideanCLM ι N).toLinearMap
      norm_map' := norm_inclEuclideanCLM_eq hN }
  have hiso : ⟪inclEuclideanCLM ι N (EuclideanSpace.single i (1 : ℝ)),
      inclEuclideanCLM ι N (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ :=
    f.inner_map_map _ _
  have horth := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι))
  rw [hiso]
  by_cases hij : i = j
  · subst hij
    simp [horth.1 i]
  · simpa [hij] using horth.2 hij

/-- At the identity `1`, each horizontal frame vector `sigFrameField i 1` has unit Frobenius norm
whenever `1 ≤ N`. -/
@[simp]
theorem norm_sigFrameField_one {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 1 ≤ N)
    (i : ι) :
    ‖sigFrameField i (1 : TruncatedTensor ℝ ι N)‖ = 1 := by
  rw [sigFrameField_def, one_mul, norm_inclEuclideanCLM_eq hN,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)).norm_eq_one]

/-- Each horizontal frame field `sigFrameField i` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_sigFrameField {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (i : ι) :
    ContDiff ℝ ⊤ (sigFrameField i : TruncatedTensor ℝ ι N → TruncatedTensor ℝ ι N) :=
  (rightMulCLM (inclEuclideanCLM ι N (EuclideanSpace.single i 1))).contDiff

/-- Left-invariant horizontal tangent distribution `ξ * range (inclEuclideanCLM ι N)` at `ξ`. -/
noncomputable def sigHorizSubmodule {ι : Type*} [Fintype ι] {N : ℕ}
    (ξ : TruncatedTensor ℝ ι N) : Submodule ℝ (TruncatedTensor ℝ ι N) :=
  LinearMap.range ((leftMulCLM ξ).toLinearMap.comp (inclEuclideanCLM ι N).toLinearMap)

/-- Membership in `TruncatedTensor.sigHorizSubmodule ξ` means `v = ξ * inclEuclideanCLM ι N a`
for some horizontal control `a : EuclideanSpace ℝ ι`. -/
@[simp, grind =]
theorem mem_sigHorizSubmodule_iff {ι : Type*} [Fintype ι] {N : ℕ}
    {ξ v : TruncatedTensor ℝ ι N} :
    v ∈ sigHorizSubmodule ξ ↔ ∃ a : EuclideanSpace ℝ ι, ξ * inclEuclideanCLM ι N a = v :=
  Iff.rfl

/-- `TruncatedTensor.sigHorizSubmodule ξ` equals the span of the horizontal frame
`{ sigFrameField i ξ | i : ι }`. -/
theorem sigHorizSubmodule_eq_span_sigFrameField {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ξ : TruncatedTensor ℝ ι N) :
    sigHorizSubmodule ξ = Submodule.span ℝ (Set.range fun i : ι ↦ sigFrameField i ξ) := by
  apply le_antisymm
  · rintro v ⟨a, rfl⟩
    change (leftMulCLM ξ) (inclEuclideanCLM ι N a) ∈ _
    rw [leftMulCLM_apply, ← sum_smul_sigFrameField_eq a ξ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨EuclideanSpace.single i 1, rfl⟩

private lemma hasDerivAt_evalWord {ι : Type*} [Fintype ι] {N : ℕ}
    {γ : ℝ → TruncatedTensor ℝ ι N} {γ' : TruncatedTensor ℝ ι N} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (w : List ι) :
    HasDerivAt (fun s : ℝ ↦ (γ s).evalWord w) (γ'.evalWord w) t := by
  by_cases hw : w.length ≤ N
  · let φ : TruncatedTensor ℝ ι N →L[ℝ] ℝ :=
      { toFun := fun X ↦ X.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩ fun r ↦ w[r.val]
        map_add' := fun X Y ↦ rfl
        map_smul' := fun c X ↦ rfl
        cont := continuous_coeff _ _ }
    have hfun : (fun s : ℝ ↦ (γ s).evalWord w) = fun s ↦ φ (γ s) := by
      funext s; exact evalWord_of_length_le (γ s) hw
    rw [hfun, evalWord_of_length_le γ' hw]
    exact φ.hasFDerivAt.comp_hasDerivAt t hγ
  · have hfun : (fun s : ℝ ↦ (γ s).evalWord w) = fun _ ↦ 0 := by
      funext s; exact evalWord_of_lt_length (γ s) (Nat.lt_of_not_ge hw)
    rw [hfun, evalWord_of_lt_length γ' (Nat.lt_of_not_ge hw)]
    exact hasDerivAt_const t 0

private lemma evalWord_mul_inclEuclideanCLM_nil {ι : Type*} [Fintype ι] {N : ℕ}
    (ξ : TruncatedTensor ℝ ι N) (a : EuclideanSpace ℝ ι) :
    (ξ * inclEuclideanCLM ι N a).evalWord [] = 0 := by
  rw [evalWord_nil, levelZero_mul, inclEuclideanCLM_apply, levelZero_inclLinearMap, mul_zero]

private lemma evalWord_mul_inclEuclideanCLM_append {ι : Type*} [Fintype ι] {N : ℕ}
    (ξ : TruncatedTensor ℝ ι N) (a : EuclideanSpace ℝ ι) (w : List ι) (c : ι)
    (hw : (w ++ [c]).length ≤ N) :
    (ξ * inclEuclideanCLM ι N a).evalWord (w ++ [c]) = ξ.evalWord w * a c := by
  have hw_le : w.length ≤ N := by simp only [List.length_append, List.length_singleton] at hw; omega
  rw [evalWord_of_length_le _ hw, coeff_mul]
  let i₀ : Fin ((w ++ [c]).length + 1) := ⟨w.length, by simp⟩
  rw [Fintype.sum_eq_single i₀]
  · have hsub : (w ++ [c]).length - i₀.val = 1 := by simp [i₀]
    rw [inclEuclideanCLM_apply, coeff_inclLinearMap, dite_eq_left hsub]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [evalWord_of_length_le ξ hw_le]
      exact ξ.coeff_congr (by simp [i₀]) fun r h₁ h₂ ↦ by
        simp [Fin.take_apply, List.getElem_append_left h₂]
    · simp only [Fin.subword_apply, i₀, Nat.add_zero]
      exact congrArg a (by simp)
  · intro b hb
    have hne : (w ++ [c]).length - b.val ≠ 1 := by
      have hb_ne : b.val ≠ w.length := fun h ↦ hb (Fin.ext h)
      have hb_le : b.val ≤ (w ++ [c]).length := Nat.le_of_lt_succ b.isLt
      simp only [List.length_append, List.length_singleton] at hb_le ⊢
      omega
    rw [inclEuclideanCLM_apply, coeff_inclLinearMap, dite_eq_right hne, mul_zero]

/-- Horizontal differential equation invariance: any differentiable curve
`γ : ℝ → TruncatedTensor ℝ ι N` starting in Ree's shuffle locus (`(γ 0).HasShuffleRelations`)
whose velocity everywhere lies in `sigHorizSubmodule (γ t)`
(`γ'(t) = γ t * inclEuclideanCLM ι N (a t)`) remains inside the shuffle locus for all `t : ℝ`. -/
theorem hasShuffleRelations_of_hasDerivAt_mul_inclEuclideanCLM {ι : Type*} [Fintype ι] {N : ℕ}
    {γ : ℝ → TruncatedTensor ℝ ι N} {a : ℝ → EuclideanSpace ℝ ι}
    (h0 : (γ 0).HasShuffleRelations)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (γ t * inclEuclideanCLM ι N (a t)) t)
    (t : ℝ) :
    (γ t).HasShuffleRelations := by
  have h0_ev := hasShuffleRelations_iff_evalWord.mp h0
  have hnil : ∀ s : ℝ, (γ s).evalWord [] = 1 := by
    have hconst : ∀ s : ℝ, (γ s).evalWord [] = (γ 0).evalWord [] :=
      fun s ↦ is_const_of_deriv_eq_zero
        (fun x ↦ (hasDerivAt_evalWord (hderiv x) []).differentiableAt)
        (fun x ↦ by
          rw [(hasDerivAt_evalWord (hderiv x) []).deriv, evalWord_mul_inclEuclideanCLM_nil])
        s 0
    intro s
    rw [hconst s, h0_ev.1]
  have hshuf : ∀ (n : ℕ) (u v : List ι), u.length + v.length = n → n ≤ N →
      ∀ s : ℝ, (γ s).evalWord u * (γ s).evalWord v = List.shufSum (γ s).evalWord u v := by
    intro n
    induction n with
    | zero =>
      intro u v huv _ s
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      simp [hnil s]
    | succ n ih =>
      intro u v huv hnN s
      cases u using List.reverseRecOn with
      | nil => simp [hnil s]
      | append_singleton u' c =>
        cases v using List.reverseRecOn with
        | nil => simp [hnil s]
        | append_singleton v' d =>
          have hlen1 : (u' ++ [c]).length ≤ N := by simp at huv hnN ⊢; omega
          have hlen2 : (v' ++ [d]).length ≤ N := by simp at huv hnN ⊢; omega
          have hih1 : ∀ x : ℝ, (γ x).evalWord u' * (γ x).evalWord (v' ++ [d]) =
              List.shufSum (γ x).evalWord u' (v' ++ [d]) :=
            ih u' (v' ++ [d]) (by simp at huv ⊢; omega) (by omega)
          have hih2 : ∀ x : ℝ, (γ x).evalWord (u' ++ [c]) * (γ x).evalWord v' =
              List.shufSum (γ x).evalWord (u' ++ [c]) v' :=
            ih (u' ++ [c]) v' (by simp at huv ⊢; omega) (by omega)
          let f : ℝ → ℝ := fun x ↦
            (γ x).evalWord (u' ++ [c]) * (γ x).evalWord (v' ++ [d]) -
              List.shufSum (γ x).evalWord (u' ++ [c]) (v' ++ [d])
          have hf_deriv : ∀ x : ℝ, HasDerivAt f 0 x := by
            intro x
            have hd1 := hasDerivAt_evalWord (hderiv x) (u' ++ [c])
            have hd2 := hasDerivAt_evalWord (hderiv x) (v' ++ [d])
            rw [evalWord_mul_inclEuclideanCLM_append _ _ _ _ hlen1] at hd1
            rw [evalWord_mul_inclEuclideanCLM_append _ _ _ _ hlen2] at hd2
            have hdlhs := hd1.mul hd2
            have hdrhs :
                HasDerivAt (fun y : ℝ ↦ List.shufSum (γ y).evalWord (u' ++ [c]) (v' ++ [d]))
                  ((List.shufSum (γ x).evalWord u' (v' ++ [d]) * a x c) +
                    (List.shufSum (γ x).evalWord (u' ++ [c]) v' * a x d)) x := by
              have hsum_eq :
                  (fun y : ℝ ↦ List.shufSum (γ y).evalWord (u' ++ [c]) (v' ++ [d])) =
                    fun y : ℝ ↦ ((List.shuffleWords u' (v' ++ [d])).map
                      (fun w ↦ (γ y).evalWord (w ++ [c]))).sum +
                      ((List.shuffleWords (u' ++ [c]) v').map
                      (fun w ↦ (γ y).evalWord (w ++ [d]))).sum := by
                funext y
                exact List.shufSum_append_singleton (γ y).evalWord u' v' c d
              rw [hsum_eq]
              have hpart1 : HasDerivAt
                  (fun y : ℝ ↦ ((List.shuffleWords u' (v' ++ [d])).map
                    (fun w ↦ (γ y).evalWord (w ++ [c]))).sum)
                  (List.shufSum (γ x).evalWord u' (v' ++ [d]) * a x c) x := by
                have hrec : ∀ L : List (List ι),
                    (∀ w ∈ L, (w ++ [c]).length ≤ N) →
                    HasDerivAt (fun y : ℝ ↦ (L.map fun w ↦ (γ y).evalWord (w ++ [c])).sum)
                      ((L.map fun w ↦ (γ x).evalWord w).sum * a x c) x := by
                  intro L hL
                  induction L with
                  | nil => simp [hasDerivAt_const]
                  | cons w L ihL =>
                    simp only [List.map_cons, List.sum_cons, add_mul]
                    have hw := hasDerivAt_evalWord (hderiv x) (w ++ [c])
                    rw [evalWord_mul_inclEuclideanCLM_append _ _ _ _
                      (hL w List.mem_cons_self)] at hw
                    exact hw.add (ihL fun w' hw' ↦ hL w' (List.mem_cons_of_mem w hw'))
                exact hrec (List.shuffleWords u' (v' ++ [d])) fun w hw ↦ by
                  have hlen_w := List.length_mem_shuffleWords hw
                  simp only [List.length_append, List.length_singleton] at huv hlen_w ⊢
                  omega
              have hpart2 : HasDerivAt
                  (fun y : ℝ ↦ ((List.shuffleWords (u' ++ [c]) v').map
                    (fun w ↦ (γ y).evalWord (w ++ [d]))).sum)
                  (List.shufSum (γ x).evalWord (u' ++ [c]) v' * a x d) x := by
                have hrec : ∀ L : List (List ι),
                    (∀ w ∈ L, (w ++ [d]).length ≤ N) →
                    HasDerivAt (fun y : ℝ ↦ (L.map fun w ↦ (γ y).evalWord (w ++ [d])).sum)
                      ((L.map fun w ↦ (γ x).evalWord w).sum * a x d) x := by
                  intro L hL
                  induction L with
                  | nil => simp [hasDerivAt_const]
                  | cons w L ihL =>
                    simp only [List.map_cons, List.sum_cons, add_mul]
                    have hw := hasDerivAt_evalWord (hderiv x) (w ++ [d])
                    rw [evalWord_mul_inclEuclideanCLM_append _ _ _ _
                      (hL w List.mem_cons_self)] at hw
                    exact hw.add (ihL fun w' hw' ↦ hL w' (List.mem_cons_of_mem w hw'))
                exact hrec (List.shuffleWords (u' ++ [c]) v') fun w hw ↦ by
                  have hlen_w := List.length_mem_shuffleWords hw
                  simp only [List.length_append, List.length_singleton] at huv hlen_w ⊢
                  omega
              exact hpart1.add hpart2
            have heq0 :
                ((γ x).evalWord u' * a x c * (γ x).evalWord (v' ++ [d]) +
                    (γ x).evalWord (u' ++ [c]) * ((γ x).evalWord v' * a x d)) -
                  (List.shufSum (γ x).evalWord u' (v' ++ [d]) * a x c +
                    List.shufSum (γ x).evalWord (u' ++ [c]) v' * a x d) = 0 := by
              rw [← hih1 x, ← hih2 x]
              ring
            rw [← heq0]
            exact hdlhs.sub hdrhs
          have hf_const : f s = f 0 :=
            is_const_of_deriv_eq_zero (fun x ↦ (hf_deriv x).differentiableAt)
              (fun x ↦ (hf_deriv x).deriv) s 0
          have hf0 : f 0 = 0 := sub_eq_zero.mpr (h0_ev.2 _ _ (by omega))
          exact sub_eq_zero.mp (hf_const.trans hf0)
  rw [hasShuffleRelations_iff_evalWord]
  exact ⟨hnil t, fun u v huv ↦ hshuf (u.length + v.length) u v rfl huv t⟩

end HorizontalFrame

/-! ### 4. Concrete non-vacuity and non-abelian witnesses -/

section RealWitnesses

/-- Real pushforward of `TruncatedTensor.reeWitnessRat` in `TruncatedTensor ℝ (Fin 2) 2`. -/
noncomputable def reeWitnessReal : TruncatedTensor ℝ (Fin 2) 2 :=
  mapRingHom (Rat.castHom ℝ) reeWitnessRat

/-- Definitional unfolding of `TruncatedTensor.reeWitnessReal`. -/
lemma reeWitnessReal_def :
    reeWitnessReal = mapRingHom (Rat.castHom ℝ) reeWitnessRat := rfl

/-- `TruncatedTensor.reeWitnessReal` satisfies Ree's shuffle relations. -/
theorem hasShuffleRelations_reeWitnessReal : reeWitnessReal.HasShuffleRelations :=
  hasShuffleRelations_reeWitnessRat.mapRingHom (Rat.castHom ℝ)

/-- `TruncatedTensor.reeWitnessReal` is non-identity and belongs to
`shuffleUnitsSubgroup ℝ (Fin 2) 2` with nontrivial Carnot dilation scaling. -/
theorem reeWitnessReal_mem_shuffleUnits_and_carnotDilate_ne :
    hasShuffleRelations_reeWitnessReal.toShuffleUnits.1 ∈
        shuffleUnitsSubgroup ℝ (Fin 2) 2 ∧
      reeWitnessReal ≠ 1 ∧ carnotDilate 2 reeWitnessReal ≠ reeWitnessReal := by
  refine ⟨hasShuffleRelations_reeWitnessReal, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun C : TruncatedTensor ℝ (Fin 2) 2 ↦ C.coeff 1 (fun _ ↦ 0)) h
    simp [reeWitnessReal_def] at h1
  · intro h
    have h1 := congrArg (fun C : TruncatedTensor ℝ (Fin 2) 2 ↦ C.coeff 1 (fun _ ↦ 0)) h
    simp [reeWitnessReal_def] at h1

/-- Concrete orthonormal horizontal frame witness at `1 : TruncatedTensor ℝ (Fin 2) 2` with
non-vanishing commutator. -/
theorem sigFrameField_one_orthonormal_witness :
    ⟪sigFrameField (0 : Fin 2) (1 : TruncatedTensor ℝ (Fin 2) 2),
      sigFrameField (1 : Fin 2) (1 : TruncatedTensor ℝ (Fin 2) 2)⟫_ℝ = 0 ∧
      ‖sigFrameField (0 : Fin 2) (1 : TruncatedTensor ℝ (Fin 2) 2)‖ = 1 ∧
      sigFrameField (0 : Fin 2) (1 : TruncatedTensor ℝ (Fin 2) 2) *
          sigFrameField (1 : Fin 2) (1 : TruncatedTensor ℝ (Fin 2) 2) -
        sigFrameField (1 : Fin 2) (1 : TruncatedTensor ℝ (Fin 2) 2) *
          sigFrameField (0 : Fin 2) (1 : TruncatedTensor ℝ (Fin 2) 2) ≠ 0 := by
  refine ⟨by simp [inner_sigFrameField_one], norm_sigFrameField_one (by omega) 0, ?_⟩
  intro h
  have h01 := congrArg (fun T : TruncatedTensor ℝ (Fin 2) 2 ↦ T.coeff 2 ![0, 1]) h
  simp only [sigFrameField_def, one_mul, coeff_sub, coeff_mul, coeff_zero,
    Fin.val_two, inclEuclideanCLM_apply, coeff_inclLinearMap] at h01
  have hval :
      (∑ x : Fin 3,
          (if _ : x.val = 1 then
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
                (Fin.take x.val (by omega) ![0, 1] ⟨0, by omega⟩)
            else 0) *
            if _ : 2 - x.val = 1 then
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
                (Fin.subword x.val (2 - x.val) (by omega) ![0, 1] ⟨0, by omega⟩)
            else 0) -
        (∑ x : Fin 3,
          (if _ : x.val = 1 then
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
                (Fin.take x.val (by omega) ![0, 1] ⟨0, by omega⟩)
            else 0) *
            if _ : 2 - x.val = 1 then
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
                (Fin.subword x.val (2 - x.val) (by omega) ![0, 1] ⟨0, by omega⟩)
            else 0) = 0 := h01
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hval
  simp [Fin.take_apply, Fin.subword_apply] at hval

end RealWitnesses

end TruncatedTensor
