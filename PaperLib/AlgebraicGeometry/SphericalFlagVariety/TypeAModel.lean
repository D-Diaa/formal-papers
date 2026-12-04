module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalBase

/-!
# Concrete Standard Chevalley Datum of Type `A_l`

This module constructs the concrete standard Chevalley datum `classicalDatumA l hl` of type `A_l`
(`l ≥ 1`, matrix dimension `l + 1`, Lie algebra `sl_{l+1}`) via `mkMatrixChevalleyDatum`.

## Main declarations

- `matEA`, `matFA`, `wtA`, `matHA`, `isSerreSystem_A`, `wBasisA`: rational matrix Serre system
  and weight-lattice basis for type `A_l`.
- `classicalDatumA`, `toMatA`, `slSubalgebra`, `lieImage_classicalDatumA`,
  `traceBilin_nondegenerate_classicalDatumA`: standard matrix Chevalley datum of type `A_l`,
  identification of its Lie image with `sl_{l+1}(K)`, and nondegeneracy of its trace form.
- `degA`, `hdegA`, `mem_map_parabolicNilradical_A_iff`,
  `mem_map_parabolicNilradical_A_compl_singleton_iff`, `mem_map_borelNilradical_A_iff`,
  `standardParabolic_A_apply_eq_zero`, `borelSubgroup_A_apply_eq_zero`: integer parabolic grading
  `degA` giving a two-way (`↔`) matrix-entry characterization of `parabolicNilradical` and
  `borelNilradical`, and one-way vanishing of strictly grade-dropping / strictly lower-triangular
  entries on `standardParabolic` and `borelSubgroup`.
- `simpleExpPosA`, `simpleExpNegA`, `weylSwapA`, `exists_signedPermA`, `exists_transvectionA`,
  `exists_blockLowerExpA`: explicit `points K` witnesses (simple root exponentials, signed
  permutations, elementary transvections, and lower-left block unipotent matrices).
- `matEA_zero_mem_slSubalgebra_one_rat`, `one_notMem_slSubalgebra_one_rat`: positive and negative
  non-vacuity witnesses for `slSubalgebra 1 ℚ` on `Matrix (Fin 2) (Fin 2) ℚ`.
-/

public section

universe u

open scoped Matrix

namespace TauCeti.DynkinType

section TypeADefinitions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Simple positive root matrix `E_{i, i+1}` of type `A_l` in `M_{l+1}(ℚ)`. -/
@[expose] def matEA (l : ℕ) (i : Fin (DynkinType.A l).rank) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ :=
  Matrix.single ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ 1

/-- Simple negative root matrix `E_{i+1, i}` of type `A_l` in `M_{l+1}(ℚ)`. -/
@[expose] def matFA (l : ℕ) (i : Fin (DynkinType.A l).rank) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ :=
  (matEA l i)ᵀ

/-- Cartan weight table of the standard `(l + 1)`-dimensional representation of `sl_{l+1}`. -/
@[expose] def wtA (l : ℕ) (a : Fin (l + 1)) (i : Fin (DynkinType.A l).rank) : ℤ :=
  (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0)

/-- Simple coroot diagonal matrix `H_i = E_{i,i} - E_{i+1,i+1}` of type `A_l`. -/
@[expose] def matHA (l : ℕ) (i : Fin (DynkinType.A l).rank) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ :=
  Matrix.diagonal fun a ↦ (wtA l a i : ℚ)

/-- Entry formula for the simple positive root matrix `matEA l i`. -/
theorem matEA_apply (l : ℕ) (i : Fin (DynkinType.A l).rank) (r s : Fin (l + 1)) :
    matEA l i r s = if r.1 = i.1 ∧ s.1 = i.1 + 1 then 1 else 0 := by
  simp only [matEA, Matrix.single, Matrix.of_apply, Fin.ext_iff]
  by_cases h : r.1 = i.1 ∧ s.1 = i.1 + 1
  · simp [h.1, h.2]
  · have h' : ¬(i.1 = r.1 ∧ i.1 + 1 = s.1) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [h, h']

/-- Entry formula for the simple negative root matrix `matFA l i`. -/
theorem matFA_apply (l : ℕ) (i : Fin (DynkinType.A l).rank) (r s : Fin (l + 1)) :
    matFA l i r s = if s.1 = i.1 ∧ r.1 = i.1 + 1 then 1 else 0 := by
  simp only [matFA, Matrix.transpose_apply, matEA_apply]

/-- Definitional unfolding of the type `A_l` Cartan weight entry `wtA l a i`. -/
theorem wtA_apply (l : ℕ) (a : Fin (l + 1)) (i : Fin (DynkinType.A l).rank) :
    wtA l a i = (if a.1 = i.1 then 1 else 0) - (if a.1 = i.1 + 1 then 1 else 0) :=
  rfl

/-- Entry formula for the simple coroot diagonal matrix `matHA l i`. -/
theorem matHA_apply (l : ℕ) (i : Fin (DynkinType.A l).rank) (r s : Fin (l + 1)) :
    matHA l i r s = if r = s then (wtA l r i : ℚ) else 0 := by
  simp only [matHA, Matrix.diagonal_apply]

/-- Product formula for two elementary matrices `single a b x * single c d y` over any semiring. -/
theorem matrix_single_mul_single {m : ℕ} {R : Type*} [Semiring R]
    (a b c d : Fin m) (x y : R) :
    Matrix.single a b x * Matrix.single c d y =
      if b = c then Matrix.single a d (x * y) else 0 := by
  by_cases hbc : b = c
  · subst hbc; simp [Matrix.single_mul_single_same]
  · simp [hbc, Matrix.single_mul_single_of_ne]

/-- Lie bracket `⁅single a b 1, single c d 1⁆` of two unit elementary matrices over any ring. -/
theorem lie_matrix_single_single {m : ℕ} {R : Type*} [Ring R]
    (a b c d : Fin m) :
    ⁅Matrix.single a b (1 : R), Matrix.single c d (1 : R)⁆ =
      (if b = c then Matrix.single a d (1 : R) else 0) -
        (if d = a then Matrix.single c b (1 : R) else 0) := by
  change Matrix.single a b (1 : R) * Matrix.single c d (1 : R) -
    Matrix.single c d (1 : R) * Matrix.single a b (1 : R) = _
  rw [matrix_single_mul_single, matrix_single_mul_single, one_mul]

private theorem cartanMatrixT_A_apply (l : ℕ) (i j : Fin (DynkinType.A l).rank) :
    (DynkinType.A l).cartanMatrixᵀ i j =
      if j = i then 2 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -1 else 0 := by
  rw [Matrix.transpose_apply, cartanMatrix_A]
  rfl

/-- `(matHA l, matEA l, matFA l)` is a Serre system for `(A l).cartanMatrixᵀ`. -/
theorem isSerreSystem_A (l : ℕ) :
    TauCeti.IsSerreSystem ℚ (DynkinType.A l).cartanMatrixᵀ
      (matHA l) (matEA l) (matFA l) := by
  refine isSerreSystem_of_diagConjTranspose (fun _ ↦ (1 : ℚ)) (fun _ ↦ one_ne_zero)
    (fun i ↦ ⟨fun a ↦ (wtA l a i : ℚ), rfl⟩)
    (fun i ↦ by simp [matFA]) ?_ ?_ ?_ ?_
  · intro i
    have hF : matFA l i =
        Matrix.single ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
          ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (1 : ℚ) := by
      ext r s
      rw [matFA_apply]
      simp only [Matrix.single, Matrix.of_apply, Fin.ext_iff]
      by_cases h : s.1 = i.1 ∧ r.1 = i.1 + 1
      · simp [h.1, h.2]
      · have h' : ¬(i.1 + 1 = r.1 ∧ i.1 = s.1) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
        simp [h, h']
    rw [matEA, hF, lie_matrix_single_single]
    simp only [↓reduceIte]
    ext r s
    simp only [Matrix.sub_apply, Matrix.single, Matrix.of_apply, matHA_apply, wtA_apply,
      Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.ext_iff]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, and_self]
      by_cases h1 : r.1 = i.1
      · simp [h1]
      · by_cases h2 : r.1 = i.1 + 1
        · simp [h2]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
      have h1 : ¬(i.1 = r.1 ∧ i.1 = s.1) := fun ⟨ha, hb⟩ ↦ hrs' (ha.symm.trans hb)
      have h2 : ¬(i.1 + 1 = r.1 ∧ i.1 + 1 = s.1) := fun ⟨ha, hb⟩ ↦ hrs' (ha.symm.trans hb)
      simp [hrs', h1, h2]
  · intro i j hij
    have hF : matFA l j =
        Matrix.single ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (1 : ℚ) := by
      ext r s
      rw [matFA_apply]
      simp only [Matrix.single, Matrix.of_apply, Fin.ext_iff]
      by_cases h : s.1 = j.1 ∧ r.1 = j.1 + 1
      · simp [h.1, h.2]
      · have h' : ¬(j.1 + 1 = r.1 ∧ j.1 = s.1) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
        simp [h, h']
    rw [matEA, hF, lie_matrix_single_single]
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have h1 : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
        ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by simp [Fin.ext_iff]; omega
    have h2 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (l + 1)) ≠
        ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by simp [Fin.ext_iff]; omega
    simp [h1, h2]
  · intro i j
    ext r s
    change (matHA l i * matEA l j - matEA l j * matHA l i) r s =
      (((DynkinType.A l).cartanMatrixᵀ i j) • matEA l j) r s
    rw [Matrix.sub_apply, matHA, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      zsmul_eq_mul, cartanMatrixT_A_apply, matEA_apply]
    by_cases h : r.1 = j.1 ∧ s.1 = j.1 + 1
    · rcases h with ⟨hr, hs⟩
      simp only [hr, hs, and_self, ↓reduceIte, mul_one, one_mul, wtA_apply]
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte, Int.cast_sub, Int.cast_one]
        norm_num
      · have hne : j.1 ≠ i.1 := fun h' ↦ hij (Fin.ext h')
        simp only [hij, ↓reduceIte]
        by_cases h1 : j.1 + 1 = i.1
        · have h2 : ¬(j.1 = i.1 + 1) := by omega
          simp [hne, h1, h2]
        · by_cases h2 : i.1 + 1 = j.1
          · have h2' : ¬(i.1 + 1 + 1 = i.1) := by omega
            simp [← h2, h2']
          · have h3 : ¬(j.1 = i.1 + 1) := by omega
            simp [hne, h1, h2, h3]
    · simp [h]
  · intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [cartanMatrixT_A_apply]
      have hji : j ≠ i := Ne.symm hij
      simp only [hji, ↓reduceIte]
      by_cases hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
      · simp only [hadj, ↓reduceIte, neg_neg, Int.toNat_one, pow_one, LieAlgebra.ad_apply]
        rcases hadj with h1 | h2
        · have hcomm : ⁅matEA l i, matEA l j⁆ =
              -Matrix.single ⟨j.1, Nat.lt_succ_of_lt j.2⟩
                ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (1 : ℚ) := by
            rw [matEA, matEA, lie_matrix_single_single]
            have ha : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
                ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by simp [Fin.ext_iff]; omega
            have hb : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (l + 1)) =
                ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := Fin.ext h1
            simp [ha, hb]
          rw [hcomm, lie_neg, matEA, lie_matrix_single_single]
          have ha : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
              ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by simp [Fin.ext_iff]; omega
          have hb : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
              ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by simp [Fin.ext_iff]
          simp [ha, hb]
        · have hcomm : ⁅matEA l i, matEA l j⁆ =
              Matrix.single ⟨i.1, Nat.lt_succ_of_lt i.2⟩
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (1 : ℚ) := by
            rw [matEA, matEA, lie_matrix_single_single]
            have ha : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) =
                ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext h2
            have hb : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (l + 1)) ≠
                ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by simp [Fin.ext_iff]; omega
            simp [ha, hb]
          rw [hcomm, matEA, lie_matrix_single_single]
          have ha : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
              ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by simp [Fin.ext_iff]
          have hb : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (l + 1)) ≠
              ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by simp [Fin.ext_iff]; omega
          simp [ha, hb]
      · simp only [hadj, ↓reduceIte, neg_zero, Int.toNat_zero, pow_zero, one_apply_eq_self]
        rw [matEA, matEA, lie_matrix_single_single]
        have ha : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
            ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by simp [Fin.ext_iff]; omega
        have hb : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (l + 1)) ≠
            ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by simp [Fin.ext_iff]; omega
        simp [ha, hb]

/-- Every simple positive root matrix `matEA l i` is square-zero. -/
theorem matEA_sq (l : ℕ) (i : Fin (DynkinType.A l).rank) : matEA l i ^ 2 = 0 := by
  rw [sq, matEA, matrix_single_mul_single]
  have hne : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
      ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
    simp [Fin.ext_iff]
  simp [hne]

/-- Every simple negative root matrix `matFA l i` is square-zero. -/
theorem matFA_sq (l : ℕ) (i : Fin (DynkinType.A l).rank) : matFA l i ^ 2 = 0 := by
  rw [sq, matFA, ← Matrix.transpose_mul, ← sq, matEA_sq, Matrix.transpose_zero]

/-- The simple coroot diagonal matrices `matHA l i` are linearly independent over `ℚ`. -/
theorem linearIndependent_matHA (l : ℕ) : LinearIndependent ℚ (matHA l) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hval : ∀ a : Fin (l + 1),
      ∑ i : Fin (DynkinType.A l).rank, g i * (wtA l a i : ℚ) = 0 := fun a ↦ by
    have h := congrFun (congrFun hg a) a
    simp only [Matrix.sum_apply, Matrix.smul_apply, matHA_apply, ↓reduceIte,
      smul_eq_mul, Matrix.zero_apply] at h
    exact h
  have hind : ∀ k : ℕ, (hk : k < (DynkinType.A l).rank) → g ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hval ⟨0, Nat.succ_pos l⟩
      rw [Finset.sum_eq_single ⟨0, hk⟩] at h0
      · rw [wtA_apply] at h0; simpa using h0
      · intro j _ hj
        have hj0 : 0 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        rw [wtA_apply]; simp [hj0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ih =>
      intro hk
      have hk' : k < (DynkinType.A l).rank := by change k < l; change k + 1 < l at hk; omega
      have ihk : g ⟨k, hk'⟩ = 0 := ih hk'
      have h1 := hval ⟨k + 1, by change k + 1 < l at hk; omega⟩
      rw [Finset.sum_eq_single ⟨k + 1, hk⟩] at h1
      · rw [wtA_apply] at h1; simpa using h1
      · intro j _ hj
        by_cases hjk : j = ⟨k, hk'⟩
        · subst hjk; rw [ihk, zero_mul]
        · have hj1 : k + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          have hj2 : k ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
          rw [wtA_apply]; simp [hj1, hj2]
      · intro h; exact (h (Finset.mem_univ _)).elim
  intro i
  exact hind i.1 i.2

/-- `ℤ`-basis of the weight lattice spanned by `wtA l`. -/
noncomputable def wBasisA (l : ℕ) :
    Module.Basis (Fin (DynkinType.A l).rank) ℤ (Submodule.span ℤ (Set.range (wtA l))) :=
  weightLatticeBasisOfSubfamily (wtA l)
    (fun i : Fin (DynkinType.A l).rank ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hcoord : ∀ i : Fin (DynkinType.A l).rank,
          ∑ a : Fin (DynkinType.A l).rank,
            g a * wtA l ⟨a.1, Nat.lt_succ_of_lt a.2⟩ i = 0 := fun i ↦ by
        have h := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
        exact h
      have hdown : ∀ d : ℕ, (hd : d < l) →
          g ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ = 0 := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hlast := hcoord ⟨l - 1, by change l - 1 < l; omega⟩
          rw [Finset.sum_eq_single ⟨l - 1, by change l - 1 < l; omega⟩] at hlast
          · rw [wtA_apply] at hlast; simpa using hlast
          · intro a _ ha
            have ha_lt : a.1 < l := a.2
            have ha1 : a.1 ≠ l - 1 := fun h ↦ ha (Fin.ext h)
            have ha2 : a.1 ≠ l - 1 + 1 := by omega
            rw [wtA_apply]; simp [ha1, ha2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        | succ d ih =>
          intro hd
          have hd' : d < l := by omega
          have ihd : g ⟨l - 1 - d, by change l - 1 - d < l; omega⟩ = 0 := ih hd'
          let idx : Fin (DynkinType.A l).rank :=
            ⟨l - 1 - (d + 1), by change l - 1 - (d + 1) < l; omega⟩
          have hstep := hcoord idx
          rw [Finset.sum_eq_single idx] at hstep
          · rw [wtA_apply] at hstep; simpa [idx] using hstep
          · intro a _ ha
            by_cases had : a = ⟨l - 1 - d, by change l - 1 - d < l; omega⟩
            · subst had; rw [ihd, zero_mul]
            · have ha1 : a.1 ≠ l - 1 - (d + 1) := fun h ↦ ha (Fin.ext h)
              have ha2 : a.1 ≠ l - 1 - (d + 1) + 1 := fun h ↦
                had (Fin.ext (show a.1 = l - 1 - d by omega))
              rw [wtA_apply]; simp [idx, ha1, ha2]
          · intro h; exact (h (Finset.mem_univ _)).elim
      intro i
      have hi_lt : i.1 < l := i.2
      have hi := hdown (l - 1 - i.1) (by omega)
      have heq : (⟨l - 1 - (l - 1 - i.1), by change l - 1 - (l - 1 - i.1) < l; omega⟩ :
          Fin (DynkinType.A l).rank) = i := Fin.ext (by dsimp; omega)
      rwa [heq] at hi)
    (fun a ↦ by
      by_cases ha : a.1 < l
      · exact Submodule.subset_span ⟨⟨a.1, ha⟩, rfl⟩
      · have hlast : a = Fin.last l := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hlast
        have hsum : wtA l (Fin.last l) =
            -∑ k : Fin (DynkinType.A l).rank, wtA l ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := by
          ext i
          simp only [Pi.neg_apply, Finset.sum_apply, wtA_apply, Fin.val_last]
          have hi_lt : i.1 < l := i.2
          have h0 : l ≠ i.1 := by omega
          simp only [h0, ↓reduceIte, zero_sub]
          by_cases hi : i.1 + 1 = l
          · simp only [hi.symm, ↓reduceIte]
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki
              have h1 : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
              have h2 : k.1 ≠ i.1 + 1 := by have := k.2; change k.1 < l at this; omega
              simp [h1, h2]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · have hlne : l ≠ i.1 + 1 := fun h ↦ hi h.symm
            simp only [hlne, ↓reduceIte, neg_zero]
            have hi1 : i.1 + 1 < (DynkinType.A l).rank := by change i.1 + 1 < l; omega
            have hpair : ∑ k : Fin (DynkinType.A l).rank,
                ((if k.1 = i.1 then (1 : ℤ) else 0) -
                  (if k.1 = i.1 + 1 then 1 else 0)) = 0 := by
              rw [Finset.sum_sub_distrib,
                Finset.sum_eq_single i
                  (fun k _ hki ↦ by simp [show k.1 ≠ i.1 from fun h ↦ hki (Fin.ext h)])
                  (fun h ↦ (h (Finset.mem_univ _)).elim),
                Finset.sum_eq_single ⟨i.1 + 1, hi1⟩
                  (fun k _ hki ↦ by simp [show k.1 ≠ i.1 + 1 from fun h ↦ hki (Fin.ext h)])
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
              simp
            rw [hpair, neg_zero]
        rw [hsum]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦
          Submodule.subset_span ⟨k, rfl⟩))

/-- The concrete standard Chevalley datum of type `A_l` (`hl : (DynkinType.A l).Valid`, i.e.
`1 ≤ l`, `dim = l + 1`, Lie algebra `sl_{l+1}`). -/
@[expose] noncomputable def classicalDatumA (l : ℕ) (hl : (DynkinType.A l).Valid) :
    ChevalleyDatum (.A l) hl :=
  mkMatrixChevalleyDatum (ht := hl) (matHA l) (matEA l) (matFA l) (isSerreSystem_A l)
    (wtA l) (fun _ ↦ rfl) (linearIndependent_matHA l) 2 (matEA_sq l) (matFA_sq l)
    (fun i ↦ dividedPower_mem_int_of_sq_zero fun r s ↦ by
      rw [matEA_apply]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩])
    (fun i ↦ dividedPower_mem_int_of_sq_zero fun r s ↦ by
      rw [matFA_apply]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩])
    (wBasisA l)

/-- Underlying `(l + 1) × (l + 1)` matrix of a point of `classicalDatumA l hl`
over any field `K`. -/
abbrev toMatA {l : ℕ} {hl : (DynkinType.A l).Valid} {K : Type u}
    [Field K] (g : (classicalDatumA l hl).points K) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) K :=
  g.1.1

/-- The representation dimension of `classicalDatumA l hl` is `l + 1`. -/
@[simp] theorem classicalDatumA_dim (l : ℕ) (hl : (DynkinType.A l).Valid) :
    (classicalDatumA l hl).dim = l + 1 := rfl

/-- The weight table of `classicalDatumA l hl` is `wtA l`. -/
@[simp] theorem classicalDatumA_weight (l : ℕ) (hl : (DynkinType.A l).Valid) :
    (classicalDatumA l hl).weight = wtA l := rfl

private theorem matrixRepRat_classicalDatumA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (x : (DynkinType.A l).lieAlgebra hl) :
    (classicalDatumA l hl).matrixRepRat x = matrixSerreLieHom (ht := hl) (isSerreSystem_A l) x :=
  matrixRepRat_mkMatrixChevalleyDatum (ht := hl) _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- Over a field `K` of characteristic `0`, `matrixRep K` sends the Chevalley generator `e i`
to the elementary matrix `E_{i, i+1}`. -/
theorem matrixRep_classicalDatumA_e (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (i : Fin (DynkinType.A l).rank) :
    (classicalDatumA l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis hl).e i) =
      Matrix.single ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumA, matrixSerreLieHom_e]
  refine Matrix.ext fun (r s : Fin (l + 1)) ↦ ?_
  have hi : i.1 < l := i.2
  let a : Fin (l + 1) := ⟨i.1, Nat.lt_succ_of_lt hi⟩
  let b : Fin (l + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
  change (matEA l i).map (algebraMap ℚ K) r s = Matrix.single a b (1 : K) r s
  rw [Matrix.map_apply, matEA_apply, Matrix.single_apply]
  simp only [a, b, Fin.ext_iff]
  by_cases h : r.1 = i.1 ∧ s.1 = i.1 + 1
  · simp [h.1, h.2]
  · have h' : ¬(i.1 = r.1 ∧ i.1 + 1 = s.1) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [h, h']

/-- Over a field `K` of characteristic `0`, `matrixRep K` sends the Chevalley generator `f i`
to the elementary matrix `E_{i+1, i}`. -/
theorem matrixRep_classicalDatumA_f (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (i : Fin (DynkinType.A l).rank) :
    (classicalDatumA l hl).matrixRep K (1 ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis hl).f i) =
      Matrix.single ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (1 : K) := by
  rw [ChevalleyDatum.matrixRep_tmul, one_smul, matrixRepRat_classicalDatumA, matrixSerreLieHom_f]
  refine Matrix.ext fun (r s : Fin (l + 1)) ↦ ?_
  have hi : i.1 < l := i.2
  let a : Fin (l + 1) := ⟨i.1, Nat.lt_succ_of_lt hi⟩
  let b : Fin (l + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
  change (matFA l i).map (algebraMap ℚ K) r s = Matrix.single b a (1 : K) r s
  rw [Matrix.map_apply, matFA_apply, Matrix.single_apply]
  simp only [a, b, Fin.ext_iff]
  by_cases h : s.1 = i.1 ∧ r.1 = i.1 + 1
  · simp [h.1, h.2]
  · have h' : ¬(i.1 + 1 = r.1 ∧ i.1 = s.1) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
    simp [h, h']

/-- Over any field `K`, the traceless Lie subalgebra `sl_{l+1}(K)` of
`Matrix (Fin (l + 1)) (Fin (l + 1)) K`. -/
def slSubalgebra (l : ℕ) (K : Type u) [Field K] :
    LieSubalgebra K (Matrix (Fin (l + 1)) (Fin (l + 1)) K) where
  toSubmodule := LinearMap.ker (Matrix.traceLinearMap (Fin (l + 1)) K K)
  lie_mem' := fun {x y} _ _ ↦ by
    change (x * y - y * x).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Over any field `K`, membership in `slSubalgebra l K` is equivalent to having trace zero. -/
theorem mem_slSubalgebra_iff (l : ℕ) (K : Type u) [Field K]
    (M : Matrix (Fin (l + 1)) (Fin (l + 1)) K) :
    M ∈ slSubalgebra l K ↔ M.trace = 0 :=
  Iff.rfl

/-- Over a field `K` of characteristic `0`, the Lie image of `classicalDatumA l hl` equals
`slSubalgebra l K`. -/
theorem lieImage_classicalDatumA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    (classicalDatumA l hl).lieImage K = slSubalgebra l K := by
  refine (classicalDatumA l hl).lieImage_eq_of_le_of_finrank K (slSubalgebra l K) ?_ ?_ ?_
  · intro i
    change ((classicalDatumA l hl).matrixRep K
      (1 ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis hl).e i)).trace = 0
    rw [matrixRep_classicalDatumA_e, Matrix.trace]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff]
    split_ifs with h
    · omega
    · rfl
  · intro i
    change ((classicalDatumA l hl).matrixRep K
      (1 ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis hl).f i)).trace = 0
    rw [matrixRep_classicalDatumA_f, Matrix.trace]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff]
    split_ifs with h
    · omega
    · rfl
  · have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin (l + 1)) K K) := fun c ↦
      ⟨Matrix.single (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) ⟨0, Nat.succ_pos l⟩ c, by
        change (Matrix.single (⟨0, Nat.succ_pos l⟩ : Fin (l + 1))
          ⟨0, Nat.succ_pos l⟩ c).trace = c
        rw [Matrix.trace, Finset.sum_eq_single (⟨0, Nat.succ_pos l⟩ : Fin (l + 1))]
        · simp only [Matrix.diag_apply, Matrix.single_apply_same]
        · intro r _ hr
          simp only [Matrix.diag_apply, Matrix.single_apply, hr.symm, false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin (l + 1)) K K)
    have hrg : LinearMap.range (Matrix.traceLinearMap (Fin (l + 1)) K K) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hrg, finrank_top, Module.finrank_self, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one] at hrk
    change Module.finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin (l + 1)) K K)) ≤ _
    have hnr : (DynkinType.A l).numRoots = l * (l + 1) := by simp
    have hrk' : (DynkinType.A l).rank = l := rfl
    rw [hnr, hrk']
    have hmul : (l + 1) * (l + 1) = l + l * (l + 1) + 1 := by ring
    omega

/-- Over a field `K` of characteristic `0`, the trace bilinear form on the Lie image of
`classicalDatumA l hl` is nondegenerate. -/
theorem traceBilin_nondegenerate_classicalDatumA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    ((classicalDatumA l hl).traceBilin K).Nondegenerate := by
  refine ((classicalDatumA l hl).traceBilin_isSymm K).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro X hX
  apply Subtype.ext
  let M : Matrix (Fin (l + 1)) (Fin (l + 1)) K := X.1
  have hXsl : M ∈ slSubalgebra l K := by
    rw [← lieImage_classicalDatumA l hl K]; exact X.2
  have htr0 : M.trace = 0 := hXsl
  have hpair : ∀ N : Matrix (Fin (l + 1)) (Fin (l + 1)) K,
      N.trace = 0 → (M * N).trace = 0 := fun N hN ↦ by
    have hNmem : N ∈ (classicalDatumA l hl).lieImage K := by
      rw [lieImage_classicalDatumA l hl K]; exact hN
    have h := hX ⟨N, hNmem⟩
    rw [ChevalleyDatum.traceBilin_apply] at h
    exact h
  have htrS : ∀ u v : Fin (l + 1),
      (M * Matrix.single v u (1 : K)).trace = M u v := fun u v ↦ by
    rw [Matrix.trace, Finset.sum_eq_single u]
    · simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [hbv.symm]
      · intro h; exact (h (Finset.mem_univ v)).elim
    · intro a _ hau
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h
      · exact (hau h.2.symm).elim
      · exact mul_zero _
    · intro h; exact (h (Finset.mem_univ u)).elim
  have hoff : ∀ r s : Fin (l + 1), r ≠ s → M r s = 0 := fun r s hrs ↦ by
    have hN : (Matrix.single s r (1 : K)).trace = 0 := by
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.single, Matrix.of_apply]
      split_ifs with h
      · exact (hrs (h.2.trans h.1.symm)).elim
      · rfl
    have h0 := hpair (Matrix.single s r 1) hN
    rwa [htrS r s] at h0
  have hdiag_eq : ∀ r s : Fin (l + 1), M r r = M s s := fun r s ↦ by
    have hN : (Matrix.single r r (1 : K) - Matrix.single s s 1).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace, Matrix.trace,
        Finset.sum_eq_single r (fun a _ ha ↦ by simp [Matrix.single, ha.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single s (fun a _ ha ↦ by simp [Matrix.single, ha.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [Matrix.single]
    have h0 := hpair _ hN
    rw [Matrix.mul_sub, Matrix.trace_sub, htrS r r, htrS s s] at h0
    exact sub_eq_zero.mp h0
  change M = 0
  ext r s
  by_cases hrs : r = s
  · subst hrs
    have hsum : ((l + 1 : ℕ) : K) * M r r = 0 := by
      have htr_eq : M.trace = ∑ a : Fin (l + 1), M r r := by
        rw [Matrix.trace]; exact Finset.sum_congr rfl fun a _ ↦ hdiag_eq a r
      rw [htr0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr_eq
      exact htr_eq.symm
    have hne : ((l + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    exact (mul_eq_zero.mp hsum).resolve_left hne
  · exact hoff r s hrs

/-! ### Degree grading and parabolic / Borel characterizations for type `A_l` -/

/-- Integer parabolic degree grading for type `A_l`: `degA l J a = #{i ∉ J | a ≤ i}`. -/
noncomputable def degA (l : ℕ) (J : Set (Fin (DynkinType.A l).rank)) (a : Fin (l + 1)) : ℤ := by
  classical
  exact ∑ i : Fin (DynkinType.A l).rank, if i ∉ J ∧ a.1 ≤ i.1 then 1 else 0

/-- Step difference of `degA l J` between consecutive indices `i` and `i + 1`. -/
theorem degA_sub_succ (l : ℕ) (J : Set (Fin (DynkinType.A l).rank))
    (i : Fin (DynkinType.A l).rank) :
    degA l J ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - degA l J ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ =
      by classical exact if i ∉ J then 1 else 0 := by
  classical
  simp only [degA, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ J <;> simp
  · intro k _ hki
    have h1 : (i.1 ≤ k.1) ↔ (i.1 + 1 ≤ k.1) := by
      have : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
      omega
    simp [h1]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Evaluation of `degA l ({k}ᶜ) a`: `1` if `a ≤ k` and `0` otherwise. -/
theorem degA_compl_singleton (l : ℕ) (k : Fin (DynkinType.A l).rank) (a : Fin (l + 1)) :
    degA l ({k}ᶜ) a = if a.1 ≤ k.1 then 1 else 0 := by
  classical
  simp only [degA]
  rw [Finset.sum_eq_single k]
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, not_false_eq_true,
      true_and]
  · intro i _ hik
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not, hik, false_and, ↓reduceIte]
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- Antitonicity of the Borel degree `degA l ∅` in the matrix index. -/
theorem degA_empty_antitone (l : ℕ) {r s : Fin (l + 1)} (hrs : r ≤ s) :
    degA l ∅ s ≤ degA l ∅ r := by
  classical
  simp only [degA, Set.mem_empty_iff_false, not_false_eq_true, true_and]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hs : s.1 ≤ i.1
  · have hr : r.1 ≤ i.1 := le_trans hrs hs
    simp [hr, hs]
  · by_cases hr : r.1 ≤ i.1 <;> simp [hr, hs]

/-- For valid type `A_l` (`hl : (DynkinType.A l).Valid`) and any `J`, the degree grading
`degA l J` is proportional (`scale = 1`) to `parabolicHeight hl J`. -/
theorem hdegA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (J : Set (Fin (DynkinType.A l).rank)) (r s : Fin (l + 1)) :
    ((degA l J r - degA l J s : ℤ) : ℚ) =
      1 * (DynkinType.A l).parabolicHeight hl J
        (fun k ↦ (((classicalDatumA l hl).weight r k -
          (classicalDatumA l hl).weight s k : ℤ) : ℚ)) := by
  let F : Fin (l + 1) → ℚ := fun a ↦
    ((degA l J a : ℤ) : ℚ) -
      (DynkinType.A l).parabolicHeight hl J (fun k ↦ ((wtA l a k : ℤ) : ℚ))
  have hstep : ∀ i : Fin (DynkinType.A l).rank,
      F ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = F ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
    intro i
    have he_ne : (classicalDatumA l hl).matrixRep ℚ
        (1 ⊗ₜ[ℚ] (DynkinType.A l).chevalleySystem hl ((DynkinType.A l).simpleIndex hl i))
        ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≠ 0 := by
      rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumA_e]
      have hi : i.1 < l := i.2
      let a : Fin (l + 1) := ⟨i.1, Nat.lt_succ_of_lt hi⟩
      let b : Fin (l + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
      change Matrix.single a b (1 : ℚ) a b ≠ 0
      simp only [Matrix.single_apply_same]
      exact one_ne_zero
    have hwt := (classicalDatumA l hl).weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero ℚ
      ((DynkinType.A l).simpleIndex hl i) he_ne
    have hwtQ : (fun k ↦ ((wtA l ⟨i.1, Nat.lt_succ_of_lt i.2⟩ k : ℤ) : ℚ)) -
        (fun k ↦ ((wtA l ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ k : ℤ) : ℚ)) =
        ((DynkinType.A l).rationalRootSystem hl).root ((DynkinType.A l).simpleIndex hl i) := by
      ext k
      have hk := congrFun hwt k
      simp only [Pi.sub_apply, classicalDatumA_weight] at hk
      simp only [Pi.sub_apply, root_rationalRootSystem]
      exact_mod_cast hk
    have hph : (DynkinType.A l).parabolicHeight hl J
        (fun k ↦ ((wtA l ⟨i.1, Nat.lt_succ_of_lt i.2⟩ k : ℤ) : ℚ)) -
        (DynkinType.A l).parabolicHeight hl J
        (fun k ↦ ((wtA l ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ k : ℤ) : ℚ)) =
        ((degA l J ⟨i.1, Nat.lt_succ_of_lt i.2⟩ -
          degA l J ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : ℤ) : ℚ) := by
      rw [← map_sub, hwtQ, degA_sub_succ]
      by_cases hi : i ∈ J
      · rw [(DynkinType.A l).parabolicHeight_root_simpleIndex_of_mem hl hi]
        simp only [hi, not_true_eq_false, ↓reduceIte, Int.cast_zero]
      · rw [(DynkinType.A l).parabolicHeight_root_simpleIndex_of_notMem hl hi]
        simp only [hi, not_false_eq_true, ↓reduceIte, Int.cast_one]
    dsimp only [F]
    push_cast at hph
    linarith
  have hconst : ∀ a : Fin (l + 1), F a = F ⟨0, Nat.succ_pos l⟩ := by
    intro a
    obtain ⟨n, hn⟩ := a
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep ⟨n, Nat.lt_of_succ_lt_succ hn⟩).symm.trans (ih (by omega))
  have hrs : F r = F s := (hconst r).trans (hconst s).symm
  have hsub : (fun k ↦ ((wtA l r k - wtA l s k : ℤ) : ℚ)) =
      (fun k ↦ ((wtA l r k : ℤ) : ℚ)) - (fun k ↦ ((wtA l s k : ℤ) : ℚ)) := by
    ext k; simp only [Int.cast_sub]; rfl
  simp only [one_mul, classicalDatumA_weight, hsub, map_sub]
  dsimp only [F] at hrs
  push_cast
  linarith

/-- Over a field `K` of characteristic `0` (`[Field K] [CharZero K]`), for valid type `A_l`
(`hl : (DynkinType.A l).Valid`) and arbitrary `J : Set (Fin (DynkinType.A l).rank)`, a matrix `M`
lies in the image of `parabolicNilradical hl K J` under `matrixRep K` iff `M ∈ slSubalgebra l K`
and `M r s = 0` whenever `degA l J r ≤ degA l J s`. -/
theorem mem_map_parabolicNilradical_A_iff (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.A l).rank))
    (M : Matrix (Fin (l + 1)) (Fin (l + 1)) K) :
    M ∈ ((DynkinType.A l).parabolicNilradical hl K J).map ((classicalDatumA l hl).matrixRep K) ↔
      M ∈ slSubalgebra l K ∧ ∀ r s : Fin (l + 1), degA l J r ≤ degA l J s → M r s = 0 := by
  have h := (classicalDatumA l hl).mem_map_parabolicNilradical_iff_of_deg K (degA l J) 1 one_pos
    (hdegA l hl J) M
  rwa [lieImage_classicalDatumA l hl K] at h

/-- Over a field `K` of characteristic `0`, a matrix `M` lies in the image of the maximal
parabolic nilradical for `J = {k}ᶜ` iff its `(r, s)`-entries vanish whenever `k < r ∨ s ≤ k`. -/
theorem mem_map_parabolicNilradical_A_compl_singleton_iff (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (k : Fin (DynkinType.A l).rank)
    (M : Matrix (Fin (l + 1)) (Fin (l + 1)) K) :
    M ∈ ((DynkinType.A l).parabolicNilradical hl K ({k}ᶜ)).map
      ((classicalDatumA l hl).matrixRep K) ↔
      ∀ r s : Fin (l + 1), (k.1 < r.1 ∨ s.1 ≤ k.1) → M r s = 0 := by
  have hmem := (classicalDatumA l hl).mem_map_parabolicNilradical_iff_of_deg K (degA l ({k}ᶜ))
    1 one_pos (hdegA l hl ({k}ᶜ)) M
  rw [lieImage_classicalDatumA] at hmem
  change M ∈ ((DynkinType.A l).parabolicNilradical hl K ({k}ᶜ)).map
      ((classicalDatumA l hl).matrixRep K) ↔
    M.trace = 0 ∧ ∀ r s : Fin (l + 1), degA l ({k}ᶜ) r ≤ degA l ({k}ᶜ) s → M r s = 0 at hmem
  have hcond : (∀ r s : Fin (l + 1), degA l ({k}ᶜ) r ≤ degA l ({k}ᶜ) s → M r s = 0) ↔
      (∀ r s : Fin (l + 1), (k.1 < r.1 ∨ s.1 ≤ k.1) → M r s = 0) := by
    refine ⟨fun h r s hrs ↦ h r s ?_, fun h r s hrs ↦ h r s ?_⟩
    · rw [degA_compl_singleton, degA_compl_singleton]
      rcases hrs with hr | hs
      · have : ¬(r.1 ≤ k.1) := by omega
        split_ifs <;> omega
      · simp only [hs, ↓reduceIte]; split_ifs <;> omega
    · rw [degA_compl_singleton, degA_compl_singleton] at hrs
      by_contra hnot; push Not at hnot
      have hr : r.1 ≤ k.1 := hnot.1
      have hs : ¬(s.1 ≤ k.1) := by omega
      simp [hr, hs] at hrs
  refine hmem.trans ?_
  rw [hcond]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun r _ ↦ h r r (by omega)

/-- Over a field `K` of characteristic `0`, a matrix `M` lies in the image of the Borel
nilradical iff it is strictly upper triangular (`s ≤ r → M r s = 0`). -/
theorem mem_map_borelNilradical_A_iff (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (M : Matrix (Fin (l + 1)) (Fin (l + 1)) K) :
    M ∈ ((DynkinType.A l).borelNilradical hl K).map ((classicalDatumA l hl).matrixRep K) ↔
      ∀ r s : Fin (l + 1), s ≤ r → M r s = 0 := by
  have hmem := (classicalDatumA l hl).mem_map_parabolicNilradical_iff_of_deg K (degA l ∅)
    1 one_pos (hdegA l hl ∅) M
  rw [lieImage_classicalDatumA] at hmem
  change M ∈ ((DynkinType.A l).borelNilradical hl K).map ((classicalDatumA l hl).matrixRep K) ↔
    M.trace = 0 ∧ ∀ r s : Fin (l + 1), degA l ∅ r ≤ degA l ∅ s → M r s = 0 at hmem
  have hdeg0 : ∀ a : Fin (l + 1), degA l ∅ a = (l : ℤ) - (a.1 : ℤ) := by
    intro a
    classical
    have hcard : (Finset.univ.filter fun i : Fin (DynkinType.A l).rank ↦ a.1 ≤ i.1).card =
        l - a.1 := by
      have heq : (Finset.univ.filter fun i : Fin (DynkinType.A l).rank ↦ a.1 ≤ i.1).map
          ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico a.1 l := by
        ext n
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Ico]
        exact ⟨fun ⟨i, hi, hni⟩ ↦ ⟨hni ▸ hi, hni ▸ i.2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨n, h2⟩, h1, rfl⟩⟩
      have hc := congrArg Finset.card heq
      rw [Finset.card_map, Nat.card_Ico] at hc
      exact hc
    simp only [degA, Set.mem_empty_iff_false, not_false_eq_true, true_and,
      Finset.sum_boole]
    rw [hcard]
    omega
  have hcond : (∀ r s : Fin (l + 1), degA l ∅ r ≤ degA l ∅ s → M r s = 0) ↔
      (∀ r s : Fin (l + 1), s ≤ r → M r s = 0) := by
    refine ⟨fun h r s hrs ↦ h r s (by rw [hdeg0, hdeg0]; omega),
      fun h r s hrs ↦ h r s ?_⟩
    rw [hdeg0, hdeg0] at hrs
    exact Fin.le_def.mpr (by omega)
  refine hmem.trans ?_
  rw [hcond]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun r _ ↦ h r r le_rfl

/-- Over a field `K` of characteristic `0`, any element of `(classicalDatumA l hl).standardParabolic
K J` has vanishing `(r, s)`-entry whenever `degA l J r < degA l J s`. -/
theorem standardParabolic_A_apply_eq_zero (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin (DynkinType.A l).rank))
    (p : (classicalDatumA l hl).standardParabolic K J)
    {r s : Fin (l + 1)} (hrs : degA l J r < degA l J s) :
    toMatA p.1 r s = 0 :=
  (classicalDatumA l hl).standardParabolic_apply_eq_zero_of_deg_lt K (degA l J) 1 one_pos
    (hdegA l hl J) p hrs

/-- Over a field `K` of characteristic `0`, any element of `(classicalDatumA l hl).borelSubgroup K`
is upper triangular (`s < r → toMatA b.1 r s = 0`). -/
theorem borelSubgroup_A_apply_eq_zero (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (b : (classicalDatumA l hl).borelSubgroup K)
    {r s : Fin (l + 1)} (hrs : s < r) :
    toMatA b.1 r s = 0 :=
  (classicalDatumA l hl).borelSubgroup_apply_eq_zero_of_lt K (degA l ∅) 1 one_pos (hdegA l hl ∅)
    (fun _ _ h ↦ degA_empty_antitone l h) b hrs

/-! ### Explicit `points K` elements for type `A_l` -/

/-- Simple positive root subgroup point `x_{α_i}(u)` in `(classicalDatumA l hl).points K`
over any field `K` (realized as `1 + u • E_{i, i+1}` in characteristic `0`). -/
noncomputable def simpleExpPosA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.A l).rank) (u : K) :
    (classicalDatumA l hl).points K :=
  (classicalDatumA l hl).rootSubgroupPoints ((DynkinType.A l).simpleIndex hl i) K
    (Multiplicative.ofAdd u)

/-- Simple negative root subgroup point `x_{-α_i}(u)` in `(classicalDatumA l hl).points K`
over any field `K` (realized as `1 + u • E_{i+1, i}` in characteristic `0`). -/
noncomputable def simpleExpNegA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.A l).rank) (u : K) :
    (classicalDatumA l hl).points K :=
  (classicalDatumA l hl).rootSubgroupPoints
    (((DynkinType.A l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.A l).simpleIndex hl i) ((DynkinType.A l).simpleIndex hl i)) K
    (Multiplicative.ofAdd u)

/-- Over a field `K` of characteristic `0`, `toMatA (simpleExpPosA l hl K i u)` equals
the elementary upper-bidiagonal transvection `1 + u • E_{i, i+1}`. -/
theorem coe_simpleExpPosA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (i : Fin (DynkinType.A l).rank) (u : K) :
    toMatA (simpleExpPosA l hl K i u) =
      1 + u • Matrix.single ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (1 : K) := by
  have hsq : ((classicalDatumA l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.A l).chevalleySystem hl
        ((DynkinType.A l).simpleIndex hl i))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumA_e, sq]
    change Matrix.single (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (l + 1))
        (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) (1 : K) *
      Matrix.single (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (l + 1))
        (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) (1 : K) = 0
    rw [matrix_single_mul_single]
    have hne : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1)) ≠
        ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
      simp [Fin.ext_iff]
    simp only [hne, ↓reduceIte]
  have h := (classicalDatumA l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    ((DynkinType.A l).simpleIndex hl i) u hsq
  rw [DynkinType.chevalleySystem_simpleIndex, matrixRep_classicalDatumA_e] at h
  exact h

/-- Over a field `K` of characteristic `0`, `toMatA (simpleExpNegA l hl K i u)` equals
the elementary lower-bidiagonal transvection `1 + u • E_{i+1, i}`. -/
theorem coe_simpleExpNegA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (i : Fin (DynkinType.A l).rank) (u : K) :
    toMatA (simpleExpNegA l hl K i u) =
      1 + u • Matrix.single ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (1 : K) := by
  have hsq : ((classicalDatumA l hl).matrixRep K
      (1 ⊗ₜ[ℚ] (DynkinType.A l).chevalleySystem hl
        (((DynkinType.A l).simplyConnectedRootDatum hl).reflectionPerm
          ((DynkinType.A l).simpleIndex hl i) ((DynkinType.A l).simpleIndex hl i)))) ^ 2 = 0 := by
    rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex, matrixRep_classicalDatumA_f, sq]
    change Matrix.single (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1))
        (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (l + 1)) (1 : K) *
      Matrix.single (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (l + 1))
        (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (l + 1)) (1 : K) = 0
    rw [matrix_single_mul_single]
    have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (l + 1)) ≠
        ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      simp [Fin.ext_iff]
    simp only [hne, ↓reduceIte]
  have h := (classicalDatumA l hl).coe_rootSubgroupPoints_eq_one_add_of_sq_zero K
    (((DynkinType.A l).simplyConnectedRootDatum hl).reflectionPerm
      ((DynkinType.A l).simpleIndex hl i) ((DynkinType.A l).simpleIndex hl i)) u hsq
  rw [DynkinType.chevalleySystem_reflectionPerm_simpleIndex, matrixRep_classicalDatumA_f] at h
  exact h

/-- Adjacent signed Weyl swap `s_i = x_i(1) x_{-i}(-1) x_i(1)` in `(classicalDatumA l hl).points K`
over any field `K`. -/
noncomputable def weylSwapA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] (i : Fin (DynkinType.A l).rank) :
    (classicalDatumA l hl).points K :=
  simpleExpPosA l hl K i 1 * simpleExpNegA l hl K i (-1) * simpleExpPosA l hl K i 1

/-- Over a field `K` of characteristic `0`, entry formula for the adjacent signed Weyl swap
`weylSwapA l hl K i`. -/
theorem coe_weylSwapA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (i : Fin (DynkinType.A l).rank) (r s : Fin (l + 1)) :
    toMatA (weylSwapA l hl K i) r s =
      if r = Equiv.swap ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ s then
        (if s.1 = i.1 then -1 else 1)
      else 0 := by
  let a : Fin (l + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let b : Fin (l + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hmat : toMatA (weylSwapA l hl K i) =
      1 - Matrix.single a a 1 - Matrix.single b b 1 +
        Matrix.single a b 1 - Matrix.single b a 1 := by
    change toMatA (simpleExpPosA l hl K i 1) * toMatA (simpleExpNegA l hl K i (-1)) *
        toMatA (simpleExpPosA l hl K i 1) = _
    rw [coe_simpleExpPosA, coe_simpleExpNegA]
    change (1 + (1 : K) • Matrix.single a b 1) * (1 + (-1 : K) • Matrix.single b a 1) *
        (1 + (1 : K) • Matrix.single a b 1) = _
    simp only [one_smul, neg_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg]
    rw [matrix_single_mul_single a b b a, matrix_single_mul_single a b a b,
      matrix_single_mul_single b a a b]
    simp only [↓reduceIte, hab.symm, mul_one]
    rw [matrix_single_mul_single a a a b]
    simp only [↓reduceIte, mul_one]
    abel
  rw [hmat]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
  by_cases hsa : s = a
  · subst hsa
    have hba : b ≠ a := hab.symm
    have hswap : Equiv.swap a b a = b := Equiv.swap_apply_left a b
    have hs1 : a.1 = i.1 := rfl
    change _ = if r = Equiv.swap a b a then if a.1 = i.1 then -1 else 1 else 0
    rw [hswap]
    simp only [hs1, ↓reduceIte]
    by_cases hrb : r = b
    · subst hrb; simp [hab, hba]
    · by_cases hra : r = a
      · subst hra; simp [hab, hba]
      · simp [hra, hrb, Ne.symm hra, Ne.symm hrb]
  · by_cases hsb : s = b
    · subst hsb
      have hswap : Equiv.swap a b b = a := Equiv.swap_apply_right a b
      have hs1 : ¬(b.1 = i.1) := by simp [b]
      change _ = if r = Equiv.swap a b b then if b.1 = i.1 then -1 else 1 else 0
      rw [hswap]
      simp only [hs1, ↓reduceIte]
      by_cases hra : r = a
      · subst hra; simp [hab, hab.symm]
      · by_cases hrb : r = b
        · subst hrb; simp [hab, hab.symm]
        · simp [hra, hrb, Ne.symm hra, Ne.symm hrb]
    · have hswap : Equiv.swap a b s = s := Equiv.swap_apply_of_ne_of_ne hsa hsb
      have hs1 : ¬(s.1 = i.1) := fun h ↦ hsa (Fin.ext h)
      change _ = if r = Equiv.swap a b s then if s.1 = i.1 then -1 else 1 else 0
      rw [hswap]
      simp only [hs1, ↓reduceIte]
      by_cases hrs : r = s
      · subst hrs; simp [Ne.symm hsa, Ne.symm hsb]
      · simp [hrs, Ne.symm hsa, Ne.symm hsb]

/-- Over a field `K` of characteristic `0`, entry formula for the inverse
`(weylSwapA l hl K i)⁻¹` (equal to the transpose of `weylSwapA l hl K i`). -/
theorem coe_weylSwapA_inv (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (i : Fin (DynkinType.A l).rank) (r s : Fin (l + 1)) :
    toMatA (weylSwapA l hl K i)⁻¹ r s =
      if s = Equiv.swap ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ r then
        (if r.1 = i.1 then -1 else 1)
      else 0 := by
  let W : Matrix (Fin (l + 1)) (Fin (l + 1)) K := toMatA (weylSwapA l hl K i)
  let Winv : Matrix (Fin (l + 1)) (Fin (l + 1)) K := toMatA (weylSwapA l hl K i)⁻¹
  have hi : i.1 < l := i.2
  let a0 : Fin (l + 1) := ⟨i.1, Nat.lt_succ_of_lt hi⟩
  let b0 : Fin (l + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
  let σ : Equiv.Perm (Fin (l + 1)) := Equiv.swap a0 b0
  have hW : ∀ p q : Fin (l + 1), W p q = if p = σ q then (if q.1 = i.1 then -1 else 1) else 0 :=
    coe_weylSwapA l hl K i
  have hWT : W * Wᵀ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · rw [Matrix.transpose_apply, hW, hW]
      have hss : σ (σ a) = a := Equiv.swap_apply_self a0 b0 a
      rw [hss]
      simp only [↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; split_ifs <;> ring
      · have hba : b ≠ a := Ne.symm hab
        simp [hba, hab]
    · intro c _ hc
      rw [hW]
      have hne : a ≠ σ c := fun h ↦ hc (by rw [h, Equiv.swap_apply_self])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hWinv_eq : Winv = Wᵀ := by
    have hmul : Winv * W = 1 := by
      change toMatA ((weylSwapA l hl K i)⁻¹ * weylSwapA l hl K i) = 1
      rw [inv_mul_cancel]; rfl
    calc Winv = Winv * (W * Wᵀ) := by rw [hWT, Matrix.mul_one]
      _ = (Winv * W) * Wᵀ := by rw [Matrix.mul_assoc]
      _ = Wᵀ := by rw [hmul, Matrix.one_mul]
  change Winv r s = _
  rw [hWinv_eq, Matrix.transpose_apply]
  exact coe_weylSwapA l hl K i s r

/-- Over a field `K` of characteristic `0`, any permutation `σ : Equiv.Perm (Fin (l + 1))` lifts
to a signed permutation matrix in `(classicalDatumA l hl).points K` for some signs
`ε : Fin (l + 1) → K` with `ε a * ε a = 1`. -/
theorem exists_signedPermA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (σ : Equiv.Perm (Fin (l + 1))) :
    ∃ (g : (classicalDatumA l hl).points K) (ε : Fin (l + 1) → K),
      (∀ a, ε a * ε a = 1) ∧
      (∀ r s, toMatA g r s = if r = σ s then ε s else 0) ∧
      (∀ r s, toMatA g⁻¹ r s = if s = σ r then ε r else 0) := by
  let P (τ : Equiv.Perm (Fin (l + 1))) : Prop :=
    ∃ (g : (classicalDatumA l hl).points K) (ε : Fin (l + 1) → K),
      (∀ a, ε a * ε a = 1) ∧
      (∀ r s, toMatA g r s = if r = τ s then ε s else 0) ∧
      (∀ r s, toMatA g⁻¹ r s = if s = τ r then ε r else 0)
  have hcomp : ∀ {σ₁ σ₂ : Equiv.Perm (Fin (l + 1))},
      P σ₁ → P σ₂ → P (σ₁ * σ₂) := by
    rintro σ₁ σ₂ ⟨g₁, ε₁, hε₁, hg₁, hg₁i⟩
    rintro ⟨g₂, ε₂, hε₂, hg₂, hg₂i⟩
    refine ⟨g₁ * g₂, fun a ↦ ε₁ (σ₂ a) * ε₂ a, fun a ↦ by
      calc (ε₁ (σ₂ a) * ε₂ a) * (ε₁ (σ₂ a) * ε₂ a)
          = (ε₁ (σ₂ a) * ε₁ (σ₂ a)) * (ε₂ a * ε₂ a) := by ring
        _ = 1 := by rw [hε₁, hε₂, mul_one], fun r s ↦ ?_, fun r s ↦ ?_⟩
    · change (toMatA g₁ * toMatA g₂) r s = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ₂ s)]
      · rw [hg₁, hg₂]
        simp only [↓reduceIte, Equiv.Perm.mul_apply]
        by_cases h : r = σ₁ (σ₂ s)
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte, zero_mul]
      · intro c _ hc; rw [hg₂]; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [mul_inv_rev]
      change (toMatA g₂⁻¹ * toMatA g₁⁻¹) r s = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ₂ r)]
      · rw [hg₂i, hg₁i]
        simp only [↓reduceIte, Equiv.Perm.mul_apply]
        by_cases h : s = σ₁ (σ₂ r)
        · simp only [h, ↓reduceIte]; ring
        · simp only [h, ↓reduceIte, mul_zero]
      · intro c _ hc; rw [hg₂i]; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hadj : ∀ i : Fin (DynkinType.A l).rank,
      P (Equiv.swap ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := fun i ↦
    ⟨weylSwapA l hl K i, fun a ↦ if a.1 = i.1 then -1 else 1,
      fun a ↦ by dsimp only; split_ifs <;> ring,
      coe_weylSwapA l hl K i, coe_weylSwapA_inv l hl K i⟩
  have hswap : ∀ (a b : Fin (l + 1)), a.1 < b.1 → P (Equiv.swap a b) := by
    have hdist : ∀ d : ℕ, ∀ (a b : Fin (l + 1)),
        b.1 = a.1 + d + 1 → P (Equiv.swap a b) := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        have ha_lt : a.1 < (DynkinType.A l).rank := by change a.1 < l; omega
        have h := hadj ⟨a.1, ha_lt⟩
        have ha : (⟨a.1, Nat.lt_succ_of_lt ha_lt⟩ : Fin (l + 1)) = a := Fin.ext rfl
        have hb : (⟨a.1 + 1, Nat.succ_lt_succ ha_lt⟩ : Fin (l + 1)) = b :=
          Fin.ext (by dsimp; omega)
        simpa [ha, hb] using h
      | succ d ih =>
        intro a b hab
        let b' : Fin (l + 1) := ⟨b.1 - 1, by omega⟩
        have hb'_lt : b.1 - 1 < (DynkinType.A l).rank := by change b.1 - 1 < l; omega
        have h1 := ih a b' (by dsimp [b']; omega)
        have h2 := hadj ⟨b.1 - 1, hb'_lt⟩
        have hb' : (⟨b.1 - 1, Nat.lt_succ_of_lt hb'_lt⟩ : Fin (l + 1)) = b' := Fin.ext rfl
        have hb : (⟨b.1 - 1 + 1, Nat.succ_lt_succ hb'_lt⟩ : Fin (l + 1)) = b :=
          Fin.ext (by dsimp; omega)
        rw [hb', hb] at h2
        have hconj : Equiv.swap b' b * Equiv.swap a b' * Equiv.swap b' b = Equiv.swap a b := by
          refine Equiv.ext fun x ↦ ?_
          have ha_ne_b' : a ≠ b' := by simp [b', Fin.ext_iff]; omega
          have ha_ne_b : a ≠ b := by simp [Fin.ext_iff]; omega
          have hb'_ne_b : b' ≠ b := by simp [b', Fin.ext_iff]; omega
          by_cases hxa : x = a
          · subst hxa
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha_ne_b' ha_ne_b,
              Equiv.swap_apply_left]
          · by_cases hxb : x = b
            · subst hxb
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne ha_ne_b' ha_ne_b]
            · by_cases hxb' : x = b'
              · subst hxb'
                simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne ha_ne_b.symm hb'_ne_b.symm,
                  Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha_ne_b'.symm hb'_ne_b]
              · simp only [Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hxb' hxb,
                  Equiv.swap_apply_of_ne_of_ne hxa hxb',
                  Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [← hconj]
        exact hcomp (hcomp h2 h1) h2
    intro a b hab
    exact hdist (b.1 - a.1 - 1) a b (by omega)
  change P σ
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · refine ⟨1, fun _ ↦ 1, fun _ ↦ one_mul 1, fun r s ↦ ?_, fun r s ↦ ?_⟩
    · change (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) r s = _
      rw [Matrix.one_apply]; rfl
    · rw [inv_one]
      change (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) r s = _
      rw [Matrix.one_apply]; simp [eq_comm]
  · intro τ x y hxy hτ
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · exact hcomp (hswap x y hlt) hτ
    · rw [Equiv.swap_comm]
      exact hcomp (hswap y x hgt) hτ

/-- Over a field `K` of characteristic `0`, every elementary transvection `1 + u • E_{r, s}`
(`r ≠ s`) belongs to `(classicalDatumA l hl).points K`. -/
theorem exists_transvectionA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (r s : Fin (l + 1)) (hrs : r ≠ s) (u : K) :
    ∃ g : (classicalDatumA l hl).points K,
      toMatA g = 1 + u • Matrix.single r s 1 := by
  have hl1 : 1 ≤ l := DynkinType.valid_A.mp hl
  have h0_lt : 0 < (DynkinType.A l).rank := by change 0 < l; omega
  let i0 : Fin (DynkinType.A l).rank := ⟨0, h0_lt⟩
  let a0 : Fin (l + 1) := ⟨0, Nat.lt_succ_of_lt h0_lt⟩
  let b0 : Fin (l + 1) := ⟨1, Nat.succ_lt_succ h0_lt⟩
  let σ : Equiv.Perm (Fin (l + 1)) :=
    Equiv.swap (Equiv.swap a0 r b0) s * Equiv.swap a0 r
  have hσ0 : σ a0 = r := by
    have hne : Equiv.swap a0 r b0 ≠ r := by
      intro h
      have h01 : b0 = a0 := (Equiv.swap a0 r).injective (h.trans (Equiv.swap_apply_left a0 r).symm)
      simp [a0, b0, Fin.ext_iff] at h01
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne.symm hrs]
  have hσ1 : σ b0 = s := by
    simp [σ, Equiv.Perm.mul_apply]
  obtain ⟨w, ε, hε, hw, hwi⟩ := exists_signedPermA l hl K σ
  let c : K := u * ε a0 * ε b0
  refine ⟨w * simpleExpPosA l hl K i0 c * w⁻¹, ?_⟩
  let W : Matrix (Fin (l + 1)) (Fin (l + 1)) K := toMatA w
  let Winv : Matrix (Fin (l + 1)) (Fin (l + 1)) K := toMatA w⁻¹
  have hWW : W * Winv = 1 := by
    change toMatA (w * w⁻¹) = 1
    rw [mul_inv_cancel]; rfl
  change W * toMatA (simpleExpPosA l hl K i0 c) * Winv = _
  rw [coe_simpleExpPosA, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hWW,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext p q
  change (c • (W * Matrix.single a0 b0 (1 : K) * Winv)) p q = _
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single b0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a0]
    · change c * (toMatA w p a0 * 1 * toMatA w⁻¹ b0 q) = u * Matrix.single r s (1 : K) p q
      rw [mul_one, hw, hwi, hσ0, hσ1]
      simp only [Matrix.single, Matrix.of_apply]
      by_cases h1 : p = r
      · by_cases h2 : q = s
        · subst h1 h2
          simp only [and_self, ↓reduceIte, mul_one, c]
          calc u * ε a0 * ε b0 * (ε a0 * ε b0)
              = u * (ε a0 * ε a0) * (ε b0 * ε b0) := by ring
            _ = u := by rw [hε a0, hε b0, mul_one, mul_one]
        · simp [h1, h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    · intro x _ hxa; simp [Matrix.single, hxa.symm]
    · intro h; exact (h (Finset.mem_univ a0)).elim
  · intro x _ hxb
    have h0 : (W * Matrix.single a0 b0 (1 : K)) p x = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [Matrix.single, hxb.symm]
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ b0)).elim

/-- Over a field `K` of characteristic `0`, every lower-left block unipotent matrix `1 + L`
(`L r s = 0` unless `k ≤ r.1 ∧ s.1 < k`) belongs to `(classicalDatumA l hl).points K`,
with inverse `1 - L`. -/
theorem exists_blockLowerExpA (l : ℕ) (hl : (DynkinType.A l).Valid)
    (K : Type u) [Field K] [CharZero K] (k : ℕ)
    (L : Matrix (Fin (l + 1)) (Fin (l + 1)) K)
    (hL : ∀ r s : Fin (l + 1), ¬(k ≤ r.1 ∧ s.1 < k) → L r s = 0) :
    ∃ g : (classicalDatumA l hl).points K,
      toMatA g = 1 + L ∧ toMatA g⁻¹ = 1 - L := by
  have hmul0 : ∀ (A B : Matrix (Fin (l + 1)) (Fin (l + 1)) K),
      (∀ r s : Fin (l + 1), ¬(k ≤ r.1 ∧ s.1 < k) → A r s = 0) →
      (∀ r s : Fin (l + 1), ¬(k ≤ r.1 ∧ s.1 < k) → B r s = 0) →
      A * B = 0 := fun A B hA hB ↦ by
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c.1 < k
    · rw [hB c s (by omega), mul_zero]
    · rw [hA r c (by omega), zero_mul]
  let S : Finset (Fin (l + 1) × Fin (l + 1)) :=
    Finset.univ.filter fun p ↦ k ≤ p.1.1 ∧ p.2.1 < k
  have hbuild : ∀ T : Finset (Fin (l + 1) × Fin (l + 1)), T ⊆ S →
      ∃ g : (classicalDatumA l hl).points K,
        toMatA g = 1 + ∑ p ∈ T, L p.1 p.2 • Matrix.single p.1 p.2 (1 : K) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨1, by rw [Finset.sum_empty, add_zero]; rfl⟩
    | @insert p T' hp ih =>
      intro hsub
      have hpS : p ∈ S := hsub (Finset.mem_insert_self p T')
      have hp_cond : k ≤ p.1.1 ∧ p.2.1 < k := (Finset.mem_filter.mp hpS).2
      have hp_ne : p.1 ≠ p.2 := fun h ↦ by omega
      obtain ⟨g1, hg1⟩ := exists_transvectionA l hl K p.1 p.2 hp_ne (L p.1 p.2)
      obtain ⟨g2, hg2⟩ := ih (Finset.Subset.trans (Finset.subset_insert p T') hsub)
      refine ⟨g1 * g2, ?_⟩
      change toMatA g1 * toMatA g2 = _
      rw [hg1, hg2, Finset.sum_insert hp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      have hA : ∀ r s : Fin (l + 1), ¬(k ≤ r.1 ∧ s.1 < k) →
          (L p.1 p.2 • Matrix.single p.1 p.2 (1 : K)) r s = 0 := fun r s hrs ↦ by
        simp only [Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
        split_ifs with h
        · exfalso; exact hrs ⟨h.1 ▸ hp_cond.1, h.2 ▸ hp_cond.2⟩
        · exact mul_zero _
      have hB : ∀ r s : Fin (l + 1), ¬(k ≤ r.1 ∧ s.1 < k) →
          (∑ q ∈ T', L q.1 q.2 • Matrix.single q.1 q.2 (1 : K)) r s = 0 := fun r s hrs ↦ by
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqS : k ≤ q.1.1 ∧ q.2.1 < k :=
          (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hq))).2
        simp only [Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
        split_ifs with h
        · exfalso; exact hrs ⟨h.1 ▸ hqS.1, h.2 ▸ hqS.2⟩
        · exact mul_zero _
      rw [hmul0 _ _ hA hB]
      abel
  obtain ⟨g, hg⟩ := hbuild S (Finset.Subset.refl S)
  have hsumL : ∑ p ∈ S, L p.1 p.2 • Matrix.single p.1 p.2 (1 : K) = L := by
    ext r s
    rw [Matrix.sum_apply]
    by_cases hrs : (r, s) ∈ S
    · rw [Finset.sum_eq_single (r, s)]
      · simp [Matrix.single]
      · intro q _ hq
        have hne : ¬(q.1 = r ∧ q.2 = s) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
        simp [Matrix.single, hne]
      · intro h; exact (h hrs).elim
    · have hcond : ¬(k ≤ r.1 ∧ s.1 < k) := by simpa [S] using hrs
      rw [hL r s hcond]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hne : ¬(q.1 = r ∧ q.2 = s) := fun ⟨h1, h2⟩ ↦
        hrs ((Prod.ext (x := q) (y := (r, s)) h1 h2) ▸ hq)
      simp [Matrix.single, hne]
  rw [hsumL] at hg
  refine ⟨g, hg, ?_⟩
  let Ginv : Matrix (Fin (l + 1)) (Fin (l + 1)) K := toMatA g⁻¹
  have hprod : (1 + L) * (1 - L) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hmul0 L L hL hL]
    abel
  have hGinvG : Ginv * (1 + L) = 1 := by
    rw [← hg]
    change toMatA (g⁻¹ * g) = 1
    rw [inv_mul_cancel]; rfl
  change Ginv = 1 - L
  calc Ginv = Ginv * ((1 + L) * (1 - L)) := by rw [hprod, Matrix.mul_one]
    _ = (Ginv * (1 + L)) * (1 - L) := by rw [Matrix.mul_assoc]
    _ = 1 - L := by rw [hGinvG, Matrix.one_mul]

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness on the nontrivial matrix ring `Matrix (Fin 2) (Fin 2) ℚ`:
`matEA 1 ⟨0, Nat.zero_lt_one⟩` is nonzero and belongs to `slSubalgebra 1 ℚ`. -/
theorem matEA_zero_mem_slSubalgebra_one_rat :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      matEA 1 ⟨0, Nat.zero_lt_one⟩ ≠ 0 ∧ matEA 1 ⟨0, Nat.zero_lt_one⟩ ∈ slSubalgebra 1 ℚ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [matEA_apply] at h01
    norm_num at h01
  · rw [mem_slSubalgebra_iff, Matrix.trace, Fin.sum_univ_two]
    change matEA 1 ⟨0, Nat.zero_lt_one⟩ 0 0 + matEA 1 ⟨0, Nat.zero_lt_one⟩ 1 1 = 0
    rw [matEA_apply, matEA_apply]
    norm_num

/-- Negative non-tautology witness on the nontrivial matrix ring `Matrix (Fin 2) (Fin 2) ℚ`:
the identity matrix `1` has trace `2 ≠ 0` and does not belong to `slSubalgebra 1 ℚ`. -/
theorem one_notMem_slSubalgebra_one_rat :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉ slSubalgebra 1 ℚ := by
  refine ⟨inferInstance, ?_⟩
  rw [mem_slSubalgebra_iff, Matrix.trace_one, Fintype.card_fin]
  norm_num

end TypeADefinitions

end TauCeti.DynkinType
