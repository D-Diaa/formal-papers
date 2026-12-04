module

public import PaperLib.Algebra.Algebra.ZeroProductDetermined.Derivations

/-!
# Zero Product Properties of Upper Triangular and Full Matrix Algebras

This module establishes the zero product determined (zpd), zero Lie product determined (zLpd),
and two-sided zero product determined (2-zpd) properties of upper triangular matrix algebras and
full matrix algebras, together with the separating truncated-polynomial matrix witnesses:

1. **Upper triangular matrix algebras**: for any commutative ring `R` and finite linearly ordered
   index type `ι` with decidable equality, Mathlib's upper triangular matrix algebra
   `Matrix.blockTriangularSubalgebra R R (id : ι → ι)` is idempotent-generated over `R`, hence
   zpd over `R`; every `R`-linear bimodule derivation from it into its dual bimodule is inner;
   and consequently it is 2-zpd over `R`.
2. **Full matrix algebras**: for any finite index type `ι` with decidable equality satisfying
   `2 ≤ Fintype.card ι`:
   * over any `R`-algebra `B` (neither commutativity nor finiteness of `B` assumed),
     `Matrix ι ι B` is idempotent-generated and zpd over `R`;
   * over any commutative `R`-algebra `C`, `Matrix ι ι C` is zLpd over `R`.
3. **Square-zero spans versus trace and separating witnesses**: over any reduced commutative ring
   `R`, every matrix in `PaperLib.Algebra.squareZeroSpan R (Matrix ι ι R)` has trace zero, so over
   a reduced nontrivial commutative ring with nonempty index type `ι`, diagonal units
   `Matrix.single i₀ i₀ 1` do not lie in `PaperLib.Algebra.squareZeroSpan R (Matrix ι ι R)` and
   `PaperLib.Algebra.squareZeroSpan R (Matrix ι ι R) ≠ ⊤`. Combining this with the truncated
   polynomial obstruction shows that for any field `F` and integers `m, n ≥ 2`, the matrix algebra
   `Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})` is both zpd and zLpd
   over `F`, yet fails to be 2-zpd over `F`.

## Main results

* `PaperLib.Algebra.isIdempotentGenerated_blockTriangularSubalgebra`,
  `PaperLib.Algebra.isZeroProductDetermined_blockTriangularSubalgebra`,
  `PaperLib.Algebra.isInner_bimoduleDerivation_dual_blockTriangularSubalgebra`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_blockTriangularSubalgebra`: idempotent
  generation, zpd, innerness of dual-bimodule derivations, and 2-zpd for upper triangular matrix
  algebras.
* `PaperLib.Matrix.isIdempotentGenerated`, `PaperLib.Matrix.isZeroProductDetermined`: idempotent
  generation and zpd for full matrix algebras `Matrix ι ι B` with `2 ≤ Fintype.card ι`.
* `PaperLib.Matrix.isZeroLieProductDetermined`: zLpd for matrix algebras `Matrix ι ι C` over a
  commutative `R`-algebra `C` with `2 ≤ Fintype.card ι`.
* `PaperLib.Matrix.trace_eq_zero_of_mem_squareZeroSpan`,
  `PaperLib.Matrix.single_diag_one_notMem_squareZeroSpan`, `PaperLib.Matrix.squareZeroSpan_ne_top`:
  vanishing of trace on `PaperLib.Algebra.squareZeroSpan` and non-containment of diagonal matrix
  units.
* `PaperLib.Algebra.isZeroProductDetermined_matrix_quotient_X_pow`,
  `PaperLib.Algebra.isZeroLieProductDetermined_matrix_quotient_X_pow`,
  `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_matrix_quotient_X_pow`: separating
  witnesses `Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})` for `2 ≤ m`
  and `2 ≤ n`.

## References

* Matej Brešar, Mateja Grašič, and Juana Sánchez Ortega, *Zero product determined matrix algebras*,
  Linear Algebra Appl. 430 (2009), 1486–1498, DOI: 10.1016/j.laa.2007.11.018.
* Matej Brešar, *Zero Product Determined Algebras*, Frontiers in Mathematics, Springer, 2021,
  DOI: 10.1007/978-3-030-80242-4.
-/

public section

open scoped Polynomial TensorProduct

namespace PaperLib

namespace Algebra

/-! ### 1. Upper triangular matrix algebras -/

section BlockTriangular

private def triUnit {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (i j : ι) (hij : i ≤ j) : Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι) :=
  ⟨Matrix.single i j (1 : R), Matrix.blockTriangular_single hij 1⟩

private def triUnitOrZero {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (i j : ι) : Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι) :=
  if hij : i ≤ j then triUnit i j hij else 0

private theorem triUnit_coe {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (i j : ι) (hij : i ≤ j) :
    ((triUnit i j hij : Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)) :
        Matrix ι ι R) =
      Matrix.single i j 1 :=
  rfl

private theorem triUnit_mul_same {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] (i j k : ι) (hij : i ≤ j) (hjk : j ≤ k) :
    (triUnit (R := R) i j hij) * (triUnit j k hjk) = triUnit i k (hij.trans hjk) := by
  apply Subtype.ext
  change Matrix.single i j (1 : R) * Matrix.single j k 1 = Matrix.single i k 1
  rw [Matrix.single_mul_single_same, mul_one]

private theorem triUnit_mul_of_ne {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {i j k l : ι} (hij : i ≤ j) (hkl : k ≤ l) (hjk : j ≠ k) :
    (triUnit (R := R) i j hij) * (triUnit k l hkl) = 0 := by
  apply Subtype.ext
  change Matrix.single i j (1 : R) * Matrix.single k l 1 = 0
  exact Matrix.single_mul_single_of_ne 1 i j k hjk 1

private theorem sum_triUnit_diag {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] :
    (∑ k : ι, triUnit (R := R) k k le_rfl) = 1 := by
  apply Subtype.ext
  change (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)).val
      (∑ k : ι, triUnit (R := R) k k le_rfl) = 1
  rw [map_sum]
  simp only [Subalgebra.coe_val, triUnit_coe, Matrix.sum_single_one]

private theorem eq_sum_smul_triUnitOrZero {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] (M : Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)) :
    M = ∑ i : ι, ∑ j : ι, (M.1 i j) • triUnitOrZero i j := by
  apply Subtype.ext
  change M.1 = (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)).val
      (∑ i : ι, ∑ j : ι, (M.1 i j) • triUnitOrZero i j)
  rw [map_sum]
  simp only [map_sum, map_smul, Subalgebra.coe_val]
  conv_lhs => rw [Matrix.matrix_eq_sum_single M.1]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i ≤ j
  · simp only [triUnitOrZero, hij, ↓reduceDIte, triUnit_coe, Matrix.smul_single, smul_eq_mul,
      mul_one]
  · have hlt : j < i := lt_of_not_ge hij
    have hzero : M.1 i j = 0 := M.2 hlt
    simp only [triUnitOrZero, hij, ↓reduceDIte, ZeroMemClass.coe_zero, smul_zero, hzero,
      Matrix.single_zero]

/-- The upper triangular matrix algebra `Matrix.blockTriangularSubalgebra R R (id : ι → ι)` is
idempotent-generated over `R`. -/
theorem isIdempotentGenerated_blockTriangularSubalgebra {R ι : Type*} [CommRing R] [Fintype ι]
    [LinearOrder ι] [DecidableEq ι] :
    IsIdempotentGenerated R (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)) := by
  rw [isIdempotentGenerated_iff, SetLike.ext_iff]
  intro M
  simp only [_root_.Algebra.mem_top, iff_true]
  let S := _root_.Algebra.adjoin R
    {e : Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι) | IsIdempotentElem e}
  have hdiag : ∀ k : ι, triUnit (R := R) k k le_rfl ∈ S := fun k ↦
    _root_.Algebra.subset_adjoin (triUnit_mul_same k k k le_rfl le_rfl)
  have hunit : ∀ (i j : ι) (hij : i ≤ j), triUnit (R := R) i j hij ∈ S := by
    intro i j hij
    by_cases heq : i = j
    · subst heq
      exact hdiag i
    · have hsum_idem : IsIdempotentElem (triUnit (R := R) i i le_rfl + triUnit i j hij) := by
        change (triUnit i i le_rfl + triUnit i j hij) * (triUnit i i le_rfl + triUnit i j hij) =
          triUnit i i le_rfl + triUnit i j hij
        rw [add_mul, mul_add, mul_add, triUnit_mul_same, triUnit_mul_same,
          triUnit_mul_of_ne hij le_rfl (Ne.symm heq), triUnit_mul_of_ne hij hij (Ne.symm heq),
          add_zero, add_zero]
      have hsum_mem : triUnit (R := R) i i le_rfl + triUnit i j hij ∈ S :=
        _root_.Algebra.subset_adjoin hsum_idem
      have hsub := S.sub_mem hsum_mem (hdiag i)
      simpa only [add_sub_cancel_left] using hsub
  have hM : M ∈ S := by
    rw [eq_sum_smul_triUnitOrZero M]
    refine S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.smul_mem ?_ (M.1 i j)
    by_cases hij : i ≤ j
    · simp only [triUnitOrZero, hij, ↓reduceDIte]
      exact hunit i j hij
    · simp only [triUnitOrZero, hij, ↓reduceDIte, S.zero_mem]
  exact hM

/-- The upper triangular matrix algebra `Matrix.blockTriangularSubalgebra R R (id : ι → ι)` is
zero product determined over `R`. -/
theorem isZeroProductDetermined_blockTriangularSubalgebra {R ι : Type*} [CommRing R] [Fintype ι]
    [LinearOrder ι] [DecidableEq ι] :
    IsZeroProductDetermined R (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)) :=
  isIdempotentGenerated_blockTriangularSubalgebra.isZeroProductDetermined

open scoped TauCeti.DualBimodule in
/-- Every `R`-linear bimodule derivation from the upper triangular matrix algebra
`Matrix.blockTriangularSubalgebra R R (id : ι → ι)` into its dual bimodule is inner. -/
theorem isInner_bimoduleDerivation_dual_blockTriangularSubalgebra {R ι : Type*} [CommRing R]
    [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (D : TauCeti.BimoduleDerivation R (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι))
      (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι) →ₗ[R] R)) :
    BimoduleDerivation.IsInner D := by
  rw [BimoduleDerivation.isInner_def]
  let T := Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)
  let e := fun (i j : ι) (hij : i ≤ j) ↦ triUnit (R := R) i j hij
  let τ : T →ₗ[R] R := -∑ k : ι, MulOpposite.op (e k k le_rfl) • D (e k k le_rfl)
  refine ⟨τ, fun a ↦ ?_⟩
  let D' : TauCeti.BimoduleDerivation R T (T →ₗ[R] R) :=
    { toFun := fun x ↦ D x - (x • τ - MulOpposite.op x • τ)
      map_add' := fun x y ↦ by
        simp only [map_add, add_smul, MulOpposite.op_add]
        abel
      map_smul' := fun r x ↦ by
        simp only [TauCeti.BimoduleDerivation.map_smul, smul_assoc, MulOpposite.op_smul,
          RingHom.id_apply, smul_sub]
      map_one_eq_zero' := by
        change D 1 - ((1 : T) • τ - MulOpposite.op (1 : T) • τ) = 0
        rw [D.map_one_eq_zero, one_smul, MulOpposite.op_one, one_smul, sub_self, sub_zero]
      leibniz' := fun x y ↦ by
        change D (x * y) - ((x * y) • τ - MulOpposite.op (x * y) • τ) =
          x • (D y - (y • τ - MulOpposite.op y • τ)) +
            MulOpposite.op y • (D x - (x • τ - MulOpposite.op x • τ))
        rw [D.leibniz, mul_smul, MulOpposite.op_mul, mul_smul]
        simp only [smul_sub, smul_comm x (MulOpposite.op y) τ]
        abel }
  have hD'_diag : ∀ i : ι, D' (e i i le_rfl) = 0 := by
    intro i
    have hdiag_idem : e i i le_rfl * e i i le_rfl = e i i le_rfl :=
      triUnit_mul_same i i i le_rfl le_rfl
    have hii_zero : MulOpposite.op (e i i le_rfl) • (e i i le_rfl • D (e i i le_rfl)) = 0 := by
      have hleib : D (e i i le_rfl) =
          e i i le_rfl • D (e i i le_rfl) + MulOpposite.op (e i i le_rfl) • D (e i i le_rfl) := by
        conv_lhs => rw [← hdiag_idem, D.leibniz]
      have hmul := congrArg (fun f : T →ₗ[R] R ↦ MulOpposite.op (e i i le_rfl) • f) hleib
      rw [smul_add, ← mul_smul, ← MulOpposite.op_mul, hdiag_idem] at hmul
      have hsub := congrArg
        (fun f : T →ₗ[R] R ↦ f - MulOpposite.op (e i i le_rfl) • D (e i i le_rfl)) hmul.symm
      simpa only [add_sub_cancel_right, sub_self] using hsub
    have hne_rel : ∀ k : ι, k ≠ i →
        e i i le_rfl • (MulOpposite.op (e k k le_rfl) • D (e k k le_rfl)) =
          -(MulOpposite.op (e k k le_rfl) • D (e i i le_rfl)) := by
      intro k hki
      have hik : e i i le_rfl * e k k le_rfl = 0 :=
        triUnit_mul_of_ne le_rfl le_rfl (Ne.symm hki)
      have hleib : e i i le_rfl • D (e k k le_rfl) +
          MulOpposite.op (e k k le_rfl) • D (e i i le_rfl) = 0 := by
        rw [← D.leibniz, hik, map_zero]
      have hmul := congrArg (fun f : T →ₗ[R] R ↦ MulOpposite.op (e k k le_rfl) • f) hleib
      rw [smul_add, smul_zero, ← mul_smul, ← MulOpposite.op_mul,
        triUnit_mul_same k k k le_rfl le_rfl] at hmul
      rw [smul_comm]
      exact eq_neg_of_add_eq_zero_left hmul
    have hleft : e i i le_rfl • τ =
        D (e i i le_rfl) - MulOpposite.op (e i i le_rfl) • D (e i i le_rfl) := by
      simp only [τ, smul_neg, Finset.smul_sum]
      have hsum_eq :
          (∑ k : ι, e i i le_rfl • (MulOpposite.op (e k k le_rfl) • D (e k k le_rfl))) =
            ∑ k : ι, if k = i then (0 : T →ₗ[R] R)
              else -(MulOpposite.op (e k k le_rfl) • D (e i i le_rfl)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, smul_comm, hii_zero]
        · simp only [hki, ↓reduceIte, hne_rel k hki]
      rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have htot : (∑ k : ι, MulOpposite.op (e k k le_rfl) • D (e i i le_rfl)) =
          D (e i i le_rfl) := by
        rw [← Finset.sum_smul]
        have hsum_op : (∑ k : ι, MulOpposite.op (e k k le_rfl)) = 1 := by
          change (∑ k : ι, MulOpposite.opLinearEquiv R (e k k le_rfl)) = 1
          rw [← map_sum, sum_triUnit_diag]
          rfl
        rw [hsum_op, one_smul]
      have hfilt :
          (∑ k ∈ Finset.univ.filter (fun k ↦ ¬k = i),
              -(MulOpposite.op (e k k le_rfl) • D (e i i le_rfl))) =
            -(∑ k : ι, MulOpposite.op (e k k le_rfl) • D (e i i le_rfl)) +
              MulOpposite.op (e i i le_rfl) • D (e i i le_rfl) := by
        have hfilt_eq : Finset.univ.filter (fun k ↦ ¬k = i) = Finset.univ.erase i := by
          ext k
          simp [and_comm]
        rw [hfilt_eq, Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        abel
      rw [hfilt, htot]
      abel
    have hright : MulOpposite.op (e i i le_rfl) • τ =
        -(MulOpposite.op (e i i le_rfl) • D (e i i le_rfl)) := by
      simp only [τ, smul_neg, Finset.smul_sum]
      have hsum_eq :
          (∑ k : ι, MulOpposite.op (e i i le_rfl) •
              (MulOpposite.op (e k k le_rfl) • D (e k k le_rfl))) =
            MulOpposite.op (e i i le_rfl) • D (e i i le_rfl) := by
        rw [Finset.sum_eq_single i]
        · rw [← mul_smul, ← MulOpposite.op_mul, hdiag_idem]
        · intro k _ hki
          rw [← mul_smul, ← MulOpposite.op_mul, triUnit_mul_of_ne le_rfl le_rfl hki,
            MulOpposite.op_zero, zero_smul]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      rw [hsum_eq]
    change D (e i i le_rfl) - (e i i le_rfl • τ - MulOpposite.op (e i i le_rfl) • τ) = 0
    rw [hleft, hright]
    abel
  have hD'_unit : ∀ (i j : ι) (hij : i ≤ j), D' (e i j hij) = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq
      exact hD'_diag i
    · have hdecomp : e i j hij = (e i i le_rfl * e i j hij) * e j j le_rfl := by
        rw [triUnit_mul_same, triUnit_mul_same]
      have hact : D' (e i j hij) =
          MulOpposite.op (e j j le_rfl) • (e i i le_rfl • D' (e i j hij)) := by
        conv_lhs => rw [hdecomp]
        rw [D'.leibniz, D'.leibniz, hD'_diag i, hD'_diag j, smul_zero, smul_zero, add_zero,
          zero_add]
      ext Y
      rw [hact, TauCeti.DualBimodule.op_smul_linearMap_apply,
        TauCeti.DualBimodule.smul_linearMap_apply, MulOpposite.unop_op]
      have hY0 : e j j le_rfl * Y * e i i le_rfl = 0 := by
        apply Subtype.ext
        change Matrix.single j j (1 : R) * Y.1 * Matrix.single i i 1 = 0
        rw [Matrix.single_mul_mul_single]
        have hij_lt : i < j := lt_of_le_of_ne hij heq
        have hYji : Y.1 j i = 0 := Y.2 hij_lt
        rw [hYji, mul_zero, zero_mul, Matrix.single_zero]
      rw [hY0, map_zero, LinearMap.zero_apply]
  have hD'_zero : D' a = 0 := by
    conv_lhs => rw [eq_sum_smul_triUnitOrZero a]
    simp only [map_sum, TauCeti.BimoduleDerivation.map_smul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i ≤ j
    · simp only [triUnitOrZero, hij, ↓reduceDIte]
      rw [hD'_unit i j hij, smul_zero]
    · simp only [triUnitOrZero, hij, ↓reduceDIte, map_zero, smul_zero]
  change D a - (a • τ - MulOpposite.op a • τ) = 0 at hD'_zero
  exact sub_eq_zero.mp hD'_zero

/-- The upper triangular matrix algebra `Matrix.blockTriangularSubalgebra R R (id : ι → ι)` is
two-sided zero product determined over `R`. -/
theorem isTwoSidedZeroProductDetermined_blockTriangularSubalgebra {R ι : Type*} [CommRing R]
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] :
    IsTwoSidedZeroProductDetermined R
      (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)) :=
  @IsZeroProductDetermined.isTwoSidedZeroProductDetermined_of_forall_dual_isInner
    R (Matrix.blockTriangularSubalgebra R R (_root_.id : ι → ι)) _ _ _
    isZeroProductDetermined_blockTriangularSubalgebra
    fun D ↦ isInner_bimoduleDerivation_dual_blockTriangularSubalgebra D

end BlockTriangular

end Algebra

namespace Matrix

open _root_.Matrix

/-! ### 2. Full matrix algebras and square-zero span versus trace -/

section FullMatrixZpd

/-- For any finite index type `ι` with `2 ≤ Fintype.card ι` and any `R`-algebra `B`, the matrix
algebra `Matrix ι ι B` is idempotent-generated over `R`. -/
theorem isIdempotentGenerated {R ι B : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Ring B]
    [Algebra R B] (hcard : 2 ≤ Fintype.card ι) :
    Algebra.IsIdempotentGenerated R (Matrix ι ι B) := by
  rw [Algebra.isIdempotentGenerated_iff, eq_top_iff]
  intro M _
  let S := _root_.Algebra.adjoin R {E : Matrix ι ι B | IsIdempotentElem E}
  have hdiag_one : ∀ i : ι, single i i (1 : B) ∈ S := fun i ↦
    _root_.Algebra.subset_adjoin (by change single i i (1 : B) * single i i 1 = single i i 1; simp)
  have hoff : ∀ {i j : ι}, i ≠ j → ∀ b : B, single i j b ∈ S := by
    intro i j hij b
    have hidem : IsIdempotentElem (single i i (1 : B) + single i j b) := by
      change (single i i (1 : B) + single i j b) * (single i i 1 + single i j b) =
        single i i 1 + single i j b
      rw [add_mul, mul_add, mul_add, single_mul_single_same, one_mul, single_mul_single_same,
        one_mul, single_mul_single_of_ne b i j i (Ne.symm hij) 1,
        single_mul_single_of_ne b i j i (Ne.symm hij) b, add_zero, add_zero]
    have hsub := S.sub_mem (_root_.Algebra.subset_adjoin hidem) (hdiag_one i)
    simpa only [add_sub_cancel_left] using hsub
  have hsingle : ∀ (i j : ι) (b : B), single i j b ∈ S := by
    intro i j b
    by_cases hij : i = j
    · subst hij
      obtain ⟨a, c, hac⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
      have hk : ∃ k : ι, k ≠ i := by
        by_cases ha : a = i
        · exact ⟨c, fun hci ↦ hac (ha.trans hci.symm)⟩
        · exact ⟨a, ha⟩
      obtain ⟨k, hki⟩ := hk
      have hprod : single i i b = single i k b * single k i (1 : B) := by
        rw [single_mul_single_same, mul_one]
      rw [hprod]
      exact S.mul_mem (hoff (Ne.symm hki) b) (hoff hki 1)
    · exact hoff hij b
  rw [matrix_eq_sum_single M]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ hsingle i j (M i j)

/-- For any finite index type `ι` with `2 ≤ Fintype.card ι` and any `R`-algebra `B`, the matrix
algebra `Matrix ι ι B` is zero product determined over `R`. -/
theorem isZeroProductDetermined {R ι B : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Ring B]
    [Algebra R B] (hcard : 2 ≤ Fintype.card ι) :
    Algebra.IsZeroProductDetermined R (Matrix ι ι B) :=
  (isIdempotentGenerated hcard).isZeroProductDetermined

end FullMatrixZpd

section FullMatrixZLpd

private lemma bilin_eq_neg_swap_of_lie_vanish {R ι C : Type*} [CommRing R] [Fintype ι]
    [CommRing C] [Algebra R C] (φ : LinearMap.BilinForm R (Matrix ι ι C))
    (hφ : ∀ X Y : Matrix ι ι C, X * Y - Y * X = 0 → φ X Y = 0) (X Y : Matrix ι ι C) :
    φ X Y = -φ Y X := by
  have hXX : φ X X = 0 := hφ X X (sub_self _)
  have hYY : φ Y Y = 0 := hφ Y Y (sub_self _)
  have hXY : φ (X + Y) (X + Y) = 0 := hφ (X + Y) (X + Y) (sub_self _)
  simp only [map_add, LinearMap.add_apply, hXX, hYY, zero_add, add_zero] at hXY
  exact eq_neg_of_add_eq_zero_right hXY

private lemma zeroLie_single_diag_left_aux {R ι C : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [CommRing C] [Algebra R C] (φ : LinearMap.BilinForm R (Matrix ι ι C))
    (hφ : ∀ X Y : Matrix ι ι C, X * Y - Y * X = 0 → φ X Y = 0) {c d : ι} (hcd : c ≠ d)
    (u v : C) :
    φ (single c c u) (single c d v) = -φ (single c d 1) (single c c (u * v)) := by
  let P : Matrix ι ι C := single c c u + single c d 1
  let Q : Matrix ι ι C := single c c (u * v) + single c d v
  have hPQ : P * Q - Q * P = 0 := by
    simp only [P, Q, add_mul, mul_add, single_mul_single_same,
      single_mul_single_of_ne _ c d c (Ne.symm hcd), add_zero]
    rw [mul_comm u (u * v), mul_one, sub_self]
  have h0 := hφ P Q hPQ
  have hdiag : φ (single c c u) (single c c (u * v)) = 0 := by
    apply hφ
    rw [single_mul_single_same, single_mul_single_same, mul_comm u (u * v), sub_self]
  have hoff : φ (single c d 1) (single c d v) = 0 := by
    apply hφ
    rw [single_mul_single_of_ne _ c d c (Ne.symm hcd),
      single_mul_single_of_ne _ c d c (Ne.symm hcd), sub_self]
  simp only [P, Q, map_add, LinearMap.add_apply, hdiag, hoff, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma zeroLie_single_swap_aux {R ι C : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [CommRing C] [Algebra R C] (φ : LinearMap.BilinForm R (Matrix ι ι C))
    (hφ : ∀ X Y : Matrix ι ι C, X * Y - Y * X = 0 → φ X Y = 0) {a b : ι} (hab : a ≠ b)
    (u v : C) :
    φ (single a b u) (single b a v) = -φ (single b a 1) (single a b (u * v)) := by
  let P : Matrix ι ι C := single a b u + single b a 1
  let Q : Matrix ι ι C := single a b (u * v) + single b a v
  have hPQ : P * Q - Q * P = 0 := by
    simp only [P, Q, add_mul, mul_add, single_mul_single_same,
      single_mul_single_of_ne _ a b a (Ne.symm hab), single_mul_single_of_ne _ b a b hab,
      zero_add, add_zero, one_mul]
    rw [mul_comm v u, mul_one, sub_self]
  have h0 := hφ P Q hPQ
  have h1 : φ (single a b u) (single a b (u * v)) = 0 := by
    apply hφ
    rw [single_mul_single_of_ne _ a b a (Ne.symm hab),
      single_mul_single_of_ne _ a b a (Ne.symm hab), sub_self]
  have h2 : φ (single b a 1) (single b a v) = 0 := by
    apply hφ
    rw [single_mul_single_of_ne _ b a b hab, single_mul_single_of_ne _ b a b hab, sub_self]
  simp only [P, Q, map_add, LinearMap.add_apply, h1, h2, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma zeroLie_single_off_off_step {R ι C : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [CommRing C] [Algebra R C] (φ : LinearMap.BilinForm R (Matrix ι ι C))
    (hφ : ∀ X Y : Matrix ι ι C, X * Y - Y * X = 0 → φ X Y = 0) {a b d : ι} (hab : a ≠ b)
    (hda : d ≠ a) (u v : C) :
    φ (single a b u) (single b d v) = φ (single a a 1) (single a d (u * v)) := by
  let P : Matrix ι ι C := single a a 1 - single a b u
  let Q : Matrix ι ι C := single b d v + single a d (u * v)
  have hPQ : P * Q - Q * P = 0 := by
    have hPQ0 : P * Q = 0 := by
      simp only [P, Q, sub_mul, mul_add, single_mul_single_same, one_mul,
        single_mul_single_of_ne _ a a b hab, single_mul_single_of_ne _ a b a (Ne.symm hab),
        zero_sub, sub_zero, neg_add_cancel]
    have hQP0 : Q * P = 0 := by
      simp only [P, Q, mul_sub, add_mul, single_mul_single_of_ne _ b d a hda,
        single_mul_single_of_ne _ a d a hda, add_zero, sub_self]
    rw [hPQ0, hQP0, sub_self]
  have h0 := hφ P Q hPQ
  have h1 : φ (single a a 1) (single b d v) = 0 := by
    apply hφ
    rw [single_mul_single_of_ne _ a a b hab, single_mul_single_of_ne _ b d a hda, sub_self]
  have h2 : φ (single a b u) (single a d (u * v)) = 0 := by
    apply hφ
    rw [single_mul_single_of_ne _ a b a (Ne.symm hab), single_mul_single_of_ne _ a d a hda,
      sub_self]
  simp only [P, Q, map_sub, map_add, LinearMap.sub_apply, h1, h2, sub_zero] at h0
  rw [zero_sub] at h0
  exact eq_of_neg_add_eq_zero h0

private lemma zeroLie_single_swap_distinct_aux {R ι C : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [CommRing C] [Algebra R C] (φ : LinearMap.BilinForm R (Matrix ι ι C))
    (hφ : ∀ X Y : Matrix ι ι C, X * Y - Y * X = 0 → φ X Y = 0)
    (τ : Matrix ι ι C →ₗ[R] R) (i₀ a b : ι) (hab : a ≠ b) (hai : a ≠ i₀) (hbi : b ≠ i₀)
    (hcase1 : ∀ x z : ι, ∀ u v : C,
      φ (single x x u) (single z z v) =
        τ (single x x u * single z z v - single z z v * single x x u))
    (hcase2 : ∀ x z d : ι, z ≠ d → ∀ u v : C,
      φ (single x x u) (single z d v) =
        τ (single x x u * single z d v - single z d v * single x x u))
    (hcase3 : ∀ x y z : ι, x ≠ y → ∀ u v : C,
      φ (single x y u) (single z z v) =
        τ (single x y u * single z z v - single z z v * single x y u))
    (hcase4 : ∀ x y z d : ι, x ≠ y → z ≠ d → ¬(y = z ∧ d = x) → ∀ u v : C,
      φ (single x y u) (single z d v) =
        τ (single x y u * single z d v - single z d v * single x y u))
    (hswap_base_right : ∀ {x : ι}, x ≠ i₀ → ∀ w : C,
      φ (single x i₀ 1) (single i₀ x w) =
        τ (single x i₀ 1 * single i₀ x w - single i₀ x w * single x i₀ 1))
    (w : C) :
    φ (single a b 1) (single b a w) =
      τ (single a b 1 * single b a w - single b a w * single a b 1) := by
  let P : Matrix ι ι C := single a b 1 + single a i₀ 1 - single b b 1 - single b i₀ 1
  let Q : Matrix ι ι C := single b a w + single b b w - single i₀ a w - single i₀ b w
  have hPQ0 : P * Q = 0 := by
    simp only [P, Q, sub_mul, mul_add, mul_sub, add_mul, single_mul_single_same,
      single_mul_single_of_ne _ a b i₀ hbi, single_mul_single_of_ne _ a i₀ b (Ne.symm hbi),
      single_mul_single_of_ne _ b b i₀ hbi, single_mul_single_of_ne _ b i₀ b (Ne.symm hbi),
      one_mul]
    abel
  have hQP0 : Q * P = 0 := by
    simp only [P, Q, sub_mul, mul_add, mul_sub, add_mul, single_mul_single_same,
      single_mul_single_of_ne _ b a b hab, single_mul_single_of_ne _ b b a (Ne.symm hab),
      single_mul_single_of_ne _ i₀ a b hab, single_mul_single_of_ne _ i₀ b a (Ne.symm hab),
      mul_one]
    abel
  have hPQ : P * Q - Q * P = 0 := by rw [hPQ0, hQP0, sub_self]
  have hzero : φ P Q - τ (P * Q - Q * P) = 0 := by rw [hφ P Q hPQ, hPQ, map_zero, sub_zero]
  let δ (X Y : Matrix ι ι C) : R := φ X Y - τ (X * Y - Y * X)
  have hδ_add_left : ∀ X₁ X₂ Y, δ (X₁ + X₂) Y = δ X₁ Y + δ X₂ Y := fun X₁ X₂ Y ↦ by
    simp only [δ, map_add, LinearMap.add_apply, add_mul, mul_add, map_sub]
    abel
  have hδ_sub_left : ∀ X₁ X₂ Y, δ (X₁ - X₂) Y = δ X₁ Y - δ X₂ Y := fun X₁ X₂ Y ↦ by
    simp only [δ, map_sub, LinearMap.sub_apply, sub_mul, mul_sub]
    abel
  have hδ_add_right : ∀ X Y₁ Y₂, δ X (Y₁ + Y₂) = δ X Y₁ + δ X Y₂ := fun X Y₁ Y₂ ↦ by
    simp only [δ, map_add, mul_add, add_mul, map_sub]
    abel
  have hδ_sub_right : ∀ X Y₁ Y₂, δ X (Y₁ - Y₂) = δ X Y₁ - δ X Y₂ := fun X Y₁ Y₂ ↦ by
    simp only [δ, map_sub, mul_sub, sub_mul]
    abel
  have h01 : δ (single a b 1) (single b b w) = 0 := sub_eq_zero.mpr (hcase3 a b b hab 1 w)
  have h02 : δ (single a b 1) (single i₀ a w) = 0 :=
    sub_eq_zero.mpr (hcase4 a b i₀ a hab (Ne.symm hai) (fun h ↦ hbi h.1) 1 w)
  have h03 : δ (single a b 1) (single i₀ b w) = 0 :=
    sub_eq_zero.mpr (hcase4 a b i₀ b hab (Ne.symm hbi) (fun h ↦ hbi h.1) 1 w)
  have h10 : δ (single a i₀ 1) (single b a w) = 0 :=
    sub_eq_zero.mpr (hcase4 a i₀ b a hai (Ne.symm hab) (fun h ↦ hbi h.1.symm) 1 w)
  have h11 : δ (single a i₀ 1) (single b b w) = 0 := sub_eq_zero.mpr (hcase3 a i₀ b hai 1 w)
  have h12 : δ (single a i₀ 1) (single i₀ a w) = 0 :=
    sub_eq_zero.mpr (hswap_base_right hai w)
  have h13 : δ (single a i₀ 1) (single i₀ b w) = 0 :=
    sub_eq_zero.mpr (hcase4 a i₀ i₀ b hai (Ne.symm hbi) (fun h ↦ hab h.2.symm) 1 w)
  have h20 : δ (single b b 1) (single b a w) = 0 :=
    sub_eq_zero.mpr (hcase2 b b a (Ne.symm hab) 1 w)
  have h21 : δ (single b b 1) (single b b w) = 0 := sub_eq_zero.mpr (hcase1 b b 1 w)
  have h22 : δ (single b b 1) (single i₀ a w) = 0 :=
    sub_eq_zero.mpr (hcase2 b i₀ a (Ne.symm hai) 1 w)
  have h23 : δ (single b b 1) (single i₀ b w) = 0 :=
    sub_eq_zero.mpr (hcase2 b i₀ b (Ne.symm hbi) 1 w)
  have h30 : δ (single b i₀ 1) (single b a w) = 0 :=
    sub_eq_zero.mpr (hcase4 b i₀ b a hbi (Ne.symm hab) (fun h ↦ hbi h.1.symm) 1 w)
  have h31 : δ (single b i₀ 1) (single b b w) = 0 := sub_eq_zero.mpr (hcase3 b i₀ b hbi 1 w)
  have h32 : δ (single b i₀ 1) (single i₀ a w) = 0 :=
    sub_eq_zero.mpr (hcase4 b i₀ i₀ a hbi (Ne.symm hai) (fun h ↦ hab h.2) 1 w)
  have h33 : δ (single b i₀ 1) (single i₀ b w) = 0 :=
    sub_eq_zero.mpr (hswap_base_right hbi w)
  have hδPQ : δ P Q = 0 := hzero
  simp only [P, Q, hδ_sub_left, hδ_add_left, hδ_sub_right, hδ_add_right, h01, h02, h03, h10,
    h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, add_zero, sub_zero] at hδPQ
  exact sub_eq_zero.mp hδPQ

/-- For any finite index type `ι` with `2 ≤ Fintype.card ι` and any commutative `R`-algebra `C`,
the matrix algebra `Matrix ι ι C` is zero Lie product determined over `R`. -/
theorem isZeroLieProductDetermined {R ι C : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [CommRing C] [Algebra R C] (hcard : 2 ≤ Fintype.card ι) :
    Algebra.IsZeroLieProductDetermined R (Matrix ι ι C) := by
  rw [Algebra.isZeroLieProductDetermined_iff]
  intro φ hφ
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let f (i j : ι) : C →ₗ[R] R :=
    if i = j then
      if i = i₀ then 0 else (φ (single i i₀ 1)).comp (singleLinearMap R i₀ i)
    else (φ (single i i 1)).comp (singleLinearMap R i j)
  let τ : Matrix ι ι C →ₗ[R] R := liftLinear R f
  have hτ_i₀ : ∀ c : C, τ (single i₀ i₀ c) = 0 := fun c ↦ by simp [τ, f]
  have hτ_diag : ∀ {i : ι}, i ≠ i₀ → ∀ c : C,
      τ (single i i c) = φ (single i i₀ 1) (single i₀ i c) := fun hi c ↦ by simp [τ, f, hi]
  have hτ_off : ∀ {i j : ι}, i ≠ j → ∀ c : C,
      τ (single i j c) = φ (single i i 1) (single i j c) := fun hij c ↦ by simp [τ, f, hij]
  have hskew := bilin_eq_neg_swap_of_lie_vanish φ hφ
  have hcase1 : ∀ (a c : ι) (u v : C),
      φ (single a a u) (single c c v) =
        τ (single a a u * single c c v - single c c v * single a a u) := by
    intro a c u v
    have hcomm : single a a u * single c c v - single c c v * single a a u = 0 := by
      by_cases hac : a = c
      · subst hac
        rw [single_mul_single_same, single_mul_single_same, mul_comm u v, sub_self]
      · rw [single_mul_single_of_ne _ a a c hac, single_mul_single_of_ne _ c c a (Ne.symm hac),
          sub_self]
    rw [hcomm, map_zero, hφ _ _ hcomm]
  have hcase2 : ∀ (a c d : ι), c ≠ d → ∀ (u v : C),
      φ (single a a u) (single c d v) =
        τ (single a a u * single c d v - single c d v * single a a u) := by
    intro a c d hcd u v
    have hdiag_left : ∀ {x y : ι}, x ≠ y → ∀ p q : C,
        φ (single x x p) (single x y q) = φ (single x x 1) (single x y (p * q)) := by
      intro x y hxy p q
      rw [zeroLie_single_diag_left_aux φ hφ hxy p q,
        zeroLie_single_diag_left_aux φ hφ hxy 1 (p * q), one_mul]
    by_cases hac : a = c
    · subst hac
      rw [single_mul_single_same, single_mul_single_of_ne _ a d a (Ne.symm hcd), sub_zero,
        hτ_off hcd, hdiag_left hcd]
    · by_cases had : a = d
      · subst had
        rw [single_mul_single_of_ne _ a a c hac, single_mul_single_same, zero_sub, map_neg,
          hτ_off hcd, mul_comm v u]
        have hpair : (single a a u + single c c u) * single c a v -
            single c a v * (single a a u + single c c u) = 0 := by
          simp only [add_mul, mul_add, single_mul_single_same,
            single_mul_single_of_ne _ a a c hac, single_mul_single_of_ne _ c a c (Ne.symm hcd),
            zero_add]
          rw [mul_comm u v, add_zero, sub_self]
        have h0 := hφ _ _ hpair
        rw [map_add, LinearMap.add_apply] at h0
        rw [eq_neg_of_add_eq_zero_left h0, hdiag_left hcd]
      · have hcomm : single a a u * single c d v - single c d v * single a a u = 0 := by
          rw [single_mul_single_of_ne _ a a c hac, single_mul_single_of_ne _ c d a (Ne.symm had),
            sub_self]
        rw [hcomm, map_zero, hφ _ _ hcomm]
  have hcase3 : ∀ (a b c : ι), a ≠ b → ∀ (u v : C),
      φ (single a b u) (single c c v) =
        τ (single a b u * single c c v - single c c v * single a b u) := by
    intro a b c hab u v
    rw [hskew, hcase2 c a b hab v u, ← neg_sub, map_neg, neg_neg]
  have hcase4 : ∀ (a b c d : ι), a ≠ b → c ≠ d → ¬(b = c ∧ d = a) → ∀ (u v : C),
      φ (single a b u) (single c d v) =
        τ (single a b u * single c d v - single c d v * single a b u) := by
    intro a b c d hab hcd hnot u v
    by_cases hbc : b = c
    · subst hbc
      have hda : d ≠ a := fun h ↦ hnot ⟨rfl, h⟩
      rw [single_mul_single_same, single_mul_single_of_ne _ b d a hda, sub_zero,
        hτ_off (Ne.symm hda), zeroLie_single_off_off_step φ hφ hab hda u v]
    · by_cases hda : d = a
      · rw [hda] at hcd hnot ⊢
        rw [hskew, zeroLie_single_off_off_step φ hφ hcd hbc v u,
          single_mul_single_of_ne _ a b c hbc, single_mul_single_same, zero_sub, map_neg,
          hτ_off (Ne.symm hbc)]
      · have hcomm : single a b u * single c d v - single c d v * single a b u = 0 := by
          rw [single_mul_single_of_ne _ a b c hbc, single_mul_single_of_ne _ c d a hda, sub_self]
        rw [hcomm, map_zero, hφ _ _ hcomm]
  have hswap_shift : ∀ {a b : ι}, a ≠ b → ∀ u v : C,
      φ (single a b u) (single b a v) = φ (single a b 1) (single b a (u * v)) := by
    intro a b hab u v
    rw [zeroLie_single_swap_aux φ hφ hab u v, zeroLie_single_swap_aux φ hφ hab 1 (u * v), one_mul]
  have hswap_base_right : ∀ {a : ι}, a ≠ i₀ → ∀ w : C,
      φ (single a i₀ 1) (single i₀ a w) =
        τ (single a i₀ 1 * single i₀ a w - single i₀ a w * single a i₀ 1) := by
    intro a ha w
    rw [single_mul_single_same, single_mul_single_same, one_mul, mul_one, map_sub, hτ_i₀, sub_zero,
      hτ_diag ha]
  have hswap_base_left : ∀ {b : ι}, i₀ ≠ b → ∀ w : C,
      φ (single i₀ b 1) (single b i₀ w) =
        τ (single i₀ b 1 * single b i₀ w - single b i₀ w * single i₀ b 1) := by
    intro b hb w
    rw [single_mul_single_same, single_mul_single_same, one_mul, mul_one, map_sub, hτ_i₀, zero_sub,
      hτ_diag (Ne.symm hb), hskew (single i₀ b 1) (single b i₀ w), hswap_shift (Ne.symm hb) w 1,
      mul_one]
  have hcase5 : ∀ (a b : ι), a ≠ b → ∀ (u v : C),
      φ (single a b u) (single b a v) =
        τ (single a b u * single b a v - single b a v * single a b u) := by
    intro a b hab u v
    rw [hswap_shift hab u v]
    have hmul : single a b u * single b a v - single b a v * single a b u =
        single a b 1 * single b a (u * v) - single b a (u * v) * single a b 1 := by
      simp only [single_mul_single_same, one_mul, mul_one, mul_comm v u]
    rw [hmul]
    by_cases hbi : b = i₀
    · subst hbi
      exact hswap_base_right hab (u * v)
    · by_cases hai : a = i₀
      · subst hai
        exact hswap_base_left hab (u * v)
      · exact zeroLie_single_swap_distinct_aux φ hφ τ i₀ a b hab hai hbi
          hcase1 hcase2 hcase3 hcase4 hswap_base_right (u * v)
  have hunit : ∀ (a b c d : ι) (u v : C),
      φ (single a b u) (single c d v) =
        τ (single a b u * single c d v - single c d v * single a b u) := by
    intro a b c d u v
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · subst hcd; exact hcase1 a c u v
      · exact hcase2 a c d hcd u v
    · by_cases hcd : c = d
      · subst hcd; exact hcase3 a b c hab u v
      · by_cases hswap : b = c ∧ d = a
        · rw [← hswap.1, hswap.2]
          exact hcase5 a b hab u v
        · exact hcase4 a b c d hab hcd hswap u v
  refine ⟨τ, fun X Y ↦ ?_⟩
  induction X using _root_.Matrix.induction_on' with
  | h_zero => simp only [zero_mul, mul_zero, sub_self, map_zero, LinearMap.zero_apply]
  | h_add X₁ X₂ hX₁ hX₂ =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, hX₁, hX₂]
    rw [← map_add]
    congr 1
    abel
  | h_std_basis a b u =>
    induction Y using _root_.Matrix.induction_on' with
    | h_zero => simp only [mul_zero, zero_mul, sub_self, map_zero]
    | h_add Y₁ Y₂ hY₁ hY₂ =>
      simp only [map_add, mul_add, add_mul, hY₁, hY₂]
      rw [← map_add]
      congr 1
      abel
    | h_std_basis c d v => exact hunit a b c d u v

end FullMatrixZLpd

section TraceAndSquareZero

/-- Every matrix in `PaperLib.Algebra.squareZeroSpan R (Matrix ι ι R)` over a reduced commutative
ring `R` has trace zero. -/
theorem trace_eq_zero_of_mem_squareZeroSpan {R ι : Type*} [CommRing R] [IsReduced R] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι R} (hM : M ∈ Algebra.squareZeroSpan R (Matrix ι ι R)) :
    M.trace = 0 := by
  have hle : Algebra.squareZeroSpan R (Matrix ι ι R) ≤
      LinearMap.ker (traceLinearMap ι R R) := by
    rw [Algebra.squareZeroSpan_def, Submodule.span_le]
    intro X hX
    rw [SetLike.mem_coe, LinearMap.mem_ker, traceLinearMap_apply]
    exact (isNilpotent_trace_of_isNilpotent ⟨2, hX⟩).eq_zero
  exact LinearMap.mem_ker.mp (hle hM)

/-- Over a reduced nontrivial commutative ring `R`, no diagonal matrix unit `single i₀ i₀ 1` lies
in `PaperLib.Algebra.squareZeroSpan R (Matrix ι ι R)`. -/
theorem single_diag_one_notMem_squareZeroSpan {R ι : Type*} [CommRing R] [IsReduced R]
    [Nontrivial R] [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    single i₀ i₀ (1 : R) ∉ Algebra.squareZeroSpan R (Matrix ι ι R) := by
  intro hmem
  have htr : (single i₀ i₀ (1 : R)).trace = 0 := trace_eq_zero_of_mem_squareZeroSpan hmem
  rw [trace_single_eq_same] at htr
  exact one_ne_zero htr

/-- Over a reduced nontrivial commutative ring `R` and a nonempty finite index type `ι`,
`PaperLib.Algebra.squareZeroSpan R (Matrix ι ι R) ≠ ⊤`. -/
theorem squareZeroSpan_ne_top {R ι : Type*} [CommRing R] [IsReduced R] [Nontrivial R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    Algebra.squareZeroSpan R (Matrix ι ι R) ≠ ⊤ := by
  intro htop
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmem : single i₀ i₀ (1 : R) ∈ Algebra.squareZeroSpan R (Matrix ι ι R) := by
    rw [htop]
    exact Submodule.mem_top
  exact single_diag_one_notMem_squareZeroSpan i₀ hmem

end TraceAndSquareZero

end Matrix

namespace Algebra

/-! ### 3. Separating witnesses over truncated polynomial rings -/

section SeparatingWitnesses

/-- For any field `F`, `m ≥ 2`, and `n : ℕ`, the matrix algebra
`Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})` is zero product
determined over `F`. -/
theorem isZeroProductDetermined_matrix_quotient_X_pow {F : Type*} [Field F] {m n : ℕ}
    (hm : 2 ≤ m) :
    IsZeroProductDetermined F
      (Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})) :=
  Matrix.isZeroProductDetermined (by simpa only [Fintype.card_fin] using hm)

/-- For any field `F`, `m ≥ 2`, and `n : ℕ`, the matrix algebra
`Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})` is zero Lie product
determined over `F`. -/
theorem isZeroLieProductDetermined_matrix_quotient_X_pow {F : Type*} [Field F] {m n : ℕ}
    (hm : 2 ≤ m) :
    IsZeroLieProductDetermined F
      (Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})) :=
  Matrix.isZeroLieProductDetermined (by simpa only [Fintype.card_fin] using hm)

/-- For any field `F` and integers `m, n ≥ 2`, the matrix algebra
`Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})` is not two-sided zero
product determined over `F`. -/
theorem not_isTwoSidedZeroProductDetermined_matrix_quotient_X_pow {F : Type*} [Field F] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ IsTwoSidedZeroProductDetermined F
        (Matrix (Fin m) (Fin m) (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})) := by
  let C := F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}
  let e : Matrix (Fin m) (Fin m) C ≃ₐ[F] Matrix (Fin m) (Fin m) F ⊗[F] C :=
    (matrixEquivTensor (Fin m) F C).trans
      (_root_.Algebra.TensorProduct.comm F C (Matrix (Fin m) (Fin m) F))
  rw [AlgEquiv.isTwoSidedZeroProductDetermined_iff e]
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hA₀ : squareZeroSpan F (Matrix (Fin m) (Fin m) F) ≠ ⊤ := Matrix.squareZeroSpan_ne_top
  exact not_isTwoSidedZeroProductDetermined_tensor_quotient_X_pow hA₀ hn

end SeparatingWitnesses

end Algebra

end PaperLib
