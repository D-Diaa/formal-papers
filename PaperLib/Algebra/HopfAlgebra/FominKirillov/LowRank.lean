module

public import PaperLib.Algebra.HopfAlgebra.FominKirillov.InductiveDiff
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Fomin–Kirillov Algebras: Low-Degree Structure, Low-Rank Cases, and Fomin–Procesi Grading

Under standard Lean axioms, development of the degree-0 and degree-1 identifications of
`FominKirillovAlgebra K n`,
explicit algebra and module isomorphisms in low ranks `n ≤ 1` and `n = 2` (including dual numbers
and `AdjoinRoot (X ^ 2)`), cyclic and swap symmetries of the three-term quadratic relation tensor,
the ascending Fomin–Procesi ideal chain `fpIdealIter`, and the public `ℕ`-grading on `CAlg K m`
together with the graded tensor product decomposition
`fpSubalgebra K m ⊗[K] FominKirillovAlgebra K m ≃ₗ[K] FominKirillovAlgebra K (m + 1)`.

## Main declarations

- **Degree-0 and degree-1 identifications**: `PaperLib.FominKirillov.fst_augExt`,
  `PaperLib.FominKirillov.degProj_one_eq_ι_snd_augExt`,
  `PaperLib.FominKirillov.range_algebraMap_eq_degSpace_zero`,
  `PaperLib.FominKirillov.algebraEquivDegSpaceZero`,
  `PaperLib.FominKirillov.range_ι_eq_degSpace_one`,
  `PaperLib.FominKirillov.genSpaceEquivDegSpaceOne`, `PaperLib.FominKirillov.degSpaceOneBasis`.
- **Low-rank isomorphisms and relation symmetries**:
  `PaperLib.FominKirillov.isEmpty_edge_of_le_one`,
  `PaperLib.FominKirillov.subsingleton_genSpace_of_le_one`,
  `PaperLib.FominKirillov.algEquivOfLeOne`,
  `PaperLib.FominKirillov.dualNumberAlgEquivTwo`, `PaperLib.FominKirillov.adjoinRootSqAlgEquivTwo`,
  `PaperLib.FominKirillov.basisTwo`, `PaperLib.FominKirillov.threeTermRelTensor`,
  `PaperLib.FominKirillov.threeTermRelTensor_cyclic`,
  `PaperLib.FominKirillov.threeTermRelTensor_swap`.
- **Ascending Fomin–Procesi ideal chain**: `PaperLib.FominKirillov.fpIdealIter`,
  `PaperLib.FominKirillov.fpIdealIter_mono`, `PaperLib.FominKirillov.freePermEquiv_mem_fpIdealIter`,
  `PaperLib.FominKirillov.skewDeriv_mem_fpIdealIter_succ`,
  `PaperLib.FominKirillov.mem_fpIdeal_iff_exists_fpIdealIter`,
  `PaperLib.FominKirillov.fpIdeal_coe_eq_iUnion`.
- **Grading on `CAlg` and `fpSubalgebra` tensor decomposition**:
  `PaperLib.FominKirillov.cAlgDegProj`,
  `PaperLib.FominKirillov.cAlgDegSpace`, `PaperLib.FominKirillov.cToFK_cAlgDegProj`,
  `PaperLib.FominKirillov.mem_cAlgDegSpace_iff`,
  `PaperLib.FominKirillov.cAlgEquivFPSubalgebra_mem_degSpace_iff`,
  `PaperLib.FominKirillov.exists_finset_sum_cAlgDegProj`,
  `PaperLib.FominKirillov.one_mem_cAlgDegSpace_zero`,
  `PaperLib.FominKirillov.cGen_mem_cAlgDegSpace_one`, `PaperLib.FominKirillov.mul_mem_cAlgDegSpace`,
  `PaperLib.FominKirillov.fpSubalgebraDecompEquiv`,
  `PaperLib.FominKirillov.fpDecompEquiv_tmul_mem_degSpace`,
  `PaperLib.FominKirillov.fpSubalgebraDecompEquiv_tmul_mem_degSpace`,
  `PaperLib.FominKirillov.degProj_fpSubalgebraDecompEquiv`,
  `PaperLib.FominKirillov.degProj_fpSubalgebraDecompEquiv_tmul`.
-/

public section

open scoped TensorProduct

namespace PaperLib

namespace FominKirillov

/-! ### 1. Degree-0 and Degree-1 Identifications and Basis -/

section DegreeZeroAndOne

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The first component of the augmentation extension `augExt K n` agrees with `counit K n`. -/
@[simp] theorem fst_augExt (a : FominKirillovAlgebra K n) :
    TrivSqZeroExt.fst (augExt K n a) = counit K n a :=
  AlgHom.congr_fun
    (algHom_ext
      (f := (TrivSqZeroExt.fstHom K K (GenSpace K n)).comp (augExt K n))
      (g := counit K n) fun i j ↦ by simp) a

/-- The degree-`1` projection equals `ι K n` applied to the second component of `augExt K n`. -/
theorem degProj_one_eq_ι_snd_augExt (a : FominKirillovAlgebra K n) :
    degProj K n 1 a = ι K n (TrivSqZeroExt.snd (augExt K n a)) := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap r =>
    rw [degProj_of_mem_of_ne one_ne_zero (algebraMap_mem_degSpace_zero r), AlgHom.commutes,
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, map_zero]
  | @gen i j _ =>
    rw [degProj_of_mem (gen_mem_degSpace i j), augExt_gen, TrivSqZeroExt.snd_inr, gen_def]
  | add _ _ ihx ihy => simp only [map_add, TrivSqZeroExt.snd_add, ihx, ihy]
  | mul x y ihx ihy =>
    have hmul : degProj K n 1 (x * y) =
        counit K n x • degProj K n 1 y + counit K n y • degProj K n 1 x := by
      obtain ⟨N₁, hx⟩ := exists_finset_sum_degProj x
      obtain ⟨N₂, hy⟩ := exists_finset_sum_degProj y
      have hsum : degProj K n 1 (x * y) =
          ∑ d₁ ∈ Finset.range (N₁ + 1), ∑ d₂ ∈ Finset.range (N₂ + 1),
            degProj K n 1 (degProj K n d₁ x * degProj K n d₂ y) := by
        conv_lhs => rw [hx, hy]
        simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      have h01 : degProj K n 1 (degProj K n 0 x * degProj K n 1 y) =
          counit K n x • degProj K n 1 y := by
        rw [degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          map_smul, degProj_of_mem (degProj_mem_degSpace 1 y)]
      have h10 : degProj K n 1 (degProj K n 1 x * degProj K n 0 y) =
          counit K n y • degProj K n 1 x := by
        rw [degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          map_smul, degProj_of_mem (degProj_mem_degSpace 1 x)]
      have h0_of_zero : ∀ z : FominKirillovAlgebra K n,
          z = ∑ d ∈ Finset.range 1, degProj K n d z → degProj K n 1 z = 0 := fun z hz ↦ by
        conv_lhs => rw [hz, Finset.range_one, Finset.sum_singleton]
        exact degProj_of_mem_of_ne one_ne_zero (degProj_mem_degSpace 0 z)
      by_cases hN₁ : N₁ = 0
      · subst hN₁
        rw [h0_of_zero x hx, smul_zero, add_zero, hsum, Finset.range_one, Finset.sum_singleton]
        by_cases hN₂ : N₂ = 0
        · subst hN₂
          rw [h0_of_zero y hy, smul_zero, Finset.range_one, Finset.sum_singleton,
            degProj_of_mem_of_ne one_ne_zero
              (mul_mem_degSpace (degProj_mem_degSpace 0 x) (degProj_mem_degSpace 0 y))]
        · rw [Finset.sum_eq_single 1
            (fun d₂ _ hd₂ ↦ degProj_of_mem_of_ne (by omega)
              (mul_mem_degSpace (degProj_mem_degSpace 0 x) (degProj_mem_degSpace d₂ y)))
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), h01]
      · by_cases hN₂ : N₂ = 0
        · subst hN₂
          rw [h0_of_zero y hy, smul_zero, zero_add, hsum, Finset.sum_eq_single 1
            (fun d₁ _ hd₁ ↦ by
              rw [Finset.range_one, Finset.sum_singleton]
              exact degProj_of_mem_of_ne (by omega)
                (mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace 0 y)))
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
            Finset.range_one, Finset.sum_singleton, h10]
        · rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ N₁)),
            Finset.sum_eq_single 1
            (fun d₁ hd₁ hd1 ↦ Finset.sum_eq_zero fun d₂ _ ↦ degProj_of_mem_of_ne
              (by have := (Finset.mem_erase.mp hd₁).1; omega)
              (mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace d₂ y)))
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩)
              h),
            Finset.sum_eq_single 1
            (fun d₂ _ hd₂ ↦ degProj_of_mem_of_ne (by omega)
              (mul_mem_degSpace (degProj_mem_degSpace 0 x) (degProj_mem_degSpace d₂ y)))
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
            Finset.sum_eq_single 0
            (fun d₂ _ hd₂ ↦ degProj_of_mem_of_ne (by omega)
              (mul_mem_degSpace (degProj_mem_degSpace 1 x) (degProj_mem_degSpace d₂ y)))
            (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N₂)) h),
            h01, h10]
    rw [hmul, ihx, ihy, map_mul, TrivSqZeroExt.snd_mul, map_add, map_smul, op_smul_eq_smul,
      map_smul, fst_augExt, fst_augExt]

/-- The degree-`0` component `degSpace K n 0` equals the range of `Algebra.linearMap K`. -/
theorem range_algebraMap_eq_degSpace_zero :
    LinearMap.range (Algebra.linearMap K (FominKirillovAlgebra K n)) = degSpace K n 0 := by
  ext a
  constructor
  · rintro ⟨r, rfl⟩
    exact algebraMap_mem_degSpace_zero r
  · intro ha
    refine ⟨counit K n a, ?_⟩
    rw [Algebra.linearMap_apply, ← degProj_zero_eq_counit, degProj_of_mem ha]

variable (K n) in
/-- Canonical `K`-linear isomorphism identifying `K` with the degree-`0` component
`degSpace K n 0` of `FominKirillovAlgebra K n`. -/
noncomputable def algebraEquivDegSpaceZero : K ≃ₗ[K] degSpace K n 0 where
  toFun r := ⟨algebraMap K (FominKirillovAlgebra K n) r, algebraMap_mem_degSpace_zero r⟩
  invFun u := counit K n u.1
  map_add' r s := Subtype.ext (map_add _ r s)
  map_smul' r s := Subtype.ext (by
    simp only [RingHom.id_apply, smul_eq_mul, map_mul, SetLike.val_smul, Algebra.smul_def])
  left_inv r := counit_algebraMap r
  right_inv u := Subtype.ext (by
    change algebraMap K (FominKirillovAlgebra K n) (counit K n u.1) = u.1
    rw [← degProj_zero_eq_counit, degProj_of_mem u.2])

@[simp] lemma algebraEquivDegSpaceZero_apply_coe (r : K) :
    (algebraEquivDegSpaceZero K n r : FominKirillovAlgebra K n) =
      algebraMap K (FominKirillovAlgebra K n) r := by
  rw [algebraEquivDegSpaceZero]; rfl

@[simp] lemma algebraEquivDegSpaceZero_symm_apply (u : degSpace K n 0) :
    (algebraEquivDegSpaceZero K n).symm u = counit K n u.1 := by
  rw [algebraEquivDegSpaceZero]; rfl

/-- The degree-`1` component `degSpace K n 1` equals the range of `ι K n`. -/
theorem range_ι_eq_degSpace_one : LinearMap.range (ι K n) = degSpace K n 1 := by
  ext a
  constructor
  · rintro ⟨v, rfl⟩
    exact ι_mem_degSpace v
  · intro ha
    refine ⟨TrivSqZeroExt.snd (augExt K n a), ?_⟩
    rw [← degProj_one_eq_ι_snd_augExt, degProj_of_mem ha]

variable (K n) in
/-- Canonical `K`-linear isomorphism identifying `GenSpace K n` with the degree-`1` component
`degSpace K n 1` of `FominKirillovAlgebra K n`. -/
noncomputable def genSpaceEquivDegSpaceOne : GenSpace K n ≃ₗ[K] degSpace K n 1 where
  toFun v := ⟨ι K n v, ι_mem_degSpace v⟩
  invFun u := TrivSqZeroExt.snd (augExt K n u.1)
  map_add' v w := Subtype.ext (map_add (ι K n) v w)
  map_smul' r v := Subtype.ext (map_smul (ι K n) r v)
  left_inv v := by simp
  right_inv u := Subtype.ext (by
    change ι K n (TrivSqZeroExt.snd (augExt K n u.1)) = u.1
    rw [← degProj_one_eq_ι_snd_augExt, degProj_of_mem u.2])

@[simp] lemma genSpaceEquivDegSpaceOne_apply_coe (v : GenSpace K n) :
    (genSpaceEquivDegSpaceOne K n v : FominKirillovAlgebra K n) = ι K n v := by
  rw [genSpaceEquivDegSpaceOne]; rfl

@[simp] lemma genSpaceEquivDegSpaceOne_symm_apply (u : degSpace K n 1) :
    (genSpaceEquivDegSpaceOne K n).symm u = TrivSqZeroExt.snd (augExt K n u.1) := by
  rw [genSpaceEquivDegSpaceOne]; rfl

variable (K n) in
/-- Canonical `Edge n`-indexed `K`-basis of the degree-`1` component `degSpace K n 1`, sending
each ordered edge `e = (i, j)` to `gen i j`. -/
noncomputable def degSpaceOneBasis : Module.Basis (Edge n) K (degSpace K n 1) :=
  (GenSpace.basis K n).map (genSpaceEquivDegSpaceOne K n)

@[simp] lemma degSpaceOneBasis_apply_coe (e : Edge n) :
    (degSpaceOneBasis K n e : FominKirillovAlgebra K n) = gen e.fst e.snd := by
  rw [degSpaceOneBasis, Module.Basis.map_apply, genSpaceEquivDegSpaceOne_apply_coe,
    GenSpace.basis_apply, ← GenSpace.gen_of_lt e.lt, gen_def]

end DegreeZeroAndOne

/-! ### 2. Low-Rank Algebra and Module Isomorphisms (`n ≤ 1` and `n = 2`) -/

section LowRank

variable {K : Type*} [CommRing K]

/-- For `n ≤ 1`, there are no ordered edges `i < j` in `Fin n`. -/
theorem isEmpty_edge_of_le_one {n : ℕ} (hn : n ≤ 1) : IsEmpty (Edge n) :=
  ⟨fun e ↦ by have := e.lt; have := e.snd.isLt; omega⟩

/-- For `n ≤ 1`, the generating space `GenSpace K n` is a subsingleton. -/
theorem subsingleton_genSpace_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (GenSpace K n) := by
  have : IsEmpty (Edge n) := isEmpty_edge_of_le_one hn
  exact (GenSpace.equivFinsupp K n).injective.subsingleton

variable (K) in
/-- For `n ≤ 1`, `FominKirillovAlgebra K n` is canonically isomorphic as a `K`-algebra to `K`. -/
noncomputable def algEquivOfLeOne {n : ℕ} (hn : n ≤ 1) : K ≃ₐ[K] FominKirillovAlgebra K n :=
  AlgEquiv.ofAlgHom (Algebra.ofId K (FominKirillovAlgebra K n)) (counit K n)
    (algHom_ext fun i j ↦ by
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp)
    (AlgHom.ext fun r ↦ counit_algebraMap r)

@[simp] lemma algEquivOfLeOne_apply {n : ℕ} (hn : n ≤ 1) (r : K) :
    algEquivOfLeOne K hn r = algebraMap K (FominKirillovAlgebra K n) r := by
  rw [algEquivOfLeOne]; rfl

@[simp] lemma algEquivOfLeOne_symm_apply {n : ℕ} (hn : n ≤ 1) (a : FominKirillovAlgebra K n) :
    (algEquivOfLeOne K hn).symm a = counit K n a := by
  rw [algEquivOfLeOne]; rfl

variable (K) in
private noncomputable def dualNumberToFK2 :
    TrivSqZeroExt K K →ₐ[K] FominKirillovAlgebra K 2 :=
  TrivSqZeroExt.lift (Algebra.ofId K (FominKirillovAlgebra K 2))
    (LinearMap.toSpanSingleton K (FominKirillovAlgebra K 2) (gen (K := K) (0 : Fin 2) 1))
    (fun r s ↦ by simp)
    (fun r s ↦ by simp [Algebra.smul_def, mul_assoc])
    (fun r s ↦ by
      simp only [op_smul_eq_smul, LinearMap.toSpanSingleton_apply, Algebra.ofId_apply,
        smul_eq_mul, Algebra.smul_def, map_mul]
      rw [mul_assoc, Algebra.commutes r (algebraMap K _ s * gen (0 : Fin 2) 1)])

variable (K) in
private noncomputable def fk2ToDualNumber :
    FominKirillovAlgebra K 2 →ₐ[K] TrivSqZeroExt K K :=
  lift
    (fun i j : Fin 2 ↦
      if i < j then TrivSqZeroExt.inr (1 : K)
      else if j < i then -TrivSqZeroExt.inr (1 : K)
      else 0)
    (fun i ↦ by simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun {i j} _ ↦ by
      fin_cases i <;> fin_cases j <;> simp [TrivSqZeroExt.inr_mul_inr])
    (fun {i j k l} hij hkl hik hil hjk hjl ↦ by
      exfalso; omega)
    (fun {i j k} hij hjk hki ↦ by
      exfalso; omega)

variable (K) in
/-- Canonical `K`-algebra isomorphism identifying the dual numbers `TrivSqZeroExt K K` with
`FominKirillovAlgebra K 2`, sending `x ↦ algebraMap K _ x.fst + x.snd • gen 0 1`. -/
noncomputable def dualNumberAlgEquivTwo :
    TrivSqZeroExt K K ≃ₐ[K] FominKirillovAlgebra K 2 :=
  AlgEquiv.ofAlgHom (dualNumberToFK2 K) (fk2ToDualNumber K)
    (algHom_ext fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp
      · change dualNumberToFK2 K (fk2ToDualNumber K (gen (0 : Fin 2) 1)) = gen (0 : Fin 2) 1
        rw [fk2ToDualNumber, lift_gen]
        simp [dualNumberToFK2]
      · change dualNumberToFK2 K (fk2ToDualNumber K (gen (1 : Fin 2) 0)) = gen (1 : Fin 2) 0
        rw [gen_swap (0 : Fin 2) 1, map_neg, map_neg, fk2ToDualNumber, lift_gen]
        simp [dualNumberToFK2]
      · simp)
    (TrivSqZeroExt.algHom_ext'
      (AlgHom.ext fun r ↦ by
        change fk2ToDualNumber K (dualNumberToFK2 K (TrivSqZeroExt.inl r)) = TrivSqZeroExt.inl r
        rw [dualNumberToFK2, TrivSqZeroExt.lift_apply_inl, Algebra.ofId_apply, AlgHom.commutes,
          TrivSqZeroExt.algebraMap_eq_inl])
      (LinearMap.ext fun r ↦ by
        change fk2ToDualNumber K (dualNumberToFK2 K (TrivSqZeroExt.inr r)) = TrivSqZeroExt.inr r
        rw [dualNumberToFK2, TrivSqZeroExt.lift_apply_inr, LinearMap.toSpanSingleton_apply,
          map_smul, fk2ToDualNumber, lift_gen]
        simp [← TrivSqZeroExt.inr_smul]))

lemma dualNumberAlgEquivTwo_apply (x : TrivSqZeroExt K K) :
    dualNumberAlgEquivTwo K x =
      algebraMap K (FominKirillovAlgebra K 2) x.fst + x.snd • gen (0 : Fin 2) 1 := by
  change dualNumberToFK2 K x = _
  rw [dualNumberToFK2, TrivSqZeroExt.lift_def]
  rfl

@[simp] lemma dualNumberAlgEquivTwo_inl (r : K) :
    dualNumberAlgEquivTwo K (TrivSqZeroExt.inl r) =
      algebraMap K (FominKirillovAlgebra K 2) r := by
  simp [dualNumberAlgEquivTwo_apply]

@[simp] lemma dualNumberAlgEquivTwo_inr (r : K) :
    dualNumberAlgEquivTwo K (TrivSqZeroExt.inr r) = r • gen (0 : Fin 2) 1 := by
  simp [dualNumberAlgEquivTwo_apply]

lemma dualNumberAlgEquivTwo_inr_one :
    dualNumberAlgEquivTwo K (TrivSqZeroExt.inr (1 : K)) = gen (0 : Fin 2) 1 := by
  simp

@[simp] lemma dualNumberAlgEquivTwo_symm_gen :
    (dualNumberAlgEquivTwo K).symm (gen (0 : Fin 2) 1) = TrivSqZeroExt.inr (1 : K) := by
  rw [← dualNumberAlgEquivTwo_inr_one, AlgEquiv.symm_apply_apply]

variable (K) in
private noncomputable def adjoinRootSqToDualNumber :
    AdjoinRoot (Polynomial.X ^ 2 : Polynomial K) →ₐ[K] TrivSqZeroExt K K :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ 2) (Algebra.ofId K (TrivSqZeroExt K K))
    (TrivSqZeroExt.inr (1 : K)) (by
      simp [pow_two, TrivSqZeroExt.inr_mul_inr])

variable (K) in
private noncomputable def dualNumberToAdjoinRootSq :
    TrivSqZeroExt K K →ₐ[K] AdjoinRoot (Polynomial.X ^ 2 : Polynomial K) :=
  TrivSqZeroExt.lift (Algebra.ofId K (AdjoinRoot (Polynomial.X ^ 2 : Polynomial K)))
    (LinearMap.toSpanSingleton K (AdjoinRoot (Polynomial.X ^ 2 : Polynomial K))
      (AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial K)))
    (fun r s ↦ by
      have hroot : AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial K) *
          AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial K) = 0 := by
        have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : Polynomial K)
        simpa [Polynomial.eval₂_pow, Polynomial.eval₂_X, pow_two] using h
      simp [hroot])
    (fun r s ↦ by simp [Algebra.smul_def, mul_assoc])
    (fun r s ↦ by
      simp only [op_smul_eq_smul, LinearMap.toSpanSingleton_apply, Algebra.ofId_apply,
        smul_eq_mul, Algebra.smul_def, map_mul]
      ring)

variable (K) in
private noncomputable def adjoinRootSqEquivDualNumber :
    AdjoinRoot (Polynomial.X ^ 2 : Polynomial K) ≃ₐ[K] TrivSqZeroExt K K :=
  AlgEquiv.ofAlgHom (adjoinRootSqToDualNumber K) (dualNumberToAdjoinRootSq K)
    (TrivSqZeroExt.algHom_ext'
      (AlgHom.ext fun r ↦ by
        change adjoinRootSqToDualNumber K (dualNumberToAdjoinRootSq K (TrivSqZeroExt.inl r)) =
          TrivSqZeroExt.inl r
        rw [dualNumberToAdjoinRootSq, TrivSqZeroExt.lift_apply_inl, Algebra.ofId_apply,
          AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl])
      (LinearMap.ext fun r ↦ by
        change adjoinRootSqToDualNumber K (dualNumberToAdjoinRootSq K (TrivSqZeroExt.inr r)) =
          TrivSqZeroExt.inr r
        rw [dualNumberToAdjoinRootSq, TrivSqZeroExt.lift_apply_inr, LinearMap.toSpanSingleton_apply,
          map_smul, adjoinRootSqToDualNumber, AdjoinRoot.liftAlgHom_root,
          ← TrivSqZeroExt.inr_smul, smul_eq_mul, mul_one]))
    (AdjoinRoot.algHom_ext (by
      change dualNumberToAdjoinRootSq K
          (adjoinRootSqToDualNumber K (AdjoinRoot.root (Polynomial.X ^ 2))) =
        AdjoinRoot.root (Polynomial.X ^ 2)
      rw [adjoinRootSqToDualNumber, AdjoinRoot.liftAlgHom_root, dualNumberToAdjoinRootSq,
        TrivSqZeroExt.lift_apply_inr, LinearMap.toSpanSingleton_apply, one_smul]))

variable (K) in
/-- Canonical `K`-algebra isomorphism
`K[X] / (X^2) = AdjoinRoot (X ^ 2) ≃ₐ[K] FominKirillovAlgebra K 2` sending `root (X ^ 2) ↦ gen 0 1`.
-/
noncomputable def adjoinRootSqAlgEquivTwo :
    AdjoinRoot (Polynomial.X ^ 2 : Polynomial K) ≃ₐ[K] FominKirillovAlgebra K 2 :=
  (adjoinRootSqEquivDualNumber K).trans (dualNumberAlgEquivTwo K)

@[simp] lemma adjoinRootSqAlgEquivTwo_root :
    adjoinRootSqAlgEquivTwo K (AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial K)) =
      gen (0 : Fin 2) 1 := by
  rw [adjoinRootSqAlgEquivTwo, AlgEquiv.trans_apply]
  change dualNumberAlgEquivTwo K
      (adjoinRootSqToDualNumber K (AdjoinRoot.root (Polynomial.X ^ 2))) = gen 0 1
  rw [adjoinRootSqToDualNumber, AdjoinRoot.liftAlgHom_root, dualNumberAlgEquivTwo_inr_one]

@[simp] lemma adjoinRootSqAlgEquivTwo_symm_gen :
    (adjoinRootSqAlgEquivTwo K).symm (gen (0 : Fin 2) 1) =
      AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial K) := by
  rw [← adjoinRootSqAlgEquivTwo_root, AlgEquiv.symm_apply_apply]

variable (K) in
private noncomputable def finTwoEquivDualNumber :
    (Fin 2 →₀ K) ≃ₗ[K] TrivSqZeroExt K K where
  toFun f := TrivSqZeroExt.inl (f 0) + TrivSqZeroExt.inr (f 1)
  invFun x := Finsupp.single (0 : Fin 2) x.fst + Finsupp.single (1 : Fin 2) x.snd
  map_add' f g := by
    apply TrivSqZeroExt.ext <;> simp
  map_smul' r f := by
    apply TrivSqZeroExt.ext <;> simp
  left_inv f := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    apply TrivSqZeroExt.ext <;> simp

variable (K) in
/-- Canonical rank-`2` `K`-basis `{1, gen 0 1}` of `FominKirillovAlgebra K 2`. -/
noncomputable def basisTwo : Module.Basis (Fin 2) K (FominKirillovAlgebra K 2) :=
  Module.Basis.ofRepr
    ((dualNumberAlgEquivTwo K).symm.toLinearEquiv.trans (finTwoEquivDualNumber K).symm)

@[simp] lemma basisTwo_zero : basisTwo K 0 = 1 := by
  change dualNumberAlgEquivTwo K (finTwoEquivDualNumber K (Finsupp.single 0 1)) = 1
  simp [finTwoEquivDualNumber]

@[simp] lemma basisTwo_one : basisTwo K 1 = gen (0 : Fin 2) 1 := by
  change dualNumberAlgEquivTwo K (finTwoEquivDualNumber K (Finsupp.single 1 1)) = gen 0 1
  simp [finTwoEquivDualNumber]

/-- `FominKirillovAlgebra K 2` is a free `K`-module (of rank `2`). -/
instance instModuleFreeTwo : Module.Free K (FominKirillovAlgebra K 2) :=
  Module.Free.of_basis (basisTwo K)

/-- The three-term quadratic relation tensor
`v_{i,j} ⊗ v_{j,k} + v_{j,k} ⊗ v_{k,i} + v_{k,i} ⊗ v_{i,j}` in `GenSpace K n ⊗[K] GenSpace K n`. -/
noncomputable def threeTermRelTensor {n : ℕ} (i j k : Fin n) :
    GenSpace K n ⊗[K] GenSpace K n :=
  GenSpace.gen i j ⊗ₜ[K] GenSpace.gen j k +
    GenSpace.gen j k ⊗ₜ[K] GenSpace.gen k i +
    GenSpace.gen k i ⊗ₜ[K] GenSpace.gen i j

lemma threeTermRelTensor_def {n : ℕ} (i j k : Fin n) :
    threeTermRelTensor (K := K) i j k =
      GenSpace.gen i j ⊗ₜ[K] GenSpace.gen j k +
        GenSpace.gen j k ⊗ₜ[K] GenSpace.gen k i +
        GenSpace.gen k i ⊗ₜ[K] GenSpace.gen i j := by
  rw [threeTermRelTensor]

/-- Cyclic invariance of the three-term quadratic relation tensor:
`r^{(3)}_{i,j,k} = r^{(3)}_{j,k,i}`. -/
theorem threeTermRelTensor_cyclic {n : ℕ} (i j k : Fin n) :
    threeTermRelTensor (K := K) i j k = threeTermRelTensor j k i := by
  simp only [threeTermRelTensor_def]
  abel

/-- Transposing the first two indices in `threeTermRelTensor` yields the reversed-order quadratic
sum `v_{k,i} ⊗ v_{j,k} + v_{j,k} ⊗ v_{i,j} + v_{i,j} ⊗ v_{k,i}` (since every term acquires two
antisymmetry signs `(-1) * (-1) = 1`). -/
theorem threeTermRelTensor_swap {n : ℕ} (i j k : Fin n) :
    threeTermRelTensor (K := K) j i k =
      GenSpace.gen k i ⊗ₜ[K] GenSpace.gen j k +
        GenSpace.gen j k ⊗ₜ[K] GenSpace.gen i j +
        GenSpace.gen i j ⊗ₜ[K] GenSpace.gen k i := by
  simp only [threeTermRelTensor_def]
  rw [GenSpace.gen_swap i j, GenSpace.gen_swap k i, GenSpace.gen_swap j k]
  simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  abel

/-- Swapping the first two indices of `threeTermRelTensor` equals the reversed-order tensor
`TensorProduct.comm K _ _ (threeTermRelTensor i j k)`. -/
theorem threeTermRelTensor_swap_eq_comm {n : ℕ} (i j k : Fin n) :
    threeTermRelTensor (K := K) j i k =
      TensorProduct.comm K (GenSpace K n) (GenSpace K n) (threeTermRelTensor i j k) := by
  simp only [threeTermRelTensor_def, map_add, TensorProduct.comm_tmul]
  rw [GenSpace.gen_swap i j, GenSpace.gen_swap j k, GenSpace.gen_swap k i]
  simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  abel

/-- Reversing the triple `(i, j, k)` to `(j, i, k)` agrees with `(i, k, j)` by cyclic invariance. -/
theorem threeTermRelTensor_swap_eq_rev {n : ℕ} (i j k : Fin n) :
    threeTermRelTensor (K := K) j i k = threeTermRelTensor i k j :=
  threeTermRelTensor_cyclic j i k

end LowRank

/-! ### 3. Fomin–Procesi Ascending Ideal Chain -/

section FPIdealChain

variable {K : Type*} [CommRing K] {m : ℕ}

variable (K m) in
/-- Inductive ascending chain `I_0 ⊆ I_1 ⊆ ⋯` of two-sided ideals in `FreeAlgebra K (Fin m)`
generating the Fomin–Procesi ideal `fpIdeal K m`: `I_0` is generated by `{ι k * ι k}`, and
`I_{r+1}` is generated by `I_r` together with all `skewDeriv K i j v` for `i < j` and `v ∈ I_r`. -/
noncomputable def fpIdealIter : ℕ → TwoSidedIdeal (FreeAlgebra K (Fin m))
  | 0 => TwoSidedIdeal.span {u | ∃ k : Fin m, u = FreeAlgebra.ι K k * FreeAlgebra.ι K k}
  | r + 1 =>
      TwoSidedIdeal.span
        ((fpIdealIter r : Set (FreeAlgebra K (Fin m))) ∪
          {u | ∃ i j : Fin m, i < j ∧ ∃ v ∈ fpIdealIter r, u = skewDeriv K i j v})

lemma fpIdealIter_zero :
    fpIdealIter K m 0 =
      TwoSidedIdeal.span {u | ∃ k : Fin m, u = FreeAlgebra.ι K k * FreeAlgebra.ι K k} := by
  rw [fpIdealIter]

lemma fpIdealIter_succ (r : ℕ) :
    fpIdealIter K m (r + 1) =
      TwoSidedIdeal.span
        ((fpIdealIter K m r : Set (FreeAlgebra K (Fin m))) ∪
          {u | ∃ i j : Fin m, i < j ∧ ∃ v ∈ fpIdealIter K m r, u = skewDeriv K i j v}) := by
  rw [fpIdealIter]

/-- The Fomin–Procesi ideal chain `fpIdealIter K m` is monotone in the iteration index. -/
theorem fpIdealIter_mono : Monotone (fpIdealIter K m) :=
  monotone_nat_of_le_succ fun _ _ hu ↦
    TwoSidedIdeal.subset_span (Or.inl hu)

/-- Every stage `fpIdealIter K m r` of the ascending chain is invariant under the symmetric-group
action `freePermEquiv K σ`. -/
theorem freePermEquiv_mem_fpIdealIter (σ : Equiv.Perm (Fin m)) :
    ∀ {r : ℕ} {u : FreeAlgebra K (Fin m)},
      u ∈ fpIdealIter K m r → freePermEquiv K σ u ∈ fpIdealIter K m r
  | 0, u, hu => by
    let I : TwoSidedIdeal (FreeAlgebra K (Fin m)) :=
      (fpIdealIter K m 0).comap (freePermEquiv K σ).toRingHom
    have hsub : {w : FreeAlgebra K (Fin m) | ∃ k : Fin m, w = FreeAlgebra.ι K k * FreeAlgebra.ι K k}
        ⊆ (I : Set _) := by
      rintro w ⟨k, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      change freePermEquiv K σ (FreeAlgebra.ι K k * FreeAlgebra.ι K k) ∈ fpIdealIter K m 0
      rw [map_mul, freePermEquiv_ι]
      exact TwoSidedIdeal.subset_span ⟨σ k, rfl⟩
    exact (TwoSidedIdeal.mem_comap (I := fpIdealIter K m 0)
      (f := (freePermEquiv K σ).toRingHom)).mp ((TwoSidedIdeal.mem_span_iff.mp hu) I hsub)
  | r + 1, u, hu => by
    let I : TwoSidedIdeal (FreeAlgebra K (Fin m)) :=
      (fpIdealIter K m (r + 1)).comap (freePermEquiv K σ).toRingHom
    have hsub : ((fpIdealIter K m r : Set (FreeAlgebra K (Fin m))) ∪
        {w | ∃ i j : Fin m, i < j ∧ ∃ v ∈ fpIdealIter K m r, w = skewDeriv K i j v}) ⊆
        (I : Set _) := by
      rintro w (hw | ⟨i, j, hij, v, hv, rfl⟩)
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
        exact fpIdealIter_mono (Nat.le_succ r) (freePermEquiv_mem_fpIdealIter σ hw)
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
        change freePermEquiv K σ (skewDeriv K i j v) ∈ fpIdealIter K m (r + 1)
        rw [freePermEquiv_skewDeriv]
        have hσv : freePermEquiv K σ v ∈ fpIdealIter K m r := freePermEquiv_mem_fpIdealIter σ hv
        rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hlt | hgt
        · exact TwoSidedIdeal.subset_span (Or.inr ⟨σ i, σ j, hlt, _, hσv, rfl⟩)
        · rw [skewDeriv_swap (σ j) (σ i), LinearMap.neg_apply]
          exact TwoSidedIdeal.neg_mem _
            (TwoSidedIdeal.subset_span (Or.inr ⟨σ j, σ i, hgt, _, hσv, rfl⟩))
    exact (TwoSidedIdeal.mem_comap (I := fpIdealIter K m (r + 1))
      (f := (freePermEquiv K σ).toRingHom)).mp ((TwoSidedIdeal.mem_span_iff.mp hu) I hsub)

/-- Any skew derivation `skewDeriv K i j` maps `fpIdealIter K m r` into `fpIdealIter K m (r + 1)`.
-/
theorem skewDeriv_mem_fpIdealIter_succ (i j : Fin m) {r : ℕ} {u : FreeAlgebra K (Fin m)}
    (hu : u ∈ fpIdealIter K m r) : skewDeriv K i j u ∈ fpIdealIter K m (r + 1) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact TwoSidedIdeal.subset_span (Or.inr ⟨i, j, hij, u, hu, rfl⟩)
  · rw [skewDeriv_self, LinearMap.zero_apply]
    exact TwoSidedIdeal.zero_mem _
  · rw [skewDeriv_swap j i, LinearMap.neg_apply]
    exact TwoSidedIdeal.neg_mem _ (TwoSidedIdeal.subset_span (Or.inr ⟨j, i, hij, u, hu, rfl⟩))

private lemma fpIdealIter_le_fpIdeal : ∀ r : ℕ, fpIdealIter K m r ≤ fpIdeal K m
  | 0 => TwoSidedIdeal.span_le.mpr (by
      rintro u ⟨k, rfl⟩
      exact sq_mem_fpIdeal k)
  | r + 1 => TwoSidedIdeal.span_le.mpr (by
      rintro u (hu | ⟨i, j, _, v, hv, rfl⟩)
      · exact fpIdealIter_le_fpIdeal r hu
      · exact skewDeriv_mem_fpIdeal i j (fpIdealIter_le_fpIdeal r hv))

/-- An element of `FreeAlgebra K (Fin m)` lies in `fpIdeal K m` if and only if it belongs to
`fpIdealIter K m r` for some `r : ℕ`. -/
theorem mem_fpIdeal_iff_exists_fpIdealIter {u : FreeAlgebra K (Fin m)} :
    u ∈ fpIdeal K m ↔ ∃ r : ℕ, u ∈ fpIdealIter K m r := by
  constructor
  · intro hu
    replace hu := mem_fpIdeal_iff.mp hu
    induction hu with
    | sq k => exact ⟨0, TwoSidedIdeal.subset_span ⟨k, rfl⟩⟩
    | zero => exact ⟨0, TwoSidedIdeal.zero_mem _⟩
    | add _ _ ihu ihv =>
      obtain ⟨r₁, hr₁⟩ := ihu
      obtain ⟨r₂, hr₂⟩ := ihv
      exact ⟨max r₁ r₂, TwoSidedIdeal.add_mem _
        (fpIdealIter_mono (le_max_left r₁ r₂) hr₁)
        (fpIdealIter_mono (le_max_right r₁ r₂) hr₂)⟩
    | neg _ ihu =>
      obtain ⟨r, hr⟩ := ihu
      exact ⟨r, TwoSidedIdeal.neg_mem _ hr⟩
    | mul_left a _ ihu =>
      obtain ⟨r, hr⟩ := ihu
      exact ⟨r, TwoSidedIdeal.mul_mem_left _ a _ hr⟩
    | mul_right b _ ihu =>
      obtain ⟨r, hr⟩ := ihu
      exact ⟨r, TwoSidedIdeal.mul_mem_right _ _ b hr⟩
    | skewDeriv i j _ ihu =>
      obtain ⟨r, hr⟩ := ihu
      exact ⟨r + 1, skewDeriv_mem_fpIdealIter_succ i j hr⟩
    | perm σ _ ihu =>
      obtain ⟨r, hr⟩ := ihu
      exact ⟨r, freePermEquiv_mem_fpIdealIter σ hr⟩
  · rintro ⟨r, hr⟩
    exact fpIdealIter_le_fpIdeal r hr

/-- The Fomin–Procesi ideal `fpIdeal K m` equals the ascending union of `fpIdealIter K m r`. -/
theorem fpIdeal_coe_eq_iUnion :
    (fpIdeal K m : Set (FreeAlgebra K (Fin m))) =
      ⋃ r : ℕ, (fpIdealIter K m r : Set (FreeAlgebra K (Fin m))) := by
  ext u
  simp [mem_fpIdeal_iff_exists_fpIdealIter]

end FPIdealChain

/-! ### 4. Public Grading on `CAlg K m` and Direct `fpSubalgebra` Tensor Decomposition -/

section CAlgGradingAndDecomp

variable {K : Type*} [CommRing K] {m : ℕ}

variable (K m) in
/-- Homogeneous degree-`d` projection on `CAlg K m`, induced by `degProj K (m + 1) d` along
`cAlgEquivFPSubalgebra K m`. -/
noncomputable def cAlgDegProj (d : ℕ) : CAlg K m →ₗ[K] CAlg K m :=
  (cAlgEquivFPSubalgebra K m).symm.toLinearMap ∘ₗ
    ((degProj K (m + 1) d).comp (fpSubalgebra K m).val.toLinearMap).codRestrict
      (fpSubalgebra K m).toSubmodule
      (fun u ↦ degProj_mem_fpSubalgebra d u.2) ∘ₗ
    (cAlgEquivFPSubalgebra K m).toLinearMap

variable (K m) in
/-- Homogeneous degree-`d` submodule of `CAlg K m`. -/
noncomputable def cAlgDegSpace (d : ℕ) : Submodule K (CAlg K m) :=
  LinearMap.range (cAlgDegProj K m d)

/-- `cToFK K m` intertwines `cAlgDegProj K m d` with `degProj K (m + 1) d`. -/
@[simp] theorem cToFK_cAlgDegProj (d : ℕ) (x : CAlg K m) :
    cToFK K m (cAlgDegProj K m d x) = degProj K (m + 1) d (cToFK K m x) := by
  rw [← cAlgEquivFPSubalgebra_apply, cAlgDegProj]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  exact (congrArg Subtype.val ((cAlgEquivFPSubalgebra K m).apply_symm_apply _)).trans
    (congrArg (degProj K (m + 1) d) (cAlgEquivFPSubalgebra_apply x))

@[simp] lemma cAlgDegProj_cAlgDegProj (d₁ d₂ : ℕ) (x : CAlg K m) :
    cAlgDegProj K m d₁ (cAlgDegProj K m d₂ x) = if d₁ = d₂ then cAlgDegProj K m d₁ x else 0 := by
  apply cToFK_injective
  rw [cToFK_cAlgDegProj, cToFK_cAlgDegProj]
  split_ifs with h
  · subst h
    rw [cToFK_cAlgDegProj, degProj_of_mem (degProj_mem_degSpace d₁ _)]
  · rw [degProj_of_mem_of_ne h (degProj_mem_degSpace d₂ _), map_zero]

/-- An element `x : CAlg K m` lies in `cAlgDegSpace K m d` if and only if `cToFK K m x` lies in
`degSpace K (m + 1) d`. -/
theorem mem_cAlgDegSpace_iff {d : ℕ} {x : CAlg K m} :
    x ∈ cAlgDegSpace K m d ↔ cToFK K m x ∈ degSpace K (m + 1) d := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [cToFK_cAlgDegProj]
    exact degProj_mem_degSpace d _
  · intro hx
    refine ⟨x, cToFK_injective ?_⟩
    rw [cToFK_cAlgDegProj, degProj_of_mem hx]

/-- `cAlgEquivFPSubalgebra K m` identifies `cAlgDegSpace K m d` with the degree-`d` component of
`fpSubalgebra K m` inside `FominKirillovAlgebra K (m + 1)`. -/
theorem cAlgEquivFPSubalgebra_mem_degSpace_iff {d : ℕ} {x : CAlg K m} :
    (cAlgEquivFPSubalgebra K m x : FominKirillovAlgebra K (m + 1)) ∈ degSpace K (m + 1) d ↔
      x ∈ cAlgDegSpace K m d := by
  rw [cAlgEquivFPSubalgebra_apply, mem_cAlgDegSpace_iff]

lemma cAlgDegProj_mem_cAlgDegSpace (d : ℕ) (x : CAlg K m) :
    cAlgDegProj K m d x ∈ cAlgDegSpace K m d :=
  ⟨x, rfl⟩

@[simp] lemma cAlgDegProj_of_mem {d : ℕ} {x : CAlg K m} (hx : x ∈ cAlgDegSpace K m d) :
    cAlgDegProj K m d x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [cAlgDegProj_cAlgDegProj, ite_eq_left rfl]

lemma cAlgDegProj_of_mem_of_ne {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) {x : CAlg K m}
    (hx : x ∈ cAlgDegSpace K m d₂) : cAlgDegProj K m d₁ x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [cAlgDegProj_cAlgDegProj, ite_eq_right hne]

/-- Every element of `CAlg K m` is a finite sum of its homogeneous degree projections
`cAlgDegProj K m d x` over `Finset.range (N + 1)`. -/
theorem exists_finset_sum_cAlgDegProj (x : CAlg K m) :
    ∃ N : ℕ, x = ∑ d ∈ Finset.range (N + 1), cAlgDegProj K m d x := by
  obtain ⟨N, hN⟩ := exists_finset_sum_degProj (cToFK K m x)
  refine ⟨N, cToFK_injective ?_⟩
  rw [map_sum]
  exact hN.trans (Finset.sum_congr rfl fun d _ ↦ (cToFK_cAlgDegProj d x).symm)

/-- The unit `1 : CAlg K m` is homogeneous of degree `0`. -/
theorem one_mem_cAlgDegSpace_zero : (1 : CAlg K m) ∈ cAlgDegSpace K m 0 := by
  rw [mem_cAlgDegSpace_iff, map_one]
  exact one_mem_degSpace

/-- Each generator `cGen K k` of `CAlg K m` is homogeneous of degree `1`. -/
theorem cGen_mem_cAlgDegSpace_one (k : Fin m) : cGen K k ∈ cAlgDegSpace K m 1 := by
  rw [mem_cAlgDegSpace_iff, cToFK_cGen]
  exact starGen_mem_degSpace k

/-- Multiplication in `CAlg K m` respects the `ℕ`-grading `cAlgDegSpace`. -/
theorem mul_mem_cAlgDegSpace {d₁ d₂ : ℕ} {x y : CAlg K m}
    (hx : x ∈ cAlgDegSpace K m d₁) (hy : y ∈ cAlgDegSpace K m d₂) :
    x * y ∈ cAlgDegSpace K m (d₁ + d₂) := by
  rw [mem_cAlgDegSpace_iff] at hx hy ⊢
  rw [map_mul]
  exact mul_mem_degSpace hx hy

variable (K m) in
/-- Direct Fomin–Procesi `K`-linear isomorphism
`fpSubalgebra K m ⊗[K] FominKirillovAlgebra K m ≃ₗ[K] FominKirillovAlgebra K (m + 1)`
sending `a ⊗ₜ b ↦ (a : FominKirillovAlgebra K (m + 1)) * embedSucc K m b`. -/
noncomputable def fpSubalgebraDecompEquiv :
    (fpSubalgebra K m ⊗[K] FominKirillovAlgebra K m) ≃ₗ[K] FominKirillovAlgebra K (m + 1) :=
  (TensorProduct.congr (cAlgEquivFPSubalgebra K m).symm.toLinearEquiv (LinearEquiv.refl K _)).trans
    (fpDecompEquiv K m)

@[simp] theorem fpSubalgebraDecompEquiv_tmul (a : fpSubalgebra K m)
    (b : FominKirillovAlgebra K m) :
    fpSubalgebraDecompEquiv K m (a ⊗ₜ[K] b) =
      (a : FominKirillovAlgebra K (m + 1)) * embedSucc K m b := by
  rw [fpSubalgebraDecompEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, fpDecompEquiv_tmul, ← cAlgEquivFPSubalgebra_apply]
  exact congrArg (· * embedSucc K m b)
    (congrArg Subtype.val ((cAlgEquivFPSubalgebra K m).apply_symm_apply a))

/-- `fpDecompEquiv K m` maps pure tensors of homogeneous elements of degrees `p` and `q` into
`degSpace K (m + 1) (p + q)`. -/
theorem fpDecompEquiv_tmul_mem_degSpace {p q : ℕ} {x : CAlg K m} {b : FominKirillovAlgebra K m}
    (hx : x ∈ cAlgDegSpace K m p) (hb : b ∈ degSpace K m q) :
    fpDecompEquiv K m (x ⊗ₜ[K] b) ∈ degSpace K (m + 1) (p + q) := by
  rw [fpDecompEquiv_tmul]
  exact mul_mem_degSpace (mem_cAlgDegSpace_iff.mp hx) (embedSucc_mem_degSpace hb)

/-- `fpSubalgebraDecompEquiv K m` maps pure tensors of homogeneous elements of degrees `p` and `q`
into `degSpace K (m + 1) (p + q)`. -/
theorem fpSubalgebraDecompEquiv_tmul_mem_degSpace {p q : ℕ} {a : fpSubalgebra K m}
    {b : FominKirillovAlgebra K m}
    (ha : (a : FominKirillovAlgebra K (m + 1)) ∈ degSpace K (m + 1) p)
    (hb : b ∈ degSpace K m q) :
    fpSubalgebraDecompEquiv K m (a ⊗ₜ[K] b) ∈ degSpace K (m + 1) (p + q) := by
  rw [fpSubalgebraDecompEquiv_tmul]
  exact mul_mem_degSpace ha (embedSucc_mem_degSpace hb)

variable (K m) in
/-- Degree-`p` projection restricted to `fpSubalgebra K m`. -/
noncomputable def fpSubalgebraDegProj (p : ℕ) : fpSubalgebra K m →ₗ[K] fpSubalgebra K m :=
  ((degProj K (m + 1) p).comp (fpSubalgebra K m).val.toLinearMap).codRestrict
    (fpSubalgebra K m).toSubmodule
    (fun u ↦ degProj_mem_fpSubalgebra p u.2)

@[simp] lemma fpSubalgebraDegProj_apply_coe (p : ℕ) (a : fpSubalgebra K m) :
    (fpSubalgebraDegProj K m p a : FominKirillovAlgebra K (m + 1)) = degProj K (m + 1) p a.1 := by
  rw [fpSubalgebraDegProj]; rfl

/-- Degree-`d` projection of a pure tensor under `fpSubalgebraDecompEquiv K m` splits as the sum
over bidegrees `(p, d - p)` with `0 ≤ p ≤ d`. -/
theorem degProj_fpSubalgebraDecompEquiv_tmul (d : ℕ) (a : fpSubalgebra K m)
    (b : FominKirillovAlgebra K m) :
    degProj K (m + 1) d (fpSubalgebraDecompEquiv K m (a ⊗ₜ[K] b)) =
      ∑ p ∈ Finset.range (d + 1),
        fpSubalgebraDecompEquiv K m
          (fpSubalgebraDegProj K m p a ⊗ₜ[K] degProj K m (d - p) b) := by
  obtain ⟨N₁, ha⟩ := exists_finset_sum_degProj a.1
  obtain ⟨N₂, hb⟩ := exists_finset_sum_degProj b
  have hsum : degProj K (m + 1) d (fpSubalgebraDecompEquiv K m (a ⊗ₜ[K] b)) =
      ∑ p ∈ Finset.range (max N₁ d + 1), ∑ q ∈ Finset.range (max N₂ d + 1),
        degProj K (m + 1) d
          (degProj K (m + 1) p a.1 * embedSucc K m (degProj K m q b)) := by
    have ha' : a.1 = ∑ p ∈ Finset.range (max N₁ d + 1), degProj K (m + 1) p a.1 := by
      conv_lhs => rw [ha]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_left N₁ d) 1)) ?_
      intro p _ hp
      conv_lhs => rw [ha, map_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne : p ≠ r := fun h ↦ hp (h ▸ hr)
      exact degProj_of_mem_of_ne hne (degProj_mem_degSpace r a.1)
    have hb' : b = ∑ q ∈ Finset.range (max N₂ d + 1), degProj K m q b := by
      conv_lhs => rw [hb]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_left N₂ d) 1)) ?_
      intro q _ hq
      conv_lhs => rw [hb, map_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : q ≠ s := fun h ↦ hq (h ▸ hs)
      exact degProj_of_mem_of_ne hne (degProj_mem_degSpace s b)
    rw [fpSubalgebraDecompEquiv_tmul]
    conv_lhs => rw [ha', hb', map_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [hsum]
  have hrow : ∀ p ∈ Finset.range (max N₁ d + 1),
      ∑ q ∈ Finset.range (max N₂ d + 1),
        degProj K (m + 1) d (degProj K (m + 1) p a.1 * embedSucc K m (degProj K m q b)) =
      if p ≤ d then
        fpSubalgebraDecompEquiv K m (fpSubalgebraDegProj K m p a ⊗ₜ[K] degProj K m (d - p) b)
      else 0 := fun p _ ↦ by
    split_ifs with hpd
    · rw [Finset.sum_eq_single (d - p)]
      · rw [fpSubalgebraDecompEquiv_tmul, fpSubalgebraDegProj_apply_coe]
        have hmem : degProj K (m + 1) p a.1 * embedSucc K m (degProj K m (d - p) b) ∈
            degSpace K (m + 1) d := by
          have h := mul_mem_degSpace (degProj_mem_degSpace p a.1)
            (embedSucc_mem_degSpace (degProj_mem_degSpace (d - p) b))
          rwa [Nat.add_sub_of_le hpd] at h
        exact degProj_of_mem hmem
      · intro q _ hq
        exact degProj_of_mem_of_ne (by omega : d ≠ p + q)
          (mul_mem_degSpace (degProj_mem_degSpace p a.1)
            (embedSucc_mem_degSpace (degProj_mem_degSpace q b)))
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · exact Finset.sum_eq_zero fun q _ ↦
        degProj_of_mem_of_ne (by omega : d ≠ p + q)
          (mul_mem_degSpace (degProj_mem_degSpace p a.1)
            (embedSucc_mem_degSpace (degProj_mem_degSpace q b)))
  rw [Finset.sum_congr rfl hrow,
    ← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ max N₁ d + 1))
      (fun p _ hp ↦ ite_eq_right (by rw [Finset.mem_range] at hp; omega))]
  exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))

/-- Graded compatibility of `fpSubalgebraDecompEquiv K m`: projecting onto degree `d` corresponds
on `fpSubalgebra K m ⊗[K] FominKirillovAlgebra K m` to summing the bidegree projections `(p, d - p)`
over `0 ≤ p ≤ d`. -/
theorem degProj_fpSubalgebraDecompEquiv (d : ℕ)
    (z : fpSubalgebra K m ⊗[K] FominKirillovAlgebra K m) :
    degProj K (m + 1) d (fpSubalgebraDecompEquiv K m z) =
      fpSubalgebraDecompEquiv K m
        (∑ p ∈ Finset.range (d + 1),
          TensorProduct.map (fpSubalgebraDegProj K m p) (degProj K m (d - p)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [map_sum, degProj_fpSubalgebraDecompEquiv_tmul]
    exact Finset.sum_congr rfl fun p _ ↦ by simp
  | add _ _ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, Finset.sum_add_distrib]

/-- Inverse graded compatibility: for a degree-`d` element `a ∈ degSpace K (m + 1) d`, its
preimage under `fpSubalgebraDecompEquiv K m` equals the sum of its bidegree `(p, d - p)`
components for `0 ≤ p ≤ d`. -/
theorem fpSubalgebraDecompEquiv_symm_eq_sum_of_mem_degSpace {d : ℕ}
    {a : FominKirillovAlgebra K (m + 1)} (ha : a ∈ degSpace K (m + 1) d) :
    (fpSubalgebraDecompEquiv K m).symm a =
      ∑ p ∈ Finset.range (d + 1),
        TensorProduct.map (fpSubalgebraDegProj K m p) (degProj K m (d - p))
          ((fpSubalgebraDecompEquiv K m).symm a) := by
  apply (fpSubalgebraDecompEquiv K m).injective
  rw [LinearEquiv.apply_symm_apply, ← degProj_fpSubalgebraDecompEquiv,
    LinearEquiv.apply_symm_apply, degProj_of_mem ha]

end CAlgGradingAndDecomp

end FominKirillov

end PaperLib
