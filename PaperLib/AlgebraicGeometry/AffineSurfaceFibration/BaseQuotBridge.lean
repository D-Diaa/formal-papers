module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.HypersurfaceGrading

/-!
# Bridges Between the Graded Fiber Quotient and the Base Linear Hypersurface

This module constructs the canonical `K`-algebra homomorphisms relating the `ℤ`-graded quotient
`GradedFiberQuot Q d c f = K[x, X_σ, Y, Z_0, Z_1] / (c Q(X_σ) x^d Y + f(Z_0, Z_1))` to the base
quotient `BaseQuot Q f = K[X_σ, Y, Z_0, Z_1] / (Q(X_σ) Y + f(Z_0, Z_1))`:

- `MvPolynomial.baseQuotToGraded`: embeds `BaseQuot Q f` as the degree-`0` subalgebra of
  `GradedFiberQuot Q d c f` via `Y ↦ c x^d Y`.
- `MvPolynomial.gradedEvalXOne`: specializes `x ↦ 1` and `Y ↦ c⁻¹ Y`, with kernel
  `Ideal.span {x - 1}` (`MvPolynomial.ker_gradedEvalXOne`).
- `MvPolynomial.gradedDegZeroAlgEquivBaseQuot`: identifies the degree-`0` subalgebra
  `MvPolynomial.gradedDegZeroSubalgebra Q d c f` with `BaseQuot Q f`.
- `MvPolynomial.gradedEvalXOne_ne_zero_of_gradedComp`: shows that `gradedEvalXOne` never kills a
  nonzero homogeneous element of `GradedFiberQuot Q d c f`.
-/

@[expose] public section

namespace MvPolynomial

open PaperLib.MvPolynomial

variable {K : Type*} [Field K] {σ : Type*}

/-- Polynomial-level embedding `K[X_σ, Y, Z_0, Z_1] →ₐ[K] K[x, X_σ, Y, Z_0, Z_1]` sending
`X_i ↦ X_i`, `Y ↦ c x^d Y`, and `Z_j ↦ Z_j`. -/
noncomputable def baseToGradedS (d : ℕ) (c : K) :
    MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K →ₐ[K] MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K :=
  aeval fun v ↦ match v with
    | Sum.inl i => X (Sum.inl (some i))
    | Sum.inr (Sum.inl ()) => C c * X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))
    | Sum.inr (Sum.inr j) => X (Sum.inr (Sum.inr j))

/-- Polynomial-level specialization `x ↦ 1`, `X_i ↦ X_i`, `Y ↦ c⁻¹ Y`, `Z_j ↦ Z_j`. -/
noncomputable def gradedEvalXOneS (c : K) :
    MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K →ₐ[K] MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K :=
  aeval fun v ↦ match v with
    | Sum.inl none => 1
    | Sum.inl (some i) => X (Sum.inl i)
    | Sum.inr (Sum.inl ()) => C c⁻¹ * X (Sum.inr (Sum.inl ()))
    | Sum.inr (Sum.inr j) => X (Sum.inr (Sum.inr j))

private lemma baseToGradedS_rename_inl (d : ℕ) (c : K) (p : MvPolynomial σ K) :
    baseToGradedS d c (rename (Sum.inl : σ → σ ⊕ Unit ⊕ Fin 2) p) =
      rename (Sum.inl ∘ Option.some) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [baseToGradedS]
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, rename_X, rename_X, ih]
    simp [baseToGradedS]

private lemma baseToGradedS_rename_Z (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K) :
    baseToGradedS (σ := σ) d c (rename (Sum.inr ∘ Sum.inr) f) = rename (Sum.inr ∘ Sum.inr) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [baseToGradedS]
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p j ih =>
    rw [map_mul, map_mul, map_mul, rename_X, rename_X, ih]
    simp [baseToGradedS]

private lemma baseToGradedS_basePoly (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) :
    baseToGradedS d c (basePoly Q f) = fiberPoly Q d (Polynomial.C c) f 0 := by
  rw [basePoly_def, fiberPoly_def, fiberCoeff_def, linearHypersurface_def, linearHypersurface_def]
  simp only [Polynomial.aeval_C, map_zero, zero_mul, add_zero, map_add, map_mul, map_pow,
    rename_X, rename_C, rename_rename, ← C_eq_algebraMap]
  rw [baseToGradedS_rename_inl, baseToGradedS_rename_Z]
  have hY : baseToGradedS (σ := σ) d c (X (Sum.inr (Sum.inl ()))) =
      C c * X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())) := by
    simp [baseToGradedS]
  rw [hY]
  ring

private lemma gradedEvalXOneS_rename_some (c : K) (p : MvPolynomial σ K) :
    gradedEvalXOneS c (rename (Sum.inl ∘ Option.some) p) = rename Sum.inl p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [gradedEvalXOneS]
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, rename_X, rename_X, ih]
    simp [gradedEvalXOneS]

private lemma gradedEvalXOneS_rename_Z (c : K) (f : MvPolynomial (Fin 2) K) :
    gradedEvalXOneS (σ := σ) c (rename (Sum.inr ∘ Sum.inr) f) = rename (Sum.inr ∘ Sum.inr) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [gradedEvalXOneS]
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p j ih =>
    rw [map_mul, map_mul, map_mul, rename_X, rename_X, ih]
    simp [gradedEvalXOneS]

private lemma gradedEvalXOneS_fiberPoly (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    gradedEvalXOneS c (fiberPoly Q d (Polynomial.C c) f 0) = basePoly Q f := by
  rw [basePoly_def, fiberPoly_def, fiberCoeff_def, linearHypersurface_def, linearHypersurface_def]
  simp only [Polynomial.aeval_C, map_zero, zero_mul, add_zero, map_add, map_mul, map_pow,
    rename_X, rename_C, rename_rename, ← C_eq_algebraMap]
  rw [gradedEvalXOneS_rename_some, gradedEvalXOneS_rename_Z]
  have hx : gradedEvalXOneS (σ := σ) c (X (Sum.inl none)) = 1 := by simp [gradedEvalXOneS]
  have hY : gradedEvalXOneS (σ := σ) c (X (Sum.inr (Sum.inl ()))) =
      C c⁻¹ * X (Sum.inr (Sum.inl ())) := by simp [gradedEvalXOneS]
  have hC : gradedEvalXOneS (σ := σ) c (C c) = C c := by simp [gradedEvalXOneS]
  rw [hx, hY, hC, one_pow, mul_one]
  have hcc : (C c : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K) * C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc
    rename Sum.inl Q * C c * (C c⁻¹ * X (Sum.inr (Sum.inl ()))) + rename (Sum.inr ∘ Sum.inr) f
      = rename Sum.inl Q * (C c * C c⁻¹) * X (Sum.inr (Sum.inl ())) +
          rename (Sum.inr ∘ Sum.inr) f := by ring
    _ = rename Sum.inl Q * X (Sum.inr (Sum.inl ())) + rename (Sum.inr ∘ Sum.inr) f := by
        rw [hcc, mul_one]

/-- Canonical `K`-algebra embedding `BaseQuot Q f →ₐ[K] GradedFiberQuot Q d c f` landing in
degree `0`. -/
noncomputable def baseQuotToGraded (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) :
    BaseQuot Q f →ₐ[K] GradedFiberQuot Q d c f :=
  Ideal.Quotient.liftₐ (Ideal.span {basePoly Q f})
    ((Ideal.Quotient.mkₐ K (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})).comp
      (baseToGradedS d c))
    (fun a ha ↦ by
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      simp only [AlgHom.comp_apply, map_mul, baseToGradedS_basePoly, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

/-- Action of `baseQuotToGraded` on a polynomial class. -/
theorem baseQuotToGraded_mk (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) (p : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K) :
    baseQuotToGraded Q d c f (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (baseToGradedS d c p) := rfl

/-- Action of `baseQuotToGraded` on `X (Sum.inl i)`. -/
@[simp]
theorem baseQuotToGraded_X_inl (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) (i : σ) :
    baseQuotToGraded Q d c f (Ideal.Quotient.mk _ (X (Sum.inl i))) =
      Ideal.Quotient.mk _ (X (Sum.inl (some i))) := by
  simp [baseQuotToGraded_mk, baseToGradedS]

/-- Action of `baseQuotToGraded` on `Y = X (Sum.inr (Sum.inl ()))`. -/
@[simp]
theorem baseQuotToGraded_X_Y (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) :
    baseQuotToGraded Q d c f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))) =
      Ideal.Quotient.mk _ (C c * X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))) := by
  simp [baseQuotToGraded_mk, baseToGradedS]

/-- Action of `baseQuotToGraded` on `Z_j = X (Sum.inr (Sum.inr j))`. -/
@[simp]
theorem baseQuotToGraded_X_Z (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) (j : Fin 2) :
    baseQuotToGraded Q d c f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j)))) =
      Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j))) := by
  simp [baseQuotToGraded_mk, baseToGradedS]

/-- Canonical specialization `GradedFiberQuot Q d c f →ₐ[K] BaseQuot Q f` sending `x ↦ 1` and
`Y ↦ c⁻¹ Y`. -/
noncomputable def gradedEvalXOne (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    GradedFiberQuot Q d c f →ₐ[K] BaseQuot Q f :=
  Ideal.Quotient.liftₐ (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
    ((Ideal.Quotient.mkₐ K (Ideal.span {basePoly Q f})).comp (gradedEvalXOneS c))
    (fun a ha ↦ by
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      simp only [AlgHom.comp_apply, map_mul, gradedEvalXOneS_fiberPoly Q d hc f,
        Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

/-- Action of `gradedEvalXOne` on a polynomial class. -/
theorem gradedEvalXOne_mk (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :
    gradedEvalXOne Q d hc f (Ideal.Quotient.mk _ H) =
      Ideal.Quotient.mk _ (gradedEvalXOneS c H) := rfl

/-- Action of `gradedEvalXOne` on `x = X (Sum.inl none)`. -/
@[simp]
theorem gradedEvalXOne_X_none (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    gradedEvalXOne Q d hc f (Ideal.Quotient.mk _ (X (Sum.inl none))) = 1 := by
  simp [gradedEvalXOne_mk, gradedEvalXOneS]

/-- Action of `gradedEvalXOne` on `X (Sum.inl (some i))`. -/
@[simp]
theorem gradedEvalXOne_X_some (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) (i : σ) :
    gradedEvalXOne Q d hc f (Ideal.Quotient.mk _ (X (Sum.inl (some i)))) =
      Ideal.Quotient.mk _ (X (Sum.inl i)) := by
  simp [gradedEvalXOne_mk, gradedEvalXOneS]

/-- Action of `gradedEvalXOne` on `Y = X (Sum.inr (Sum.inl ()))`. -/
@[simp]
theorem gradedEvalXOne_X_Y (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    gradedEvalXOne Q d hc f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))) =
      Ideal.Quotient.mk _ (C c⁻¹ * X (Sum.inr (Sum.inl ()))) := by
  simp [gradedEvalXOne_mk, gradedEvalXOneS]

/-- Action of `gradedEvalXOne` on `Z_j = X (Sum.inr (Sum.inr j))`. -/
@[simp]
theorem gradedEvalXOne_X_Z (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) (j : Fin 2) :
    gradedEvalXOne Q d hc f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j)))) =
      Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j))) := by
  simp [gradedEvalXOne_mk, gradedEvalXOneS]

/-- `gradedEvalXOne` is a left inverse of `baseQuotToGraded`. -/
@[simp]
theorem gradedEvalXOne_baseQuotToGraded (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) (u : BaseQuot Q f) :
    gradedEvalXOne Q d hc f (baseQuotToGraded Q d c f u) = u := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [baseQuotToGraded_mk, gradedEvalXOne_mk]
  congr 1
  have hcomp : (gradedEvalXOneS (σ := σ) c).comp (baseToGradedS d c) = AlgHom.id K _ := by
    refine algHom_ext fun v ↦ ?_
    rcases v with i | u' | j
    · simp [gradedEvalXOneS, baseToGradedS]
    · cases u'
      simp only [AlgHom.comp_apply, AlgHom.id_apply, baseToGradedS, aeval_X, map_mul, map_pow,
        gradedEvalXOneS, aeval_C, one_pow, mul_one]
      rw [← C_eq_algebraMap, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    · simp [gradedEvalXOneS, baseToGradedS]
  exact AlgHom.congr_fun hcomp p

/-- `baseQuotToGraded` is injective whenever `c ≠ 0`. -/
theorem baseQuotToGraded_injective (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    Function.Injective (baseQuotToGraded Q d c f) :=
  Function.LeftInverse.injective (gradedEvalXOne_baseQuotToGraded Q d hc f)

/-- `gradedEvalXOne` is surjective whenever `c ≠ 0`. -/
theorem gradedEvalXOne_surjective (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    Function.Surjective (gradedEvalXOne Q d hc f) :=
  Function.RightInverse.surjective (gradedEvalXOne_baseQuotToGraded Q d hc f)

/-- Every element in the image of `baseQuotToGraded` is homogeneous of degree `0`. -/
theorem gradedComp_baseQuotToGraded (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) (u : BaseQuot Q f) :
    gradedComp Q d c f 0 (baseQuotToGraded Q d c f u) = baseQuotToGraded Q d c f u := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [baseQuotToGraded_mk, gradedComp_mk]
  congr 1
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [baseToGradedS, aeval_C, ← C_eq_algebraMap]
    exact fiberCompS_C d a
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
  | mul_X p v ih =>
    rw [map_mul]
    have hv : fiberCompS d 0 (baseToGradedS (σ := σ) d c (X v)) = baseToGradedS d c (X v) := by
      rcases v with i | u' | j
      · simpa [baseToGradedS] using fiberCompS_X (K := K) (σ := σ) d (Sum.inl (some i))
      · cases u'
        simp only [baseToGradedS, aeval_X]
        have hx := fiberCompS_pow_hom d (-1) (fiberCompS_X (K := K) (σ := σ) d (Sum.inl none)) d
        have hcx := fiberCompS_mul_hom d 0 ((d : ℤ) * (-1)) (fiberCompS_C d c) hx
        have hmul := fiberCompS_mul_hom d (0 + (d : ℤ) * (-1)) (d : ℤ) hcx
          (fiberCompS_X (K := K) (σ := σ) d (Sum.inr (Sum.inl ())))
        have h0 : 0 + (d : ℤ) * (-1) + (d : ℤ) = 0 := by ring
        rwa [h0] at hmul
      · simpa [baseToGradedS] using fiberCompS_X (K := K) (σ := σ) d (Sum.inr (Sum.inr j))
    simpa using fiberCompS_mul_hom d 0 0 ih hv

/-- The degree-`0` `K`-subalgebra of `GradedFiberQuot Q d c f`. -/
noncomputable def gradedDegZeroSubalgebra (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) : Subalgebra K (GradedFiberQuot Q d c f) where
  carrier := { b | gradedComp Q d c f 0 b = b }
  mul_mem' {a b} ha hb := by
    change gradedComp Q d c f 0 (a * b) = a * b
    simpa using gradedComp_mul Q d c f 0 0 a b ha hb
  one_mem' := gradedComp_one Q d c f
  add_mem' {a b} ha hb := by
    change gradedComp Q d c f 0 (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero _
  algebraMap_mem' r := by
    change gradedComp Q d c f 0 (algebraMap K _ r) = algebraMap K _ r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, gradedComp_one]

/-- Membership characterization of `gradedDegZeroSubalgebra`. -/
@[simp]
theorem mem_gradedDegZeroSubalgebra_iff (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) (b : GradedFiberQuot Q d c f) :
    b ∈ gradedDegZeroSubalgebra Q d c f ↔ gradedComp Q d c f 0 b = b := Iff.rfl

private lemma baseToGradedS_gradedEvalXOneS_of_weight_zero (d : ℕ) {c : K} (hc : c ≠ 0)
    {H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K} (hH : fiberCompS d 0 H = H) :
    baseToGradedS d c (gradedEvalXOneS c H) = H := by
  classical
  have hwt := (fiberCompS_eq_self_iff d 0 H).mp hH
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hwm : fiberMonoWeight d m = 0 := hwt m hm
  rw [fiberMonoWeight_def] at hwm
  have hmx : m (Sum.inl none) = m (Sum.inr (Sum.inl ())) * d := by omega
  have hbase_eval_X : ∀ v : Option σ ⊕ Unit ⊕ Fin 2,
      baseToGradedS d c (gradedEvalXOneS c (X v)) = match v with
        | Sum.inl none => 1
        | Sum.inl (some i) => X (Sum.inl (some i))
        | Sum.inr (Sum.inl ()) => X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))
        | Sum.inr (Sum.inr j) => X (Sum.inr (Sum.inr j)) := fun v ↦ by
    rcases v with (_ | i) | u | j
    · simp [gradedEvalXOneS, baseToGradedS]
    · simp [gradedEvalXOneS, baseToGradedS]
    · cases u
      simp only [gradedEvalXOneS, aeval_X, map_mul, baseToGradedS, aeval_C, ← C_eq_algebraMap]
      have hcc : (C c⁻¹ : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) * C c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      calc
        C c⁻¹ * (C c * X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())))
          = (C c⁻¹ * C c) * (X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))) := by ring
        _ = X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())) := by rw [hcc, one_mul]
    · simp [gradedEvalXOneS, baseToGradedS]
  rw [monomial_eq, map_mul, map_mul, C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes,
    ← C_eq_algebraMap]
  congr 1
  rw [Finsupp.prod, map_prod, map_prod]
  let rest := m.support.filter (fun v ↦ v ≠ Sum.inl none ∧ v ≠ Sum.inr (Sum.inl ()))
  have hprod_eq : ∀ g : (Option σ ⊕ Unit ⊕ Fin 2) → MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K,
      (∏ v ∈ m.support, g v ^ m v) =
        g (Sum.inl none) ^ m (Sum.inl none) *
        g (Sum.inr (Sum.inl ())) ^ m (Sum.inr (Sum.inl ())) *
        ∏ v ∈ rest, g v ^ m v := fun g ↦ by
    let S2 : Finset (Option σ ⊕ Unit ⊕ Fin 2) := {Sum.inl none, Sum.inr (Sum.inl ())}
    have hdisj : Disjoint (S2 ∩ m.support) rest := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv1
      simp only [rest, Finset.mem_filter] at hv2
      rcases hv1.1 with rfl | rfl <;> simp at hv2
    have hunion : (S2 ∩ m.support) ∪ rest = m.support := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, S2, Finset.mem_insert, Finset.mem_singleton,
        rest, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    have hne : (Sum.inl none : Option σ ⊕ Unit ⊕ Fin 2) ≠ Sum.inr (Sum.inl ()) := Sum.inl_ne_inr
    have hS2 : ∏ v ∈ S2, g v ^ m v =
        g (Sum.inl none) ^ m (Sum.inl none) *
          g (Sum.inr (Sum.inl ())) ^ m (Sum.inr (Sum.inl ())) := by
      simp [S2, hne]
    rw [← hS2]
    refine Finset.prod_subset Finset.inter_subset_left fun v hv hvn ↦ ?_
    have hm0 : m v = 0 := by
      by_contra hne0
      exact hvn (Finset.mem_inter.mpr ⟨hv, Finsupp.mem_support_iff.mpr hne0⟩)
    rw [hm0, pow_zero]
  simp only [map_pow]
  rw [hprod_eq (fun v ↦ baseToGradedS d c (gradedEvalXOneS c (X v))), hprod_eq X]
  rw [hbase_eval_X (Sum.inl none), hbase_eval_X (Sum.inr (Sum.inl ())), one_pow, one_mul,
    mul_pow, ← pow_mul, mul_comm d, ← hmx]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hne1 : v ≠ Sum.inl none := (Finset.mem_filter.mp hv).2.1
  have hne2 : v ≠ Sum.inr (Sum.inl ()) := (Finset.mem_filter.mp hv).2.2
  rw [hbase_eval_X v]
  rcases v with (_ | i) | u | j
  · exact absurd rfl hne1
  · rfl
  · cases u; exact absurd rfl hne2
  · rfl

/-- `K`-algebra equivalence between the degree-`0` subalgebra of `GradedFiberQuot Q d c f` and
`BaseQuot Q f`. -/
noncomputable def gradedDegZeroAlgEquivBaseQuot (Q : MvPolynomial σ K) (d : ℕ) {c : K}
    (hc : c ≠ 0) (f : MvPolynomial (Fin 2) K) :
    gradedDegZeroSubalgebra Q d c f ≃ₐ[K] BaseQuot Q f :=
  AlgEquiv.ofAlgHom
    ((gradedEvalXOne Q d hc f).comp (gradedDegZeroSubalgebra Q d c f).val)
    ((baseQuotToGraded Q d c f).codRestrict (gradedDegZeroSubalgebra Q d c f)
      (gradedComp_baseQuotToGraded Q d c f))
    (by
      ext u
      exact gradedEvalXOne_baseQuotToGraded Q d hc f u)
    (by
      ext ⟨b, hb⟩
      change baseQuotToGraded Q d c f (gradedEvalXOne Q d hc f b) = b
      obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective b
      change gradedComp Q d c f 0 (Ideal.Quotient.mk _ H) = Ideal.Quotient.mk _ H at hb
      rw [← hb, gradedComp_mk, gradedEvalXOne_mk, baseQuotToGraded_mk,
        baseToGradedS_gradedEvalXOneS_of_weight_zero d hc (fiberCompS_idem d 0 H)])

/-- The kernel of `gradedEvalXOne` is generated by `x - 1`. -/
theorem ker_gradedEvalXOne (Q : MvPolynomial σ K) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    RingHom.ker (gradedEvalXOne Q d hc f).toRingHom =
      Ideal.span (Set.singleton (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
        (X (Sum.inl none)) - 1)) := by
  let x : GradedFiberQuot Q d c f := Ideal.Quotient.mk _ (X (Sum.inl none))
  refine le_antisymm ?_ ?_
  · intro b hb
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective b
    change gradedEvalXOne Q d hc f (Ideal.Quotient.mk _ H) = 0 at hb
    rw [gradedEvalXOne_mk, Ideal.Quotient.eq_zero_iff_mem] at hb
    rcases Ideal.mem_span_singleton.mp hb with ⟨q, hq⟩
    have hmod_x1 : H - baseToGradedS d c (gradedEvalXOneS c H) ∈
        Ideal.span ({X (Sum.inl none) - 1} : Set (MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K)) := by
      let J : Ideal (MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :=
        Ideal.span {X (Sum.inl none) - 1}
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hcomp : (Ideal.Quotient.mkₐ K J).comp ((baseToGradedS d c).comp (gradedEvalXOneS c)) =
          Ideal.Quotient.mkₐ K J := by
        refine algHom_ext fun v ↦ ?_
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        have hx1 : Ideal.Quotient.mk J (X (Sum.inl none)) = 1 := by
          rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rcases v with (_ | i) | u | j
        · simp [gradedEvalXOneS, baseToGradedS, hx1]
        · simp [gradedEvalXOneS, baseToGradedS]
        · cases u
          simp only [gradedEvalXOneS, aeval_X, map_mul, baseToGradedS, aeval_C, ← C_eq_algebraMap]
          have hcc : (C c⁻¹ : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) * C c = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hc, map_one]
          rw [← mul_assoc, ← mul_assoc, ← map_mul (Ideal.Quotient.mk J), hcc, map_one, one_mul,
            map_pow, hx1, one_pow, one_mul]
        · simp [gradedEvalXOneS, baseToGradedS]
      exact (AlgHom.congr_fun hcomp H).symm
    rcases Ideal.mem_span_singleton.mp hmod_x1 with ⟨r, hr⟩
    have hH : H = (X (Sum.inl none) - 1) * r +
        fiberPoly Q d (Polynomial.C c) f 0 * baseToGradedS d c q := by
      have hbq := congr_arg (baseToGradedS d c) hq
      rw [map_mul, baseToGradedS_basePoly] at hbq
      linear_combination hr + hbq
    rw [hH, map_add, map_mul, map_mul, map_sub, map_one,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
      zero_mul, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ r, rfl⟩
  · rw [Ideal.span_le]
    rintro _ rfl
    change gradedEvalXOne Q d hc f (x - 1) = 0
    rw [map_sub, map_one, gradedEvalXOne_X_none, sub_self]

/-- A nonzero homogeneous element of `GradedFiberQuot Q d c f` cannot lie in
`ker gradedEvalXOne`. -/
theorem gradedEvalXOne_ne_zero_of_gradedComp {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {c : K} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) {k : ℤ}
    {b : GradedFiberQuot Q d c f} (hb : b ≠ 0) (hhom : gradedComp Q d c f k b = b) :
    gradedEvalXOne Q d hc f b ≠ 0 := by
  classical
  have : IsDomain (GradedFiberQuot Q d c f) :=
    isDomain_quotient_linearHypersurface (fiberCoeff_ne_zero hQ d (by simpa using hc))
      (exists_mem_support_ne_zero_of_irreducible hf) _
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  intro h0
  have hmem : b ∈ RingHom.ker (gradedEvalXOne Q d hc f).toRingHom := h0
  rw [ker_gradedEvalXOne] at hmem
  rcases Ideal.mem_span_singleton.mp hmem with ⟨v, hv⟩
  let x : GradedFiberQuot Q d c f := Ideal.Quotient.mk _ (X (Sum.inl none))
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have h1 := congr_arg (gradedEvalXOne Q d hc f) hx0
    rw [gradedEvalXOne_X_none, map_zero] at h1
    exact one_ne_zero h1
  have hv_ne : v ≠ 0 := fun hv0 ↦ hb (by rw [hv, hv0, mul_zero])
  obtain ⟨s, hs⟩ := gradedComp_sum Q d c f v
  let s' := s.filter (fun j ↦ gradedComp Q d c f j v ≠ 0)
  have hs'_sum : ∑ j ∈ s', gradedComp Q d c f j v = v := by
    conv_rhs => rw [hs]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
    simp only [s', Finset.mem_filter, hj, true_and, not_not] at hjn
    exact hjn
  have hne : s'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hs'_sum
    exact hv_ne hs'_sum.symm
  let jmin := s'.min' hne
  let jmax := s'.max' hne
  have hjmin_mem : jmin ∈ s' := Finset.min'_mem s' hne
  have hjmax_mem : jmax ∈ s' := Finset.max'_mem s' hne
  have hjmin_le : jmin ≤ jmax := Finset.min'_le s' jmax hjmax_mem
  have hb_sum : b = ∑ j ∈ s', (x * gradedComp Q d c f j v - gradedComp Q d c f j v) := by
    conv_lhs => rw [hv, sub_mul, one_mul, ← hs'_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hx_deg : gradedComp Q d c f (-1) x = x := by
    simpa [x] using gradedComp_mk_X Q d c f (Sum.inl none)
  have hcomp_jmin : gradedComp Q d c f (jmin - 1) b = x * gradedComp Q d c f jmin v := by
    rw [hb_sum, map_sum, Finset.sum_eq_single jmin]
    · rw [map_sub]
      have h1 : gradedComp Q d c f (jmin - 1) (x * gradedComp Q d c f jmin v) =
          x * gradedComp Q d c f jmin v := by
        have hm := gradedComp_mul Q d c f (-1) jmin x (gradedComp Q d c f jmin v) hx_deg
          (gradedComp_idem Q d c f jmin v)
        have heq : (-1 : ℤ) + jmin = jmin - 1 := by ring
        rwa [heq] at hm
      have h2 : gradedComp Q d c f (jmin - 1) (gradedComp Q d c f jmin v) = 0 :=
        gradedComp_orth Q d c f (jmin - 1) jmin v (by omega)
      rw [h1, h2, sub_zero]
    · intro j hj hne_j
      have hle : jmin ≤ j := Finset.min'_le s' j hj
      rw [map_sub]
      have h1 : gradedComp Q d c f (jmin - 1) (x * gradedComp Q d c f j v) = 0 := by
        have hm := gradedComp_mul Q d c f (-1) j x (gradedComp Q d c f j v) hx_deg
          (gradedComp_idem Q d c f j v)
        rw [← hm]
        exact gradedComp_orth Q d c f (jmin - 1) (-1 + j) _ (by omega)
      have h2 : gradedComp Q d c f (jmin - 1) (gradedComp Q d c f j v) = 0 :=
        gradedComp_orth Q d c f (jmin - 1) j v (by omega)
      rw [h1, h2, sub_zero]
    · intro hnot; exact absurd hjmin_mem hnot
  have hcomp_jmax : gradedComp Q d c f jmax b = -gradedComp Q d c f jmax v := by
    rw [hb_sum, map_sum, Finset.sum_eq_single jmax]
    · rw [map_sub]
      have h1 : gradedComp Q d c f jmax (x * gradedComp Q d c f jmax v) = 0 := by
        have hm := gradedComp_mul Q d c f (-1) jmax x (gradedComp Q d c f jmax v) hx_deg
          (gradedComp_idem Q d c f jmax v)
        rw [← hm]
        exact gradedComp_orth Q d c f jmax (-1 + jmax) _ (by omega)
      rw [h1, gradedComp_idem, zero_sub]
    · intro j hj hne_j
      have hle : j ≤ jmax := Finset.le_max' s' j hj
      rw [map_sub]
      have h1 : gradedComp Q d c f jmax (x * gradedComp Q d c f j v) = 0 := by
        have hm := gradedComp_mul Q d c f (-1) j x (gradedComp Q d c f j v) hx_deg
          (gradedComp_idem Q d c f j v)
        rw [← hm]
        exact gradedComp_orth Q d c f jmax (-1 + j) _ (by omega)
      have h2 : gradedComp Q d c f jmax (gradedComp Q d c f j v) = 0 :=
        gradedComp_orth Q d c f jmax j v (by omega)
      rw [h1, h2, sub_zero]
    · intro hnot; exact absurd hjmax_mem hnot
  have hne_jmin : gradedComp Q d c f (jmin - 1) b ≠ 0 := by
    rw [hcomp_jmin]
    exact mul_ne_zero hx_ne (Finset.mem_filter.mp hjmin_mem).2
  have hne_jmax : gradedComp Q d c f jmax b ≠ 0 := by
    rw [hcomp_jmax, neg_ne_zero]
    exact (Finset.mem_filter.mp hjmax_mem).2
  have heq1 : jmin - 1 = k := by
    by_contra hne1
    rw [← hhom] at hne_jmin
    exact hne_jmin (gradedComp_orth Q d c f (jmin - 1) k b hne1)
  have heq2 : jmax = k := by
    by_contra hne2
    rw [← hhom] at hne_jmax
    exact hne_jmax (gradedComp_orth Q d c f jmax k b hne2)
  omega

end MvPolynomial
