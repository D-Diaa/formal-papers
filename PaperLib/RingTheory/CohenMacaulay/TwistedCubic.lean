module

public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Localization.LocalizationLocalization

/-!
# The Twisted Cubic: Determinantal Presentation and Cohen–Macaulayness

Let `k` be a field and let `R = k[s³, s²t, st², t³] ⊆ k[s, t]` be the homogeneous coordinate ring
of the twisted cubic curve in `ℙ³_k`, with homogeneous maximal ideal `𝔪 = (s³, s²t, st², t³)`.
This file establishes:

1. **Determinantal presentation**: the evaluation `k`-algebra homomorphism
   `k[x₀, x₁, x₂, x₃] → R` sending `(x₀, x₁, x₂, x₃) ↦ (s³, s²t, st², t³)` induces a `k`-algebra
   isomorphism `k[x₀, x₁, x₂, x₃] ⧸ I₂ ≃ₐ[k] R`, where `I₂` is the ideal of `2 × 2` minors of the
   `2 × 3` catalecticant matrix `((x₀, x₁, x₂), (x₁, x₂, x₃))`.
2. **Explicit regular sequence**: `[s³, t³]` is a regular sequence on `R`, and its image is a
   regular sequence of length `2` in the maximal ideal of the local ring `R_𝔪`.
3. **Local and global Cohen–Macaulayness**: `R_𝔪` has Krull dimension `2`, depth `2`, and is a
   Cohen–Macaulay local ring; moreover, `R[s⁻³] ≃+* k[v][u, u⁻¹]` and `R[t⁻³] ≃+* k[v][u, u⁻¹]`
   are Cohen–Macaulay, so `R` is globally a Cohen–Macaulay ring.

## Main declarations

* `RingTheory.TwistedCubic.coordRing`, `coordRing_def`: the coordinate subalgebra
  `k[s³, s²t, st², t³] ⊆ k[s, t]`.
* `RingTheory.TwistedCubic.gen0`, `gen1`, `gen2`, `gen3`: the four monomial generators.
* `RingTheory.TwistedCubic.maxIdeal`, `maxIdeal_def`, `maxIdeal_isMaximal`: the homogeneous
  maximal ideal `𝔪 = (s³, s²t, st², t³)`.
* `RingTheory.TwistedCubic.catalecticantMatrix`, `catalecticantMatrix_def`,
  `catalecticantMatrix_apply`, `minorsIdeal`, `minorsIdeal_def`: the `2 × 3` catalecticant matrix
  and its ideal of `2 × 2` minors.
* `RingTheory.TwistedCubic.evalHom`, `evalHom_def`, `evalHom_X0`, `evalHom_X1`, `evalHom_X2`,
  `evalHom_X3`, `evalHom_surjective`, `ker_evalHom_eq_minorsIdeal`, `determinantalEquiv`,
  `determinantalEquiv_mk`: the evaluation map, its kernel, and the determinantal `k`-algebra
  isomorphism.
* `RingTheory.TwistedCubic.isRegular_gen0_gen3`, `isRegular_localization_gen0_gen3`,
  `ringKrullDim_localization_maxIdeal`, `depth_localization_maxIdeal`,
  `isCohenMacaulay_localization_maxIdeal`, `isCohenMacaulay_coordRing`: regularity, dimension,
  depth, and local and global Cohen–Macaulayness.
-/

public section

universe u

open MvPolynomial RingTheory.Sequence

namespace RingTheory.TwistedCubic

variable (k : Type u) [Field k]

/-! ### Definitions and basic API -/

/-- The homogeneous coordinate ring `R = k[s³, s²t, st², t³] ⊆ k[s, t]` of the twisted cubic. -/
noncomputable def coordRing : Subalgebra k (MvPolynomial (Fin 2) k) :=
  Algebra.adjoin k
    {(X 0 : MvPolynomial (Fin 2) k) ^ 3,
      (X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1,
      (X 0 : MvPolynomial (Fin 2) k) * (X 1 : MvPolynomial (Fin 2) k) ^ 2,
      (X 1 : MvPolynomial (Fin 2) k) ^ 3}

/-- Unfolding lemma for `coordRing`. -/
theorem coordRing_def :
    coordRing k = Algebra.adjoin k
      {(X 0 : MvPolynomial (Fin 2) k) ^ 3,
        (X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1,
        (X 0 : MvPolynomial (Fin 2) k) * (X 1 : MvPolynomial (Fin 2) k) ^ 2,
        (X 1 : MvPolynomial (Fin 2) k) ^ 3} := by
  rfl

/-- The generator `s³` of `coordRing k`. -/
noncomputable def gen0 : coordRing k :=
  ⟨(X 0 : MvPolynomial (Fin 2) k) ^ 3,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, true_or])⟩

/-- The generator `s²t` of `coordRing k`. -/
noncomputable def gen1 : coordRing k :=
  ⟨(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, true_or, or_true])⟩

/-- The generator `st²` of `coordRing k`. -/
noncomputable def gen2 : coordRing k :=
  ⟨(X 0 : MvPolynomial (Fin 2) k) * (X 1 : MvPolynomial (Fin 2) k) ^ 2,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
      or_true])⟩

/-- The generator `t³` of `coordRing k`. -/
noncomputable def gen3 : coordRing k :=
  ⟨(X 1 : MvPolynomial (Fin 2) k) ^ 3,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])⟩

/-- Underlying polynomial of `gen0`. -/
@[simp, grind =]
theorem gen0_coe : (gen0 k : MvPolynomial (Fin 2) k) = X 0 ^ 3 := by rfl

/-- Underlying polynomial of `gen1`. -/
@[simp, grind =]
theorem gen1_coe : (gen1 k : MvPolynomial (Fin 2) k) = X 0 ^ 2 * X 1 := by rfl

/-- Underlying polynomial of `gen2`. -/
@[simp, grind =]
theorem gen2_coe : (gen2 k : MvPolynomial (Fin 2) k) = X 0 * X 1 ^ 2 := by rfl

/-- Underlying polynomial of `gen3`. -/
@[simp, grind =]
theorem gen3_coe : (gen3 k : MvPolynomial (Fin 2) k) = X 1 ^ 3 := by rfl

/-- The homogeneous maximal ideal `𝔪 = (s³, s²t, st², t³)` of `coordRing k`. -/
noncomputable def maxIdeal : Ideal (coordRing k) :=
  Ideal.span {gen0 k, gen1 k, gen2 k, gen3 k}

/-- Unfolding lemma for `maxIdeal`. -/
theorem maxIdeal_def : maxIdeal k = Ideal.span {gen0 k, gen1 k, gen2 k, gen3 k} := by rfl

/-- The `2 × 3` catalecticant matrix `((x₀, x₁, x₂), (x₁, x₂, x₃))` over `k[x₀, x₁, x₂, x₃]`. -/
noncomputable def catalecticantMatrix : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 4) k) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => X 0
    | 0, 1 => X 1
    | 0, 2 => X 2
    | 1, 0 => X 1
    | 1, 1 => X 2
    | 1, 2 => X 3

/-- Unfolding lemma for `catalecticantMatrix`. -/
theorem catalecticantMatrix_def :
    catalecticantMatrix k = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => X 0
      | 0, 1 => X 1
      | 0, 2 => X 2
      | 1, 0 => X 1
      | 1, 1 => X 2
      | 1, 2 => X 3 := by
  rfl

/-- Entry formula for `catalecticantMatrix`. -/
@[simp, grind =]
theorem catalecticantMatrix_apply (i : Fin 2) (j : Fin 3) :
    catalecticantMatrix k i j = match i, j with
      | 0, 0 => X 0
      | 0, 1 => X 1
      | 0, 2 => X 2
      | 1, 0 => X 1
      | 1, 1 => X 2
      | 1, 2 => X 3 := by
  rfl

/-- The determinantal ideal `I₂ ⊆ k[x₀, x₁, x₂, x₃]` generated by the `2 × 2` minors of
`catalecticantMatrix k`. -/
noncomputable def minorsIdeal : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span (Set.range fun c : Fin 2 ↪ Fin 3 ↦ ((catalecticantMatrix k).submatrix id c).det)

/-- Unfolding lemma for `minorsIdeal`. -/
theorem minorsIdeal_def :
    minorsIdeal k = Ideal.span
      (Set.range fun c : Fin 2 ↪ Fin 3 ↦ ((catalecticantMatrix k).submatrix id c).det) := by
  rfl

/-- The evaluation `k`-algebra homomorphism `k[x₀, x₁, x₂, x₃] → R` sending
`(x₀, x₁, x₂, x₃) ↦ (s³, s²t, st², t³)`. -/
noncomputable def evalHom : MvPolynomial (Fin 4) k →ₐ[k] coordRing k :=
  MvPolynomial.aeval fun i : Fin 4 ↦ match i with
    | 0 => gen0 k
    | 1 => gen1 k
    | 2 => gen2 k
    | 3 => gen3 k

/-- Unfolding lemma for `evalHom`. -/
theorem evalHom_def :
    evalHom k = MvPolynomial.aeval fun i : Fin 4 ↦ match i with
      | 0 => gen0 k
      | 1 => gen1 k
      | 2 => gen2 k
      | 3 => gen3 k := by
  rfl

/-- Evaluation of `evalHom` on `X 0`. -/
@[simp, grind =]
theorem evalHom_X0 : evalHom k (X 0) = gen0 k := by
  rw [evalHom_def, aeval_X]

/-- Evaluation of `evalHom` on `X 1`. -/
@[simp, grind =]
theorem evalHom_X1 : evalHom k (X 1) = gen1 k := by
  rw [evalHom_def, aeval_X]

/-- Evaluation of `evalHom` on `X 2`. -/
@[simp, grind =]
theorem evalHom_X2 : evalHom k (X 2) = gen2 k := by
  rw [evalHom_def, aeval_X]

/-- Evaluation of `evalHom` on `X 3`. -/
@[simp, grind =]
theorem evalHom_X3 : evalHom k (X 3) = gen3 k := by
  rw [evalHom_def, aeval_X]

/-! ### Algebraic relations and maximality of `maxIdeal` -/

private lemma gen1_sq : (gen1 k) ^ 2 = gen0 k * gen2 k := by
  apply Subtype.ext
  simp only [Subalgebra.coe_pow, Subalgebra.coe_mul, gen0_coe, gen1_coe, gen2_coe]
  ring

private lemma gen2_sq : (gen2 k) ^ 2 = gen1 k * gen3 k := by
  apply Subtype.ext
  simp only [Subalgebra.coe_pow, Subalgebra.coe_mul, gen1_coe, gen2_coe, gen3_coe]
  ring

private lemma gen1_cube : (gen1 k) ^ 3 = (gen0 k) ^ 2 * gen3 k := by
  apply Subtype.ext
  simp only [Subalgebra.coe_pow, Subalgebra.coe_mul, gen0_coe, gen1_coe, gen3_coe]
  ring

private lemma gen2_cube : (gen2 k) ^ 3 = gen0 k * (gen3 k) ^ 2 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_pow, Subalgebra.coe_mul, gen0_coe, gen2_coe, gen3_coe]
  ring

/-- The evaluation homomorphism `evalHom k` is surjective onto `coordRing k`. -/
theorem evalHom_surjective : Function.Surjective (evalHom k) := by
  intro x
  have hx : (x : MvPolynomial (Fin 2) k) ∈ ((coordRing k).val.comp (evalHom k)).range := by
    have hsub : ({(X 0 : MvPolynomial (Fin 2) k) ^ 3, (X 0) ^ 2 * X 1, (X 0) * (X 1) ^ 2,
        (X 1) ^ 3} : Set (MvPolynomial (Fin 2) k)) ⊆
        ((coordRing k).val.comp (evalHom k)).range := by
      rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨X 0, by
          change (evalHom k (X 0) : MvPolynomial (Fin 2) k) = _
          rw [evalHom_X0, gen0_coe]⟩
      · exact ⟨X 1, by
          change (evalHom k (X 1) : MvPolynomial (Fin 2) k) = _
          rw [evalHom_X1, gen1_coe]⟩
      · exact ⟨X 2, by
          change (evalHom k (X 2) : MvPolynomial (Fin 2) k) = _
          rw [evalHom_X2, gen2_coe]⟩
      · exact ⟨X 3, by
          change (evalHom k (X 3) : MvPolynomial (Fin 2) k) = _
          rw [evalHom_X3, gen3_coe]⟩
    exact Algebra.adjoin_le hsub x.2
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, Subtype.ext hp⟩

/-- The homogeneous coordinate ring `coordRing k` of the twisted cubic is Noetherian. -/
scoped instance instIsNoetherianRingCoordRing : IsNoetherianRing (coordRing k) :=
  isNoetherianRing_of_surjective _ _ (evalHom k).toRingHom (evalHom_surjective k)

private lemma maxIdeal_eq_ker_constantCoeff :
    maxIdeal k = RingHom.ker (MvPolynomial.constantCoeff.comp (coordRing k).val.toRingHom) := by
  refine le_antisymm ?_ ?_
  · rw [maxIdeal_def, Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_comp, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Subalgebra.coe_val, Function.comp_apply, gen0_coe, gen1_coe, gen2_coe,
        gen3_coe, map_pow, map_mul, constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hmem : ∀ p : MvPolynomial (Fin 4) k,
        evalHom k p - algebraMap k (coordRing k)
          (MvPolynomial.constantCoeff (evalHom k p : MvPolynomial (Fin 2) k)) ∈
        maxIdeal k := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        simp only [evalHom_def, aeval_C, SubalgebraClass.coe_algebraMap, algebraMap_eq,
          constantCoeff_C, sub_self, Ideal.zero_mem]
      | add p q hp hq =>
        convert Ideal.add_mem _ hp hq using 1
        simp only [map_add, Subalgebra.coe_add]
        ring
      | mul_X p i _ =>
        have hc : MvPolynomial.constantCoeff ((evalHom k (X i) : coordRing k) :
            MvPolynomial (Fin 2) k) = 0 := by
          fin_cases i
          · simp only [Fin.zero_eta, evalHom_X0, gen0_coe, map_pow, constantCoeff_X, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          · simp only [Fin.mk_one, evalHom_X1, gen1_coe, map_mul, map_pow, constantCoeff_X,
              mul_zero]
          · simp only [Fin.reduceFinMk, evalHom_X2, gen2_coe, map_mul, map_pow, constantCoeff_X,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          · simp only [Fin.reduceFinMk, evalHom_X3, gen3_coe, map_pow, constantCoeff_X, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hgi : evalHom k (X i) ∈ maxIdeal k := by
          fin_cases i
          · change evalHom k (X 0) ∈ maxIdeal k
            rw [evalHom_X0]
            exact Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or])
          · change evalHom k (X 1) ∈ maxIdeal k
            rw [evalHom_X1]
            exact Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or, or_true])
          · change evalHom k (X 2) ∈ maxIdeal k
            rw [evalHom_X2]
            exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              true_or, or_true])
          · change evalHom k (X 3) ∈ maxIdeal k
            rw [evalHom_X3]
            exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              or_true])
        simp only [map_mul, Subalgebra.coe_mul, hc, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ hgi
    obtain ⟨p, rfl⟩ := evalHom_surjective k x
    have h0 := hmem p
    change MvPolynomial.constantCoeff (evalHom k p : MvPolynomial (Fin 2) k) = 0 at hx
    simpa [hx] using h0

/-- The homogeneous ideal `maxIdeal k` is a maximal ideal of `coordRing k`. -/
scoped instance maxIdeal_isMaximal : (maxIdeal k).IsMaximal := by
  rw [maxIdeal_eq_ker_constantCoeff]
  refine RingHom.ker_isMaximal_of_surjective _ fun c ↦ ?_
  refine ⟨algebraMap k (coordRing k) c, ?_⟩
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
    Function.comp_apply, SubalgebraClass.coe_algebraMap, algebraMap_eq, constantCoeff_C]

/-! ### Determinantal presentation `k[x₀, x₁, x₂, x₃] ⧸ I₂ ≃ₐ[k] R` -/

private lemma minorsIdeal_le_ker :
    minorsIdeal k ≤ RingHom.ker (evalHom k).toRingHom := by
  rw [minorsIdeal_def, Ideal.span_le]
  rintro _ ⟨c, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  apply Subtype.ext
  have hne : c 0 ≠ c 1 := fun h ↦ by simpa using c.injective h
  have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a ↦ by fin_cases a <;> simp
  rcases hcases (c 0) with h0 | h0 | h0 <;>
    rcases hcases (c 1) with h1 | h1 | h1 <;>
    try (rw [h0, h1] at hne; exact absurd rfl hne)
  all_goals
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, h0, h1,
      catalecticantMatrix_apply, map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul,
      ZeroMemClass.coe_zero, evalHom_X0, evalHom_X1, evalHom_X2, evalHom_X3,
      gen0_coe, gen1_coe, gen2_coe, gen3_coe]
    ring

private lemma minor_1_mem :
    (X 1 : MvPolynomial (Fin 4) k) ^ 2 - X 0 * X 2 ∈ minorsIdeal k := by
  let c : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
  have hmem : ((catalecticantMatrix k).submatrix id c).det ∈ minorsIdeal k :=
    Ideal.subset_span ⟨c, rfl⟩
  have heq : (X 1 : MvPolynomial (Fin 4) k) ^ 2 - X 0 * X 2 =
      -((catalecticantMatrix k).submatrix id c).det := by
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, Function.Embedding.coeFn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, catalecticantMatrix_apply, c]
    ring
  rw [heq]
  exact neg_mem hmem

private lemma minor_2_mem :
    (X 1 : MvPolynomial (Fin 4) k) * X 2 - X 0 * X 3 ∈ minorsIdeal k := by
  let c : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  have hmem : ((catalecticantMatrix k).submatrix id c).det ∈ minorsIdeal k :=
    Ideal.subset_span ⟨c, rfl⟩
  have heq : (X 1 : MvPolynomial (Fin 4) k) * X 2 - X 0 * X 3 =
      -((catalecticantMatrix k).submatrix id c).det := by
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, Function.Embedding.coeFn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, catalecticantMatrix_apply, c]
    ring
  rw [heq]
  exact neg_mem hmem

private lemma minor_3_mem :
    (X 2 : MvPolynomial (Fin 4) k) ^ 2 - X 1 * X 3 ∈ minorsIdeal k := by
  let c : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
  have hmem : ((catalecticantMatrix k).submatrix id c).det ∈ minorsIdeal k :=
    Ideal.subset_span ⟨c, rfl⟩
  have heq : (X 2 : MvPolynomial (Fin 4) k) ^ 2 - X 1 * X 3 =
      -((catalecticantMatrix k).submatrix id c).det := by
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, Function.Embedding.coeFn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, catalecticantMatrix_apply, c]
    ring
  rw [heq]
  exact neg_mem hmem

private noncomputable def expMap (e : Fin 4 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (3 * e 0 + 2 * e 1 + e 2) + Finsupp.single 1 (e 1 + 2 * e 2 + 3 * e 3)

private lemma expMap_apply_0 (e : Fin 4 →₀ ℕ) : expMap e 0 = 3 * e 0 + 2 * e 1 + e 2 := by
  simp only [expMap, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
    show ((1 : Fin 2) = 0) ↔ False by decide, ite_false, add_zero]

private lemma expMap_apply_1 (e : Fin 4 →₀ ℕ) : expMap e 1 = e 1 + 2 * e 2 + 3 * e 3 := by
  simp only [expMap, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
    show ((0 : Fin 2) = 1) ↔ False by decide, ite_false, zero_add]

private lemma expMap_injOn (e₁ e₂ : Fin 4 →₀ ℕ) (h₁ : e₁ 1 + e₁ 2 ≤ 1) (h₂ : e₂ 1 + e₂ 2 ≤ 1)
    (heq : expMap e₁ = expMap e₂) : e₁ = e₂ := by
  have h0 : expMap e₁ 0 = expMap e₂ 0 := by rw [heq]
  have h1 : expMap e₁ 1 = expMap e₂ 1 := by rw [heq]
  rw [expMap_apply_0, expMap_apply_0] at h0
  rw [expMap_apply_1, expMap_apply_1] at h1
  ext i
  fin_cases i
  · change e₁ 0 = e₂ 0; omega
  · change e₁ 1 = e₂ 1; omega
  · change e₁ 2 = e₂ 2; omega
  · change e₁ 3 = e₂ 3; omega

private lemma evalHom_monomial (e : Fin 4 →₀ ℕ) (r : k) :
    ((evalHom k) (monomial e r) : MvPolynomial (Fin 2) k) = monomial (expMap e) r := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
  simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, evalHom_X0, evalHom_X1,
    evalHom_X2, evalHom_X3, gen0_coe, gen1_coe, gen2_coe, gen3_coe]
  have hc : ((evalHom k (C r)) : MvPolynomial (Fin 2) k) = C r := by
    simp only [evalHom_def, aeval_C, SubalgebraClass.coe_algebraMap, algebraMap_eq]
  rw [hc, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [expMap_apply_0, expMap_apply_1]
  ring

private lemma monomial_step_1 (e' : Fin 4 →₀ ℕ) (r : k) :
    monomial (e' + Finsupp.single 1 2) r -
      monomial (e' + Finsupp.single 0 1 + Finsupp.single 2 1) r ∈ minorsIdeal k := by
  have h : monomial (e' + Finsupp.single 1 2) r -
      monomial (e' + Finsupp.single 0 1 + Finsupp.single 2 1) r =
      monomial e' r * (X 1 ^ 2 - X 0 * X 2) := by
    simp only [mul_sub, X, pow_two, monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add]
  rw [h]
  exact Ideal.mul_mem_left _ _ (minor_1_mem k)

private lemma monomial_step_2 (e' : Fin 4 →₀ ℕ) (r : k) :
    monomial (e' + Finsupp.single 2 2) r -
      monomial (e' + Finsupp.single 1 1 + Finsupp.single 3 1) r ∈ minorsIdeal k := by
  have h : monomial (e' + Finsupp.single 2 2) r -
      monomial (e' + Finsupp.single 1 1 + Finsupp.single 3 1) r =
      monomial e' r * (X 2 ^ 2 - X 1 * X 3) := by
    simp only [mul_sub, X, pow_two, monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add]
  rw [h]
  exact Ideal.mul_mem_left _ _ (minor_3_mem k)

private lemma monomial_step_3 (e' : Fin 4 →₀ ℕ) (r : k) :
    monomial (e' + Finsupp.single 1 1 + Finsupp.single 2 1) r -
      monomial (e' + Finsupp.single 0 1 + Finsupp.single 3 1) r ∈ minorsIdeal k := by
  have h : monomial (e' + Finsupp.single 1 1 + Finsupp.single 2 1) r -
      monomial (e' + Finsupp.single 0 1 + Finsupp.single 3 1) r =
      monomial e' r * (X 1 * X 2 - X 0 * X 3) := by
    simp only [mul_sub, X, monomial_mul_monomial, mul_one, add_assoc]
  rw [h]
  exact Ideal.mul_mem_left _ _ (minor_2_mem k)

private lemma fin4_add_tsub_single {e : Fin 4 →₀ ℕ} {j : Fin 4} {c : ℕ} (hc : c ≤ e j) :
    e = (e - Finsupp.single j c) + Finsupp.single j c := by
  ext i
  by_cases hij : j = i
  · subst hij
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same]
    omega
  · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_of_ne (Ne.symm hij), tsub_zero, add_zero]

private lemma monomial_mod_minors :
    ∀ (n : ℕ) (e : Fin 4 →₀ ℕ) (r : k), e 1 + e 2 ≤ n →
      ∃ e' : Fin 4 →₀ ℕ, e' 1 + e' 2 ≤ 1 ∧
        monomial e r - monomial e' r ∈ minorsIdeal k
  | 0, e, r, _ => ⟨e, by omega, by simp only [sub_self, Ideal.zero_mem]⟩
  | 1, e, r, hn => ⟨e, hn, by simp only [sub_self, Ideal.zero_mem]⟩
  | n + 2, e, r, _ => by
    by_cases hle : e 1 + e 2 ≤ 1
    · exact ⟨e, hle, by simp only [sub_self, Ideal.zero_mem]⟩
    · by_cases h1 : 2 ≤ e 1
      · let e' := e - Finsupp.single 1 2
        have he : e = e' + Finsupp.single 1 2 := fin4_add_tsub_single h1
        let e₁ := e' + Finsupp.single 0 1 + Finsupp.single 2 1
        have hdeg : e₁ 1 + e₁ 2 ≤ n + 1 := by
          have he1 : e₁ 1 = e 1 - 2 := by
            simp only [e₁, e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply, ite_true, show ((0 : Fin 4) = 1) ↔ False by decide,
              show ((2 : Fin 4) = 1) ↔ False by decide, ite_false, add_zero]
          have he2 : e₁ 2 = e 2 + 1 := by
            simp only [e₁, e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply, ite_true, show ((1 : Fin 4) = 2) ↔ False by decide,
              show ((0 : Fin 4) = 2) ↔ False by decide, ite_false, tsub_zero, add_zero]
          omega
        obtain ⟨e'', he'', hmem⟩ := monomial_mod_minors (n + 1) e₁ r hdeg
        refine ⟨e'', he'', ?_⟩
        rw [he]
        convert Ideal.add_mem _ (monomial_step_1 k e' r) hmem using 1
        ring
      · by_cases h2 : 2 ≤ e 2
        · let e' := e - Finsupp.single 2 2
          have he : e = e' + Finsupp.single 2 2 := fin4_add_tsub_single h2
          let e₁ := e' + Finsupp.single 1 1 + Finsupp.single 3 1
          have hdeg : e₁ 1 + e₁ 2 ≤ n + 1 := by
            have he1 : e₁ 1 = e 1 + 1 := by
              simp only [e₁, e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, ite_true, show ((2 : Fin 4) = 1) ↔ False by decide,
                show ((3 : Fin 4) = 1) ↔ False by decide, ite_false, tsub_zero, add_zero]
            have he2 : e₁ 2 = e 2 - 2 := by
              simp only [e₁, e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, ite_true, show ((1 : Fin 4) = 2) ↔ False by decide,
                show ((3 : Fin 4) = 2) ↔ False by decide, ite_false, add_zero]
            omega
          obtain ⟨e'', he'', hmem⟩ := monomial_mod_minors (n + 1) e₁ r hdeg
          refine ⟨e'', he'', ?_⟩
          rw [he]
          convert Ideal.add_mem _ (monomial_step_2 k e' r) hmem using 1
          ring
        · have h1ge : 1 ≤ e 1 := by omega
          have h2ge : 1 ≤ ((e - Finsupp.single (1 : Fin 4) 1 : Fin 4 →₀ ℕ) 2) := by
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
              show ((1 : Fin 4) = 2) ↔ False by decide, ite_false, tsub_zero]
            omega
          let e' := e - Finsupp.single 1 1 - Finsupp.single 2 1
          have he : e = e' + Finsupp.single 1 1 + Finsupp.single 2 1 := by
            have hstep1 := fin4_add_tsub_single h1ge
            have hstep2 := fin4_add_tsub_single h2ge
            rw [hstep2] at hstep1
            rw [hstep1]
            change e' + Finsupp.single 2 1 + Finsupp.single 1 1 =
              e' + Finsupp.single 1 1 + Finsupp.single 2 1
            rw [add_right_comm]
          let e₁ := e' + Finsupp.single 0 1 + Finsupp.single 3 1
          have hdeg : e₁ 1 + e₁ 2 ≤ 1 := by
            have he1 : e₁ 1 = e 1 - 1 := by
              simp only [e₁, e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, ite_true, show ((2 : Fin 4) = 1) ↔ False by decide,
                show ((0 : Fin 4) = 1) ↔ False by decide, show ((3 : Fin 4) = 1) ↔ False by decide,
                ite_false, tsub_zero, add_zero]
            have he2 : e₁ 2 = e 2 - 1 := by
              simp only [e₁, e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply, ite_true, show ((1 : Fin 4) = 2) ↔ False by decide,
                show ((0 : Fin 4) = 2) ↔ False by decide, show ((3 : Fin 4) = 2) ↔ False by decide,
                ite_false, tsub_zero, add_zero]
            omega
          refine ⟨e₁, hdeg, ?_⟩
          rw [he]
          exact monomial_step_3 k e' r

private lemma poly_mod_minors (P : MvPolynomial (Fin 4) k) :
    ∃ Q : MvPolynomial (Fin 4) k, (∀ e ∈ Q.support, e 1 + e 2 ≤ 1) ∧
      P - Q ∈ minorsIdeal k := by
  induction P using MvPolynomial.induction_on' with
  | monomial e r =>
    obtain ⟨e', he', hmem⟩ := monomial_mod_minors k (e 1 + e 2) e r le_rfl
    refine ⟨monomial e' r, ?_, hmem⟩
    intro d hd
    have hde : d = e' := by
      by_contra hne
      rw [mem_support_iff, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne] at hd
      exact hd rfl
    rwa [hde]
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁, hm₁⟩ := ih₁
    obtain ⟨Q₂, hQ₂, hm₂⟩ := ih₂
    refine ⟨Q₁ + Q₂, fun e he ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp (support_add he) with h | h
      · exact hQ₁ e h
      · exact hQ₂ e h
    · convert Ideal.add_mem _ hm₁ hm₂ using 1
      ring

private lemma reduced_eq_zero_of_evalHom_eq_zero (Q : MvPolynomial (Fin 4) k)
    (hQ : ∀ e ∈ Q.support, e 1 + e 2 ≤ 1) (h0 : evalHom k Q = 0) : Q = 0 := by
  have hval : ((evalHom k Q) : MvPolynomial (Fin 2) k) = 0 := by rw [h0]; rfl
  have heq : ((evalHom k Q) : MvPolynomial (Fin 2) k) =
      ∑ e ∈ Q.support, monomial (expMap e) (Q.coeff e) := by
    conv_lhs => rw [Q.as_sum]
    change (coordRing k).val (evalHom k (∑ e ∈ Q.support, monomial e (Q.coeff e))) = _
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ evalHom_monomial k e (Q.coeff e)
  rw [heq] at hval
  ext e
  by_cases he : e ∈ Q.support
  · have hc := congr_arg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff (expMap e)) hval
    simp only [coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero] at hc
    rw [Finset.sum_eq_single e] at hc
    · simpa using hc
    · intro b hb hne
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (expMap_injOn e b (hQ e he) (hQ b hb) h.symm).symm hne
    · intro hnot
      exact absurd he hnot
  · exact notMem_support_iff.mp he

/-- The kernel of `evalHom k` equals the ideal of `2 × 2` minors `minorsIdeal k`. -/
theorem ker_evalHom_eq_minorsIdeal :
    RingHom.ker (evalHom k).toRingHom = minorsIdeal k := by
  refine le_antisymm ?_ (minorsIdeal_le_ker k)
  intro P hP
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hP
  obtain ⟨Q, hQ, hPQ⟩ := poly_mod_minors k P
  have hsub : evalHom k (P - Q) = 0 := by
    have := minorsIdeal_le_ker k hPQ
    rwa [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  have hQ0 : evalHom k Q = 0 := by
    rw [map_sub, hP, zero_sub, neg_eq_zero] at hsub
    exact hsub
  have rflQ : Q = 0 := reduced_eq_zero_of_evalHom_eq_zero k Q hQ hQ0
  simpa [rflQ] using hPQ

/-- The determinantal `k`-algebra isomorphism `k[x₀, x₁, x₂, x₃] ⧸ I₂ ≃ₐ[k] R` induced by
`evalHom k`. -/
noncomputable def determinantalEquiv :
    (MvPolynomial (Fin 4) k ⧸ minorsIdeal k) ≃ₐ[k] coordRing k :=
  (Ideal.quotientEquivAlgOfEq k (ker_evalHom_eq_minorsIdeal k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evalHom_surjective k))

/-- Action of `determinantalEquiv` on quotient classes. -/
@[simp, grind =]
theorem determinantalEquiv_mk (p : MvPolynomial (Fin 4) k) :
    determinantalEquiv k (Ideal.Quotient.mk (minorsIdeal k) p) = evalHom k p := by
  rfl

/-! ### Explicit regular sequence `[s³, t³]` and local Cohen–Macaulayness at `maxIdeal` -/

private lemma expMap_sum_dvd (e : Fin 4 →₀ ℕ) : 3 ∣ (expMap e 0 + expMap e 1) := by
  rw [expMap_apply_0, expMap_apply_1]
  omega

private lemma exists_expMap_of_dvd (m : Fin 2 →₀ ℕ) (h : 3 ∣ (m 0 + m 1)) :
    ∃ e : Fin 4 →₀ ℕ, expMap e = m := by
  by_cases h0 : m 1 % 3 = 0
  · refine ⟨Finsupp.single 0 (m 0 / 3) + Finsupp.single 3 (m 1 / 3), ?_⟩
    ext i
    fin_cases i
    · change expMap _ 0 = m 0
      simp only [expMap_apply_0, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
        show ((3 : Fin 4) = 0) ↔ False by decide, show ((0 : Fin 4) = 1) ↔ False by decide,
        show ((3 : Fin 4) = 1) ↔ False by decide, show ((0 : Fin 4) = 2) ↔ False by decide,
        show ((3 : Fin 4) = 2) ↔ False by decide, ite_false]
      omega
    · change expMap _ 1 = m 1
      simp only [expMap_apply_1, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
        show ((0 : Fin 4) = 1) ↔ False by decide, show ((3 : Fin 4) = 1) ↔ False by decide,
        show ((0 : Fin 4) = 2) ↔ False by decide, show ((3 : Fin 4) = 2) ↔ False by decide,
        show ((0 : Fin 4) = 3) ↔ False by decide, ite_false]
      omega
  · by_cases h1 : m 1 % 3 = 1
    · refine ⟨Finsupp.single 0 ((m 0 - 2) / 3) + Finsupp.single 1 1 +
          Finsupp.single 3 ((m 1 - 1) / 3), ?_⟩
      ext i
      fin_cases i
      · change expMap _ 0 = m 0
        simp only [expMap_apply_0, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
          show ((1 : Fin 4) = 0) ↔ False by decide, show ((3 : Fin 4) = 0) ↔ False by decide,
          show ((0 : Fin 4) = 1) ↔ False by decide, show ((3 : Fin 4) = 1) ↔ False by decide,
          show ((0 : Fin 4) = 2) ↔ False by decide, show ((1 : Fin 4) = 2) ↔ False by decide,
          show ((3 : Fin 4) = 2) ↔ False by decide, ite_false]
        omega
      · change expMap _ 1 = m 1
        simp only [expMap_apply_1, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
          show ((0 : Fin 4) = 1) ↔ False by decide, show ((3 : Fin 4) = 1) ↔ False by decide,
          show ((0 : Fin 4) = 2) ↔ False by decide, show ((1 : Fin 4) = 2) ↔ False by decide,
          show ((3 : Fin 4) = 2) ↔ False by decide, show ((0 : Fin 4) = 3) ↔ False by decide,
          show ((1 : Fin 4) = 3) ↔ False by decide, ite_false]
        omega
    · refine ⟨Finsupp.single 0 ((m 0 - 1) / 3) + Finsupp.single 2 1 +
          Finsupp.single 3 ((m 1 - 2) / 3), ?_⟩
      ext i
      fin_cases i
      · change expMap _ 0 = m 0
        simp only [expMap_apply_0, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
          show ((2 : Fin 4) = 0) ↔ False by decide, show ((3 : Fin 4) = 0) ↔ False by decide,
          show ((0 : Fin 4) = 1) ↔ False by decide, show ((2 : Fin 4) = 1) ↔ False by decide,
          show ((3 : Fin 4) = 1) ↔ False by decide, show ((0 : Fin 4) = 2) ↔ False by decide,
          show ((3 : Fin 4) = 2) ↔ False by decide, ite_false]
        omega
      · change expMap _ 1 = m 1
        simp only [expMap_apply_1, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
          show ((0 : Fin 4) = 1) ↔ False by decide, show ((2 : Fin 4) = 1) ↔ False by decide,
          show ((3 : Fin 4) = 1) ↔ False by decide, show ((0 : Fin 4) = 2) ↔ False by decide,
          show ((3 : Fin 4) = 2) ↔ False by decide, show ((0 : Fin 4) = 3) ↔ False by decide,
          show ((2 : Fin 4) = 3) ↔ False by decide, ite_false]
        omega

private lemma mem_coordRing_iff (f : MvPolynomial (Fin 2) k) :
    f ∈ coordRing k ↔ ∀ m ∈ f.support, 3 ∣ (m 0 + m 1) := by
  constructor
  · intro hf m hm
    obtain ⟨p, hp⟩ := evalHom_surjective k ⟨f, hf⟩
    have heq : f = ∑ e ∈ p.support, monomial (expMap e) (p.coeff e) := by
      have h1 : f = (evalHom k p : MvPolynomial (Fin 2) k) := by rw [hp]
      rw [h1]
      conv_lhs => rw [p.as_sum]
      change (coordRing k).val (evalHom k (∑ e ∈ p.support, monomial e (p.coeff e))) = _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ ↦ evalHom_monomial k e (p.coeff e)
    rw [heq, mem_support_iff, coeff_sum] at hm
    obtain ⟨e, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hne
    split_ifs at hne with he
    · rw [← he]
      exact expMap_sum_dvd e
    · exact absurd rfl hne
  · intro hf
    rw [f.as_sum]
    refine sum_mem fun m hm ↦ ?_
    obtain ⟨e, rfl⟩ := exists_expMap_of_dvd m (hf m hm)
    rw [← evalHom_monomial k e (f.coeff (expMap e))]
    exact (evalHom k (monomial e (f.coeff (expMap e)))).2

private lemma monomial_single_three (i : Fin 2) :
    monomial (Finsupp.single i 3) (1 : k) = (X i : MvPolynomial (Fin 2) k) ^ 3 := by
  rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma isRegular_pair_of_conditions {R₀ : Type*} [CommRing R₀] (a b : R₀)
    (ha : ∀ x y : R₀, a * x = a * y → x = y)
    (hb : ∀ x y : R₀, a * y = b * x → ∃ z : R₀, a * z = x)
    (htop : Ideal.ofList [a, b] ≠ ⊤) :
    IsRegular R₀ [a, b] := by
  have hreg_a : IsSMulRegular R₀ a := fun x y hxy ↦ ha x y hxy
  have hreg_b : IsSMulRegular (QuotSMulTop a R₀) b := by
    intro q₁ q₂ hq
    induction q₁ using Submodule.Quotient.induction_on with | _ x₁ =>
    induction q₂ using Submodule.Quotient.induction_on with | _ x₂ =>
    change b • Submodule.Quotient.mk x₁ = b • Submodule.Quotient.mk x₂ at hq
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hq
    rw [Submodule.Quotient.eq]
    obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hq
    have hy' : a * y = b * (x₁ - x₂) := by
      change a * y = b * x₁ - b * x₂ at hy
      rw [hy]
      ring
    obtain ⟨z, hz⟩ := hb (x₁ - x₂) y hy'
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, Submodule.mem_top, hz⟩
  have htop' : (⊤ : Submodule R₀ R₀) ≠ Ideal.ofList [a, b] • ⊤ := by
    intro heq
    apply htop
    simpa using heq.symm
  refine ⟨?_, htop'⟩
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact ⟨hreg_a, hreg_b⟩

/-- The pair `[s³, t³]` is a regular sequence on `coordRing k`. -/
theorem isRegular_gen0_gen3 :
    IsRegular (coordRing k) [gen0 k, gen3 k] := by
  refine isRegular_pair_of_conditions (gen0 k) (gen3 k) ?_ ?_ ?_
  · intro x y hxy
    apply Subtype.ext
    have h1 : (gen0 k : MvPolynomial (Fin 2) k) * x.1 =
        (gen0 k : MvPolynomial (Fin 2) k) * y.1 := congr_arg Subtype.val hxy
    have hne : (gen0 k : MvPolynomial (Fin 2) k) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff (Finsupp.single 0 3)) h0
      simp only [gen0_coe, ← monomial_single_three k 0, coeff_monomial, ↓reduceIte,
        AddMonoidAlgebra.coeff_zero] at hc
      exact one_ne_zero hc
    exact mul_left_cancel₀ hne h1
  · intro x y hy
    have hy' : (gen0 k : MvPolynomial (Fin 2) k) * y.1 =
        (gen3 k : MvPolynomial (Fin 2) k) * x.1 := congr_arg Subtype.val hy
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 3
    let d₁ : Fin 2 →₀ ℕ := Finsupp.single 1 3
    have hd0 : (gen0 k : MvPolynomial (Fin 2) k) = monomial d₀ 1 :=
      (monomial_single_three k 0).symm
    have hd1 : (gen3 k : MvPolynomial (Fin 2) k) = monomial d₁ 1 :=
      (monomial_single_three k 1).symm
    rw [hd0, hd1] at hy'
    have hle : ∀ m ∈ x.1.support, d₀ ≤ m := by
      intro m hm
      have hc : (monomial d₁ 1 * x.1).coeff (d₁ + m) ≠ 0 := by
        rw [coeff_monomial_mul, one_mul]
        exact mem_support_iff.mp hm
      rw [← hy', coeff_monomial_mul'] at hc
      split_ifs at hc with h
      · intro i
        fin_cases i
        · have h0 := h 0
          change d₀ 0 ≤ m 0
          simpa only [Finsupp.single_apply, Finsupp.coe_add, Pi.add_apply, ite_true,
            show ((1 : Fin 2) = 0) ↔ False by decide, ite_false, zero_add, d₀, d₁] using h0
        · change d₀ 1 ≤ m 1
          simp only [Finsupp.single_apply, show ((0 : Fin 2) = 1) ↔ False by decide,
            ite_false, zero_le, d₀]
      · exact absurd rfl hc
    have hmod : x.1.modMonomial d₀ = 0 := by
      ext m
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases hm : d₀ ≤ m
      · exact coeff_modMonomial_of_le x.1 hm
      · rw [coeff_modMonomial_of_not_le x.1 hm]
        by_contra hne
        exact hm (hle m (mem_support_iff.mpr hne))
    let z₀ := x.1.divMonomial d₀
    have hz₀_eq : monomial d₀ 1 * z₀ = x.1 := by
      have := divMonomial_add_modMonomial x.1 d₀
      simpa [hmod] using this
    have hz₀_mem : z₀ ∈ coordRing k := by
      rw [mem_coordRing_iff]
      intro m hm
      rw [mem_support_iff, coeff_divMonomial] at hm
      have hdvd : 3 ∣ ((d₀ + m) 0 + (d₀ + m) 1) :=
        (mem_coordRing_iff k x.1).mp x.2 (d₀ + m) (mem_support_iff.mpr hm)
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true,
        show ((0 : Fin 2) = 1) ↔ False by decide, ite_false, zero_add, d₀] at hdvd
      omega
    refine ⟨⟨z₀, hz₀_mem⟩, Subtype.ext ?_⟩
    change (gen0 k : MvPolynomial (Fin 2) k) * z₀ = x.1
    rwa [hd0]
  · intro heq
    have hle : Ideal.ofList [gen0 k, gen3 k] ≤ maxIdeal k := by
      rw [Ideal.ofList, Ideal.span_le]
      intro r hr
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          true_or, or_true])
    rw [heq, top_le_iff] at hle
    exact (maxIdeal_isMaximal k).ne_top hle

/-- The image of `[s³, t³]` is a regular sequence of length `2` in the localization of `coordRing k`
at `maxIdeal k`. -/
theorem isRegular_localization_gen0_gen3 :
    IsRegular (Localization.AtPrime (maxIdeal k))
      ([gen0 k, gen3 k].map (algebraMap (coordRing k) (Localization.AtPrime (maxIdeal k)))) := by
  refine (isRegular_gen0_gen3 k).toIsWeaklyRegular.isRegular_of_isLocalization_of_mem
    (Localization.AtPrime (maxIdeal k)) (maxIdeal k) fun r hr ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true])

/-- The local ring `(coordRing k)_𝔪` has Krull dimension `2`. -/
theorem ringKrullDim_localization_maxIdeal :
    ringKrullDim (Localization.AtPrime (maxIdeal k)) = 2 := by
  let A := Localization.AtPrime (maxIdeal k)
  let rs : List A := [gen0 k, gen3 k].map (algebraMap (coordRing k) A)
  have hreg : IsRegular A rs := isRegular_localization_gen0_gen3 k
  have hprime_eq : ∀ (P : Ideal A) [P.IsPrime], Ideal.ofList rs ≤ P →
      P = IsLocalRing.maximalIdeal A := by
    intro P hP hle
    refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    have hspan : Ideal.span {gen0 k, gen1 k, gen2 k, gen3 k} ≤
        P.comap (algebraMap (coordRing k) A) := by
      rw [Ideal.span_le]
      have ha0 : algebraMap (coordRing k) A (gen0 k) ∈ P :=
        hle (Ideal.subset_span (by simp only [List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_ofPred_eq, true_or, rs]))
      have ha3 : algebraMap (coordRing k) A (gen3 k) ∈ P :=
        hle (Ideal.subset_span (by simp only [List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_ofPred_eq, or_true, rs]))
      have ha1 : algebraMap (coordRing k) A (gen1 k) ∈ P := by
        apply hP.mem_of_pow_mem 2
        rw [← map_pow, gen1_sq, map_mul]
        exact Ideal.mul_mem_right _ _ ha0
      have ha2 : algebraMap (coordRing k) A (gen2 k) ∈ P := by
        apply hP.mem_of_pow_mem 2
        rw [← map_pow, gen2_sq, map_mul]
        exact Ideal.mul_mem_left _ _ ha3
      rintro x (rfl | rfl | rfl | rfl) <;> exact Ideal.mem_comap.mpr ‹_›
    exact (le_of_eq (maxIdeal_def k)).trans hspan
  have hsub : Subsingleton (PrimeSpectrum (A ⧸ Ideal.ofList rs)) := by
    refine ⟨fun p₁ p₂ ↦ PrimeSpectrum.ext ?_⟩
    have hle₁ : Ideal.ofList rs ≤ p₁.asIdeal.comap (Ideal.Quotient.mk (Ideal.ofList rs)) := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Ideal.zero_mem _
    have hle₂ : Ideal.ofList rs ≤ p₂.asIdeal.comap (Ideal.Quotient.mk (Ideal.ofList rs)) := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Ideal.zero_mem _
    have heq := (hprime_eq _ hle₁).trans (hprime_eq _ hle₂).symm
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq
  have hne_top : Ideal.ofList rs ≠ ⊤ := by
    intro heq
    apply hreg.top_ne_smul
    simpa using heq.symm
  have _ : Nontrivial (A ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  have hle0 : Ring.KrullDimLE 0 (A ⧸ Ideal.ofList rs) := ⟨Order.krullDim_nonpos_of_subsingleton⟩
  have hdim0 : ringKrullDim (A ⧸ Ideal.ofList rs) = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hle0
  have hadd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg
  have hlen : (rs.length : WithBot ℕ∞) = 2 := by
    simp only [List.length_map, List.length_cons, List.length_nil, rs]
    rfl
  rw [hdim0, zero_add, hlen] at hadd
  exact hadd.symm

/-- The local ring `(coordRing k)_𝔪` has depth `2`. -/
theorem depth_localization_maxIdeal :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (maxIdeal k))
      (Localization.AtPrime (maxIdeal k))) = 2 := by
  let A := Localization.AtPrime (maxIdeal k)
  let rs : List A := [gen0 k, gen3 k].map (algebraMap (coordRing k) A)
  have hreg : IsRegular A rs := isRegular_localization_gen0_gen3 k
  have hmem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal A := by
    intro r hr
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, rs] at hr
    rcases hr with rfl | rfl
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or]))
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff, or_true]))
  have hge : (2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A A) := by
    rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular]
    exact le_sSup ⟨rs, hreg.toIsWeaklyRegular, hmem, by simp [rs]⟩
  have hle : (IsLocalRing.depth (ModuleCat.of A A) : WithBot ℕ∞) ≤ (2 : WithBot ℕ∞) := by
    calc (IsLocalRing.depth (ModuleCat.of A A) : WithBot ℕ∞)
        ≤ Module.supportDim A A := IsLocalRing.depth_le_supportDim
      _ = ringKrullDim A := Module.supportDim_self_eq_ringKrullDim A
      _ = 2 := ringKrullDim_localization_maxIdeal k
  exact le_antisymm (WithBot.coe_le_coe.mp hle) hge

/-- The local ring `(coordRing k)_𝔪` is a Cohen–Macaulay local ring. -/
theorem isCohenMacaulay_localization_maxIdeal :
    Module.IsCohenMacaulay (Localization.AtPrime (maxIdeal k))
      (Localization.AtPrime (maxIdeal k)) := by
  rw [Module.isCohenMacaulay_iff_depth_eq, Module.supportDim_self_eq_ringKrullDim,
    depth_localization_maxIdeal k, ringKrullDim_localization_maxIdeal k]
  rfl

/-! ### Global Cohen–Macaulayness of `coordRing k` -/

private noncomputable def swapPoly : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)

private lemma swapPoly_mem (x : MvPolynomial (Fin 2) k) (hx : x ∈ coordRing k) :
    swapPoly k x ∈ coordRing k := by
  have hle : Algebra.adjoin k
      {(X 0 : MvPolynomial (Fin 2) k) ^ 3,
        (X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1,
        (X 0 : MvPolynomial (Fin 2) k) * (X 1 : MvPolynomial (Fin 2) k) ^ 2,
        (X 1 : MvPolynomial (Fin 2) k) ^ 3} ≤
      (coordRing k).comap (swapPoly k).toAlgHom := by
    rw [Algebra.adjoin_le_iff]
    rintro y (rfl | rfl | rfl | rfl)
    · change swapPoly k (X 0 ^ 3) ∈ coordRing k
      have h : swapPoly k (X 0 ^ 3) = (gen3 k : MvPolynomial (Fin 2) k) := by
        simp [swapPoly, gen3_coe]
      rw [h]; exact (gen3 k).2
    · change swapPoly k (X 0 ^ 2 * X 1) ∈ coordRing k
      have h : swapPoly k (X 0 ^ 2 * X 1) = (gen2 k : MvPolynomial (Fin 2) k) := by
        simp [swapPoly, gen2_coe, mul_comm]
      rw [h]; exact (gen2 k).2
    · change swapPoly k (X 0 * X 1 ^ 2) ∈ coordRing k
      have h : swapPoly k (X 0 * X 1 ^ 2) = (gen1 k : MvPolynomial (Fin 2) k) := by
        simp [swapPoly, gen1_coe, mul_comm]
      rw [h]; exact (gen1 k).2
    · change swapPoly k (X 1 ^ 3) ∈ coordRing k
      have h : swapPoly k (X 1 ^ 3) = (gen0 k : MvPolynomial (Fin 2) k) := by
        simp [swapPoly, gen0_coe]
      rw [h]; exact (gen0 k).2
  exact hle ((coordRing_def k) ▸ hx)

private lemma swapPoly_swapPoly (p : MvPolynomial (Fin 2) k) :
    swapPoly k (swapPoly k p) = p := by
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) = p
  rw [MvPolynomial.rename_rename]
  have hcomp : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    exact Equiv.swap_apply_self (0 : Fin 2) 1 i
  rw [hcomp, MvPolynomial.rename_id]
  rfl

/-- The ring involution of `coordRing k` swapping `s ↔ t` (hence `gen0 ↔ gen3`). -/
private noncomputable def swapEquiv : coordRing k ≃+* coordRing k where
  toFun x := ⟨swapPoly k x.1, swapPoly_mem k x.1 x.2⟩
  invFun x := ⟨swapPoly k x.1, swapPoly_mem k x.1 x.2⟩
  left_inv x := Subtype.ext (swapPoly_swapPoly k x.1)
  right_inv x := Subtype.ext (swapPoly_swapPoly k x.1)
  map_mul' _ _ := Subtype.ext (map_mul (swapPoly k) _ _)
  map_add' _ _ := Subtype.ext (map_add (swapPoly k) _ _)

private lemma swapEquiv_gen0 : swapEquiv k (gen0 k) = gen3 k := by
  apply Subtype.ext
  simp [swapEquiv, swapPoly, gen0_coe, gen3_coe]

private noncomputable def polyModelMap :
    MvPolynomial (Fin 4) k →ₐ[k] Polynomial (Polynomial k) :=
  MvPolynomial.aeval fun i : Fin 4 ↦ match i with
    | 0 => Polynomial.X
    | 1 => Polynomial.C Polynomial.X * Polynomial.X
    | 2 => Polynomial.C Polynomial.X ^ 2 * Polynomial.X
    | 3 => Polynomial.C Polynomial.X ^ 3 * Polynomial.X

private lemma minorsIdeal_le_ker_polyModelMap :
    minorsIdeal k ≤ RingHom.ker (polyModelMap k).toRingHom := by
  rw [minorsIdeal_def, Ideal.span_le]
  rintro _ ⟨c, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hne : c 0 ≠ c 1 := fun h ↦ by simpa using c.injective h
  have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a ↦ by fin_cases a <;> simp
  rcases hcases (c 0) with h0 | h0 | h0 <;>
    rcases hcases (c 1) with h1 | h1 | h1 <;>
    try (rw [h0, h1] at hne; exact absurd rfl hne)
  all_goals
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, h0, h1,
      catalecticantMatrix_apply, map_sub, map_mul, polyModelMap, aeval_X]
    ring

private lemma polyModelMap_eq_zero_of_mem (a : MvPolynomial (Fin 4) k) (ha : a ∈ minorsIdeal k) :
    (polyModelMap k).toRingHom a = 0 :=
  minorsIdeal_le_ker_polyModelMap k ha

private noncomputable def coordRingToPoly :
    coordRing k →+* Localization.Away (Polynomial.X : Polynomial (Polynomial k)) :=
  (algebraMap (Polynomial (Polynomial k))
    (Localization.Away (Polynomial.X : Polynomial (Polynomial k)))).comp
    ((Ideal.Quotient.lift (minorsIdeal k) (polyModelMap k).toRingHom
      (polyModelMap_eq_zero_of_mem k)).comp (determinantalEquiv k).symm.toRingEquiv.toRingHom)

private lemma coordRingToPoly_evalHom (p : MvPolynomial (Fin 4) k) :
    coordRingToPoly k (evalHom k p) =
      algebraMap (Polynomial (Polynomial k))
        (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) (polyModelMap k p) := by
  have hmk : (determinantalEquiv k).symm (evalHom k p) =
      Ideal.Quotient.mk (minorsIdeal k) p :=
    (determinantalEquiv k).injective (by simp)
  change algebraMap _ _ (Ideal.Quotient.lift (minorsIdeal k) (polyModelMap k).toRingHom
    (polyModelMap_eq_zero_of_mem k) ((determinantalEquiv k).symm (evalHom k p))) = _
  rw [hmk, Ideal.Quotient.lift_mk]
  rfl

private noncomputable def awayGen0ToPoly :
    Localization.Away (gen0 k) →+*
      Localization.Away (Polynomial.X : Polynomial (Polynomial k)) := by
  have h0 : coordRingToPoly k (gen0 k) =
      algebraMap (Polynomial (Polynomial k))
        (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) Polynomial.X := by
    have h := coordRingToPoly_evalHom k (X 0)
    rw [evalHom_X0] at h
    simpa [polyModelMap] using h
  have hu : IsUnit (coordRingToPoly k (gen0 k)) := by
    rw [h0]
    exact IsLocalization.Away.algebraMap_isUnit
      (Polynomial.X : Polynomial (Polynomial k))
  exact IsLocalization.Away.lift (gen0 k) hu

private noncomputable def polyToAwayGen0Base :
    Polynomial (Polynomial k) →+* Localization.Away (gen0 k) :=
  Polynomial.eval₂RingHom
    (Polynomial.aeval (IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
      ⟨gen0 k, Submonoid.mem_powers _⟩)).toRingHom
    (algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k))

private noncomputable def polyToAwayGen0 :
    Localization.Away (Polynomial.X : Polynomial (Polynomial k)) →+*
      Localization.Away (gen0 k) := by
  have hu : IsUnit (polyToAwayGen0Base k Polynomial.X) := by
    change IsUnit (Polynomial.eval₂ _ _ Polynomial.X)
    rw [Polynomial.eval₂_X]
    exact IsLocalization.Away.algebraMap_isUnit (gen0 k)
  exact IsLocalization.Away.lift (Polynomial.X : Polynomial (Polynomial k)) hu

private lemma awayGen0ToPoly_evalHom (p : MvPolynomial (Fin 4) k) :
    awayGen0ToPoly k (algebraMap (coordRing k) (Localization.Away (gen0 k)) (evalHom k p)) =
      algebraMap (Polynomial (Polynomial k))
        (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) (polyModelMap k p) := by
  rw [awayGen0ToPoly, IsLocalization.Away.lift_eq, coordRingToPoly_evalHom]

private lemma polyToAwayGen0_X :
    polyToAwayGen0 k (algebraMap (Polynomial (Polynomial k))
      (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) Polynomial.X) =
      algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k) := by
  rw [polyToAwayGen0, IsLocalization.Away.lift_eq, polyToAwayGen0Base]
  exact Polynomial.eval₂_X _ _

private lemma polyToAwayGen0_CX :
    polyToAwayGen0 k (algebraMap (Polynomial (Polynomial k))
      (Localization.Away (Polynomial.X : Polynomial (Polynomial k)))
      (Polynomial.C Polynomial.X)) =
      IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
        ⟨gen0 k, Submonoid.mem_powers _⟩ := by
  rw [polyToAwayGen0, IsLocalization.Away.lift_eq, polyToAwayGen0Base]
  change Polynomial.eval₂ _ _ (Polynomial.C Polynomial.X) = _
  rw [Polynomial.eval₂_C]
  simp

private lemma polyToAwayGen0_CC (c : k) :
    polyToAwayGen0 k (algebraMap (Polynomial (Polynomial k))
      (Localization.Away (Polynomial.X : Polynomial (Polynomial k)))
      (Polynomial.C (Polynomial.C c))) =
      algebraMap (coordRing k) (Localization.Away (gen0 k))
        (algebraMap k (coordRing k) c) := by
  rw [polyToAwayGen0, IsLocalization.Away.lift_eq, polyToAwayGen0Base]
  change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.C c)) = _
  rw [Polynomial.eval₂_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
  rfl

private lemma awayGen0ToPoly_gen0 :
    awayGen0ToPoly k (algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k)) =
      algebraMap (Polynomial (Polynomial k))
        (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) Polynomial.X := by
  have h := awayGen0ToPoly_evalHom k (X 0)
  rw [evalHom_X0] at h
  simpa [polyModelMap] using h

private lemma awayGen0ToPoly_gen1 :
    awayGen0ToPoly k (algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen1 k)) =
      algebraMap (Polynomial (Polynomial k))
        (Localization.Away (Polynomial.X : Polynomial (Polynomial k)))
        (Polynomial.C Polynomial.X * Polynomial.X) := by
  have h := awayGen0ToPoly_evalHom k (X 1)
  rw [evalHom_X1] at h
  simpa [polyModelMap] using h

private lemma polyToAwayGen0_comp_awayGen0ToPoly :
    (polyToAwayGen0 k).comp (awayGen0ToPoly k) = RingHom.id (Localization.Away (gen0 k)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (gen0 k))
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := evalHom_surjective k x
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [awayGen0ToPoly_evalHom]
    have hpc : polyModelMap k (C c) = Polynomial.C (Polynomial.C c) := by
      simp only [polyModelMap, aeval_C]
      rfl
    rw [hpc, polyToAwayGen0_CC k c]
    simp only [evalHom_def, aeval_C]
  | add p q ihp ihq =>
    simp only [map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p i ihp =>
    simp only [RingHom.comp_apply, RingHom.id_apply] at ihp ⊢
    rw [map_mul, map_mul, map_mul, map_mul, ihp]
    congr 1
    rw [awayGen0ToPoly_evalHom]
    have hu : IsUnit (algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k)) :=
      IsLocalization.Away.algebraMap_isUnit (gen0 k)
    have hmul0 : IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
        ⟨gen0 k, Submonoid.mem_powers _⟩ *
        algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k) =
        algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen1 k) :=
      IsLocalization.mk'_spec (Localization.Away (gen0 k)) (gen1 k)
        ⟨gen0 k, Submonoid.mem_powers _⟩
    fin_cases i
    · change polyToAwayGen0 k (algebraMap _ _ (polyModelMap k (X 0))) =
          algebraMap (coordRing k) (Localization.Away (gen0 k)) (evalHom k (X 0))
      rw [evalHom_X0, show polyModelMap k (X 0) = Polynomial.X by simp [polyModelMap],
        polyToAwayGen0_X]
    · change polyToAwayGen0 k (algebraMap _ _ (polyModelMap k (X 1))) =
          algebraMap (coordRing k) (Localization.Away (gen0 k)) (evalHom k (X 1))
      rw [evalHom_X1,
        show polyModelMap k (X 1) = Polynomial.C Polynomial.X * Polynomial.X by
          simp [polyModelMap],
        map_mul, map_mul, polyToAwayGen0_CX, polyToAwayGen0_X, hmul0]
    · change polyToAwayGen0 k (algebraMap _ _ (polyModelMap k (X 2))) =
          algebraMap (coordRing k) (Localization.Away (gen0 k)) (evalHom k (X 2))
      rw [evalHom_X2,
        show polyModelMap k (X 2) = Polynomial.C Polynomial.X ^ 2 * Polynomial.X by
          simp [polyModelMap],
        map_mul, map_pow, map_mul, map_pow, polyToAwayGen0_CX, polyToAwayGen0_X]
      apply hu.mul_left_cancel
      have hstep : algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k) *
          (IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
            ⟨gen0 k, Submonoid.mem_powers _⟩ ^ 2 *
            algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k)) =
          (IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
            ⟨gen0 k, Submonoid.mem_powers _⟩ *
            algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k)) ^ 2 := by ring
      rw [hstep, hmul0, ← map_pow, gen1_sq, map_mul]
    · change polyToAwayGen0 k (algebraMap _ _ (polyModelMap k (X 3))) =
          algebraMap (coordRing k) (Localization.Away (gen0 k)) (evalHom k (X 3))
      rw [evalHom_X3,
        show polyModelMap k (X 3) = Polynomial.C Polynomial.X ^ 3 * Polynomial.X by
          simp [polyModelMap],
        map_mul, map_pow, map_mul, map_pow, polyToAwayGen0_CX, polyToAwayGen0_X]
      apply (hu.pow 2).mul_left_cancel
      have hstep : algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k) ^ 2 *
          (IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
            ⟨gen0 k, Submonoid.mem_powers _⟩ ^ 3 *
            algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k)) =
          (IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
            ⟨gen0 k, Submonoid.mem_powers _⟩ *
            algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k)) ^ 3 := by ring
      rw [hstep, hmul0, ← map_pow, gen1_cube, map_mul, map_pow]

private lemma awayGen0ToPoly_comp_polyToAwayGen0 :
    (awayGen0ToPoly k).comp (polyToAwayGen0 k) =
      RingHom.id (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial (Polynomial k)))
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [polyToAwayGen0_CC k c]
      have hevc : algebraMap k (coordRing k) c = evalHom k (C c) := by
        simp only [evalHom_def, aeval_C]
      rw [hevc, awayGen0ToPoly_evalHom]
      have hpc : polyModelMap k (C c) = Polynomial.C (Polynomial.C c) := by
        simp only [polyModelMap, aeval_C]
        rfl
      rw [hpc]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [polyToAwayGen0_CX]
      have huX : IsUnit (algebraMap (Polynomial (Polynomial k))
          (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) Polynomial.X) :=
        IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial (Polynomial k))
      apply huX.mul_right_cancel
      have hspec : IsLocalization.mk' (Localization.Away (gen0 k)) (gen1 k)
          ⟨gen0 k, Submonoid.mem_powers _⟩ *
          algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen0 k) =
          algebraMap (coordRing k) (Localization.Away (gen0 k)) (gen1 k) :=
        IsLocalization.mk'_spec (Localization.Away (gen0 k)) (gen1 k)
          ⟨gen0 k, Submonoid.mem_powers _⟩
      have hmul := congr_arg (awayGen0ToPoly k) hspec
      rw [map_mul, awayGen0ToPoly_gen0, awayGen0ToPoly_gen1, map_mul] at hmul
      exact hmul
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [polyToAwayGen0_X, awayGen0ToPoly_gen0]

private lemma awayGen0_equiv_exists :
    Nonempty (Localization.Away (gen0 k) ≃+*
      Localization.Away (Polynomial.X : Polynomial (Polynomial k))) :=
  ⟨RingEquiv.ofRingHom (awayGen0ToPoly k) (polyToAwayGen0 k)
    (awayGen0ToPoly_comp_polyToAwayGen0 k) (polyToAwayGen0_comp_awayGen0ToPoly k)⟩

private theorem isCohenMacaulay_localization_away_gen0 :
    TauCeti.Ring.IsCohenMacaulay (Localization.Away (gen0 k)) := by
  have _ : TauCeti.Ring.IsCohenMacaulay k := TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  have _ : TauCeti.Ring.IsCohenMacaulay (Polynomial (Polynomial k)) := inferInstance
  have _ : TauCeti.Ring.IsCohenMacaulay
      (Localization.Away (Polynomial.X : Polynomial (Polynomial k))) :=
    TauCeti.Ring.IsCohenMacaulay.of_isLocalization
      (Submonoid.powers (Polynomial.X : Polynomial (Polynomial k)))
      (Localization.Away (Polynomial.X : Polynomial (Polynomial k)))
  obtain ⟨e⟩ := awayGen0_equiv_exists k
  exact e.symm.isCohenMacaulay

private theorem isCohenMacaulay_localization_away_gen3 :
    TauCeti.Ring.IsCohenMacaulay (Localization.Away (gen3 k)) := by
  have _ : TauCeti.Ring.IsCohenMacaulay (Localization.Away (gen0 k)) :=
    isCohenMacaulay_localization_away_gen0 k
  have hmap : Submonoid.map (swapEquiv k).toMonoidHom (Submonoid.powers (gen0 k)) =
      Submonoid.powers (gen3 k) := by
    ext x
    simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      change gen3 k ^ n = swapEquiv k (gen0 k ^ n)
      rw [map_pow, swapEquiv_gen0]
    · rintro ⟨n, rfl⟩
      refine ⟨gen0 k ^ n, ⟨n, rfl⟩, ?_⟩
      change swapEquiv k (gen0 k ^ n) = gen3 k ^ n
      rw [map_pow, swapEquiv_gen0]
  let e : Localization.Away (gen0 k) ≃+* Localization.Away (gen3 k) :=
    IsLocalization.ringEquivOfRingEquiv _ _ (swapEquiv k) hmap
  exact e.isCohenMacaulay

/-- The homogeneous coordinate ring `coordRing k` of the twisted cubic is globally a
Cohen–Macaulay ring. -/
theorem isCohenMacaulay_coordRing : TauCeti.Ring.IsCohenMacaulay (coordRing k) := by
  rw [TauCeti.Ring.isCohenMacaulay_iff_forall_localization]
  intro p hp
  by_cases h0 : gen0 k ∈ p
  · by_cases h3 : gen3 k ∈ p
    · have h1 : gen1 k ∈ p := hp.mem_of_pow_mem 3 (by
        rw [gen1_cube]; exact Ideal.mul_mem_left _ _ h3)
      have h2 : gen2 k ∈ p := hp.mem_of_pow_mem 3 (by
        rw [gen2_cube]; exact Ideal.mul_mem_right _ _ h0)
      have hle : maxIdeal k ≤ p := by
        rw [maxIdeal_def, Ideal.span_le]
        rintro x (rfl | rfl | rfl | rfl) <;> assumption
      have heq : p = maxIdeal k := ((maxIdeal_isMaximal k).eq_of_le hp.ne_top hle).symm
      subst heq
      exact isCohenMacaulay_localization_maxIdeal k
    · have hcm3 : TauCeti.Ring.IsCohenMacaulay (Localization.Away (gen3 k)) :=
        isCohenMacaulay_localization_away_gen3 k
      have hdisj :
          Disjoint (Submonoid.powers (gen3 k) : Set (coordRing k)) (p : Set (coordRing k)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hmem
        exact h3 (hp.mem_of_pow_mem n hmem)
      obtain ⟨P, hP, -, ⟨e⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime
        (Submonoid.powers (gen3 k)) (Localization.Away (gen3 k)) p hdisj
      exact e.isCohenMacaulay_self_iff.mpr (hcm3.isCohenMacaulay_localization P)
  · have hcm0 : TauCeti.Ring.IsCohenMacaulay (Localization.Away (gen0 k)) :=
      isCohenMacaulay_localization_away_gen0 k
    have hdisj :
        Disjoint (Submonoid.powers (gen0 k) : Set (coordRing k)) (p : Set (coordRing k)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem
      exact h0 (hp.mem_of_pow_mem n hmem)
    obtain ⟨P, hP, -, ⟨e⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime
      (Submonoid.powers (gen0 k)) (Localization.Away (gen0 k)) p hdisj
    exact e.isCohenMacaulay_self_iff.mpr (hcm0.isCohenMacaulay_localization P)

/-! ### Nontrivial witnesses over `ℚ` -/

/-- Nontriviality witness: the twisted cubic coordinate ring over `ℚ` is nontrivial. -/
theorem nontrivial_coordRing_rat : Nontrivial (coordRing ℚ) := inferInstance

/-- Concrete Cohen–Macaulay witness: the twisted cubic coordinate ring over `ℚ` is
Cohen–Macaulay. -/
theorem isCohenMacaulay_coordRing_rat : TauCeti.Ring.IsCohenMacaulay (coordRing ℚ) :=
  isCohenMacaulay_coordRing ℚ

end RingTheory.TwistedCubic
