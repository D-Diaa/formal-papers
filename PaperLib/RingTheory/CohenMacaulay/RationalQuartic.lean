module

public import TauCeti.RingTheory.CohenMacaulay.Ring

import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Macaulay's Rational Quartic: Determinantal Presentation and Non-Cohen–Macaulayness

Let `k` be a field and let `R = k[s⁴, s³t, st³, t⁴] ⊆ k[s, t]` be the homogeneous coordinate ring
of Macaulay's smooth rational quartic curve in `ℙ³_k`, with homogeneous maximal ideal
`𝔪 = (s⁴, s³t, st³, t⁴)`. This file establishes:

1. **Determinantal presentation**: the evaluation `k`-algebra homomorphism
   `k[x₀, x₁, x₂, x₃] → R` sending `(x₀, x₁, x₂, x₃) ↦ (s⁴, s³t, st³, t⁴)` induces a `k`-algebra
   isomorphism `k[x₀, x₁, x₂, x₃] ⧸ J ≃ₐ[k] R`, where `J` is the ideal of `2 × 2` minors of the
   `2 × 4` matrix `((x₀, x₁², x₁ x₃, x₂), (x₁, x₀ x₂, x₂², x₃))`.
2. **Dimension and depth**: the local ring `R_𝔪` has Krull dimension `2`, yet admits no regular
   sequence of length `2` in `R_𝔪` (its depth is `1`, witnessed by the element `s²t² ∉ R` satisfying
   `s²t² · 𝔪 ⊆ R`).
3. **Failure of Cohen–Macaulayness**: neither `R_𝔪` nor `R` is Cohen–Macaulay.

## Main declarations

* `RingTheory.RationalQuartic.coordRing`, `coordRing_def`: the coordinate subalgebra
  `k[s⁴, s³t, st³, t⁴] ⊆ k[s, t]`.
* `RingTheory.RationalQuartic.gen0`, `gen1`, `gen2`, `gen3`: the four monomial generators.
* `RingTheory.RationalQuartic.maxIdeal`, `maxIdeal_def`, `maxIdeal_isMaximal`: the homogeneous
  maximal ideal `𝔪 = (s⁴, s³t, st³, t⁴)`.
* `RingTheory.RationalQuartic.quarticMatrix`, `quarticMatrix_def`, `minorsIdeal`,
  `minorsIdeal_def`: the `2 × 4` defining matrix and its ideal of `2 × 2` minors.
* `RingTheory.RationalQuartic.evalHom`, `evalHom_def`, `evalHom_X0`, `evalHom_X1`, `evalHom_X2`,
  `evalHom_X3`, `ker_evalHom_eq_minorsIdeal`, `determinantalEquiv`, `determinantalEquiv_mk`:
  the determinantal `k`-algebra isomorphism.
* `RingTheory.RationalQuartic.ringKrullDim_localization_maxIdeal`,
  `not_isRegular_pair_localization_maxIdeal`, `depth_localization_maxIdeal`,
  `not_isCohenMacaulay_localization_maxIdeal`, `not_isCohenMacaulay_coordRing`: dimension `2`,
  depth `1`, absence of length-`2` regular sequences, and non-Cohen–Macaulayness.
* `RingTheory.RationalQuartic.nontrivial_coordRing_rat`,
  `RingTheory.RationalQuartic.not_isCohenMacaulay_coordRing_rat`: specializations over `ℚ`.
-/

public section

open MvPolynomial RingTheory.Sequence

namespace RingTheory.RationalQuartic

universe u

variable (k : Type u) [Field k]

/-! ### Coordinate ring, generators, and defining matrix -/

/-- The homogeneous coordinate ring `k[s⁴, s³t, st³, t⁴] ⊆ k[s, t]` of Macaulay's smooth rational
quartic curve in `ℙ³_k`. -/
noncomputable def coordRing : Subalgebra k (MvPolynomial (Fin 2) k) :=
  Algebra.adjoin k
    {(X 0 : MvPolynomial (Fin 2) k) ^ 4,
      (X 0 : MvPolynomial (Fin 2) k) ^ 3 * X 1,
      (X 0 : MvPolynomial (Fin 2) k) * (X 1 : MvPolynomial (Fin 2) k) ^ 3,
      (X 1 : MvPolynomial (Fin 2) k) ^ 4}

/-- Definitional unfolding of `coordRing k`. -/
theorem coordRing_def :
    coordRing k = Algebra.adjoin k
      {(X 0 : MvPolynomial (Fin 2) k) ^ 4,
        (X 0 : MvPolynomial (Fin 2) k) ^ 3 * X 1,
        (X 0 : MvPolynomial (Fin 2) k) * (X 1 : MvPolynomial (Fin 2) k) ^ 3,
        (X 1 : MvPolynomial (Fin 2) k) ^ 4} := by
  rfl

/-- The generator `s⁴` of `coordRing k`. -/
noncomputable def gen0 : coordRing k :=
  ⟨(X 0 : MvPolynomial (Fin 2) k) ^ 4,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, true_or])⟩

/-- The generator `s³t` of `coordRing k`. -/
noncomputable def gen1 : coordRing k :=
  ⟨(X 0 : MvPolynomial (Fin 2) k) ^ 3 * X 1,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, true_or, or_true])⟩

/-- The generator `st³` of `coordRing k`. -/
noncomputable def gen2 : coordRing k :=
  ⟨(X 0 : MvPolynomial (Fin 2) k) * (X 1 : MvPolynomial (Fin 2) k) ^ 3,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true])⟩

/-- The generator `t⁴` of `coordRing k`. -/
noncomputable def gen3 : coordRing k :=
  ⟨(X 1 : MvPolynomial (Fin 2) k) ^ 4,
    Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])⟩

/-- Underlying polynomial of `gen0 k`. -/
@[simp, grind =]
theorem gen0_coe : (gen0 k : MvPolynomial (Fin 2) k) = X 0 ^ 4 := by rfl

/-- Underlying polynomial of `gen1 k`. -/
@[simp, grind =]
theorem gen1_coe : (gen1 k : MvPolynomial (Fin 2) k) = X 0 ^ 3 * X 1 := by rfl

/-- Underlying polynomial of `gen2 k`. -/
@[simp, grind =]
theorem gen2_coe : (gen2 k : MvPolynomial (Fin 2) k) = X 0 * X 1 ^ 3 := by rfl

/-- Underlying polynomial of `gen3 k`. -/
@[simp, grind =]
theorem gen3_coe : (gen3 k : MvPolynomial (Fin 2) k) = X 1 ^ 4 := by rfl

/-- The homogeneous maximal ideal `𝔪 = (s⁴, s³t, st³, t⁴)` of `coordRing k`. -/
noncomputable def maxIdeal : Ideal (coordRing k) :=
  Ideal.span {gen0 k, gen1 k, gen2 k, gen3 k}

/-- Definitional unfolding of `maxIdeal k`. -/
theorem maxIdeal_def : maxIdeal k = Ideal.span {gen0 k, gen1 k, gen2 k, gen3 k} := by rfl

/-- The `2 × 4` matrix `((x₀, x₁², x₁ x₃, x₂), (x₁, x₀ x₂, x₂², x₃))` whose `2 × 2` minors cut out
Macaulay's rational quartic curve. -/
noncomputable def quarticMatrix : Matrix (Fin 2) (Fin 4) (MvPolynomial (Fin 4) k) :=
  Matrix.of ![![X 0, X 1 ^ 2, X 1 * X 3, X 2], ![X 1, X 0 * X 2, X 2 ^ 2, X 3]]

/-- Definitional unfolding of `quarticMatrix k`. -/
theorem quarticMatrix_def :
    quarticMatrix k =
      Matrix.of ![![X 0, X 1 ^ 2, X 1 * X 3, X 2], ![X 1, X 0 * X 2, X 2 ^ 2, X 3]] := by
  rfl

/-- The ideal `J ⊆ k[x₀, x₁, x₂, x₃]` generated by all `2 × 2` minors of `quarticMatrix k`. -/
noncomputable def minorsIdeal : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span (Set.range fun p : Fin 4 × Fin 4 ↦
    ((quarticMatrix k).submatrix id (fun r : Fin 2 ↦ if r = 0 then p.1 else p.2)).det)

/-- Definitional unfolding of `minorsIdeal k`. -/
theorem minorsIdeal_def :
    minorsIdeal k = Ideal.span (Set.range fun p : Fin 4 × Fin 4 ↦
      ((quarticMatrix k).submatrix id (fun r : Fin 2 ↦ if r = 0 then p.1 else p.2)).det) := by
  rfl

/-- The `k`-algebra evaluation homomorphism `k[x₀, x₁, x₂, x₃] → coordRing k` sending
`(x₀, x₁, x₂, x₃) ↦ (s⁴, s³t, st³, t⁴)`. -/
noncomputable def evalHom : MvPolynomial (Fin 4) k →ₐ[k] coordRing k :=
  MvPolynomial.aeval ![gen0 k, gen1 k, gen2 k, gen3 k]

/-- Definitional unfolding of `evalHom k`. -/
theorem evalHom_def :
    evalHom k = MvPolynomial.aeval ![gen0 k, gen1 k, gen2 k, gen3 k] := by
  rfl

/-- Evaluation of `evalHom k` on `X 0`. -/
@[simp, grind =]
theorem evalHom_X0 : evalHom k (X 0) = gen0 k := by
  rw [evalHom_def, aeval_X]
  rfl

/-- Evaluation of `evalHom k` on `X 1`. -/
@[simp, grind =]
theorem evalHom_X1 : evalHom k (X 1) = gen1 k := by
  rw [evalHom_def, aeval_X]
  rfl

/-- Evaluation of `evalHom k` on `X 2`. -/
@[simp, grind =]
theorem evalHom_X2 : evalHom k (X 2) = gen2 k := by
  rw [evalHom_def, aeval_X]
  rfl

/-- Evaluation of `evalHom k` on `X 3`. -/
@[simp, grind =]
theorem evalHom_X3 : evalHom k (X 3) = gen3 k := by
  rw [evalHom_def, aeval_X]
  rfl

/-- The evaluation homomorphism `evalHom k` is surjective onto `coordRing k`. -/
theorem evalHom_surjective : Function.Surjective (evalHom k) := by
  intro x
  have hx : (x : MvPolynomial (Fin 2) k) ∈ ((coordRing k).val.comp (evalHom k)).range := by
    have hsub : ({(X 0 : MvPolynomial (Fin 2) k) ^ 4, (X 0) ^ 3 * X 1, (X 0) * (X 1) ^ 3,
        (X 1) ^ 4} : Set (MvPolynomial (Fin 2) k)) ⊆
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

/-- The homogeneous coordinate ring `coordRing k` of Macaulay's rational quartic is Noetherian. -/
scoped instance instIsNoetherianRingCoordRing : IsNoetherianRing (coordRing k) :=
  isNoetherianRing_of_surjective _ _ (evalHom k).toRingHom (evalHom_surjective k)

/-! ### Monomial weight, normal-form reduction, and determinantal isomorphism -/

private noncomputable def ambientHom : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k :=
  (coordRing k).val.comp (evalHom k)

private lemma ambientHom_apply (f : MvPolynomial (Fin 4) k) :
    ambientHom k f = (evalHom k f : MvPolynomial (Fin 2) k) := rfl

private lemma ambientHom_X0 : ambientHom k (X 0) = X 0 ^ 4 := by
  rw [ambientHom_apply, evalHom_X0, gen0_coe]

private lemma ambientHom_X1 : ambientHom k (X 1) = X 0 ^ 3 * X 1 := by
  rw [ambientHom_apply, evalHom_X1, gen1_coe]

private lemma ambientHom_X2 : ambientHom k (X 2) = X 0 * X 1 ^ 3 := by
  rw [ambientHom_apply, evalHom_X2, gen2_coe]

private lemma ambientHom_X3 : ambientHom k (X 3) = X 1 ^ 4 := by
  rw [ambientHom_apply, evalHom_X3, gen3_coe]

private noncomputable def f4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d]

private lemma f4_apply_1 (a b c d : ℕ) : f4 a b c d 1 = b := rfl

private lemma f4_apply_2 (a b c d : ℕ) : f4 a b c d 2 = c := rfl

private lemma f4_apply_3 (a b c d : ℕ) : f4 a b c d 3 = d := rfl

private noncomputable def weight (u : Fin 4 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![4 * u 0 + 3 * u 1 + u 2, u 1 + 3 * u 2 + 4 * u 3]

private lemma eq_f4 (u : Fin 4 →₀ ℕ) : u = f4 (u 0) (u 1) (u 2) (u 3) := by
  ext i
  fin_cases i <;> rfl

private lemma monomial_f4_eq (a b c d : ℕ) :
    monomial (f4 a b c d) (1 : k) = X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d := by
  simp only [X, monomial_pow, monomial_mul_monomial, one_pow, mul_one]
  congr 2
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [f4]

private lemma ambientHom_monomial (u : Fin 4 →₀ ℕ) :
    ambientHom k (monomial u 1) = monomial (weight u) 1 := by
  rw [eq_f4 u, monomial_f4_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    ambientHom_X0, ambientHom_X1, ambientHom_X2, ambientHom_X3]
  simp only [X, monomial_pow, monomial_mul_monomial, one_pow, mul_one]
  congr 2
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [weight, f4] <;> ring

private lemma minor_det_eq (i j : Fin 4) :
    ((quarticMatrix k).submatrix id (fun r : Fin 2 ↦ if r = 0 then i else j)).det =
      quarticMatrix k 0 i * quarticMatrix k 1 j - quarticMatrix k 0 j * quarticMatrix k 1 i := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, ite_true,
    show ((1 : Fin 2) = 0) ↔ False by decide, ite_false]

private lemma det_mem_minorsIdeal (i j : Fin 4) :
    ((quarticMatrix k).submatrix id (fun r : Fin 2 ↦ if r = 0 then i else j)).det ∈
      minorsIdeal k :=
  Ideal.subset_span ⟨(i, j), rfl⟩

private lemma ambientHom_det_eq_zero (i j : Fin 4) :
    ambientHom k
      ((quarticMatrix k).submatrix id (fun r : Fin 2 ↦ if r = 0 then i else j)).det = 0 := by
  rw [minor_det_eq, map_sub, map_mul, map_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [quarticMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow,
      ambientHom_X0, ambientHom_X1, ambientHom_X2, ambientHom_X3] <;>
    ring

private lemma mk_f4_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ} {i j : Fin 4} {q : MvPolynomial (Fin 4) k}
    (hq : (X 0 ^ a₁ * X 1 ^ b₁ * X 2 ^ c₁ * X 3 ^ d₁ : MvPolynomial (Fin 4) k) -
        X 0 ^ a₂ * X 1 ^ b₂ * X 2 ^ c₂ * X 3 ^ d₂ =
      q * ((quarticMatrix k).submatrix id (fun r : Fin 2 ↦ if r = 0 then i else j)).det) :
    Ideal.Quotient.mk (minorsIdeal k) (monomial (f4 a₁ b₁ c₁ d₁) 1) =
      Ideal.Quotient.mk (minorsIdeal k) (monomial (f4 a₂ b₂ c₂ d₂) 1) := by
  rw [monomial_f4_eq, monomial_f4_eq, Ideal.Quotient.eq, hq]
  exact Ideal.mul_mem_left _ q (det_mem_minorsIdeal k i j)

private def isReduced (u : Fin 4 →₀ ℕ) : Prop :=
  (u 1 = 0 ∨ u 2 = 0) ∧ u 1 ≤ 2 ∧ u 2 ≤ 2 ∧ ¬(u 1 = 2 ∧ 1 ≤ u 3)

private lemma isReduced_unique {u v : Fin 4 →₀ ℕ} (hu : isReduced u) (hv : isReduced v)
    (hw : weight u = weight v) : u = v := by
  have h0 : 4 * u 0 + 3 * u 1 + u 2 = 4 * v 0 + 3 * v 1 + v 2 :=
    congr_fun (congr_arg DFunLike.coe hw) 0
  have h1 : u 1 + 3 * u 2 + 4 * u 3 = v 1 + 3 * v 2 + 4 * v 3 :=
    congr_fun (congr_arg DFunLike.coe hw) 1
  rcases hu with ⟨hu0, hu1, hu2, hu3⟩
  rcases hv with ⟨hv0, hv1, hv2, hv3⟩
  have hu1' : u 1 = 0 ∨ u 1 = 1 ∨ u 1 = 2 := by omega
  have hu2' : u 2 = 0 ∨ u 2 = 1 ∨ u 2 = 2 := by omega
  have hv1' : v 1 = 0 ∨ v 1 = 1 ∨ v 1 = 2 := by omega
  have hv2' : v 2 = 0 ∨ v 2 = 1 ∨ v 2 = 2 := by omega
  ext i
  fin_cases i
  · change u 0 = v 0; omega
  · change u 1 = v 1; omega
  · change u 2 = v 2; omega
  · change u 3 = v 3; omega

private lemma weight_f4_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (h0 : 4 * a₁ + 3 * b₁ + c₁ = 4 * a₂ + 3 * b₂ + c₂)
    (h1 : b₁ + 3 * c₁ + 4 * d₁ = b₂ + 3 * c₂ + 4 * d₂) :
    weight (f4 a₁ b₁ c₁ d₁) = weight (f4 a₂ b₂ c₂ d₂) := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma exists_isReduced_aux (n : ℕ) :
    ∀ u : Fin 4 →₀ ℕ, u 1 + u 2 ≤ n →
      ∃ v : Fin 4 →₀ ℕ, isReduced v ∧ weight v = weight u ∧
        Ideal.Quotient.mk (minorsIdeal k) (monomial u 1) =
          Ideal.Quotient.mk (minorsIdeal k) (monomial v 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    by_cases h12 : 1 ≤ u 1 ∧ 1 ≤ u 2
    · let u' := f4 (u 0 + 1) (u 1 - 1) (u 2 - 1) (u 3 + 1)
      have hlt : u' 1 + u' 2 < n := by
        change (u 1 - 1) + (u 2 - 1) < n
        omega
      obtain ⟨v, hv, hw, hmk⟩ := ih (u' 1 + u' 2) hlt u' le_rfl
      refine ⟨v, hv, hw.trans ?_, ?_⟩
      · rw [eq_f4 u]
        apply weight_f4_eq <;> omega
      · rw [← hmk, eq_f4 u]
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h12.1
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h12.2
        simp only [u', hb, hc, show 1 + b - 1 = b by omega, show 1 + c - 1 = c by omega]
        exact mk_f4_eq k (i := 0) (j := 3)
          (q := -(X 0 ^ u 0 * X 1 ^ b * X 2 ^ c * X 3 ^ u 3))
          (by
            rw [minor_det_eq]
            simp only [quarticMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
            ring)
    · by_cases hb3 : 3 ≤ u 1
      · let u' := f4 (u 0 + 2) (u 1 - 3) (u 2 + 1) (u 3)
        have hlt : u' 1 + u' 2 < n := by
          change (u 1 - 3) + (u 2 + 1) < n
          omega
        obtain ⟨v, hv, hw, hmk⟩ := ih (u' 1 + u' 2) hlt u' le_rfl
        refine ⟨v, hv, hw.trans ?_, ?_⟩
        · rw [eq_f4 u]
          apply weight_f4_eq <;> omega
        · rw [← hmk, eq_f4 u]
          obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hb3
          simp only [u', hb, show 3 + b - 3 = b by omega]
          exact mk_f4_eq k (i := 0) (j := 1)
            (q := -(X 0 ^ u 0 * X 1 ^ b * X 2 ^ u 2 * X 3 ^ u 3))
            (by
              rw [minor_det_eq]
              simp only [quarticMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
              ring)
      · by_cases hc3 : 3 ≤ u 2
        · let u' := f4 (u 0) (u 1 + 1) (u 2 - 3) (u 3 + 2)
          have hlt : u' 1 + u' 2 < n := by
            change (u 1 + 1) + (u 2 - 3) < n
            omega
          obtain ⟨v, hv, hw, hmk⟩ := ih (u' 1 + u' 2) hlt u' le_rfl
          refine ⟨v, hv, hw.trans ?_, ?_⟩
          · rw [eq_f4 u]
            apply weight_f4_eq <;> omega
          · rw [← hmk, eq_f4 u]
            obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hc3
            simp only [u', hc, show 3 + c - 3 = c by omega]
            exact mk_f4_eq k (i := 2) (j := 3)
              (q := -(X 0 ^ u 0 * X 1 ^ u 1 * X 2 ^ c * X 3 ^ u 3))
              (by
                rw [minor_det_eq]
                simp only [quarticMatrix, Matrix.of_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
                  Matrix.head_cons, Matrix.tail_cons]
                ring)
        · by_cases hd : u 1 = 2 ∧ 1 ≤ u 3
          · let u' := f4 (u 0 + 1) 0 2 (u 3 - 1)
            have hc0 : u 2 = 0 := by omega
            refine ⟨u', ?_, ?_, ?_⟩
            · refine ⟨Or.inl (f4_apply_1 _ _ _ _), by rw [f4_apply_1]; omega,
                by rw [f4_apply_2], fun h ↦ by rw [f4_apply_1] at h; omega⟩
            · rw [eq_f4 u]
              apply weight_f4_eq <;> omega
            · rw [eq_f4 u, hd.1, hc0]
              obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hd.2
              simp only [u', hd', show 1 + d - 1 = d by omega]
              exact mk_f4_eq k (i := 0) (j := 2) (q := -(X 0 ^ u 0 * X 3 ^ d))
                (by
                  rw [minor_det_eq]
                  simp only [quarticMatrix, Matrix.of_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                  ring)
          · refine ⟨u, ⟨by omega, by omega, by omega, hd⟩, rfl, rfl⟩

private def goodExp (e : Fin 2 →₀ ℕ) : Prop :=
  4 ∣ (e 0 + e 1) ∧ ¬(e 0 = 2 ∧ e 1 = 2)

private lemma goodExp_weight (u : Fin 4 →₀ ℕ) : goodExp (weight u) := by
  refine ⟨⟨u 0 + u 1 + u 2 + u 3, ?_⟩, ?_⟩
  · change (4 * u 0 + 3 * u 1 + u 2) + (u 1 + 3 * u 2 + 4 * u 3) = 4 * (u 0 + u 1 + u 2 + u 3)
    ring
  · rintro ⟨h0, h1⟩
    change 4 * u 0 + 3 * u 1 + u 2 = 2 at h0
    change u 1 + 3 * u 2 + 4 * u 3 = 2 at h1
    have hu0 : u 0 = 0 := by omega
    have hu1 : u 1 = 0 := by omega
    omega

private noncomputable def reducedOfExp (e : Fin 2 →₀ ℕ) : Fin 4 →₀ ℕ :=
  if e 1 % 4 = 0 then f4 (e 0 / 4) 0 0 (e 1 / 4)
  else if e 1 % 4 = 1 then f4 ((e 0 - 3) / 4) 1 0 ((e 1 - 1) / 4)
  else if e 1 % 4 = 3 then f4 ((e 0 - 1) / 4) 0 1 ((e 1 - 3) / 4)
  else if e 1 = 2 then f4 ((e 0 - 6) / 4) 2 0 0
  else f4 ((e 0 - 2) / 4) 0 2 ((e 1 - 6) / 4)

private lemma isReduced_reducedOfExp (e : Fin 2 →₀ ℕ) : isReduced (reducedOfExp e) := by
  dsimp only [reducedOfExp]
  split_ifs
  · exact ⟨Or.inl (f4_apply_1 _ _ _ _), by rw [f4_apply_1]; omega,
      by rw [f4_apply_2]; omega, fun h ↦ by rw [f4_apply_1] at h; omega⟩
  · exact ⟨Or.inr (f4_apply_2 _ _ _ _), by rw [f4_apply_1]; omega,
      by rw [f4_apply_2]; omega, fun h ↦ by rw [f4_apply_1] at h; omega⟩
  · exact ⟨Or.inl (f4_apply_1 _ _ _ _), by rw [f4_apply_1]; omega,
      by rw [f4_apply_2]; omega, fun h ↦ by rw [f4_apply_1] at h; omega⟩
  · exact ⟨Or.inr (f4_apply_2 _ _ _ _), by rw [f4_apply_1],
      by rw [f4_apply_2]; omega, fun h ↦ by rw [f4_apply_3] at h; omega⟩
  · exact ⟨Or.inl (f4_apply_1 _ _ _ _), by rw [f4_apply_1]; omega,
      by rw [f4_apply_2], fun h ↦ by rw [f4_apply_1] at h; omega⟩

private lemma weight_reducedOfExp {e : Fin 2 →₀ ℕ} (he : goodExp e) :
    weight (reducedOfExp e) = e := by
  rcases he with ⟨hdiv, hne⟩
  dsimp only [reducedOfExp]
  split_ifs with h0 h1 h3 h2
  · ext i; fin_cases i
    · change 4 * (e 0 / 4) + 3 * 0 + 0 = e 0; omega
    · change 0 + 3 * 0 + 4 * (e 1 / 4) = e 1; omega
  · ext i; fin_cases i
    · change 4 * ((e 0 - 3) / 4) + 3 * 1 + 0 = e 0; omega
    · change 1 + 3 * 0 + 4 * ((e 1 - 1) / 4) = e 1; omega
  · ext i; fin_cases i
    · change 4 * ((e 0 - 1) / 4) + 3 * 0 + 1 = e 0; omega
    · change 0 + 3 * 1 + 4 * ((e 1 - 3) / 4) = e 1; omega
  · ext i; fin_cases i
    · change 4 * ((e 0 - 6) / 4) + 3 * 2 + 0 = e 0; omega
    · change 2 + 3 * 0 + 4 * 0 = e 1; omega
  · ext i; fin_cases i
    · change 4 * ((e 0 - 2) / 4) + 3 * 0 + 2 = e 0; omega
    · change 0 + 3 * 2 + 4 * ((e 1 - 6) / 4) = e 1; omega

private noncomputable def retractCoeff (e : Fin 2 →₀ ℕ) :
    MvPolynomial (Fin 4) k ⧸ minorsIdeal k :=
  Ideal.Quotient.mk (minorsIdeal k) (monomial (reducedOfExp e) 1)

private lemma retractCoeff_weight (u : Fin 4 →₀ ℕ) :
    retractCoeff k (weight u) = Ideal.Quotient.mk (minorsIdeal k) (monomial u 1) := by
  obtain ⟨v, hv, hw, hmk⟩ := exists_isReduced_aux k (u 1 + u 2) u le_rfl
  have heq : reducedOfExp (weight u) = v :=
    isReduced_unique (isReduced_reducedOfExp (weight u)) hv
      ((weight_reducedOfExp (goodExp_weight u)).trans hw.symm)
  rw [retractCoeff, heq, hmk]

private noncomputable def retractMap :
    MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 4) k ⧸ minorsIdeal k :=
  (Finsupp.lsum k fun e ↦ LinearMap.toSpanSingleton k _ (retractCoeff k e)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

private lemma retractMap_ambientHom (f : MvPolynomial (Fin 4) k) :
    retractMap k (ambientHom k f) = Ideal.Quotient.mk (minorsIdeal k) f := by
  induction f using MvPolynomial.induction_on' with
  | add f g ihf ihg =>
    simp only [map_add, ihf, ihg]
  | monomial u c =>
    have hmc : monomial u c = c • monomial u (1 : k) := by
      simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [hmc, map_smul, map_smul, ambientHom_monomial]
    change _ = Ideal.Quotient.mkₐ k (minorsIdeal k) (c • monomial u 1)
    rw [map_smul]
    congr 1
    change (Finsupp.lsum k fun e ↦ LinearMap.toSpanSingleton k _ (retractCoeff k e))
      (Finsupp.single (weight u) 1) = _
    simp only [Finsupp.coe_lsum, retractCoeff_weight, LinearMap.toSpanSingleton_apply,
      zero_smul, Finsupp.sum_single_index, one_smul, Ideal.Quotient.mkₐ_eq_mk]

/-- The kernel of the evaluation homomorphism `evalHom k` equals the `2 × 2`-minors ideal
`minorsIdeal k`. -/
theorem ker_evalHom_eq_minorsIdeal :
    RingHom.ker (evalHom k).toRingHom = minorsIdeal k := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have h0 : ambientHom k f = 0 := congr_arg Subtype.val hf
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← retractMap_ambientHom k f, h0, map_zero]
  · rw [minorsIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact Subtype.ext (ambientHom_det_eq_zero k i j)

/-- The canonical `k`-algebra isomorphism `k[x₀, x₁, x₂, x₃] ⧸ J ≃ₐ[k] coordRing k` presenting
Macaulay's rational quartic as a determinantal ring. -/
noncomputable def determinantalEquiv :
    (MvPolynomial (Fin 4) k ⧸ minorsIdeal k) ≃ₐ[k] coordRing k :=
  (Ideal.quotientEquivAlgOfEq k (ker_evalHom_eq_minorsIdeal k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evalHom_surjective k))

/-- On cosets, `determinantalEquiv k` agrees with `evalHom k`. -/
@[simp, grind =]
theorem determinantalEquiv_mk (p : MvPolynomial (Fin 4) k) :
    determinantalEquiv k (Ideal.Quotient.mk (minorsIdeal k) p) = evalHom k p := by
  rfl

/-! ### Support characterization of `coordRing k` and the maximal ideal `maxIdeal k` -/

private lemma goodExp_of_ambientHom (f : MvPolynomial (Fin 4) k) :
    ∀ e ∈ (ambientHom k f).support, goodExp e := by
  induction f using MvPolynomial.induction_on' with
  | add f g ihf ihg =>
    intro e he
    rw [map_add] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hf' | hg'
    · exact ihf e hf'
    · exact ihg e hg'
  | monomial u c =>
    intro e he
    have hmc : monomial u c = c • monomial u (1 : k) := by
      simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [hmc, map_smul, ambientHom_monomial, smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.mem_support_iff, coeff_monomial] at he
    have heq : e = weight u := by
      by_contra hne
      exact he (ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim)
    rw [heq]
    exact goodExp_weight u

private lemma goodExp_of_mem {p : MvPolynomial (Fin 2) k} (hp : p ∈ coordRing k) :
    ∀ e ∈ p.support, goodExp e := by
  obtain ⟨f, hf⟩ := evalHom_surjective k ⟨p, hp⟩
  have hfp : ambientHom k f = p := congr_arg Subtype.val hf
  rw [← hfp]
  exact goodExp_of_ambientHom k f

private lemma mem_of_goodExp {p : MvPolynomial (Fin 2) k}
    (hp : ∀ e ∈ p.support, goodExp e) : p ∈ coordRing k := by
  rw [p.as_sum]
  refine Subalgebra.sum_mem _ fun e he ↦ ?_
  have hmc : monomial e (p.coeff e) = p.coeff e • monomial e (1 : k) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  rw [hmc, ← weight_reducedOfExp (hp e he), ← ambientHom_monomial]
  exact Subalgebra.smul_mem _ (evalHom k (monomial (reducedOfExp e) 1)).2 _

private noncomputable def ev00 : coordRing k →+* k :=
  (MvPolynomial.aeval (0 : Fin 2 → k)).toRingHom.comp (coordRing k).val.toRingHom

private lemma ev00_eq_coeff_zero (r : coordRing k) : ev00 k r = r.1.coeff 0 := by
  have h : (MvPolynomial.aeval (0 : Fin 2 → k)).toRingHom = MvPolynomial.constantCoeff := by
    ext i
    · simp only [AlgHom.toRingHom_eq_coe, coe_aeval_eq_eval, eval_zero, constantCoeff_comp_C,
        RingHom.id_apply]
    · simp only [AlgHom.toRingHom_eq_coe, coe_aeval_eq_eval, eval_zero, constantCoeff_X]
  change aeval (0 : Fin 2 → k) r.1 = r.1.coeff 0
  rw [← constantCoeff_eq, ← h]
  rfl

private lemma maxIdeal_eq_ker_ev00 : maxIdeal k = RingHom.ker (ev00 k) := by
  apply le_antisymm
  · rw [maxIdeal_def, Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, ev00, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.val_apply, gen0_coe,
        map_pow, aeval_X, Pi.zero_apply, zero_pow (by decide : 4 ≠ 0)]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, ev00, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.val_apply, gen1_coe,
        map_mul, map_pow, aeval_X, Pi.zero_apply, zero_pow (by decide : 3 ≠ 0), mul_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, ev00, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.val_apply, gen2_coe,
        map_mul, map_pow, aeval_X, Pi.zero_apply, zero_pow (by decide : 3 ≠ 0), mul_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, ev00, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.val_apply, gen3_coe,
        map_pow, aeval_X, Pi.zero_apply, zero_pow (by decide : 4 ≠ 0)]
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨p, rfl⟩ := evalHom_surjective k x
    have hc : constantCoeff p = 0 := by
      have hcomp : (ev00 k).comp (evalHom k).toRingHom = MvPolynomial.constantCoeff := by
        ext i
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            evalHom_def, aeval_C, ev00, Algebra.algebraMap_eq_smul_one,
            map_smul, map_one, smul_eq_mul, mul_one, constantCoeff_C]
        · fin_cases i
          · change ev00 k (evalHom k (X 0)) = constantCoeff (X 0)
            simp only [evalHom_X0, ev00, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, Subalgebra.val_apply, gen0_coe, map_pow, aeval_X,
              Pi.zero_apply, zero_pow (by decide : 4 ≠ 0), constantCoeff_X]
          · change ev00 k (evalHom k (X 1)) = constantCoeff (X 1)
            simp only [evalHom_X1, ev00, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, Subalgebra.val_apply, gen1_coe, map_mul, map_pow, aeval_X,
              Pi.zero_apply, zero_pow (by decide : 3 ≠ 0), mul_zero, constantCoeff_X]
          · change ev00 k (evalHom k (X 2)) = constantCoeff (X 2)
            simp only [evalHom_X2, ev00, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, Subalgebra.val_apply, gen2_coe, map_mul, map_pow, aeval_X,
              Pi.zero_apply, zero_pow (by decide : 3 ≠ 0), mul_zero, constantCoeff_X]
          · change ev00 k (evalHom k (X 3)) = constantCoeff (X 3)
            simp only [evalHom_X3, ev00, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, Subalgebra.val_apply, gen3_coe, map_pow, aeval_X,
              Pi.zero_apply, zero_pow (by decide : 4 ≠ 0), constantCoeff_X]
      simpa [← hcomp] using hx
    have hmem_span : p ∈ Ideal.span (Set.range (X : Fin 4 → MvPolynomial (Fin 4) k)) := by
      have hker : RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 4) (R := k)) =
          Ideal.span (Set.range X) := by
        apply le_antisymm
        · intro q hq
          rw [RingHom.mem_ker] at hq
          rw [q.as_sum]
          refine Ideal.sum_mem _ fun d hd ↦ ?_
          have hd0 : d ≠ 0 := by
            intro h0
            subst h0
            rw [mem_support_iff, ← constantCoeff_eq] at hd
            exact hd hq
          obtain ⟨i, hi⟩ : ∃ i : Fin 4, d i ≠ 0 := by
            by_contra h
            push Not at h
            exact hd0 (Finsupp.ext h)
          have hfact : monomial d (q.coeff d) =
              X i * monomial (d - Finsupp.single i 1) (q.coeff d) := by
            rw [X, monomial_mul_monomial, one_mul]
            congr 2
            apply Finsupp.ext
            intro j
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hj : i = j
            · subst hj; simp only [ite_true]; omega
            · simp only [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), zero_add, tsub_zero]
          rw [hfact]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          simp only [SetLike.mem_coe, RingHom.mem_ker, constantCoeff_X]
      rw [← hker, RingHom.mem_ker]
      exact hc
    have hmap : Ideal.map (evalHom k).toRingHom (Ideal.span (Set.range X)) ≤ maxIdeal k := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, maxIdeal_def]
      fin_cases i
      · change evalHom k (X 0) ∈ _
        rw [evalHom_X0]
        exact Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or])
      · change evalHom k (X 1) ∈ _
        rw [evalHom_X1]
        exact Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or, or_true])
      · change evalHom k (X 2) ∈ _
        rw [evalHom_X2]
        exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          true_or, or_true])
      · change evalHom k (X 3) ∈ _
        rw [evalHom_X3]
        exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          or_true])
    exact hmap (Ideal.mem_map_of_mem _ hmem_span)

/-- The homogeneous ideal `maxIdeal k` is a maximal ideal of `coordRing k`. -/
theorem maxIdeal_isMaximal : (maxIdeal k).IsMaximal := by
  rw [maxIdeal_eq_ker_ev00]
  have hsurj : Function.Surjective (ev00 k) := fun c ↦
    ⟨algebraMap k (coordRing k) c, by
      simp only [ev00, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_eq_mul, mul_one]⟩
  exact RingHom.ker_isMaximal_of_surjective (ev00 k) hsurj

/-- The homogeneous maximal ideal `maxIdeal k` is a prime ideal of `coordRing k`. -/
scoped instance instIsPrimeMaxIdeal : (maxIdeal k).IsPrime := (maxIdeal_isMaximal k).isPrime

/-! ### Krull dimension `2` of the local ring `(coordRing k)_𝔪` -/

private noncomputable def ev0 : coordRing k →+* Polynomial k :=
  (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)]).toRingHom.comp
    (coordRing k).val.toRingHom

private noncomputable def p1Ideal : Ideal (coordRing k) := RingHom.ker (ev0 k)

private instance instIsPrimeP1Ideal : (p1Ideal k).IsPrime := RingHom.ker_isPrime (ev0 k)

private lemma eval0_comp_ev0 : (Polynomial.evalRingHom 0).comp (ev0 k) = ev00 k := by
  have h : (Polynomial.aeval (0 : k)).comp
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)]) =
      MvPolynomial.aeval (0 : Fin 2 → k) := by
    ext i
    fin_cases i
    · simp only [AlgHom.coe_comp, Polynomial.coe_aeval_eq_eval, Function.comp_apply,
        aeval_X, Fin.zero_eta, Matrix.cons_val_zero, Polynomial.eval_X, Pi.zero_apply]
    · simp only [AlgHom.coe_comp, Polynomial.coe_aeval_eq_eval, Function.comp_apply,
        aeval_X, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.eval_zero, Pi.zero_apply]
  ext r
  simpa [ev0, ev00] using DFunLike.congr_fun h r.1

private lemma bot_lt_p1Ideal : (⊥ : Ideal (coordRing k)) < p1Ideal k := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : gen3 k ∈ p1Ideal k := by
    rw [p1Ideal, RingHom.mem_ker]
    change MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)]
      ((X 1 : MvPolynomial (Fin 2) k) ^ 4) = 0
    simp only [map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_pow (by decide : 4 ≠ 0)]
  rw [← h, Ideal.mem_bot, Subtype.ext_iff, gen3_coe] at hmem
  have hc := congr_arg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff (Finsupp.single 1 4)) hmem
  have hpow : (X 1 : MvPolynomial (Fin 2) k) ^ 4 = monomial (Finsupp.single 1 4) 1 := by
    simp only [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hpow, coeff_monomial, Subalgebra.coe_zero, AddMonoidAlgebra.coeff_zero] at hc
  simp only [↓reduceIte] at hc
  exact one_ne_zero hc

private lemma p1Ideal_lt_maxIdeal : p1Ideal k < maxIdeal k := by
  refine lt_of_le_of_ne ?_ fun h ↦ ?_
  · intro r hr
    rw [p1Ideal, RingHom.mem_ker] at hr
    rw [maxIdeal_eq_ker_ev00, RingHom.mem_ker, ← eval0_comp_ev0]
    simp only [RingHom.comp_apply, hr, map_zero]
  · have hmem : gen0 k ∈ maxIdeal k :=
      Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or])
    rw [← h, p1Ideal, RingHom.mem_ker] at hmem
    have h1 : (ev0 k (gen0 k)).coeff 4 = 0 := by
      rw [hmem, Polynomial.coeff_zero]
    have hev : ev0 k (gen0 k) = (Polynomial.X : Polynomial k) ^ 4 := by
      change MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)]
        ((X 0 : MvPolynomial (Fin 2) k) ^ 4) = _
      simp only [map_pow, aeval_X, Matrix.cons_val_zero]
    rw [hev, Polynomial.coeff_X_pow] at h1
    simp only [↓reduceIte] at h1
    exact one_ne_zero h1

private lemma two_le_height_maxIdeal : (2 : ℕ∞) ≤ (maxIdeal k).height := by
  rw [PrimeSpectrum.height_eq_orderHeight ⟨maxIdeal k, inferInstance⟩, Order.height]
  let s : LTSeries (PrimeSpectrum (coordRing k)) :=
    ⟨2,
      ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p1Ideal k, inferInstance⟩, ⟨maxIdeal k, inferInstance⟩],
      fun i ↦ by
        fin_cases i
        · exact bot_lt_p1Ideal k
        · exact p1Ideal_lt_maxIdeal k⟩
  exact le_iSup₂_of_le s le_rfl le_rfl

private lemma gen1_pow_four : gen1 k ^ 4 = gen0 k ^ 3 * gen3 k := by
  apply Subtype.ext
  change ((X 0 : MvPolynomial (Fin 2) k) ^ 3 * X 1) ^ 4 = (X 0 ^ 4) ^ 3 * X 1 ^ 4
  ring

private lemma gen2_pow_four : gen2 k ^ 4 = gen0 k * gen3 k ^ 3 := by
  apply Subtype.ext
  change ((X 0 : MvPolynomial (Fin 2) k) * X 1 ^ 3) ^ 4 = X 0 ^ 4 * (X 1 ^ 4) ^ 3
  ring

private lemma height_maxIdeal_le_two : (maxIdeal k).height ≤ 2 := by
  have hmin : maxIdeal k ∈ (Ideal.span ({gen0 k, gen3 k} : Set (coordRing k))).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      rintro x (rfl | rfl) <;>
        exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          true_or, or_true])
    · rintro P ⟨hP, hle⟩ _
      rw [maxIdeal_def, Ideal.span_le]
      have h0 : gen0 k ∈ P := hle (Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or]))
      have h3 : gen3 k ∈ P :=
        hle (Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]))
      have h1 : gen1 k ∈ P := hP.mem_of_pow_mem 4 (by
        rw [gen1_pow_four]; exact Ideal.mul_mem_left _ _ h3)
      have h2 : gen2 k ∈ P := hP.mem_of_pow_mem 4 (by
        rw [gen2_pow_four]; exact Ideal.mul_mem_right _ _ h0)
      rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have hle := Ideal.height_le_encard_of_mem_minimalPrimes_span hmin
  refine hle.trans ((Set.encard_insert_le _ _).trans ?_)
  rw [Set.encard_singleton]
  rfl

/-- The local ring `(coordRing k)_𝔪` has Krull dimension `2`. -/
theorem ringKrullDim_localization_maxIdeal :
    ringKrullDim (Localization.AtPrime (maxIdeal k)) = 2 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (maxIdeal k)]
  have hht : (maxIdeal k).height = 2 :=
    le_antisymm (height_maxIdeal_le_two k) (two_le_height_maxIdeal k)
  rw [hht]
  rfl

/-! ### Absence of length-`2` regular sequences, depth `1`, and non-Cohen–Macaulayness -/

private noncomputable def e22 : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![2, 2]

private noncomputable def s2t2 : MvPolynomial (Fin 2) k := monomial e22 1

private lemma mul_s2t2_mem_of_mem_maxIdeal (r : coordRing k) (hr : r ∈ maxIdeal k) :
    r.1 * s2t2 k ∈ coordRing k := by
  apply mem_of_goodExp
  intro e he
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  have he₂' : e₂ = e22 := by
    rw [s2t2, MvPolynomial.mem_support_iff, coeff_monomial] at he₂
    by_contra hne
    exact he₂ (ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim)
  subst he₂'
  have hg₁ := goodExp_of_mem k r.2 e₁ he₁
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    subst h0
    rw [maxIdeal_eq_ker_ev00, RingHom.mem_ker, ev00_eq_coeff_zero] at hr
    rw [MvPolynomial.mem_support_iff] at he₁
    exact he₁ hr
  have hne' : e₁ 0 ≠ 0 ∨ e₁ 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply he₁_ne
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hg₁ with ⟨hdiv, _⟩
  change 4 ∣ ((e₁ 0 + 2) + (e₁ 1 + 2)) ∧ ¬(e₁ 0 + 2 = 2 ∧ e₁ 1 + 2 = 2)
  omega

private lemma mul_s2t2_notMem_of_notMem_maxIdeal (r : coordRing k) (hr : r ∉ maxIdeal k) :
    r.1 * s2t2 k ∉ coordRing k := by
  intro hmem
  have hg := goodExp_of_mem k hmem e22
  rw [maxIdeal_eq_ker_ev00, RingHom.mem_ker, ev00_eq_coeff_zero] at hr
  have he22 : e22 ∈ (r.1 * s2t2 k).support := by
    have h := coeff_mul_monomial 0 e22 (1 : k) r.1
    rw [zero_add, mul_one] at h
    rw [MvPolynomial.mem_support_iff, s2t2, h]
    exact hr
  exact (hg he22).2 ⟨rfl, rfl⟩

private lemma ne_zero_of_notMem_maxIdeal (r : coordRing k) (hr : r ∉ maxIdeal k) : r.1 ≠ 0 := by
  intro h0
  apply hr
  rw [maxIdeal_eq_ker_ev00, RingHom.mem_ker]
  have : r = 0 := Subtype.ext h0
  rw [this, map_zero]

private lemma not_isUnit_of_mem_isRegular {A : Type*} [CommRing A] {rs : List A}
    (hreg : IsRegular A rs) {r : A} (hr : r ∈ rs) : ¬ IsUnit r := by
  intro hu
  apply hreg.top_ne_smul
  symm
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : A) ∈ Ideal.ofList rs := by
    have hr' : r ∈ Ideal.ofList rs := Ideal.subset_span hr
    simpa using Ideal.mul_mem_right (↑hu.unit⁻¹) _ hr'
  have hx : (x * 1) • (1 : A) ∈ Ideal.ofList rs • (⊤ : Submodule A A) :=
    Submodule.smul_mem_smul (Ideal.mul_mem_left _ x h1) trivial
  simpa using hx

private lemma head_ne_zero_of_isRegular {A : Type*} [CommRing A] {x : A} {rs : List A}
    (hreg : IsRegular A (x :: rs)) : x ≠ 0 := by
  intro hx
  have h0 := hreg.regular_mod_prev 0 (by simp)
  simp only [List.take_zero, List.getElem_cons_zero] at h0
  have heq : x • Submodule.Quotient.mk (p := (Ideal.ofList ([] : List A) • (⊤ : Submodule A A)))
      (1 : A) = x • Submodule.Quotient.mk (0 : A) := by
    simp only [smul_eq_mul, hx, Ideal.Quotient.mk_eq_mk, map_one, zero_smul, map_zero, smul_zero]
  have hmk := h0 heq
  rw [Submodule.Quotient.eq, sub_zero, Ideal.ofList_nil, Submodule.bot_smul,
    Submodule.mem_bot] at hmk
  have : Subsingleton A := subsingleton_of_zero_eq_one hmk.symm
  exact hreg.top_ne_smul (Subsingleton.elim _ _)

private lemma mem_prime_of_not_isUnit_mk {R : Type*} [CommRing R] {p : Ideal R} [p.IsPrime]
    (a : R) (u : p.primeCompl) (h : ¬ IsUnit (Localization.mk a u)) : a ∈ p := by
  by_contra ha
  let a' : p.primeCompl := ⟨a, ha⟩
  apply h
  refine IsUnit.of_mul_eq_one (Localization.mk u.1 a') ?_
  rw [Localization.mk_mul, show a * u.1 = (u * a').1 from mul_comm a u.1, Localization.mk_self]

private lemma mul_mem_ofList_singleton_smul_top {A : Type*} [CommRing A] (x q : A) :
    x * q ∈ Ideal.ofList [x] • (⊤ : Submodule A A) := by
  have hx : x ∈ Ideal.ofList [x] :=
    Ideal.subset_span (by simp only [Set.mem_ofPred_eq, List.mem_cons, true_or])
  have h1 : (x * q) • (1 : A) ∈ Ideal.ofList [x] • (⊤ : Submodule A A) :=
    Submodule.smul_mem_smul (Ideal.mul_mem_right q _ hx) trivial
  simpa using h1

private lemma mem_span_singleton_of_mem_ofList_singleton_smul_top {A : Type*} [CommRing A]
    {x w : A} (hw : w ∈ Ideal.ofList [x] • (⊤ : Submodule A A)) : ∃ q : A, x * q = w := by
  have hle : Ideal.ofList [x] • (⊤ : Submodule A A) ≤ Ideal.span {x} := by
    rw [Submodule.smul_le]
    intro r hr y _
    have hrx : r ∈ Ideal.span {x} := by simpa [Ideal.ofList] using hr
    exact Ideal.mul_mem_right y _ hrx
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle hw)
  exact ⟨q, hq.symm⟩

private lemma mul_eq_mul_of_isRegular_cons_cons {A : Type*} [CommRing A] {x y : A} {rs : List A}
    (hreg : IsRegular A (x :: y :: rs)) {w z : A} (hyw : y * w = x * z) :
    ∃ q : A, x * q = w := by
  have hreg1 := hreg.regular_mod_prev 1 (by simp)
  simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
    List.getElem_cons_zero] at hreg1
  let N : Submodule A A := Ideal.ofList [x] • ⊤
  have hmk_eq :
      y • Submodule.Quotient.mk (p := N) w = y • Submodule.Quotient.mk (p := N) (0 : A) := by
    rw [Submodule.Quotient.mk_zero, smul_zero, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, hyw]
    exact mul_mem_ofList_singleton_smul_top _ _
  have hw_mem : w ∈ Ideal.ofList [x] • (⊤ : Submodule A A) := by
    have h := hreg1 hmk_eq
    rwa [Submodule.Quotient.eq, sub_zero] at h
  exact mem_span_singleton_of_mem_ofList_singleton_smul_top hw_mem

/-- The local ring `(coordRing k)_𝔪` admits no regular sequence of length `2` or more. -/
theorem not_isRegular_pair_localization_maxIdeal
    (x y : Localization.AtPrime (maxIdeal k)) (rs : List (Localization.AtPrime (maxIdeal k))) :
    ¬ IsRegular (Localization.AtPrime (maxIdeal k)) (x :: y :: rs) := by
  intro hreg
  have hx_ne : x ≠ 0 := head_ne_zero_of_isRegular hreg
  have hx_nu : ¬ IsUnit x :=
    not_isUnit_of_mem_isRegular hreg (by simp only [List.mem_cons, true_or])
  have hy_nu : ¬ IsUnit y :=
    not_isUnit_of_mem_isRegular hreg (by simp only [List.mem_cons, true_or, or_true])
  induction x using Localization.induction_on with
  | H xu =>
    rcases xu with ⟨a, u⟩
    induction y using Localization.induction_on with
    | H yv =>
      rcases yv with ⟨b, v⟩
      have ha_m : a ∈ maxIdeal k := mem_prime_of_not_isUnit_mk a u hx_nu
      have hb_m : b ∈ maxIdeal k := mem_prime_of_not_isUnit_mk b v hy_nu
      have ha_ne : a.1 ≠ 0 := by
        intro ha0
        apply hx_ne
        have : a = 0 := Subtype.ext ha0
        simp only [this, Localization.mk_zero]
      let ca : coordRing k := ⟨a.1 * s2t2 k, mul_s2t2_mem_of_mem_maxIdeal k a ha_m⟩
      let cb : coordRing k := ⟨b.1 * s2t2 k, mul_s2t2_mem_of_mem_maxIdeal k b hb_m⟩
      have hcomm : b * ca = a * cb := by
        apply Subtype.ext
        change b.1 * (a.1 * s2t2 k) = a.1 * (b.1 * s2t2 k)
        ring
      let w : Localization.AtPrime (maxIdeal k) := Localization.mk ca u
      have hyw : Localization.mk b v * w = Localization.mk a u * Localization.mk cb v := by
        dsimp [w]
        rw [Localization.mk_mul, Localization.mk_mul, hcomm, mul_comm v u]
      obtain ⟨q, hq⟩ := mul_eq_mul_of_isRegular_cons_cons hreg hyw
      induction q using Localization.induction_on with
      | H qt =>
        rcases qt with ⟨e, t'⟩
        rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hq
        obtain ⟨s', hs'⟩ := hq
        have hs'_sub :
            ((s'.1 * (u.1 * (a * e)) : coordRing k) : MvPolynomial (Fin 2) k) =
            ((s'.1 * ((u * t').1 * ca) : coordRing k) : MvPolynomial (Fin 2) k) :=
          congr_arg Subtype.val hs'
        have hfac : (s'.1.1 * u.1.1 * a.1) * (e.1 - t'.1.1 * s2t2 k) = 0 := by
          change s'.1.1 * (u.1.1 * (a.1 * e.1)) =
            s'.1.1 * ((u.1.1 * t'.1.1) * (a.1 * s2t2 k)) at hs'_sub
          linear_combination hs'_sub
        have hnz : s'.1.1 * u.1.1 * a.1 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (ne_zero_of_notMem_maxIdeal k s'.1 s'.2)
            (ne_zero_of_notMem_maxIdeal k u.1 u.2)) ha_ne
        have he_eq : e.1 - t'.1.1 * s2t2 k = 0 := (mul_eq_zero.mp hfac).resolve_left hnz
        have htz : t'.1.1 * s2t2 k = e.1 := (sub_eq_zero.mp he_eq).symm
        exact mul_s2t2_notMem_of_notMem_maxIdeal k t'.1 t'.2 (htz ▸ e.2)

/-- The local ring `(coordRing k)_𝔪` has depth `1`. -/
theorem depth_localization_maxIdeal :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (maxIdeal k))
      (Localization.AtPrime (maxIdeal k))) = 1 := by
  let A := Localization.AtPrime (maxIdeal k)
  apply le_antisymm
  · rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular]
    refine sSup_le ?_
    rintro _ ⟨rs, hwr, hmem, rfl⟩
    cases rs with
    | nil => simp
    | cons x rs' =>
      cases rs' with
      | nil => simp
      | cons y rs'' =>
        exfalso
        have hle : Ideal.ofList (x :: y :: rs'') ≤ IsLocalRing.maximalIdeal A := by
          rw [Ideal.ofList, Ideal.span_le]
          intro r hr
          exact hmem r hr
        have htop : (⊤ : Submodule A A) ≠ Ideal.ofList (x :: y :: rs'') • ⊤ := by
          intro heq
          have h1 : (1 : A) ∈ Ideal.ofList (x :: y :: rs'') := by
            have h1' : (1 : A) ∈ Ideal.ofList (x :: y :: rs'') • (⊤ : Submodule A A) := by
              rw [← heq]
              trivial
            simpa using h1'
          exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
            (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one)
        exact not_isRegular_pair_localization_maxIdeal k x y rs'' ⟨hwr, htop⟩
  · rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular]
    let x0 : A := algebraMap (coordRing k) A (gen0 k)
    have hx0_ne : x0 ≠ 0 := by
      have hinj : Function.Injective (algebraMap (coordRing k) A) :=
        IsLocalization.injective A (maxIdeal k).primeCompl_le_nonZeroDivisors
      intro h0
      have hg0 : gen0 k = 0 := hinj (h0.trans (map_zero _).symm)
      have hc := congr_arg (fun r : coordRing k ↦ r.1.coeff (Finsupp.single 0 4)) hg0
      have hpow : (X 0 : MvPolynomial (Fin 2) k) ^ 4 = monomial (Finsupp.single 0 4) 1 := by
        simp only [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      change ((X 0 : MvPolynomial (Fin 2) k) ^ 4).coeff (Finsupp.single 0 4) =
        (0 : MvPolynomial (Fin 2) k).coeff (Finsupp.single 0 4) at hc
      rw [hpow, coeff_monomial, AddMonoidAlgebra.coeff_zero] at hc
      simp only [↓reduceIte] at hc
      exact one_ne_zero hc
    have hx0_reg : IsSMulRegular A x0 := by
      intro a b hab
      exact mul_left_cancel₀ hx0_ne hab
    have hwr : IsWeaklyRegular A [x0] :=
      (isWeaklyRegular_singleton_iff A x0).mpr hx0_reg
    have hx0_mem : x0 ∈ IsLocalRing.maximalIdeal A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _
        (Ideal.subset_span (by simp only [Set.mem_insert_iff, true_or]))
    exact le_sSup ⟨[x0], hwr, fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact hr ▸ hx0_mem, by simp⟩

/-- The local ring `(coordRing k)_𝔪` is not a Cohen–Macaulay local ring. -/
theorem not_isCohenMacaulay_localization_maxIdeal :
    ¬ Module.IsCohenMacaulay (Localization.AtPrime (maxIdeal k))
      (Localization.AtPrime (maxIdeal k)) := by
  intro hcm
  have heq := Module.isCohenMacaulay_iff_depth_eq.mp hcm
  rw [Module.supportDim_self_eq_ringKrullDim, depth_localization_maxIdeal k,
    ringKrullDim_localization_maxIdeal k] at heq
  exact (by decide : ((1 : ℕ∞) : WithBot ℕ∞) ≠ (2 : WithBot ℕ∞)) heq

/-- The homogeneous coordinate ring `coordRing k` of Macaulay's rational quartic is not
Cohen–Macaulay. -/
theorem not_isCohenMacaulay_coordRing : ¬ TauCeti.Ring.IsCohenMacaulay (coordRing k) := by
  intro hcm
  have hloc := TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mp hcm (maxIdeal k)
  exact not_isCohenMacaulay_localization_maxIdeal k hloc

/-! ### Specialization over `ℚ` -/

/-- The coordinate ring `coordRing ℚ` is nontrivial. -/
theorem nontrivial_coordRing_rat : Nontrivial (coordRing ℚ) := inferInstance

/-- The coordinate ring `coordRing ℚ` is a Noetherian determinantal integral domain that is not
Cohen–Macaulay. -/
theorem not_isCohenMacaulay_coordRing_rat : ¬ TauCeti.Ring.IsCohenMacaulay (coordRing ℚ) :=
  not_isCohenMacaulay_coordRing ℚ

end RingTheory.RationalQuartic
