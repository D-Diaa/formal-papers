module

public import PaperLib.RepresentationTheory.Character.BeilinsonBernstein.RankOne.WeylAlgebra
public import TauCeti.Algebra.Lie.Sl2.Center

/-!
# Twisted `𝔰𝔩₂` Chart Differential Operators and Laurent Overlap Gluing

For `𝔤 = 𝔰𝔩₂(R) = LieAlgebra.SpecialLinear.sl (Fin 2) R` with standard basis `(e, f, h)` and
Casimir element `Ω = h² + 2h + 4fe`, this module develops the `λ`-twisted `𝔰𝔩₂` chart differential
operators on `Spec(R[X]) ⊆ ℙ¹_R`, their Casimir action and Weyl dot symmetry, and the Chevalley–Weyl
overlap transition on `Spec(R[T, T⁻¹])`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LieAlgebra.SpecialLinear.sl2ChartE`, `PaperLib.LieAlgebra.SpecialLinear.sl2ChartH`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartF`: twisted chart operators `E_λ = -∂_X`,
  `H_λ = -2 M_X ∂_X + λ id`, and `F_λ = M_{X²} ∂_X - λ M_X` in
  `TauCeti.differentialOperators R R[X] R[X] R[X] 1` and `PaperLib.Polynomial.weylAlgebra R`.
* `PaperLib.LieAlgebra.SpecialLinear.sl2ChartLieHom`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom`: Lie and universal enveloping
  representations landing in `PaperLib.Polynomial.weylAlgebra R`.
* `PaperLib.LieAlgebra.SpecialLinear.laurentDerivLinear`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentDeriv`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentChartE`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentChartH`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentChartF`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentTwistEquiv`: formal Laurent derivation, chart
  operators, and involutive overlap transition intertwining
  `(E^L, F^L_n, H^L_n) ↦ (F^L_n, E^L, -H^L_n)`.

## Main results

* `PaperLib.LieAlgebra.SpecialLinear.polynomial_end_ext_X_pow`: monomial extensionality for
  `Module.End R R[X]`.
* `PaperLib.LieAlgebra.SpecialLinear.sl2ChartE_mem_differentialOperators_one`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartH_mem_differentialOperators_one`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartF_mem_differentialOperators_one`: Grothendieck order
  bounds for the twisted chart operators.
* `PaperLib.LieAlgebra.SpecialLinear.sl2ChartE_mem_weylAlgebra`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartH_mem_weylAlgebra`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartF_mem_weylAlgebra`,
  `PaperLib.LieAlgebra.SpecialLinear.range_sl2ChartEnvelopingHom_le_weylAlgebra`: Weyl subalgebra
  membership and containment of the enveloping image in `PaperLib.Polynomial.weylAlgebra R`.
* `PaperLib.LieAlgebra.SpecialLinear.lie_sl2ChartE_sl2ChartF`,
  `PaperLib.LieAlgebra.SpecialLinear.lie_sl2ChartH_sl2ChartE`,
  `PaperLib.LieAlgebra.SpecialLinear.lie_sl2ChartH_sl2ChartF`,
  `PaperLib.LieAlgebra.SpecialLinear.eq_sl2ChartLieHom`: `𝔰𝔩₂` commutator identities and
  uniqueness of the chart representation.
* `PaperLib.LieAlgebra.SpecialLinear.sl2ChartCasimir_eq_smul_one`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2ChartEnvelopingHom_slTwoOmega`,
  `PaperLib.LieAlgebra.SpecialLinear.sl2DotReflect_casimir_eq`: Casimir eigenvalue `λ(λ + 2)` and
  Weyl dot-reflection invariance `λ ↦ -λ - 2`.
* `PaperLib.LieAlgebra.SpecialLinear.laurentTwistEquiv_symm`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentTwistEquiv_conj_laurentChartE`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentTwistEquiv_conj_laurentChartH`,
  `PaperLib.LieAlgebra.SpecialLinear.laurentTwistEquiv_conj_laurentChartF`: involutivity of the
  overlap transition and Chevalley–Weyl conjugation identities.

## References

* R. Hotta, K. Takeuchi, and T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*,
  Progress in Mathematics 236, Birkhäuser, 2008. DOI: `10.1007/978-0-8176-4523-6`.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category O*, Graduate
  Studies in Mathematics 94, American Mathematical Society, 2008. DOI: `10.1090/gsm/094`.
-/

public section

namespace PaperLib.LieAlgebra.SpecialLinear

open _root_.LieAlgebra.SpecialLinear _root_.Polynomial Algebra UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two `R`-linear endomorphisms of `R[X]` agree whenever they agree on all monomials `X ^ k`. -/
theorem polynomial_end_ext_X_pow {R : Type*} [CommRing R] {f g : Module.End R R[X]}
    (h : ∀ k : ℕ, f (Polynomial.X ^ k) = g (Polynomial.X ^ k)) : f = g :=
  Polynomial.lhom_ext' fun k ↦ LinearMap.ext_ring <| by
    simpa [Polynomial.monomial_one_right_eq_X_pow] using h k

section ChartOperators

variable {R : Type*} [CommRing R]

/-- The raising `𝔰𝔩₂` chart operator `E_λ = -∂_X` on `R[X]`. -/
noncomputable def sl2ChartE : Module.End R R[X] := -Polynomial.derivative

/-- Definitional unfolding of `sl2ChartE` as `-Polynomial.derivative`. -/
theorem sl2ChartE_def : (sl2ChartE : Module.End R R[X]) = -Polynomial.derivative := by rfl

/-- Evaluation of `sl2ChartE` on a polynomial `p : R[X]`. -/
theorem sl2ChartE_apply (p : R[X]) : sl2ChartE p = -Polynomial.derivative p := by rfl

/-- The Cartan `𝔰𝔩₂` chart operator `H_λ = -2 M_X ∂_X + λ id` on `R[X]` at `lam : R`. -/
noncomputable def sl2ChartH (lam : R) : Module.End R R[X] :=
  -(2 : R) • (Algebra.lsmul R R R[X] (Polynomial.X : R[X]) ∘ₗ Polynomial.derivative) +
    lam • LinearMap.id

/-- Definitional unfolding of `sl2ChartH lam`. -/
theorem sl2ChartH_def (lam : R) :
    sl2ChartH lam =
      -(2 : R) • (Algebra.lsmul R R R[X] (Polynomial.X : R[X]) ∘ₗ Polynomial.derivative) +
        lam • LinearMap.id := by rfl

/-- Evaluation of `sl2ChartH lam` on a polynomial `p : R[X]`. -/
theorem sl2ChartH_apply (lam : R) (p : R[X]) :
    sl2ChartH lam p = -(2 : R) • (Polynomial.X * Polynomial.derivative p) + lam • p := by
  simp [sl2ChartH_def]

/-- The lowering `𝔰𝔩₂` chart operator `F_λ = M_{X²} ∂_X - λ M_X` on `R[X]` at `lam : R`. -/
noncomputable def sl2ChartF (lam : R) : Module.End R R[X] :=
  Algebra.lsmul R R R[X] (Polynomial.X ^ 2 : R[X]) ∘ₗ Polynomial.derivative -
    lam • Algebra.lsmul R R R[X] (Polynomial.X : R[X])

/-- Definitional unfolding of `sl2ChartF lam`. -/
theorem sl2ChartF_def (lam : R) :
    sl2ChartF lam =
      Algebra.lsmul R R R[X] (Polynomial.X ^ 2 : R[X]) ∘ₗ Polynomial.derivative -
        lam • Algebra.lsmul R R R[X] (Polynomial.X : R[X]) := by rfl

/-- Evaluation of `sl2ChartF lam` on a polynomial `p : R[X]`. -/
theorem sl2ChartF_apply (lam : R) (p : R[X]) :
    sl2ChartF lam p = Polynomial.X ^ 2 * Polynomial.derivative p - lam • (Polynomial.X * p) := by
  rw [sl2ChartF_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Algebra.lsmul_coe, Algebra.lsmul_coe]; rfl

/-- `sl2ChartE` annihilates the constant polynomial `1`. -/
@[simp, grind =] theorem sl2ChartE_one : sl2ChartE (1 : R[X]) = 0 := by
  rw [sl2ChartE_apply, derivative_one, neg_zero]

/-- `sl2ChartE` annihilates every constant polynomial `C r`. -/
@[simp, grind =] theorem sl2ChartE_C (r : R) : sl2ChartE (C r : R[X]) = 0 := by
  rw [sl2ChartE_apply, derivative_C, neg_zero]

/-- `sl2ChartH lam` acts on `1` as multiplication by `C lam`. -/
@[simp, grind =] theorem sl2ChartH_one (lam : R) : sl2ChartH lam (1 : R[X]) = C lam := by
  simp [sl2ChartH_apply, Algebra.smul_def]

/-- `sl2ChartF lam` sends `1` to `-(lam • X)`. -/
@[simp, grind =] theorem sl2ChartF_one (lam : R) :
    sl2ChartF lam (1 : R[X]) = -(lam • Polynomial.X) := by simp [sl2ChartF_apply]

/-- `sl2ChartE` sends `X` to `-1`. -/
@[simp, grind =] theorem sl2ChartE_X : sl2ChartE (Polynomial.X : R[X]) = -1 := by
  rw [sl2ChartE_apply, derivative_X]

/-- Action of `sl2ChartE` on monomials: `E_λ(X^k) = -k X^{k - 1}` (vanishing at `k = 0`). -/
@[simp, grind =]
theorem sl2ChartE_X_pow (k : ℕ) :
    sl2ChartE (Polynomial.X ^ k : R[X]) = -(k : R) • Polynomial.X ^ (k - 1) := by
  rw [sl2ChartE_apply, derivative_X_pow,
    show C (k : R) * Polynomial.X ^ (k - 1) = (k : R) • Polynomial.X ^ (k - 1) by
      rw [Algebra.smul_def, algebraMap_eq], neg_smul]

/-- Action of `sl2ChartH lam` on monomials: `H_λ(X^k) = (λ - 2k) X^k`. -/
@[simp, grind =]
theorem sl2ChartH_X_pow (lam : R) (k : ℕ) :
    sl2ChartH lam (Polynomial.X ^ k) = (lam - 2 * (k : R)) • Polynomial.X ^ k := by
  rw [sl2ChartH_apply, derivative_X_pow,
    show C (k : R) * Polynomial.X ^ (k - 1) = (k : R) • Polynomial.X ^ (k - 1) by
      rw [Algebra.smul_def, algebraMap_eq]]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, mul_smul_comm, ← pow_succ', Nat.cast_add, Nat.cast_one]; module

/-- Action of `sl2ChartF lam` on monomials: `F_λ(X^k) = (k - λ) X^{k + 1}`. -/
@[simp, grind =]
theorem sl2ChartF_X_pow (lam : R) (k : ℕ) :
    sl2ChartF lam (Polynomial.X ^ k) = ((k : R) - lam) • Polynomial.X ^ (k + 1) := by
  rw [sl2ChartF_apply, derivative_X_pow,
    show C (k : R) * Polynomial.X ^ (k - 1) = (k : R) • Polynomial.X ^ (k - 1) by
      rw [Algebra.smul_def, algebraMap_eq], ← pow_succ']
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, mul_smul_comm, ← pow_add, show 2 + k = k + 1 + 1 by omega,
      Nat.cast_add, Nat.cast_one]; module

/-- The `k`-th coefficient of `sl2ChartE p` is `-(k + 1) * p.coeff (k + 1)`. -/
@[simp] theorem coeff_sl2ChartE (p : R[X]) (k : ℕ) :
    (sl2ChartE p).coeff k = -((k + 1 : R) * p.coeff (k + 1)) := by
  rw [sl2ChartE_apply, coeff_neg, coeff_derivative, mul_comm]

/-- The `k`-th coefficient of `sl2ChartH lam p` is `(lam - 2 * k) * p.coeff k`. -/
@[simp] theorem coeff_sl2ChartH (lam : R) (p : R[X]) (k : ℕ) :
    (sl2ChartH lam p).coeff k = (lam - 2 * (k : R)) * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]; ring
  | monomial m r =>
    rw [← C_mul_X_pow_eq_monomial, C_mul', map_smul, sl2ChartH_X_pow, smul_comm,
      AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow,
      smul_eq_mul, smul_eq_mul]
    split_ifs with hmk <;> simp [hmk]

/-- The `(k + 1)`-st coefficient of `sl2ChartF lam p` is `(k - lam) * p.coeff k`. -/
theorem coeff_sl2ChartF_succ (lam : R) (p : R[X]) (k : ℕ) :
    (sl2ChartF lam p).coeff (k + 1) = ((k : R) - lam) * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]; ring
  | monomial m r =>
    rw [← C_mul_X_pow_eq_monomial, C_mul', map_smul, sl2ChartF_X_pow, smul_comm,
      AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, coeff_X_pow,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hmk : k = m
    · subst hmk; simp
    · simp [hmk]

/-- The constant term of `sl2ChartF lam p` is zero. -/
@[simp] theorem coeff_sl2ChartF_zero (lam : R) (p : R[X]) : (sl2ChartF lam p).coeff 0 = 0 := by
  rw [sl2ChartF_apply, sq, mul_assoc, coeff_sub, coeff_X_mul_zero,
    AddMonoidAlgebra.coeff_smul_apply, coeff_X_mul_zero, smul_zero, sub_self]

/-- Iterated action of `sl2ChartE ^ b` on `X^k`. -/
theorem sl2ChartE_pow_X_pow (b k : ℕ) :
    (sl2ChartE ^ b) (Polynomial.X ^ k : R[X]) =
      (∏ j ∈ Finset.range b, -((k - j : ℕ) : R)) • Polynomial.X ^ (k - b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, sl2ChartE_X_pow, smul_smul,
      Finset.prod_range_succ, Nat.sub_sub]

/-- Iterated action of `sl2ChartF lam ^ a` on `X^k`. -/
theorem sl2ChartF_pow_X_pow (lam : R) (a k : ℕ) :
    (sl2ChartF lam ^ a) (Polynomial.X ^ k : R[X]) =
      (∏ j ∈ Finset.range a, (((k + j : ℕ) : R) - lam)) • Polynomial.X ^ (k + a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, sl2ChartF_X_pow, smul_smul,
      Finset.prod_range_succ, add_assoc]

/-- `sl2ChartE` is a Grothendieck differential operator of order at most `1` on `R[X]`. -/
theorem sl2ChartE_mem_differentialOperators_one :
    (sl2ChartE : Module.End R R[X]) ∈ TauCeti.differentialOperators R R[X] R[X] R[X] 1 :=
  neg_mem PaperLib.Polynomial.derivative_mem_differentialOperators_one

/-- `sl2ChartH lam` is a Grothendieck differential operator of order at most `1` on `R[X]`. -/
theorem sl2ChartH_mem_differentialOperators_one (lam : R) :
    sl2ChartH lam ∈ TauCeti.differentialOperators R R[X] R[X] R[X] 1 := by
  rw [sl2ChartH_def]
  have hX : Algebra.lsmul R R R[X] (Polynomial.X : R[X]) ∘ₗ Polynomial.derivative =
      (Polynomial.X : R[X]) • (Polynomial.derivative : Module.End R R[X]) :=
    LinearMap.ext fun _ ↦ rfl
  rw [hX]
  exact add_mem (Submodule.smul_mem _ (-(2 : R))
    (TauCeti.smul_mem_differentialOperators Polynomial.X
      PaperLib.Polynomial.derivative_mem_differentialOperators_one))
    (Submodule.smul_mem _ lam (TauCeti.differentialOperators_le_succ 0 (SetLike.one_mem_graded _)))

/-- `sl2ChartF lam` is a Grothendieck differential operator of order at most `1` on `R[X]`. -/
theorem sl2ChartF_mem_differentialOperators_one (lam : R) :
    sl2ChartF lam ∈ TauCeti.differentialOperators R R[X] R[X] R[X] 1 := by
  rw [sl2ChartF_def]
  have hX2 : Algebra.lsmul R R R[X] (Polynomial.X ^ 2 : R[X]) ∘ₗ Polynomial.derivative =
      (Polynomial.X ^ 2 : R[X]) • (Polynomial.derivative : Module.End R R[X]) :=
    LinearMap.ext fun _ ↦ rfl
  have hX : Algebra.lsmul R R R[X] (Polynomial.X : R[X]) = LinearMap.mulLeft R Polynomial.X :=
    LinearMap.ext fun _ ↦ smul_eq_mul _ _
  rw [hX2, hX]
  exact sub_mem (TauCeti.smul_mem_differentialOperators (Polynomial.X ^ 2)
    PaperLib.Polynomial.derivative_mem_differentialOperators_one)
    (Submodule.smul_mem _ lam (TauCeti.differentialOperators_le_succ 0
      (PaperLib.Polynomial.mulLeft_mem_differentialOperators_zero Polynomial.X)))

/-- `sl2ChartE` belongs to `PaperLib.Polynomial.weylAlgebra R`. -/
theorem sl2ChartE_mem_weylAlgebra :
    (sl2ChartE : Module.End R R[X]) ∈ PaperLib.Polynomial.weylAlgebra R :=
  (PaperLib.Polynomial.weylAlgebra R).neg_mem
    (PaperLib.Polynomial.derivative_mem_weylAlgebra R)

/-- `sl2ChartH lam` belongs to `PaperLib.Polynomial.weylAlgebra R`. -/
theorem sl2ChartH_mem_weylAlgebra (lam : R) :
    sl2ChartH lam ∈ PaperLib.Polynomial.weylAlgebra R := by
  have h : sl2ChartH lam =
      (-(2 : R)) • (LinearMap.mulLeft R Polynomial.X * Polynomial.derivative) +
        lam • (1 : Module.End R R[X]) := by apply LinearMap.ext; intro p; simp [sl2ChartH_apply]
  exact h ▸ (PaperLib.Polynomial.weylAlgebra R).add_mem (Subalgebra.smul_mem _
    ((PaperLib.Polynomial.weylAlgebra R).mul_mem
      (PaperLib.Polynomial.mulLeft_X_mem_weylAlgebra R)
      (PaperLib.Polynomial.derivative_mem_weylAlgebra R)) _)
    (Subalgebra.smul_mem _ (PaperLib.Polynomial.weylAlgebra R).one_mem lam)

/-- `sl2ChartF lam` belongs to `PaperLib.Polynomial.weylAlgebra R`. -/
theorem sl2ChartF_mem_weylAlgebra (lam : R) :
    sl2ChartF lam ∈ PaperLib.Polynomial.weylAlgebra R := by
  have h : sl2ChartF lam =
      LinearMap.mulLeft R (Polynomial.X ^ 2) * Polynomial.derivative -
        lam • LinearMap.mulLeft R Polynomial.X := by
    apply LinearMap.ext; intro p; simp [sl2ChartF_apply]
  exact h ▸ (PaperLib.Polynomial.weylAlgebra R).sub_mem
    ((PaperLib.Polynomial.weylAlgebra R).mul_mem
      (PaperLib.Polynomial.mulLeft_mem_weylAlgebra R _)
      (PaperLib.Polynomial.derivative_mem_weylAlgebra R))
    (Subalgebra.smul_mem _ (PaperLib.Polynomial.mulLeft_X_mem_weylAlgebra R) lam)

/-- Commutator identity `⁅E_λ, F_λ⁆ = H_λ` in `Module.End R R[X]`. -/
theorem lie_sl2ChartE_sl2ChartF (lam : R) :
    ⁅(sl2ChartE : Module.End R R[X]), sl2ChartF lam⁆ = sl2ChartH lam := by
  refine polynomial_end_ext_X_pow fun k ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  rcases k with _ | k
  · rw [pow_zero, sl2ChartF_one, sl2ChartE_one, sl2ChartH_one, map_zero, sub_zero, map_neg,
      map_smul, sl2ChartE_X, smul_neg, neg_neg, Algebra.smul_def, algebraMap_eq, mul_one]
  · simp only [sl2ChartF_X_pow, sl2ChartE_X_pow, sl2ChartH_X_pow, map_smul, smul_smul,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; module

/-- Commutator identity `⁅H_λ, E_λ⁆ = 2 E_λ` in `Module.End R R[X]`. -/
theorem lie_sl2ChartH_sl2ChartE (lam : R) :
    ⁅sl2ChartH lam, (sl2ChartE : Module.End R R[X])⁆ = (2 : R) • sl2ChartE := by
  refine polynomial_end_ext_X_pow fun k ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  rcases k with _ | k
  · simp
  · simp only [sl2ChartE_X_pow, sl2ChartH_X_pow, LinearMap.smul_apply, map_smul, smul_smul,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; module

/-- Commutator identity `⁅H_λ, F_λ⁆ = -2 F_λ` in `Module.End R R[X]`. -/
theorem lie_sl2ChartH_sl2ChartF (lam : R) :
    ⁅sl2ChartH lam, sl2ChartF lam⁆ = -(2 : R) • sl2ChartF lam := by
  refine polynomial_end_ext_X_pow fun k ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  simp only [sl2ChartF_X_pow, sl2ChartH_X_pow, LinearMap.smul_apply, map_smul, smul_smul,
    Nat.cast_add, Nat.cast_one]; module

/-- Unique `R`-Lie algebra homomorphism `ρ_λ : 𝔰𝔩₂(R) →ₗ⁅R⁆ Module.End R R[X]` sending `(e, f, h)`
to `(E_λ, F_λ, H_λ)`. -/
noncomputable def sl2ChartLieHom (lam : R) : sl (Fin 2) R →ₗ⁅R⁆ Module.End R R[X] :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis R) (TauCeti.lie_slFinTwoBasis_zero_one R)
    (TauCeti.lie_slFinTwoBasis_two_zero R) (TauCeti.lie_slFinTwoBasis_two_one R)
    sl2ChartE (sl2ChartF lam) (sl2ChartH lam) (lie_sl2ChartE_sl2ChartF lam)
    (lie_sl2ChartH_sl2ChartE lam) (by rw [← neg_smul]; exact lie_sl2ChartH_sl2ChartF lam)

/-- Definitional unfolding of `sl2ChartLieHom lam` via `TauCeti.lieHomOfSl2Basis`. -/
theorem sl2ChartLieHom_def (lam : R) :
    sl2ChartLieHom lam =
      TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis R) (TauCeti.lie_slFinTwoBasis_zero_one R)
        (TauCeti.lie_slFinTwoBasis_two_zero R) (TauCeti.lie_slFinTwoBasis_two_one R)
        sl2ChartE (sl2ChartF lam) (sl2ChartH lam) (lie_sl2ChartE_sl2ChartF lam)
        (lie_sl2ChartH_sl2ChartE lam) (by rw [← neg_smul]; exact lie_sl2ChartH_sl2ChartF lam) := by
  rfl

/-- Values of `sl2ChartLieHom lam` on the standard `𝔰𝔩₂` basis `(e, f, h)`. -/
theorem sl2ChartLieHom_slFinTwoBasis (lam : R) (i : Fin 3) :
    sl2ChartLieHom lam (TauCeti.slFinTwoBasis R i) =
      ![sl2ChartE, sl2ChartF lam, sl2ChartH lam] i := by
  rw [sl2ChartLieHom_def]
  exact TauCeti.lieHomOfSl2Basis_apply ..

/-- `sl2ChartLieHom lam` sends the raising basis element `e` to `sl2ChartE`. -/
theorem sl2ChartLieHom_slFinTwoBasis_zero (lam : R) :
    sl2ChartLieHom lam (TauCeti.slFinTwoBasis R 0) = sl2ChartE := sl2ChartLieHom_slFinTwoBasis lam 0

/-- `sl2ChartLieHom lam` sends the lowering basis element `f` to `sl2ChartF lam`. -/
theorem sl2ChartLieHom_slFinTwoBasis_one (lam : R) :
    sl2ChartLieHom lam (TauCeti.slFinTwoBasis R 1) = sl2ChartF lam :=
  sl2ChartLieHom_slFinTwoBasis lam 1

/-- `sl2ChartLieHom lam` sends the Cartan basis element `h` to `sl2ChartH lam`. -/
theorem sl2ChartLieHom_slFinTwoBasis_two (lam : R) :
    sl2ChartLieHom lam (TauCeti.slFinTwoBasis R 2) = sl2ChartH lam :=
  sl2ChartLieHom_slFinTwoBasis lam 2

/-- `sl2ChartLieHom lam` sends `E₀₁` (`SpecialLinear.single 0 1 _ 1`) to `sl2ChartE`. -/
@[simp, grind =] theorem sl2ChartLieHom_single_zero_one (lam : R) :
    sl2ChartLieHom lam (single 0 1 zero_ne_one 1) = sl2ChartE := by
  rw [← TauCeti.slFinTwoBasis_zero R, sl2ChartLieHom_slFinTwoBasis_zero]

/-- `sl2ChartLieHom lam` sends `E₁₀` (`SpecialLinear.single 1 0 _ 1`) to `sl2ChartF lam`. -/
@[simp, grind =] theorem sl2ChartLieHom_single_one_zero (lam : R) :
    sl2ChartLieHom lam (single 1 0 one_ne_zero 1) = sl2ChartF lam := by
  rw [← TauCeti.slFinTwoBasis_one R, sl2ChartLieHom_slFinTwoBasis_one]

/-- `sl2ChartLieHom lam` sends `E₀₀ - E₁₁` (`SpecialLinear.singleSubSingle 0 1 1`) to
`sl2ChartH lam`. -/
@[simp, grind =] theorem sl2ChartLieHom_singleSubSingle_zero_one (lam : R) :
    sl2ChartLieHom lam (singleSubSingle 0 1 (1 : R)) = sl2ChartH lam := by
  rw [← TauCeti.slFinTwoBasis_two R, sl2ChartLieHom_slFinTwoBasis_two]

/-- Uniqueness of `sl2ChartLieHom lam`: any `R`-Lie homomorphism out of `𝔰𝔩₂(R)` sending `e ↦ E_λ`
and `f ↦ F_λ` equals `sl2ChartLieHom lam`. -/
theorem eq_sl2ChartLieHom {lam : R} {φ : sl (Fin 2) R →ₗ⁅R⁆ Module.End R R[X]}
    (he : φ (TauCeti.slFinTwoBasis R 0) = sl2ChartE)
    (hf : φ (TauCeti.slFinTwoBasis R 1) = sl2ChartF lam) : φ = sl2ChartLieHom lam :=
  TauCeti.lieHom_ext_slFinTwo (by simpa using he) (by simpa using hf)

/-- Universal enveloping lift `ρ̃_λ : U(𝔰𝔩₂(R)) →ₐ[R] Module.End R R[X]` of `sl2ChartLieHom lam`. -/
noncomputable def sl2ChartEnvelopingHom (lam : R) :
    UniversalEnvelopingAlgebra R (sl (Fin 2) R) →ₐ[R] Module.End R R[X] :=
  UniversalEnvelopingAlgebra.lift R (sl2ChartLieHom lam)

/-- Definitional unfolding of `sl2ChartEnvelopingHom lam`. -/
theorem sl2ChartEnvelopingHom_def (lam : R) :
    sl2ChartEnvelopingHom lam = UniversalEnvelopingAlgebra.lift R (sl2ChartLieHom lam) := by rfl

/-- `sl2ChartEnvelopingHom lam` restricts along `UniversalEnvelopingAlgebra.ι R` to
`sl2ChartLieHom lam`. -/
theorem sl2ChartEnvelopingHom_ι (lam : R) (x : sl (Fin 2) R) :
    sl2ChartEnvelopingHom lam (UniversalEnvelopingAlgebra.ι R x) = sl2ChartLieHom lam x := by
  rw [sl2ChartEnvelopingHom_def]
  exact UniversalEnvelopingAlgebra.lift_ι_apply (R := R) (sl2ChartLieHom lam) x

/-- `sl2ChartEnvelopingHom lam` evaluates on `mkAlgHom (TensorAlgebra.ι R x)` as
`sl2ChartLieHom lam x`. -/
@[simp, grind =] theorem sl2ChartEnvelopingHom_mkAlgHom_ι (lam : R)
    (x : sl (Fin 2) R) :
    sl2ChartEnvelopingHom lam
      (UniversalEnvelopingAlgebra.mkAlgHom R (sl (Fin 2) R) (TensorAlgebra.ι R x)) =
      sl2ChartLieHom lam x :=
  sl2ChartEnvelopingHom_ι lam x

/-- The range of `sl2ChartEnvelopingHom lam` lands inside `PaperLib.Polynomial.weylAlgebra R`. -/
theorem range_sl2ChartEnvelopingHom_le_weylAlgebra (lam : R) :
    (sl2ChartEnvelopingHom lam).range ≤ PaperLib.Polynomial.weylAlgebra R := by
  have hcomp : ∀ x : sl (Fin 2) R, sl2ChartLieHom lam x ∈ PaperLib.Polynomial.weylAlgebra R :=
    fun x ↦ by
      rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x (zero_ne_one' (Fin 2)),
        map_add, map_add, map_smul, map_smul, map_smul, sl2ChartLieHom_single_zero_one,
        sl2ChartLieHom_single_one_zero, sl2ChartLieHom_singleSubSingle_zero_one]
      exact (PaperLib.Polynomial.weylAlgebra R).add_mem
        ((PaperLib.Polynomial.weylAlgebra R).add_mem
          (Subalgebra.smul_mem _ sl2ChartE_mem_weylAlgebra _)
          (Subalgebra.smul_mem _ (sl2ChartF_mem_weylAlgebra lam) _))
        (Subalgebra.smul_mem _ (sl2ChartH_mem_weylAlgebra lam) _)
  let φ : sl (Fin 2) R →ₗ⁅R⁆ PaperLib.Polynomial.weylAlgebra R :=
    { toFun := fun x ↦ ⟨sl2ChartLieHom lam x, hcomp x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x)
      map_lie' := fun {x y} ↦ Subtype.ext ((sl2ChartLieHom lam).map_lie x y) }
  have hlift : (PaperLib.Polynomial.weylAlgebra R).val.comp (UniversalEnvelopingAlgebra.lift R φ) =
      sl2ChartEnvelopingHom lam :=
    UniversalEnvelopingAlgebra.hom_ext R
      (LieHom.ext fun x ↦ by simp [φ, sl2ChartEnvelopingHom_def])
  rintro _ ⟨u, rfl⟩; change sl2ChartEnvelopingHom lam u ∈ PaperLib.Polynomial.weylAlgebra R
  rw [← hlift]; exact (UniversalEnvelopingAlgebra.lift R φ u).2

/-- Explicit operator Casimir identity `H_λ² + 2 H_λ + 4 F_λ E_λ = λ(λ + 2) id` on `R[X]`. -/
theorem sl2ChartCasimir_eq_smul_one (lam : R) :
    sl2ChartH lam ^ 2 + (2 : R) • sl2ChartH lam + (4 : R) • (sl2ChartF lam * sl2ChartE) =
      (lam * (lam + 2)) • (1 : Module.End R R[X]) := by
  refine polynomial_end_ext_X_pow fun k ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, sq, mul_apply_eq_comp, one_apply_eq_self]
  rcases k with _ | k
  · have hH0 : sl2ChartH lam (Polynomial.X ^ 0 : R[X]) = lam • Polynomial.X ^ 0 := by
      simpa using sl2ChartH_X_pow lam 0
    rw [show sl2ChartE (Polynomial.X ^ 0 : R[X]) = 0 by simp, hH0, map_zero, smul_zero, add_zero,
      map_smul, hH0, smul_smul]; module
  · simp only [sl2ChartH_X_pow, sl2ChartE_X_pow, sl2ChartF_X_pow, map_smul, smul_smul,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; module

/-- Under `sl2ChartEnvelopingHom lam`, `TauCeti.slTwoOmega R` acts as `lam * (lam + 2) • 1`. -/
@[simp, grind =]
theorem sl2ChartEnvelopingHom_slTwoOmega (lam : R) :
    sl2ChartEnvelopingHom lam (TauCeti.slTwoOmega R) =
      (lam * (lam + 2)) • (1 : Module.End R R[X]) := by
  rw [TauCeti.slTwoOmega_def, map_add, map_add, map_mul, map_smul, map_smul, map_mul,
    sl2ChartEnvelopingHom_ι, sl2ChartEnvelopingHom_ι, sl2ChartEnvelopingHom_ι,
    sl2ChartLieHom_slFinTwoBasis_zero, sl2ChartLieHom_slFinTwoBasis_one,
    sl2ChartLieHom_slFinTwoBasis_two, ← sq]
  exact sl2ChartCasimir_eq_smul_one lam

/-- Weyl dot-reflection invariance of the Casimir eigenvalue `λ(λ + 2)` under `λ ↦ -λ - 2`. -/
theorem sl2DotReflect_casimir_eq (lam : R) :
    (-lam - 2) * ((-lam - 2) + 2) = lam * (lam + 2) := by ring

/-- Underlying `R`-linear endomorphism of `LaurentPolynomial R` sending `T^m` to `m T^{m - 1}`. -/
noncomputable def laurentDerivLinear : LaurentPolynomial R →ₗ[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.basis ℤ R).constr R fun m : ℤ ↦ (m : R) • LaurentPolynomial.T (m - 1)

/-- Evaluation of `laurentDerivLinear` on a single monomial `r T^m`. -/
theorem laurentDerivLinear_single (m : ℤ) (r : R) :
    laurentDerivLinear (AddMonoidAlgebra.single m r : LaurentPolynomial R) =
      AddMonoidAlgebra.single (m - 1) ((m : R) * r) := by
  have h1 : (AddMonoidAlgebra.single m r : LaurentPolynomial R) =
      r • AddMonoidAlgebra.basis ℤ R m := by
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, laurentDerivLinear, Module.Basis.constr_basis, smul_smul, LaurentPolynomial.T,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, mul_comm]

/-- Formal derivation `∂_T` on `LaurentPolynomial R` sending `T^m` to `m T^{m - 1}` (`m : ℤ`). -/
noncomputable def laurentDeriv : Derivation R (LaurentPolynomial R) (LaurentPolynomial R) where
  __ := laurentDerivLinear
  map_one_eq_zero' := by
    change laurentDerivLinear 1 = 0
    rw [← LaurentPolynomial.single_zero_one_eq_one, laurentDerivLinear_single, Int.cast_zero,
      zero_mul, AddMonoidAlgebra.single_zero]
  leibniz' p q := by
    change laurentDerivLinear (p * q) = p • laurentDerivLinear q + q • laurentDerivLinear p
    induction p using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      simp only [add_mul, map_add, smul_eq_mul] at hf hg ⊢; linear_combination hf + hg
    | C_mul_T a r =>
      induction q using LaurentPolynomial.induction_on' with
      | add f g hf hg =>
        simp only [mul_add, map_add, smul_eq_mul] at hf hg ⊢; linear_combination hf + hg
      | C_mul_T b s =>
        simp only [smul_eq_mul, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, laurentDerivLinear_single, Int.cast_add]
        rw [show a + (b - 1) = a + b - 1 by omega, show b + (a - 1) = a + b - 1 by omega,
          ← AddMonoidAlgebra.single_add]; congr 1; ring

/-- Evaluation of `laurentDeriv` on a single Laurent term `r T^m`. -/
theorem laurentDeriv_single (m : ℤ) (r : R) :
    laurentDeriv (AddMonoidAlgebra.single m r : LaurentPolynomial R) =
      AddMonoidAlgebra.single (m - 1) ((m : R) * r) := by
  exact laurentDerivLinear_single m r

/-- Evaluation of `laurentDeriv` on a Laurent monomial `T^m`. -/
@[simp, grind =] theorem laurentDeriv_T (m : ℤ) :
    laurentDeriv (LaurentPolynomial.T m : LaurentPolynomial R) =
      (m : R) • LaurentPolynomial.T (m - 1) := by
  change laurentDeriv (AddMonoidAlgebra.single m 1) = (m : R) • AddMonoidAlgebra.single (m - 1) 1
  rw [laurentDeriv_single, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Raising chart operator `E^L = -∂_T` on `LaurentPolynomial R`. -/
noncomputable def laurentChartE : Module.End R (LaurentPolynomial R) :=
  -(laurentDeriv (R := R)).toLinearMap

/-- Definitional unfolding of `laurentChartE`. -/
theorem laurentChartE_def :
    (laurentChartE : Module.End R (LaurentPolynomial R)) =
      -(laurentDeriv (R := R)).toLinearMap := by rfl

/-- Cartan chart operator `H^L_n = -2 M_T ∂_T + n id` on `LaurentPolynomial R` for `n : ℤ`. -/
noncomputable def laurentChartH (n : ℤ) : Module.End R (LaurentPolynomial R) :=
  -(2 : R) • (Algebra.lsmul R R (LaurentPolynomial R)
    (LaurentPolynomial.T 1 : LaurentPolynomial R) ∘ₗ (laurentDeriv (R := R)).toLinearMap) +
    (n : R) • LinearMap.id

/-- Definitional unfolding of `laurentChartH n`. -/
theorem laurentChartH_def (n : ℤ) :
    (laurentChartH n : Module.End R (LaurentPolynomial R)) =
      -(2 : R) • (Algebra.lsmul R R (LaurentPolynomial R)
        (LaurentPolynomial.T 1 : LaurentPolynomial R) ∘ₗ (laurentDeriv (R := R)).toLinearMap) +
        (n : R) • LinearMap.id := by rfl

/-- Lowering chart operator `F^L_n = M_{T²} ∂_T - n M_T` on `LaurentPolynomial R` for `n : ℤ`. -/
noncomputable def laurentChartF (n : ℤ) : Module.End R (LaurentPolynomial R) :=
  Algebra.lsmul R R (LaurentPolynomial R) (LaurentPolynomial.T 2 : LaurentPolynomial R) ∘ₗ
    (laurentDeriv (R := R)).toLinearMap -
    (n : R) • Algebra.lsmul R R (LaurentPolynomial R) (LaurentPolynomial.T 1 : LaurentPolynomial R)

/-- Definitional unfolding of `laurentChartF n`. -/
theorem laurentChartF_def (n : ℤ) :
    (laurentChartF n : Module.End R (LaurentPolynomial R)) =
      Algebra.lsmul R R (LaurentPolynomial R) (LaurentPolynomial.T 2 : LaurentPolynomial R) ∘ₗ
        (laurentDeriv (R := R)).toLinearMap -
        (n : R) • Algebra.lsmul R R (LaurentPolynomial R)
          (LaurentPolynomial.T 1 : LaurentPolynomial R) := by rfl

/-- Action of `laurentChartE` on a Laurent monomial `T^m`. -/
@[simp, grind =] theorem laurentChartE_T (m : ℤ) :
    laurentChartE (LaurentPolynomial.T m : LaurentPolynomial R) =
      -(m : R) • LaurentPolynomial.T (m - 1) := by
  rw [laurentChartE_def, LinearMap.neg_apply, Derivation.coeFn_coe, laurentDeriv_T, neg_smul]

/-- Action of `laurentChartH n` on a Laurent monomial `T^m`. -/
@[simp, grind =] theorem laurentChartH_T (n m : ℤ) :
    laurentChartH n (LaurentPolynomial.T m : LaurentPolynomial R) =
      ((n : R) - 2 * (m : R)) • LaurentPolynomial.T m := by
  rw [laurentChartH_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Algebra.lsmul_coe, Derivation.coeFn_coe, laurentDeriv_T]
  change (-(2 : R)) • ((LaurentPolynomial.T 1 : LaurentPolynomial R) *
      ((m : R) • LaurentPolynomial.T (m - 1))) +
      (n : R) • (LaurentPolynomial.T m : LaurentPolynomial R) = _
  rw [mul_smul_comm, ← LaurentPolynomial.T_add, show (1 : ℤ) + (m - 1) = m by omega]; module

/-- Action of `laurentChartF n` on a Laurent monomial `T^m`. -/
@[simp, grind =] theorem laurentChartF_T (n m : ℤ) :
    laurentChartF n (LaurentPolynomial.T m : LaurentPolynomial R) =
      ((m : R) - (n : R)) • LaurentPolynomial.T (m + 1) := by
  rw [laurentChartF_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Algebra.lsmul_coe, Algebra.lsmul_coe, Derivation.coeFn_coe, laurentDeriv_T]
  change LaurentPolynomial.T 2 * ((m : R) • LaurentPolynomial.T (m - 1)) -
      (n : R) • (LaurentPolynomial.T 1 * LaurentPolynomial.T m) = _
  rw [mul_smul_comm, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
    show (2 : ℤ) + (m - 1) = m + 1 by omega, show (1 : ℤ) + m = m + 1 by omega]; module

/-- Involutive `R`-linear transition equivalence `Φ_n : R[T;T⁻¹] ≃ₗ[R] R[T;T⁻¹]` sending
`T^m ↦ T^{n - m}` for `n : ℤ`. -/
noncomputable def laurentTwistEquiv (n : ℤ) : LaurentPolynomial R ≃ₗ[R] LaurentPolynomial R :=
  AddMonoidAlgebra.mapDomainLinearEquiv R R (Equiv.subLeft n)

/-- Definitional unfolding of `laurentTwistEquiv n`. -/
theorem laurentTwistEquiv_def (n : ℤ) :
    (laurentTwistEquiv n : LaurentPolynomial R ≃ₗ[R] LaurentPolynomial R) =
      AddMonoidAlgebra.mapDomainLinearEquiv R R (Equiv.subLeft n) := by rfl

/-- Evaluation of `laurentTwistEquiv n` on a single Laurent term `r T^m`. -/
theorem laurentTwistEquiv_single (n m : ℤ) (r : R) :
    laurentTwistEquiv n (AddMonoidAlgebra.single m r : LaurentPolynomial R) =
      AddMonoidAlgebra.single (n - m) r := by
  rw [laurentTwistEquiv_def, AddMonoidAlgebra.mapDomainLinearEquiv_single, Equiv.subLeft_apply]

/-- Action of `laurentTwistEquiv n` on a Laurent monomial `T^m`. -/
@[simp, grind =] theorem laurentTwistEquiv_T (n m : ℤ) :
    laurentTwistEquiv n (LaurentPolynomial.T m : LaurentPolynomial R) =
      LaurentPolynomial.T (n - m) := laurentTwistEquiv_single n m 1

/-- `laurentTwistEquiv n` is involutive (`Φ_n⁻¹ = Φ_n`). -/
@[simp] theorem laurentTwistEquiv_symm (n : ℤ) :
    (laurentTwistEquiv n : LaurentPolynomial R ≃ₗ[R] LaurentPolynomial R).symm =
      laurentTwistEquiv n := by
  have hsymm : (Equiv.subLeft n).symm = Equiv.subLeft n := by ext m; simp [sub_eq_add_neg, add_comm]
  rw [laurentTwistEquiv_def, AddMonoidAlgebra.symm_mapDomainLinearEquiv, hsymm]

/-- Applying `laurentTwistEquiv n` twice yields the identity on `LaurentPolynomial R`. -/
@[simp] theorem laurentTwistEquiv_apply_apply (n : ℤ) (f : LaurentPolynomial R) :
    laurentTwistEquiv n (laurentTwistEquiv n f) = f := by
  have h := (laurentTwistEquiv n).symm_apply_apply f; rwa [laurentTwistEquiv_symm] at h

private theorem laurent_end_ext_T {f g : Module.End R (LaurentPolynomial R)}
    (h : ∀ m : ℤ, f (LaurentPolynomial.T m) = g (LaurentPolynomial.T m)) : f = g :=
  AddMonoidAlgebra.lhom_ext' fun m ↦ LinearMap.ext_ring <| by simpa using h m

/-- Chevalley–Weyl overlap conjugation `Φ_n ∘ E^L ∘ Φ_n⁻¹ = F^L_n`. -/
theorem laurentTwistEquiv_conj_laurentChartE (n : ℤ) :
    (laurentTwistEquiv n).toLinearMap ∘ₗ laurentChartE ∘ₗ (laurentTwistEquiv n).symm.toLinearMap =
      (laurentChartF n : Module.End R (LaurentPolynomial R)) := by
  refine laurent_end_ext_T fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, laurentTwistEquiv_symm,
    laurentTwistEquiv_T, laurentChartE_T, laurentChartF_T, map_smul, Int.cast_sub]
  rw [show n - (n - m - 1) = m + 1 by omega]; module

/-- Chevalley–Weyl overlap conjugation `Φ_n ∘ H^L_n ∘ Φ_n⁻¹ = -H^L_n`. -/
theorem laurentTwistEquiv_conj_laurentChartH (n : ℤ) :
    (laurentTwistEquiv n).toLinearMap ∘ₗ laurentChartH n ∘ₗ (laurentTwistEquiv n).symm.toLinearMap =
      -(laurentChartH n : Module.End R (LaurentPolynomial R)) := by
  refine laurent_end_ext_T fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe, laurentTwistEquiv_symm,
    laurentTwistEquiv_T, laurentChartH_T, map_smul, Int.cast_sub, sub_sub_cancel]; module

/-- Chevalley–Weyl overlap conjugation `Φ_n ∘ F^L_n ∘ Φ_n⁻¹ = E^L`. -/
theorem laurentTwistEquiv_conj_laurentChartF (n : ℤ) :
    (laurentTwistEquiv n).toLinearMap ∘ₗ laurentChartF n ∘ₗ (laurentTwistEquiv n).symm.toLinearMap =
      (laurentChartE : Module.End R (LaurentPolynomial R)) := by
  refine laurent_end_ext_T fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, laurentTwistEquiv_symm,
    laurentTwistEquiv_T, laurentChartF_T, laurentChartE_T, map_smul, Int.cast_sub]
  rw [show n - (n - m + 1) = m - 1 by omega]; module

end ChartOperators

end PaperLib.LieAlgebra.SpecialLinear
