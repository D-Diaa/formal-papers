module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Entire.Factorization

import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Non-Archimedean Entire Power Series, Picard Theory, and Lacunary Independence

This module develops zero-set factorization, Gauss-norm derivative estimates, positive
characteristic Frobenius root extraction, and super-lacunary algebraic independence for entire
formal power series (`PowerSeries.IsEntire`) over ultrametric normed fields:

1: **Algebra and evaluation interfaces on `IsEntire.subring`**
   (`PaperLib.PowerSeries.IsEntire.instAlgebraSubring`,
   `PaperLib.PowerSeries.IsEntire.evalAtAlgHom`, `PaperLib.PowerSeries.IsEntire.evalFunAlgHom`,
   `PaperLib.PowerSeries.IsEntire.evalFunAlgHom_injective`):
   canonical `S`-algebra structure on entire series over a normed `S`-algebra `R`, bundled
   evaluation algebra homomorphisms, and injectivity of global evaluation over complete
   nontrivially normed fields.
2. **Non-Archimedean Picard theorem on the affine line**
   (`PaperLib.PowerSeries.IsEntire.exists_eq_C_of_forall_evalAt_ne_zero`,
   `PaperLib.PowerSeries.IsEntire.eq_C_constantCoeff_of_forall_evalAt_ne_zero`): over an
   algebraically closed complete ultrametric normed field `K`, any zero-free entire power series is
   a nonzero constant.
3. **Prescribed sub-multiplicities and common-zero factorization**
   (`PaperLib.PowerSeries.IsEntire.exists_isEntire_order_taylor_eq`,
   `PaperLib.PowerSeries.IsEntire.exists_isEntire_mul_of_order_taylor_le`,
   `PaperLib.PowerSeries.IsEntire.exists_mul_forall_exists_evalAt_ne_zero_of_finite`,
   `PaperLib.PowerSeries.IsEntire.exists_mul_forall_exists_evalAt_ne_zero`): given a nonzero entire
   series `f₀` and multiplicities `m : K → ℕ` bounded by the Taylor orders of `f₀`, normalized
   Weierstrass subproducts converge in `_root_.PowerSeries.IsEntire.subring K` to an entire series
   `H` realizing `m`; hence any finite non-identically-zero tuple `G₀, …, G_M` of entire series
   factors as `G_i = H * g_i` with `g₀, …, g_M` entire and free of common zeros in `K`.
4. **Gauss-norm derivative estimate and vanishing criterion**
   (`PaperLib.PowerSeries.gaussNorm_derivative_le`,
   `PaperLib.PowerSeries.IsEntire.gaussNorm_derivative_le`,
   `PaperLib.PowerSeries.IsEntire.derivative_and_gaussNorm_le`,
   `PaperLib.PowerSeries.IsEntire.eq_zero_of_eventually_gaussNorm_le_div`):
   `‖d⁄dX f‖_r ≤ r⁻¹ ‖f‖_r` at every `r > 0`, and any entire series `h` with `‖h‖_r ≤ C / r`
   eventually as `r → ∞` vanishes identically.
5. **Frobenius root extraction and finite iteration bound in characteristic `p`**
   (`PaperLib.PowerSeries.IsEntire.exists_pow_char_eq_of_derivative_mul_sub_eq_zero`,
   `PaperLib.PowerSeries.exists_not_exists_eq_pow_char_pow_of_ne_C`,
   `PaperLib.PowerSeries.exists_not_exists_tuple_eq_pow_char_pow_of_ne_C_mul`,
   `PaperLib.PowerSeries.exists_not_exists_tuple_eq_pow_char_pow_of_evalAt_mul_ne`,
   `PaperLib.PowerSeries.not_exists_frobenius_tower_of_evalAt_mul_ne`): common-zero-free entire
   tuples satisfying `f_i' f_j - f_i f_j' = 0` admit entire common-zero-free `p`-th root tuples,
   while nonconstant projective coordinate ratios preclude unbounded Frobenius root extraction.
6. **Algebraically independent entire series** (`PaperLib.PowerSeries.IsEntire.lacunarySeries`,
   `PaperLib.PowerSeries.IsEntire.exists_algebraicIndependent`): over any complete nontrivially
   valued ultrametric normed field `K` and any `m : ℕ`, `m` super-lacunary entire series are
   algebraically independent over `K` both in `_root_.PowerSeries.IsEntire.subring K` and as
   `K`-valued functions `K → K`.

## Main declarations

- `PaperLib.PowerSeries.IsEntire.instAlgebraSubring`,
  `PaperLib.PowerSeries.IsEntire.evalAtAlgHom`,
  `PaperLib.PowerSeries.IsEntire.evalFunAlgHom`,
  `PaperLib.PowerSeries.IsEntire.evalFunAlgHom_injective`
- `PaperLib.PowerSeries.IsEntire.exists_eq_C_of_forall_evalAt_ne_zero`,
  `PaperLib.PowerSeries.IsEntire.eq_C_constantCoeff_of_forall_evalAt_ne_zero`
- `PaperLib.PowerSeries.IsEntire.exists_eq_C_mul_of_order_taylor_eq`,
  `PaperLib.PowerSeries.IsEntire.exists_isEntire_order_taylor_eq`,
  `PaperLib.PowerSeries.IsEntire.exists_isEntire_mul_of_order_taylor_le`,
  `PaperLib.PowerSeries.IsEntire.exists_mul_forall_exists_evalAt_ne_zero_of_finite`,
  `PaperLib.PowerSeries.IsEntire.exists_mul_forall_exists_evalAt_ne_zero`
- `PaperLib.PowerSeries.gaussNorm_derivative_le`,
  `PaperLib.PowerSeries.IsEntire.gaussNorm_derivative_le`,
  `PaperLib.PowerSeries.IsEntire.derivative_and_gaussNorm_le`,
  `PaperLib.PowerSeries.IsEntire.eq_zero_of_eventually_gaussNorm_le_div`
- `PaperLib.PowerSeries.coeff_pow_char_of_not_dvd`,
  `PaperLib.PowerSeries.coeff_pow_char_pow_of_not_dvd`,
  `PaperLib.PowerSeries.exists_not_exists_eq_pow_char_pow_of_ne_C`,
  `PaperLib.PowerSeries.IsEntire.exists_pow_char_eq_of_derivative_mul_sub_eq_zero`,
  `PaperLib.PowerSeries.exists_not_exists_tuple_eq_pow_char_pow_of_ne_C_mul`,
  `PaperLib.PowerSeries.exists_not_exists_tuple_eq_pow_char_pow_of_evalAt_mul_ne`,
  `PaperLib.PowerSeries.not_exists_frobenius_tower_of_evalAt_mul_ne`
- `PaperLib.PowerSeries.IsEntire.lacunarySeries`,
  `PaperLib.PowerSeries.IsEntire.isEntire_lacunarySeries`,
  `PaperLib.PowerSeries.IsEntire.algebraicIndependent_lacunarySeries_subring`,
  `PaperLib.PowerSeries.IsEntire.algebraicIndependent_evalAt_lacunarySeries`,
  `PaperLib.PowerSeries.IsEntire.exists_algebraicIndependent`
- `PaperLib.PowerSeries.isEntire_C_one_padicTwo_and_forall_evalAt_ne_zero`,
  `PaperLib.PowerSeries.not_exists_eq_pow_two_pow_X_zmodTwo`
-/

public section

namespace PaperLib.PowerSeries

open Filter Finset _root_.PowerSeries TauCeti.PowerSeries
open scoped Topology

/-! ### Algebra Structure and Evaluation Homomorphisms on Entire Series -/

section AlgebraSubring

namespace IsEntire

variable {R : Type*} [NormedRing R]

/-- A commutative scalar algebra structure on `R` induces an algebra structure on the subring
`_root_.PowerSeries.IsEntire.subring R` of entire power series via constant series. -/
noncomputable scoped instance instAlgebraSubring {S : Type*}
    [CommSemiring S] [Algebra S R] : Algebra S (_root_.PowerSeries.IsEntire.subring R) where
  smul s f := ⟨s • (f : R⟦X⟧), by
    rw [Algebra.smul_def, _root_.PowerSeries.algebraMap_apply]
    exact _root_.PowerSeries.IsEntire.mem_subring.mpr
      ((isEntire_C (algebraMap S R s)).mul (_root_.PowerSeries.IsEntire.mem_subring.mp f.2))⟩
  algebraMap := (algebraMap S R⟦X⟧).codRestrict _ fun s ↦ by
    rw [_root_.PowerSeries.algebraMap_apply]
    exact _root_.PowerSeries.IsEntire.mem_subring.mpr (isEntire_C _)
  commutes' s f := Subtype.ext <| by
    simpa only [Subring.coe_mul, RingHom.codRestrict_apply] using Algebra.commutes s (f : R⟦X⟧)
  smul_def' s f := Subtype.ext <| by
    rw [Subring.coe_mul, RingHom.codRestrict_apply]
    exact Algebra.smul_def s (f : R⟦X⟧)

/-- A scalar maps into `_root_.PowerSeries.IsEntire.subring R` as the constant entire series of its
image in `R`. -/
@[scoped simp]
theorem coe_algebraMap_subring {S : Type*} [CommSemiring S] [Algebra S R] (s : S) :
    (algebraMap S (_root_.PowerSeries.IsEntire.subring R) s : R⟦X⟧) = C (algebraMap S R s) :=
  _root_.PowerSeries.algebraMap_apply

/-- Scalars act on `_root_.PowerSeries.IsEntire.subring R` through the ambient formal power series
scalar action. -/
@[scoped simp]
theorem coe_smul_subring {S : Type*} [CommSemiring S] [Algebra S R] (s : S)
    (f : _root_.PowerSeries.IsEntire.subring R) :
    ((s • f : _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧) = s • (f : R⟦X⟧) :=
  rfl

/-- Scalar towers on the coefficient ring lift to `_root_.PowerSeries.IsEntire.subring R`. -/
scoped instance instIsScalarTowerSubring {S T : Type*}
    [CommSemiring S] [CommSemiring T] [Algebra S R] [Algebra T R] [SMul S T]
    [IsScalarTower S T R] : IsScalarTower S T (_root_.PowerSeries.IsEntire.subring R) where
  smul_assoc s t f := Subtype.ext (smul_assoc s t (f : R⟦X⟧))

end IsEntire

end AlgebraSubring

open scoped PaperLib.PowerSeries.IsEntire

section EvalAlgHom

variable (R : Type*) {A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A]
  [IsBoundedSMul R A] [CompleteSpace A]

/-- Evaluation of entire power series at `b : A` bundled as an `R`-algebra homomorphism
`_root_.PowerSeries.IsEntire.subring R →ₐ[R] A`. -/
@[expose] noncomputable def IsEntire.evalAtAlgHom (b : A) :
    _root_.PowerSeries.IsEntire.subring R →ₐ[R] A where
  toRingHom := _root_.PowerSeries.IsEntire.evalAtHom R b
  commutes' r := by simp

/-- Underlying ring homomorphism characterization of `IsEntire.evalAtAlgHom`. -/
theorem IsEntire.evalAtAlgHom_def (b : A) :
    (IsEntire.evalAtAlgHom R b).toRingHom = _root_.PowerSeries.IsEntire.evalAtHom R b :=
  rfl

/-- Evaluating `IsEntire.evalAtAlgHom R b` on an entire series `f` returns
`(f : R⟦X⟧).evalAt b`. -/
@[simp]
theorem IsEntire.evalAtAlgHom_apply (b : A) (f : _root_.PowerSeries.IsEntire.subring R) :
    IsEntire.evalAtAlgHom R b f = (f : R⟦X⟧).evalAt b :=
  _root_.PowerSeries.IsEntire.evalAtHom_apply b f

end EvalAlgHom

section EvalFunAlgHom

/-- Global evaluation sending an entire power series `f ∈ _root_.PowerSeries.IsEntire.subring R` to
the function `z ↦ f.evalAt z`, bundled as an `R`-algebra homomorphism
`_root_.PowerSeries.IsEntire.subring R →ₐ[R] (R → R)`. -/
@[expose] noncomputable def IsEntire.evalFunAlgHom (R : Type*) [NormedCommRing R] [CompleteSpace R]
  :
    _root_.PowerSeries.IsEntire.subring R →ₐ[R] (R → R) :=
  AlgHom.pi fun z : R ↦ IsEntire.evalAtAlgHom R z

/-- Pointwise characterization of `IsEntire.evalFunAlgHom`. -/
theorem IsEntire.evalFunAlgHom_def (R : Type*) [NormedCommRing R] [CompleteSpace R] :
    IsEntire.evalFunAlgHom R = AlgHom.pi fun z : R ↦ IsEntire.evalAtAlgHom R z :=
  rfl

/-- Evaluating `IsEntire.evalFunAlgHom R` on `f` at `z : R` returns `(f : R⟦X⟧).evalAt z`. -/
@[simp]
theorem IsEntire.evalFunAlgHom_apply {R : Type*} [NormedCommRing R] [CompleteSpace R]
    (f : _root_.PowerSeries.IsEntire.subring R) (z : R) :
    IsEntire.evalFunAlgHom R f z = (f : R⟦X⟧).evalAt z :=
  _root_.PowerSeries.IsEntire.evalAtHom_apply z f

/-- Over a complete nontrivially normed field `K`, an entire power series is uniquely determined by
its evaluation function `K → K`. -/
theorem IsEntire.evalFunAlgHom_injective {K : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] : Function.Injective (IsEntire.evalFunAlgHom K) := by
  intro f g hfg
  apply Subtype.ext
  refine (_root_.PowerSeries.IsEntire.mem_subring.mp f.2).eq_of_forall_evalAt_eq
    (_root_.PowerSeries.IsEntire.mem_subring.mp g.2) ?_
    fun z ↦ by simpa only [IsEntire.evalFunAlgHom_apply] using congrFun hfg z
  rw [Filter.Frequently]
  intro hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt K hε
  exact hball (by simpa using hc1) (mem_nonZeroDivisors_iff_ne_zero.mpr (norm_pos_iff.mp hc0))

end EvalFunAlgHom

/-! ### Non-Archimedean Picard Theorem on the Affine Line -/

section Picard

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Over an algebraically closed complete ultrametric normed field `K`, any entire power series
`f : PowerSeries K` with `f.evalAt z ≠ 0` for all `z : K` is a nonzero constant `C c`. -/
theorem IsEntire.exists_eq_C_of_forall_evalAt_ne_zero {f : PowerSeries K} (hf : f.IsEntire)
    (hnz : ∀ z : K, f.evalAt z ≠ 0) : ∃ c : K, c ≠ 0 ∧ f = C c := by
  have hfin : {z : K | f.evalAt z = 0}.Finite :=
    Set.Subsingleton.finite fun z hz ↦ absurd hz (hnz z)
  obtain ⟨p, rfl⟩ := hf.exists_polynomial_eq_of_finite hfin
  have hp_eval (z : K) : p.eval z ≠ 0 := by simpa [evalAt_coe] using hnz z
  have hdeg : p.natDegree = 0 := by
    by_contra hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p
      (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hpos)).ne'
    exact hp_eval z hz
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  refine ⟨p.coeff 0, fun hc0 ↦ hp_eval 0 (by rw [hpC, hc0, Polynomial.C_0, Polynomial.eval_zero]),
    by conv_lhs => rw [hpC, Polynomial.coe_C]⟩

/-- Explicit constant-coefficient form of the non-Archimedean Picard theorem on the affine line:
a zero-free entire power series equals `C (constantCoeff f)` with `constantCoeff f ≠ 0`. -/
theorem IsEntire.eq_C_constantCoeff_of_forall_evalAt_ne_zero {f : PowerSeries K}
    (hf : f.IsEntire) (hnz : ∀ z : K, f.evalAt z ≠ 0) :
    f = C (constantCoeff f) ∧ constantCoeff f ≠ 0 := by
  obtain ⟨c, hc, hfc⟩ := IsEntire.exists_eq_C_of_forall_evalAt_ne_zero hf hnz
  have hconst : constantCoeff f = c := by simp [hfc]
  exact ⟨hconst ▸ hfc, hconst ▸ hc⟩

end Picard

/-! ### Prescribed Sub-Multiplicities and Common-Zero Factorization -/

section CommonZeroFactor

/-- Ultrametric product stability around `1`: in an ultrametric normed commutative ring with
`‖1‖ = 1`, if every factor `x ∈ M` satisfies `‖x - 1‖ ≤ B` for `0 ≤ B ≤ 1`, then
`‖M.prod - 1‖ ≤ B` and `‖M.prod‖ ≤ 1`. -/
private lemma norm_multiset_prod_sub_one_le {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [NormOneClass A] {M : Multiset A} {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hM : ∀ x ∈ M, ‖x - 1‖ ≤ B) : ‖M.prod - 1‖ ≤ B ∧ ‖M.prod‖ ≤ 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [hB0]
  | cons a M ih =>
    have ha : ‖a - 1‖ ≤ B := hM a (Multiset.mem_cons_self a M)
    obtain ⟨hp_sub, _⟩ := ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    have ha1 : ‖a‖ ≤ 1 := by
      calc ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖a - 1‖ ‖(1 : A)‖ := IsUltrametricDist.isNonarchimedean_norm _ _
        _ ≤ max B 1 := max_le_max ha norm_one.le
        _ = 1 := max_eq_right hB1
    have hsub : ‖(a ::ₘ M).prod - 1‖ ≤ B := by
      rw [Multiset.prod_cons, show a * M.prod - 1 = a * (M.prod - 1) + (a - 1) by ring]
      exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans <|
        max_le ((norm_mul_le _ _).trans (by nlinarith [norm_nonneg (M.prod - 1)])) ha
    refine ⟨hsub, ?_⟩
    calc ‖(a ::ₘ M).prod‖ = ‖((a ::ₘ M).prod - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖(a ::ₘ M).prod - 1‖ ‖(1 : A)‖ := IsUltrametricDist.isNonarchimedean_norm _ _
      _ ≤ max B 1 := max_le_max hsub norm_one.le
      _ = 1 := max_eq_right hB1

/-- Cauchy criterion for multiplicative sequences with factors approaching `1` at rate `D / (k+1)`
and bounded partial products. -/
private lemma cauchySeq_of_mul_sub_one_le {A : Type*} [NormedCommRing A] {u : ℕ → A}
    {N₀ : ℕ} {C D : ℝ} (hC : 0 < C)
    (hstep : ∀ k ≥ N₀, ∀ n ≥ k, ∃ w : A, u n = u k * w ∧ ‖u k‖ ≤ C ∧ ‖w - 1‖ ≤ D / (k + 1)) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C * |D| / ε)
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  set k := max N₀ N₁
  obtain ⟨w, hun, huk_le, hw_le⟩ := hstep k (le_max_left _ _) n hn
  rw [dist_eq_norm, hun, show u k * w - u k = u k * (w - 1) by ring]
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  have hw_abs : ‖w - 1‖ ≤ |D| / (k + 1) :=
    hw_le.trans (div_le_div_of_nonneg_right (le_abs_self D) hk_pos.le)
  calc ‖u k * (w - 1)‖ ≤ ‖u k‖ * ‖w - 1‖ := norm_mul_le _ _
    _ ≤ C * (|D| / (k + 1)) := mul_le_mul huk_le hw_abs (norm_nonneg _) hC.le
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ hk_pos]
        have h1 : C * |D| < N₁ * ε := (div_lt_iff₀ hε).mp hN₁
        have h2 : (N₁ : ℝ) < k + 1 := by exact_mod_cast Nat.lt_succ_of_le (le_max_right N₀ N₁)
        nlinarith

/-- At any positive radius `s`, the normalized linear factor `1 - α⁻¹ X` has distance at most
`s / ‖α‖` from `1` in the restricted-series Gauss norm. -/
private lemma norm_polynomialToRestricted_linear_sub_one_le {K : Type*} [NormedField K]
    [IsUltrametricDist K] {s : ℝ} [hs : Fact (0 < s)] {α : K} :
    ‖polynomialToRestricted s (1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) - 1‖ ≤
      s / ‖α‖ := by
  have hs0 : 0 < s := hs.out
  rw [TauCeti.PowerSeries.norm_le_iff]
  intro n
  have hcoe : ((polynomialToRestricted s (1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) - 1 :
      IsRestricted.subring (R := K) s) : PowerSeries K) = -(C α⁻¹ * X) := by
    simp [coe_polynomialToRestricted]
  rw [hcoe]
  rcases n with _ | _ | n
  · simp [div_nonneg hs0.le (norm_nonneg α)]
  · simp [div_eq_mul_inv, mul_comm]
  · simp [div_nonneg hs0.le (norm_nonneg α)]

/-- For a multiset `M` of nonzero field elements, `∏_{α ∈ M} (1 - α⁻¹ X)` has constant coefficient
`1`, is nonzero, and has root multiplicity `M.count z` at every `z : K`. -/
private lemma rootMultiplicity_prod_linear {K : Type*} [Field K] [DecidableEq K]
    {M : Multiset K} (hM : ∀ α ∈ M, α ≠ 0) :
    ((M.map fun α ↦ (1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K)).prod).coeff 0 = 1 ∧
      (M.map fun α ↦ (1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K)).prod ≠ 0 ∧
      ∀ z : K, ((M.map fun α ↦
        (1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K)).prod).rootMultiplicity z =
          M.count z := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨by simp, one_ne_zero, fun z ↦ by simp⟩
  | cons α M ih =>
    have hα : α ≠ 0 := hM α (Multiset.mem_cons_self α M)
    obtain ⟨hc0, hne, hmult⟩ := ih fun β hβ ↦ hM β (Multiset.mem_cons_of_mem hβ)
    set L : Polynomial K := 1 - Polynomial.C α⁻¹ * Polynomial.X
    set P : Polynomial K :=
      (M.map fun β ↦ (1 - Polynomial.C β⁻¹ * Polynomial.X : Polynomial K)).prod
    have hL_eq : L = Polynomial.C (-α⁻¹) * (Polynomial.X - Polynomial.C α) := by
      rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hα, Polynomial.C_neg,
        Polynomial.C_neg, Polynomial.C_1]
      ring
    have hL_ne : L ≠ 0 := hL_eq ▸ mul_ne_zero
      (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hα))) (Polynomial.X_sub_C_ne_zero α)
    have hLP_c0 : (L * P).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, show L.eval 0 = 1 by simp [L],
        one_mul, ← Polynomial.coeff_zero_eq_eval_zero, hc0]
    refine ⟨by simpa [L, P] using hLP_c0, by simpa [L, P] using mul_ne_zero hL_ne hne, fun z ↦ ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hL_ne hne), hmult z, hL_eq,
      Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr (inv_ne_zero hα)),
      Polynomial.rootMultiplicity_X_sub_C, Multiset.count_cons]
    split_ifs with hz <;> omega

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Taylor order of a nonzero constant series `C c` is `0` at every `z : K`. -/
private lemma order_taylor_C_ne_zero {c : K} (hc : c ≠ 0) (z : K) :
    (_root_.PowerSeries.taylor z (C c : PowerSeries K)).order = 0 :=
  isGoodZero_iff_order_taylor_eq.mp (isGoodZero_zero_iff.mpr (by simp [hc]))

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Taylor order of `X ^ n` at `z : K` is `n` when `z = 0` and `0` when `z ≠ 0`. -/
private lemma order_taylor_X_pow [DecidableEq K] (n : ℕ) (z : K) :
    (_root_.PowerSeries.taylor z (X ^ n : PowerSeries K)).order =
      if z = 0 then (n : ℕ∞) else 0 := by
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl]
    have h0 := isGoodZero_X_sub_C_pow (R := K) (a := 0) (h := n)
    rw [map_zero, sub_zero] at h0
    exact isGoodZero_iff_order_taylor_eq.mp h0
  · rw [ite_eq_right hz]
    refine isGoodZero_iff_order_taylor_eq.mp (isGoodZero_zero_iff.mpr ?_)
    have hP : (X ^ n : PowerSeries K) = ((Polynomial.X ^ n : Polynomial K) : PowerSeries K) := by
      simp
    rw [hP, evalAt_coe]
    simp [pow_ne_zero n hz]

/-- Normalized sub-multiplicity realization: if `f₁` is entire with `constantCoeff f₁ = 1` and
`m : K → ℕ` satisfies `(m z : ℕ∞) ≤ (taylor z f₁).order` for all `z : K`, then there exists an
entire series `H` with `constantCoeff H = 1` and `(taylor z H).order = m z` for all `z : K`. -/
private lemma exists_isEntire_order_taylor_eq_of_constantCoeff_eq_one {f₁ : PowerSeries K}
    (hf₁ : f₁.IsEntire) (h0 : constantCoeff f₁ = 1) {m : K → ℕ}
    (hm : ∀ z : K, (m z : ℕ∞) ≤ (_root_.PowerSeries.taylor z f₁).order) :
    ∃ H : PowerSeries K, H.IsEntire ∧ constantCoeff H = 1 ∧
      ∀ z : K, (_root_.PowerSeries.taylor z H).order = m z := by
  classical
  have hf₁_ne : f₁ ≠ 0 := by rintro rfl; simp at h0
  let Z : ℝ → Multiset K := fun r ↦
    (f₁.zeroMultiset r K).toFinset.val.bind fun α ↦ Multiset.replicate (m α) α
  have hZ_count {r : ℝ} (hr : 0 < r) (z : K) :
      (Z r).count z = if ‖z‖ ≤ r then m z else 0 := by
    have hcnt : (Z r).count z = if z ∈ (f₁.zeroMultiset r K).toFinset then m z else 0 := by
      simp only [Z, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
      split_ifs with hz
      · rw [Finset.sum_eq_single z (fun b _ hbz ↦ by
            rw [Multiset.count_replicate, ite_eq_right hbz]) (fun hz' ↦ absurd hz hz')]
        simp
      · exact Finset.sum_eq_zero fun b hb ↦ by
          have hbz : b ≠ z := fun h ↦ hz (h ▸ hb)
          rw [Multiset.count_replicate, ite_eq_right hbz]
    rw [hcnt]
    split_ifs with hzmem hzr hzr
    · rfl
    · exact absurd (norm_le_of_mem_zeroMultiset (Multiset.mem_toFinset.mp hzmem)) hzr
    · have hord0 : (_root_.PowerSeries.taylor z f₁).order = 0 := by
        have hc := (hf₁.isRestricted r).order_taylor_eq_count_zeroMultiset (L := K) hr hf₁_ne hzr
        rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hzmem)] at hc
        simpa using hc
      exact (Nat.eq_zero_of_le_zero (by exact_mod_cast (hord0 ▸ hm z))).symm
    · rfl
  have hZ_mem {r : ℝ} (hr : 0 < r) {α : K} (hα : α ∈ Z r) : α ≠ 0 ∧ ‖α‖ ≤ r := by
    have hpos : 0 < (Z r).count α := Multiset.count_pos.mpr hα
    rw [hZ_count hr] at hpos
    split_ifs at hpos with hαr
    · refine ⟨fun hα0 ↦ ?_, hαr⟩
      subst hα0
      have hord0 : (_root_.PowerSeries.taylor (0 : K) f₁).order = 0 := by
        rw [taylor_zero]
        exact not_ne_iff.mp fun hne ↦ by
          simpa [h0] using order_ne_zero_iff_constCoeff_eq_zero.mp hne
      have : m 0 = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (hord0 ▸ hm 0))
      omega
    · omega
  have hZ_le {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r') :
      Z r ≤ Z r' ∧ ∀ α ∈ Z r' - Z r, α ≠ 0 ∧ r < ‖α‖ := by
    have hr' : 0 < r' := hr.trans_le hrr'
    refine ⟨Multiset.le_iff_count.mpr fun z ↦ ?_, fun α hα ↦ ?_⟩
    · rw [hZ_count hr, hZ_count hr']
      split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (h1.trans hrr') h2; exact Nat.zero_le _;
        exact le_rfl]
    · have hpos : 0 < (Z r' - Z r).count α := Multiset.count_pos.mpr hα
      rw [Multiset.count_sub, hZ_count hr', hZ_count hr] at hpos
      have hlt : r < ‖α‖ := not_le.mp fun hαr ↦ by
        rw [ite_eq_left (hαr.trans hrr'), ite_eq_left hαr, tsub_self] at hpos; omega
      exact ⟨norm_pos_iff.mp (hr.trans hlt), hlt⟩
  let L : K → Polynomial K := fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X
  let Q : ℝ → Polynomial K := fun r ↦ ((Z r).map L).prod
  have hdiff {s r r' : ℝ} [hs : Fact (0 < s)] (hsr : s ≤ r) (hrr' : r ≤ r') :
      ‖polynomialToRestricted s (((Z r' - Z r).map L).prod) - 1‖ ≤ s / r ∧
        ‖polynomialToRestricted s (((Z r' - Z r).map L).prod)‖ ≤ 1 := by
    have hs0 : 0 < s := hs.out
    have hr0 : 0 < r := hs0.trans_le hsr
    have hM := (hZ_le hr0 hrr').2
    rw [map_multiset_prod (polynomialToRestricted s) _, Multiset.map_map]
    refine norm_multiset_prod_sub_one_le (div_nonneg hs0.le hr0.le) ((div_le_one hr0).mpr hsr) ?_
    intro x hx
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_polynomialToRestricted_linear_sub_one_le.trans
      (div_le_div_of_nonneg_left hs0.le hr0 (hM α hα).2.le)
  have hmultiset_add {a b : Multiset K} (hab : a ≤ b) : b = a + (b - a) :=
    Multiset.ext.mpr fun x ↦ by simp [Nat.add_sub_of_le (Multiset.le_iff_count.mp hab x)]
  have hcauchy : CauchySeq (fun n : ℕ ↦ _root_.PowerSeries.IsEntire.polynomialHom (Q (n + 1))) := by
    let : ∀ r : Set.Ioi (0 : ℝ), Fact (0 < (r : ℝ)) := fun r ↦ ⟨r.2⟩
    rw [CauchySeq, ← TauCeti.PowerSeries.IsEntire.isUniformInducing_restrictFamily.cauchy_map_iff,
      Filter.map_map, cauchy_pi_iff']
    intro s
    rw [Filter.map_map]
    change CauchySeq fun n : ℕ ↦
      TauCeti.PowerSeries.IsEntire.restrictFamily
        (_root_.PowerSeries.IsEntire.polynomialHom (Q (n + 1))) s
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (s : ℝ)
    have hres (r : ℝ) :
        TauCeti.PowerSeries.IsEntire.restrictFamily
          (_root_.PowerSeries.IsEntire.polynomialHom (Q r)) s
        = polynomialToRestricted (s : ℝ) (Q r) := by
      apply Subtype.ext
      rw [TauCeti.PowerSeries.IsEntire.restrictFamily_apply,
        TauCeti.PowerSeries.IsEntire.coe_restrict, _root_.PowerSeries.IsEntire.coe_polynomialHom,
        coe_polynomialToRestricted]
    simp_rw [hres]
    refine cauchySeq_of_mul_sub_one_le (N₀ := N₀)
      (C := ‖polynomialToRestricted (s : ℝ) (Q s)‖ + 1) (D := s) (by positivity) ?_
    intro k hk n hn
    have hsk : (s : ℝ) ≤ k + 1 := hN₀.trans (by exact_mod_cast Nat.le_succ_of_le hk)
    have hkn : (k + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have hadd1 := hmultiset_add (hZ_le s.2 hsk).1
    have hadd2 := hmultiset_add (hZ_le (s.2.trans_le hsk) hkn).1
    refine ⟨polynomialToRestricted (s : ℝ) (((Z (n + 1) - Z (k + 1)).map L).prod), ?_, ?_,
      (hdiff hsk hkn).1⟩
    · simp only [Q]; conv_lhs => rw [hadd2, Multiset.map_add, Multiset.prod_add, map_mul]
    · have hQk : Q (k + 1) = Q s * ((Z (k + 1) - Z s).map L).prod := by
        simp only [Q]; conv_lhs => rw [hadd1, Multiset.map_add, Multiset.prod_add]
      rw [hQk, map_mul]
      exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (hdiff le_rfl hsk).2)).trans (by linarith)
  obtain ⟨H_sub, hH_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨(H_sub : PowerSeries K), _root_.PowerSeries.IsEntire.mem_subring.mp H_sub.2, ?_,
    fun z ↦ ?_⟩
  · have hcoeff0 := ((TauCeti.PowerSeries.IsEntire.uniformContinuous_coeff (R := K)
      0).continuous.tendsto H_sub).comp hH_tendsto
    have hQ0 (n : ℕ) : coeff 0 ((_root_.PowerSeries.IsEntire.polynomialHom (Q (n + 1)) :
        _root_.PowerSeries.IsEntire.subring K) : PowerSeries K) = 1 := by
      rw [_root_.PowerSeries.IsEntire.coe_polynomialHom, Polynomial.coeff_coe]
      exact (rootMultiplicity_prod_linear fun α hα ↦
        (hZ_mem (by positivity : (0 : ℝ) < n + 1) hα).1).1
    simpa only [coeff_zero_eq_constantCoeff] using
      tendsto_nhds_unique hcoeff0 (tendsto_const_nhds.congr fun n ↦ (hQ0 n).symm)
  · obtain ⟨N, hNz⟩ := exists_nat_ge ‖z‖
    set s : ℝ := N + 1
    have hs0 : 0 < s := by positivity
    let : Fact (0 < s) := ⟨hs0⟩
    have hzs : ‖z‖ ≤ s := hNz.trans (by dsimp [s]; linarith)
    let Rseq : ℕ → IsRestricted.subring (R := K) s := fun n ↦
      polynomialToRestricted s (((Z (n + 1) - Z (s + 1)).map L).prod)
    have hR_cauchy : CauchySeq Rseq := by
      refine cauchySeq_of_mul_sub_one_le (N₀ := N + 1) (C := 1) (D := s) zero_lt_one ?_
      intro k hk n hn
      have hsk : s + 1 ≤ k + 1 := by dsimp [s]; exact_mod_cast Nat.add_le_add_right hk 1
      have hkn : (k + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      have hle1 := (hZ_le (by positivity) hsk).1
      have hle2 := (hZ_le (by positivity) hkn).1
      have hsub_add : Z (n + 1) - Z (s + 1) =
          (Z (k + 1) - Z (s + 1)) + (Z (n + 1) - Z (k + 1)) := by
        ext x; simp only [Multiset.count_add, Multiset.count_sub]
        have hx1 := Multiset.le_iff_count.mp hle1 x
        have hx2 := Multiset.le_iff_count.mp hle2 x
        omega
      refine ⟨polynomialToRestricted s (((Z (n + 1) - Z (k + 1)).map L).prod), ?_,
        (hdiff (by linarith) hsk).2, (hdiff (by linarith) hkn).1⟩
      simp only [Rseq]; rw [hsub_add, Multiset.map_add, Multiset.prod_add, map_mul]
    obtain ⟨e, he_tendsto⟩ := cauchySeq_tendsto_of_complete hR_cauchy
    have he_sub_lt : ((e : PowerSeries K) - 1).gaussNorm norm s < 1 := by
      have hlim := (continuous_norm.tendsto (e - 1)).comp (he_tendsto.sub tendsto_const_nhds)
      have hle : ‖e - 1‖ ≤ s / (s + 1) := le_of_tendsto_of_tendsto hlim tendsto_const_nhds <| by
        filter_upwards [eventually_ge_atTop (N + 1)] with n hn
        exact (hdiff (by linarith) (by dsimp [s]; exact_mod_cast Nat.add_le_add_right hn 1)).1
      exact (TauCeti.PowerSeries.norm_eq_gaussNorm (e - 1)).symm.trans_le hle |>.trans_lt
        ((div_lt_one (by positivity)).mpr (by linarith))
    have he_c0 : constantCoeff (e : PowerSeries K) = 1 := by
      have hcoeff0 := ((TauCeti.PowerSeries.uniformContinuous_coeff (R := K) (c := s)
        0).continuous.tendsto e).comp he_tendsto
      have hR0 : ∀ᶠ n : ℕ in atTop, coeff 0 (Rseq n : PowerSeries K) = 1 := by
        filter_upwards [eventually_ge_atTop (N + 1)] with n hn
        have hsn : s + 1 ≤ n + 1 := by dsimp [s]; exact_mod_cast Nat.add_le_add_right hn 1
        simp only [Rseq, coe_polynomialToRestricted, Polynomial.coeff_coe]
        exact (rootMultiplicity_prod_linear fun α hα ↦
          ((hZ_le (by positivity) hsn).2 α hα).1).1
      simpa only [coeff_zero_eq_constantCoeff] using
        tendsto_nhds_unique hcoeff0 (tendsto_const_nhds.congr' (hR0.mono fun _ h ↦ h.symm))
    have he_unit : IsUnit e := (isUnit_iff_gaussNorm_sub_one_lt_one hs0 e he_c0).mpr he_sub_lt
    let s' : Set.Ioi (0 : ℝ) := ⟨s, Set.mem_Ioi.mpr hs0⟩
    have hH_res := ((TauCeti.PowerSeries.IsEntire.tendsto_iff).mp hH_tendsto) s'
    have hev_eq : ∀ᶠ n : ℕ in atTop,
        TauCeti.PowerSeries.IsEntire.restrict s'
            (_root_.PowerSeries.IsEntire.polynomialHom (Q (n + 1))) =
          Rseq n * polynomialToRestricted s (Q (s + 1)) := by
      filter_upwards [eventually_ge_atTop (N + 1)] with n hn
      have hsn : s + 1 ≤ n + 1 := by dsimp [s]; exact_mod_cast Nat.add_le_add_right hn 1
      have hadd := hmultiset_add (hZ_le (by positivity) hsn).1
      apply Subtype.ext
      rw [TauCeti.PowerSeries.IsEntire.coe_restrict, _root_.PowerSeries.IsEntire.coe_polynomialHom,
        Subring.coe_mul]
      simp only [Rseq, coe_polynomialToRestricted, Q]
      conv_lhs => rw [hadd, Multiset.map_add, Multiset.prod_add, Polynomial.coe_mul, mul_comm]
    have hHeq : (H_sub : PowerSeries K) = (e : PowerSeries K) * Q (s + 1) := by
      have hsub_eq := congrArg Subtype.val
        (tendsto_nhds_unique_of_eventuallyEq hH_res (he_tendsto.mul tendsto_const_nhds) hev_eq)
      have h1 := (TauCeti.PowerSeries.IsEntire.coe_restrict s' H_sub).symm.trans hsub_eq
      simpa only [Subring.coe_mul, coe_polynomialToRestricted] using h1
    have hQ_props := rootMultiplicity_prod_linear fun α hα ↦
      (hZ_mem (by positivity : 0 < s + 1) hα).1
    rw [hHeq, order_taylor_mul_eq_rootMultiplicity he_unit hQ_props.2.1 hzs, hQ_props.2.2 z,
      hZ_count (by positivity : 0 < s + 1) z, ite_eq_left (hzs.trans (by linarith))]

/-- Over a complete ultrametric normed field `K`, given any nonzero entire series `f₀` and
prescribed multiplicities `m : K → ℕ` bounded pointwise by `(taylor z f₀).order`, there exists a
nonzero entire series `H` with `(taylor z H).order = m z` at every `z : K`. -/
theorem IsEntire.exists_isEntire_order_taylor_eq {f₀ : PowerSeries K} (hf₀ : f₀.IsEntire)
    (hf₀_ne : f₀ ≠ 0) {m : K → ℕ}
    (hm : ∀ z : K, (m z : ℕ∞) ≤ (_root_.PowerSeries.taylor z f₀).order) :
    ∃ H : PowerSeries K, H.IsEntire ∧ H ≠ 0 ∧
      ∀ z : K, (_root_.PowerSeries.taylor z H).order = m z := by
  classical
  obtain ⟨k₀, hfk₀⟩ := hf₀.exists_isGoodZero hf₀_ne 0
  obtain ⟨u₀, hu₀, hfu₀, hu₀_unit⟩ := hf₀.isGoodZero_iff.mp hfk₀
  rw [map_zero, sub_zero] at hfu₀
  set c₀ := constantCoeff u₀
  have hc₀ : c₀ ≠ 0 := by simpa [c₀] using hu₀_unit.ne_zero
  set f₁ := C c₀⁻¹ * u₀
  have hf₁ : f₁.IsEntire := (isEntire_C _).mul hu₀
  let m' : K → ℕ := fun z ↦ if z = 0 then 0 else m z
  obtain ⟨H₁, hH₁, hH₁_c0, hH₁_ord⟩ :=
    exists_isEntire_order_taylor_eq_of_constantCoeff_eq_one hf₁ (by simp [f₁, c₀, hc₀])
      (m := m') fun z ↦ by
        by_cases hz : z = 0
        · simp [m', hz]
        · simp only [m', ite_eq_right hz]
          have hf₀_ord : (_root_.PowerSeries.taylor z f₀).order =
              (_root_.PowerSeries.taylor z u₀).order := by
            rw [hfu₀, (isEntire_X.pow k₀).taylor_mul hu₀, order_mul, order_taylor_X_pow,
              ite_eq_right hz, zero_add]
          rw [(isEntire_C _).taylor_mul hu₀, order_mul,
            order_taylor_C_ne_zero (inv_ne_zero hc₀), zero_add, ← hf₀_ord]
          exact hm z
  have hH₁_ne : H₁ ≠ 0 := by rintro rfl; simp at hH₁_c0
  refine ⟨X ^ (m 0) * H₁, (isEntire_X.pow (m 0)).mul hH₁,
    mul_ne_zero (pow_ne_zero _ X_ne_zero) hH₁_ne, fun z ↦ ?_⟩
  rw [(isEntire_X.pow (m 0)).taylor_mul hH₁, order_mul, hH₁_ord z, order_taylor_X_pow]
  by_cases hz : z = 0 <;> simp [hz, m']

variable [IsAlgClosed K]

/-- Over an algebraically closed complete ultrametric normed field `K`, if `f` is a nonzero entire
power series and `g` is an entire power series whose Taylor translates have the same order at every
`z : K`, then `f = C c * g` for some nonzero constant `c : K`. -/
theorem IsEntire.exists_eq_C_mul_of_order_taylor_eq {f g : PowerSeries K} (hf : f.IsEntire)
    (hg : g.IsEntire) (hf0 : f ≠ 0)
    (hord : ∀ z : K, (_root_.PowerSeries.taylor z f).order =
      (_root_.PowerSeries.taylor z g).order) :
    ∃ c : K, c ≠ 0 ∧ f = C c * g := by
  classical
  obtain ⟨k, hfk⟩ := hf.exists_isGoodZero hf0 0
  have hgk : g.IsGoodZero 0 k :=
    isGoodZero_iff_order_taylor_eq.mpr ((hord 0).symm.trans (isGoodZero_iff_order_taylor_eq.mp hfk))
  obtain ⟨u, hu, hfu, hu0⟩ := hf.isGoodZero_iff.mp hfk
  obtain ⟨v, hv, hgv, hv0⟩ := hg.isGoodZero_iff.mp hgk
  rw [map_zero, sub_zero] at hfu hgv
  set cu := constantCoeff u
  set cv := constantCoeff v
  have huc : cu ≠ 0 := by simpa [cu] using hu0.ne_zero
  have hvc : cv ≠ 0 := by simpa [cv] using hv0.ne_zero
  have huv_eq : C cu⁻¹ * u = C cv⁻¹ * v := by
    refine ((isEntire_C _).mul hu).eq_of_order_taylor_eq ((isEntire_C _).mul hv)
      (by simp [cu, huc]) (by simp [cv, hvc]) fun z ↦ ?_
    rw [(isEntire_C _).taylor_mul hu, (isEntire_C _).taylor_mul hv, order_mul, order_mul,
      order_taylor_C_ne_zero (inv_ne_zero huc), order_taylor_C_ne_zero (inv_ne_zero hvc),
      zero_add, zero_add]
    by_cases hz : z = 0
    · subst hz
      rw [isGoodZero_iff_order_taylor_eq.mp (isGoodZero_zero_iff.mpr hu0),
        isGoodZero_iff_order_taylor_eq.mp (isGoodZero_zero_iff.mpr hv0)]
    · have hzz := hord z
      rw [hfu, hgv, (isEntire_X.pow k).taylor_mul hu, (isEntire_X.pow k).taylor_mul hv,
        order_mul, order_mul, order_taylor_X_pow, ite_eq_right hz, zero_add, zero_add] at hzz
      exact hzz
  refine ⟨cu * cv⁻¹, mul_ne_zero huc (inv_ne_zero hvc), ?_⟩
  have hcu1 : C cu * C cu⁻¹ = (1 : PowerSeries K) := by rw [← map_mul, mul_inv_cancel₀ huc, map_one]
  calc f = X ^ k * ((C cu * C cu⁻¹) * u) := by rw [hfu, hcu1, one_mul]
    _ = X ^ k * (C cu * (C cu⁻¹ * u)) := by rw [mul_assoc (C cu)]
    _ = X ^ k * (C cu * (C cv⁻¹ * v)) := by rw [huv_eq]
    _ = C (cu * cv⁻¹) * g := by rw [map_mul, hgv]; ring

/-- Divisibility of entire power series by zero multiplicities: if `H` is a nonzero entire series
and `F` is an entire series with `(taylor z H).order ≤ (taylor z F).order` at every `z : K`, then
`F = H * g` for some entire series `g`. -/
theorem IsEntire.exists_isEntire_mul_of_order_taylor_le {H F : PowerSeries K} (hH : H.IsEntire)
    (hH0 : H ≠ 0) (hF : F.IsEntire)
    (hle : ∀ z : K, (_root_.PowerSeries.taylor z H).order ≤
      (_root_.PowerSeries.taylor z F).order) :
    ∃ g : PowerSeries K, g.IsEntire ∧ F = H * g := by
  by_cases hF0 : F = 0
  · exact ⟨0, isEntire_zero, by simp [hF0]⟩
  have hex_H (z : K) : ∃ k : ℕ, (_root_.PowerSeries.taylor z H).order = k :=
    let ⟨k, hk⟩ := hH.exists_isGoodZero hH0 z; ⟨k, isGoodZero_iff_order_taylor_eq.mp hk⟩
  have hex_F (z : K) : ∃ k : ℕ, (_root_.PowerSeries.taylor z F).order = k :=
    let ⟨k, hk⟩ := hF.exists_isGoodZero hF0 z; ⟨k, isGoodZero_iff_order_taylor_eq.mp hk⟩
  choose kH hkH using hex_H
  choose kF hkF using hex_F
  obtain ⟨q, hq, -, hq_ord⟩ := IsEntire.exists_isEntire_order_taylor_eq hF hF0
    (m := fun z ↦ kF z - kH z) fun z ↦ by
      rw [hkF z]; exact_mod_cast Nat.sub_le (kF z) (kH z)
  obtain ⟨c, -, hc⟩ :=
    IsEntire.exists_eq_C_mul_of_order_taylor_eq hF (hH.mul hq) hF0 fun z ↦ by
      have hkle : kH z ≤ kF z := by
        have hz := hle z; rw [hkH z, hkF z] at hz; exact_mod_cast hz
      rw [hH.taylor_mul hq, order_mul, hkH z, hq_ord z, hkF z, ← Nat.cast_add,
        Nat.add_sub_of_le hkle]
  exact ⟨C c * q, (isEntire_C c).mul hq, by rw [hc]; ring⟩

/-- Common-zero factorization for finite families of entire series: over an algebraically closed
complete ultrametric normed field `K`, any finite family `G : ι → PowerSeries K` of entire series,
not all zero, factors as `G i = H * g i` with `H` and all `g i` entire and with no common zero of
`(g i)` in `K`. -/
theorem IsEntire.exists_mul_forall_exists_evalAt_ne_zero_of_finite {ι : Type*} [Finite ι]
    {G : ι → PowerSeries K} (hG : ∀ i, (G i).IsEntire) (hne : ∃ i₀, G i₀ ≠ 0) :
    ∃ (H : PowerSeries K) (g : ι → PowerSeries K),
      H.IsEntire ∧ (∀ i, (g i).IsEntire) ∧ (∀ i, G i = H * g i) ∧
        ∀ z : K, ∃ i, (g i).evalAt z ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hne
  have : Nonempty ι := ⟨i₀⟩
  cases nonempty_fintype ι
  let Mz : K → ℕ∞ := fun z ↦
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ (_root_.PowerSeries.taylor z (G i)).order
  have hMz_lt_top (z : K) : Mz z ≠ ⊤ := by
    obtain ⟨k₀, hk₀⟩ := (hG i₀).exists_isGoodZero hi₀ z
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top k₀) <|
      (Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq (isGoodZero_iff_order_taylor_eq.mp hk₀)
  let m : K → ℕ := fun z ↦ (Mz z).toNat
  have hm_eq (z : K) : (m z : ℕ∞) = Mz z := ENat.natCast_toNat (hMz_lt_top z)
  obtain ⟨H, hH, hH0, hH_ord⟩ :=
    IsEntire.exists_isEntire_order_taylor_eq (hG i₀) hi₀ (m := m) fun z ↦ by
      rw [hm_eq z]; exact Finset.inf'_le _ (Finset.mem_univ i₀)
  have hdiv (i : ι) : ∃ gi : PowerSeries K, gi.IsEntire ∧ G i = H * gi :=
    IsEntire.exists_isEntire_mul_of_order_taylor_le hH hH0 (hG i) fun z ↦ by
      rw [hH_ord z, hm_eq z]; exact Finset.inf'_le _ (Finset.mem_univ i)
  choose g hg hG_eq using hdiv
  refine ⟨H, g, hH, hg, hG_eq, fun z ↦ ?_⟩
  obtain ⟨iz, -, hiz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun i ↦ (_root_.PowerSeries.taylor z (G i)).order
  refine ⟨iz, ?_⟩
  have hord_eq : (m z : ℕ∞) = (m z : ℕ∞) + (_root_.PowerSeries.taylor z (g iz)).order := by
    conv_lhs =>
      rw [hm_eq z]
      dsimp only [Mz]
      rw [hiz, hG_eq iz, hH.taylor_mul (hg iz), order_mul, hH_ord z]
  have hg_ord0 : (_root_.PowerSeries.taylor z (g iz)).order = 0 := by
    cases hgo : (_root_.PowerSeries.taylor z (g iz)).order with
    | top => rw [hgo] at hord_eq; simp at hord_eq
    | coe k =>
      rw [hgo, ← Nat.cast_add] at hord_eq
      have hk0 : k = 0 := by have := Nat.cast_injective (R := ℕ∞) hord_eq; omega
      simp [hk0]
  exact (isGoodZero_zero_iff.mp
    (isGoodZero_iff_order_taylor_eq.mpr (by simpa using hg_ord0))).ne_zero

/-- Common-zero factorization for `(M + 1)`-tuples of entire power series over an algebraically
closed complete ultrametric normed field `K`. -/
theorem IsEntire.exists_mul_forall_exists_evalAt_ne_zero {M : ℕ}
    {G : Fin (M + 1) → PowerSeries K} (hG : ∀ i, (G i).IsEntire) (hne : ∃ i₀, G i₀ ≠ 0) :
    ∃ (H : PowerSeries K) (g : Fin (M + 1) → PowerSeries K),
      H.IsEntire ∧ (∀ i, (g i).IsEntire) ∧ (∀ i, G i = H * g i) ∧
        ∀ z : K, ∃ i, (g i).evalAt z ≠ 0 :=
  IsEntire.exists_mul_forall_exists_evalAt_ne_zero_of_finite hG hne

end CommonZeroFactor

/-! ### Gauss Norm Derivative Estimate and Vanishing Criterion -/

section GaussDeriv

/-- Over an ultrametric seminormed commutative ring, at every radius `r > 0`, the formal derivative
of any series `f` with finite Gauss norm satisfies `‖d⁄dX f‖_r ≤ r⁻¹ * ‖f‖_r`. -/
theorem gaussNorm_derivative_le {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R]
    {f : PowerSeries R} {r : ℝ} (hr : 0 < r) (hf : f.HasGaussNorm norm r) :
    (d⁄dX f).gaussNorm norm r ≤ r⁻¹ * f.gaussNorm norm r := by
  simpa only [hasseDeriv_one_apply, pow_one] using gaussNorm_hasseDeriv_le hr hf 1

/-- Over an ultrametric normed commutative ring, the formal derivative of an entire series `f`
satisfies `‖d⁄dX f‖_r ≤ r⁻¹ * ‖f‖_r` at every positive radius `r`. -/
theorem IsEntire.gaussNorm_derivative_le {K : Type*} [NormedCommRing K] [IsUltrametricDist K]
    {f : PowerSeries K} (hf : f.IsEntire) {r : ℝ} (hr : 0 < r) :
    (d⁄dX f).gaussNorm norm r ≤ r⁻¹ * f.gaussNorm norm r :=
  PaperLib.PowerSeries.gaussNorm_derivative_le hr
    (hasGaussNorm_of_isRestricted (hf.isRestricted r))

/-- Over an ultrametric normed commutative ring, for every entire series `f` and every `r > 0`,
`d⁄dX f` is entire and satisfies `(d⁄dX f).gaussNorm norm r ≤ r⁻¹ * f.gaussNorm norm r`. -/
theorem IsEntire.derivative_and_gaussNorm_le {K : Type*} [NormedCommRing K] [IsUltrametricDist K]
    {f : PowerSeries K} (hf : f.IsEntire) {r : ℝ} (hr : 0 < r) :
    (d⁄dX f).IsEntire ∧ (d⁄dX f).gaussNorm norm r ≤ r⁻¹ * f.gaussNorm norm r :=
  ⟨hf.derivative, IsEntire.gaussNorm_derivative_le hf hr⟩

/-- Vanishing criterion for entire series from decay of the Gauss norm: if `h` is entire over a
normed ring `K` and `h.gaussNorm norm r ≤ C / r` for some `C : ℝ` and all sufficiently large `r`,
then `h = 0`. -/
theorem IsEntire.eq_zero_of_eventually_gaussNorm_le_div {K : Type*} [NormedRing K]
    {h : PowerSeries K} (hh : h.IsEntire)
    (hbound : ∃ C : ℝ, ∀ᶠ r in atTop, h.gaussNorm norm r ≤ C / r) : h = 0 := by
  obtain ⟨C, hC⟩ := hbound
  ext n
  rw [map_zero, ← norm_le_zero_iff]
  have hlim : Tendsto (fun r : ℝ ↦ C / r) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop tendsto_id
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with r hr hr1
  calc ‖coeff n h‖ = ‖coeff n h‖ * 1 := (mul_one _).symm
    _ ≤ ‖coeff n h‖ * r ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1) (norm_nonneg _)
    _ ≤ h.gaussNorm norm r :=
        _root_.PowerSeries.le_gaussNorm norm r h
          (hasGaussNorm_of_isRestricted (hh.isRestricted r)) n
    _ ≤ C / r := hr

end GaussDeriv

/-! ### Frobenius Root Extraction and Iteration Bounds in Characteristic `p` -/

section FrobeniusCharP

section CommRing

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- In prime characteristic `p`, the `(p ^ k)`-th power of any formal power series has vanishing
coefficients at all indices not divisible by `p ^ k`. -/
theorem coeff_pow_char_pow_of_not_dvd (g : PowerSeries R) (k : ℕ) {n : ℕ} (hn : ¬ p ^ k ∣ n) :
    coeff n (g ^ (p ^ k)) = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_iterateFrobenius_expand p hp0 g k, coeff_map,
    coeff_expand_of_not_dvd (p ^ k) (pow_ne_zero k hp0) g hn, map_zero]

/-- In prime characteristic `p`, the `p`-th power of any formal power series has vanishing
coefficients at all indices not divisible by `p`. -/
theorem coeff_pow_char_of_not_dvd (g : PowerSeries R) {n : ℕ} (hn : ¬ p ∣ n) :
    coeff n (g ^ p) = 0 := by
  simpa using coeff_pow_char_pow_of_not_dvd g 1 (by simpa using hn)

/-- A nonconstant formal power series in prime characteristic `p` cannot be a `(p ^ k)`-th power
for arbitrarily large `k`: there exists `M : ℕ` such that `h ≠ g ^ (p ^ k)` for all `k ≥ M` and
all `g : PowerSeries R`. -/
theorem exists_not_exists_eq_pow_char_pow_of_ne_C {h : PowerSeries R} (hh : ∀ c : R, h ≠ C c) :
    ∃ M : ℕ, ∀ k ≥ M, ¬ ∃ g : PowerSeries R, h = g ^ (p ^ k) := by
  have hex : ∃ n : ℕ, 1 ≤ n ∧ coeff n h ≠ 0 := by
    by_contra! hzero
    refine hh (constantCoeff h) (_root_.PowerSeries.ext fun n ↦ ?_)
    rcases n with _ | n
    · simp
    · rw [coeff_C, ite_eq_right n.succ_ne_zero]
      exact hzero (n + 1) (Nat.succ_pos n)
  obtain ⟨n, hn1, hcoeff⟩ := hex
  refine ⟨n, fun k hk ⟨g, hg⟩ ↦ hcoeff ?_⟩
  have hlt : n < p ^ k :=
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans_le
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk)
  rw [hg, coeff_pow_char_pow_of_not_dvd g k (Nat.not_dvd_of_pos_of_lt hn1 hlt)]

end CommRing

section RootExtraction

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Over an algebraically closed complete ultrametric normed field `K` of prime characteristic `p`,
if a family `f : ι → PowerSeries K` of entire series has no common zero in `K` and satisfies
`d⁄dX (f i) * f j - f i * d⁄dX (f j) = 0` for all `i, j`, then there exists a family
`g : ι → PowerSeries K` of entire series with no common zero in `K` such that `f i = g i ^ p` for
all `i`. -/
theorem IsEntire.exists_pow_char_eq_of_derivative_mul_sub_eq_zero {ι : Type*}
    {f : ι → PowerSeries K} (hf : ∀ i, (f i).IsEntire)
    (hnz : ∀ z : K, ∃ i, (f i).evalAt z ≠ 0)
    (hderiv : ∀ i j, d⁄dX (f i) * f j - f i * d⁄dX (f j) = 0) :
    ∃ g : ι → PowerSeries K, (∀ i, (g i).IsEntire) ∧ (∀ z : K, ∃ i, (g i).evalAt z ≠ 0) ∧
      ∀ i, f i = g i ^ p := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hex_i (i : ι) : ∃ gi : PowerSeries K, gi.IsEntire ∧ f i = gi ^ p := by
    by_cases hfi0 : f i = 0
    · exact ⟨0, isEntire_zero, by rw [hfi0, zero_pow hp_pos.ne']⟩
    have hex_ord (z : K) : ∃ k : ℕ, (_root_.PowerSeries.taylor z (f i)).order = k ∧ p ∣ k := by
      obtain ⟨k, hk_good⟩ := (hf i).exists_isGoodZero hfi0 z
      have hk_ord : (_root_.PowerSeries.taylor z (f i)).order = k :=
        isGoodZero_iff_order_taylor_eq.mp hk_good
      refine ⟨k, hk_ord, ?_⟩
      obtain ⟨j₀, hj₀⟩ := hnz z
      set A := _root_.PowerSeries.taylor z (f i)
      set B := _root_.PowerSeries.taylor z (f j₀)
      have hB_c0 : constantCoeff B ≠ 0 := by simpa [B, constantCoeff_taylor] using hj₀
      obtain ⟨u, hu⟩ := isUnit_iff_constantCoeff.mpr hB_c0.isUnit
      have hderiv_taylor {h : PowerSeries K} (hh : h.IsEntire) :
          d⁄dX (_root_.PowerSeries.taylor z h) = _root_.PowerSeries.taylor z (d⁄dX h) := by
        simpa only [hasseDeriv_one_apply] using hh.hasseDeriv_taylor z 1
      have hAB_rel : d⁄dX A * B - A * d⁄dX B = 0 := by
        have h0 := congrArg (_root_.PowerSeries.taylor z) (hderiv i j₀)
        have hsub : _root_.PowerSeries.taylor z (d⁄dX (f i) * f j₀ - f i * d⁄dX (f j₀)) =
            _root_.PowerSeries.taylor z (d⁄dX (f i) * f j₀) -
              _root_.PowerSeries.taylor z (f i * d⁄dX (f j₀)) := by
          rw [sub_eq_add_neg, ((hf i).derivative.mul (hf j₀)).taylor_add
            (((hf i).mul (hf j₀).derivative).neg) z,
            show -(f i * d⁄dX (f j₀)) = (-1 : K) • (f i * d⁄dX (f j₀)) by simp,
            ((hf i).mul (hf j₀).derivative).taylor_smul (-1) z]
          simp [sub_eq_add_neg]
        have ht0 : _root_.PowerSeries.taylor z (0 : PowerSeries K) = 0 := by ext n; simp
        rwa [ht0, hsub, (hf i).derivative.taylor_mul (hf j₀),
          (hf i).taylor_mul (hf j₀).derivative, ← hderiv_taylor (hf i),
          ← hderiv_taylor (hf j₀)] at h0
      set Q := A * (↑u⁻¹ : PowerSeries K)
      have hQB : Q * B = A := by rw [← hu]; simp [Q, mul_assoc]
      have hQ_deriv : d⁄dX Q = 0 := by
        have hleib := (d⁄dX).leibniz Q B
        rw [hQB, smul_eq_mul, smul_eq_mul] at hleib
        have hB2 : B ^ 2 * d⁄dX Q = 0 := by
          calc B ^ 2 * d⁄dX Q = (B * d⁄dX Q + Q * d⁄dX B) * B - (Q * B) * d⁄dX B := by ring
            _ = d⁄dX A * B - A * d⁄dX B := by rw [add_comm (B * d⁄dX Q), ← hleib, hQB]
            _ = 0 := hAB_rel
        exact (u.isUnit.pow 2).mul_right_eq_zero.mp (hu.symm ▸ hB2)
      have hB_ord0 : B.order = 0 := not_ne_iff.mp fun hne ↦
        hB_c0 (order_ne_zero_iff_constCoeff_eq_zero.mp hne)
      have hQ_ord : Q.order = k := by
        have hord := congrArg _root_.PowerSeries.order hQB
        rwa [order_mul, hB_ord0, add_zero, hk_ord] at hord
      by_contra hnp
      exact (order_eq_nat.mp hQ_ord).1 (coeff_eq_zero_of_derivative_eq_zero hQ_deriv hnp)
    choose k hk_ord hk_dvd using hex_ord
    obtain ⟨h, hh, -, hh_ord⟩ :=
      IsEntire.exists_isEntire_order_taylor_eq (hf i) hfi0 (m := fun z ↦ k z / p) fun z ↦ by
        rw [hk_ord z]; exact_mod_cast Nat.div_le_self (k z) p
    have hpow_ord (z : K) : (_root_.PowerSeries.taylor z (f i)).order =
        (_root_.PowerSeries.taylor z (h ^ p)).order := by
      have htaylor_pow (n : ℕ) :
          _root_.PowerSeries.taylor z (h ^ n) = (_root_.PowerSeries.taylor z h) ^ n := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, (hh.pow n).taylor_mul hh, ih, pow_succ]
      rw [htaylor_pow p, order_pow, hh_ord z, hk_ord z, nsmul_eq_mul, ← Nat.cast_mul,
        Nat.mul_div_cancel' (hk_dvd z)]
    obtain ⟨c, -, hfc⟩ :=
      IsEntire.exists_eq_C_mul_of_order_taylor_eq (hf i) (hh.pow p) hfi0 hpow_ord
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp_pos
    exact ⟨C d * h, (isEntire_C d).mul hh, by rw [mul_pow, ← map_pow, hfc]⟩
  choose g hg hfg using hex_i
  refine ⟨g, hg, fun z ↦ ?_, hfg⟩
  obtain ⟨i, hi⟩ := hnz z
  exact ⟨i, fun hgz ↦ hi (by rw [hfg i, (hg i).evalAt_pow p z, hgz, zero_pow hp_pos.ne'])⟩

end RootExtraction

section NonIteration

variable {K : Type*} [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Over a normed field `K` of prime characteristic `p`, if `f : ι → PowerSeries K` has no common
zero in `K` and admits indices with `f j ≠ 0` and `∀ c : K, f i ≠ C c * f j`, then `f` cannot be a
coordinatewise `(p ^ k)`-th power for arbitrarily large `k`. -/
theorem exists_not_exists_tuple_eq_pow_char_pow_of_ne_C_mul {ι : Type*} {f : ι → PowerSeries K}
    (hnz : ∀ z : K, ∃ i, (f i).evalAt z ≠ 0) (hnc : ∃ i j, f j ≠ 0 ∧ ∀ c : K, f i ≠ C c * f j) :
    ∃ M : ℕ, ∀ k ≥ M, ¬ ∃ g : ι → PowerSeries K, ∀ i, f i = g i ^ (p ^ k) := by
  obtain ⟨j₀, hj₀⟩ := hnz 0
  have hj₀_c0 : constantCoeff (f j₀) ≠ 0 := by simpa using hj₀
  obtain ⟨i₁, i₂, hi₂_ne, hne_mul⟩ := hnc
  have hex_i₀ : ∃ i₀ : ι, ∀ c : K, f i₀ ≠ C c * f j₀ := by
    by_contra! hall
    obtain ⟨c₁, hc₁⟩ := hall i₁
    obtain ⟨c₂, hc₂⟩ := hall i₂
    have hc₂0 : c₂ ≠ 0 := fun h ↦ hi₂_ne (by simpa [h] using hc₂)
    refine hne_mul (c₁ * c₂⁻¹) ?_
    have hc₂_inv : C c₂⁻¹ * C c₂ = (1 : PowerSeries K) := by
      rw [← map_mul, inv_mul_cancel₀ hc₂0, map_one]
    calc f i₁ = C c₁ * ((C c₂⁻¹ * C c₂) * f j₀) := by rw [hc₁, hc₂_inv, one_mul]
      _ = C c₁ * C c₂⁻¹ * (C c₂ * f j₀) := by ring
      _ = C (c₁ * c₂⁻¹) * f i₂ := by rw [← hc₂, map_mul]
  obtain ⟨i₀, hi₀_nc⟩ := hex_i₀
  obtain ⟨u, hu⟩ := isUnit_iff_constantCoeff.mpr hj₀_c0.isUnit
  set h : PowerSeries K := f i₀ * ↑u⁻¹
  have hh_nc : ∀ c : K, h ≠ C c := fun c hc ↦ hi₀_nc c <| by
    calc f i₀ = f i₀ * (↑u⁻¹ * (u : PowerSeries K)) := by simp
      _ = h * (u : PowerSeries K) := by rw [← mul_assoc]
      _ = C c * f j₀ := by rw [hc, hu]
  obtain ⟨M, hM⟩ := exists_not_exists_eq_pow_char_pow_of_ne_C (p := p) hh_nc
  refine ⟨M, fun k hk ⟨g, hg⟩ ↦ hM k hk ?_⟩
  have hpow_unit : IsUnit (g j₀ ^ (p ^ k)) := hg j₀ ▸ (hu ▸ u.isUnit)
  obtain ⟨v, hv⟩ := (isUnit_pow_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp hpow_unit
  have hv_pow : v ^ (p ^ k) = u := Units.ext (by rw [Units.val_pow_eq_pow_val, hv, ← hg j₀, hu])
  refine ⟨g i₀ * ↑v⁻¹, ?_⟩
  have hvinv : (↑v⁻¹ : PowerSeries K) ^ (p ^ k) = ↑u⁻¹ := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hv_pow]
  rw [mul_pow, hvinv, ← hg i₀]

/-- Pointwise coordinate-ratio form of the Frobenius iteration bound: if `f : ι → PowerSeries K`
has no common zero in `K` and has nonconstant projective coordinate ratio
`(f i).evalAt z₁ * (f j).evalAt z₂ ≠ (f i).evalAt z₂ * (f j).evalAt z₁` for some `i, j, z₁, z₂`,
then `f` cannot be a coordinatewise `(p ^ k)`-th power for arbitrarily large `k`. -/
theorem exists_not_exists_tuple_eq_pow_char_pow_of_evalAt_mul_ne {ι : Type*}
    {f : ι → PowerSeries K} (hnz : ∀ z : K, ∃ i, (f i).evalAt z ≠ 0)
    (hnc : ∃ (i j : ι) (z₁ z₂ : K),
      (f i).evalAt z₁ * (f j).evalAt z₂ ≠ (f i).evalAt z₂ * (f j).evalAt z₁) :
    ∃ M : ℕ, ∀ k ≥ M, ¬ ∃ g : ι → PowerSeries K, ∀ i, f i = g i ^ (p ^ k) := by
  obtain ⟨i, j, z₁, z₂, hne⟩ := hnc
  refine exists_not_exists_tuple_eq_pow_char_pow_of_ne_C_mul p hnz
    ⟨i, j, fun hj0 ↦ hne (by simp [hj0]), fun c hfc ↦ hne ?_⟩
  have heval (z : K) : (f i).evalAt z = c * (f j).evalAt z := by
    rw [hfc, evalAt_def, evalAt_def, ← tsum_mul_left]
    congr 1 with n
    simp [coeff_C_mul, smul_eq_mul, mul_assoc]
  rw [heval z₁, heval z₂]
  ring

/-- Non-existence of an infinite Frobenius root tower for tuples `f : ι → PowerSeries K` with no
common zero in `K` and a nonconstant projective coordinate ratio. -/
theorem not_exists_frobenius_tower_of_evalAt_mul_ne {ι : Type*} {f : ι → PowerSeries K}
    (hnz : ∀ z : K, ∃ i, (f i).evalAt z ≠ 0)
    (hnc : ∃ (i j : ι) (z₁ z₂ : K),
      (f i).evalAt z₁ * (f j).evalAt z₂ ≠ (f i).evalAt z₂ * (f j).evalAt z₁) :
    ¬ ∃ F : ℕ → ι → PowerSeries K, F 0 = f ∧ ∀ k i, F k i = F (k + 1) i ^ p := by
  obtain ⟨M, hM⟩ := exists_not_exists_tuple_eq_pow_char_pow_of_evalAt_mul_ne p hnz hnc
  rintro ⟨F, hF0, hFstep⟩
  refine hM M le_rfl ⟨F M, fun i ↦ ?_⟩
  have hiter (k : ℕ) : ∀ j, F 0 j = F k j ^ (p ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => intro j; rw [ih j, hFstep k j, ← pow_mul, pow_succ']
  simpa only [hF0] using hiter M i

end NonIteration

end FrobeniusCharP

/-! ### Lacunary Entire Power Series and Algebraic Independence -/

section AlgIndep

/-- Base-`B` evaluation of `α : Fin m →₀ ℕ`, sending `α` to `∑ i, α i * B ^ (i : ℕ)`. -/
private def baseEval {m : ℕ} (B : ℕ) (α : Fin m →₀ ℕ) : ℕ :=
  ∑ i : Fin m, α i * B ^ (i : ℕ)

/-- When `B` strictly bounds all coordinates of `α` and `β`, equality of base-`B` evaluations
forces `α = β`. -/
private lemma baseEval_eq_iff {m B : ℕ} {α β : Fin m →₀ ℕ} (hα : ∀ i, α i < B)
    (hβ : ∀ i, β i < B) (h : baseEval B α = baseEval B β) : α = β := by
  induction m with
  | zero => exact Finsupp.ext fun i ↦ Fin.elim0 i
  | succ m ih =>
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hα 0)
    have hsplit (γ : Fin (m + 1) →₀ ℕ) :
        baseEval B γ = γ 0 + B * ∑ j : Fin m, γ j.succ * B ^ (j : ℕ) := by
      simp only [baseEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        pow_succ', ← mul_assoc, Finset.mul_sum]
      exact congrArg (γ 0 + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hsplit α, hsplit β] at h
    have h0 : α 0 = β 0 := by
      have hm := congrArg (· % B) h
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hα 0),
        Nat.mod_eq_of_lt (hβ 0)] at hm
    have hdiv : ∑ j : Fin m, α j.succ * B ^ (j : ℕ) = ∑ j : Fin m, β j.succ * B ^ (j : ℕ) := by
      have hd := congrArg (· / B) h
      rwa [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hα 0), Nat.div_eq_of_lt (hβ 0), zero_add, zero_add] at hd
    have hαβ' := ih (α := Finsupp.equivFunOnFinite.symm fun j ↦ α j.succ)
      (β := Finsupp.equivFunOnFinite.symm fun j ↦ β j.succ)
      (fun j ↦ hα j.succ) (fun j ↦ hβ j.succ) hdiv
    ext i
    exact Fin.cases h0 (fun j ↦ congrArg (fun γ : Fin m →₀ ℕ ↦ γ j) hαβ') i

/-- Arithmetic dominance `2 k + 1 < 4 ^ (s * k)` for all `s ≥ 1` and `k ≥ 1`. -/
private lemma two_mul_add_one_lt_four_pow {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    2 * k + 1 < 4 ^ (s * k) := by
  have hk4 : 2 * k + 1 < 4 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  exact hk4.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left k hs))

/-- Super-lacunary formal power series `∑_{j ≥ 1} c^{2 j 4^{s j}} X^{4^{s j}}` associated to a
scalar `c : R` and positive lacunarity parameter `s : ℕ`. -/
noncomputable def IsEntire.lacunarySeries {R : Type*} [CommRing R] (c : R) (s : ℕ) :
    PowerSeries R :=
  mk fun n ↦ by
    classical
    exact if h : ∃ j : ℕ, 1 ≤ j ∧ n = 4 ^ (s * j) then c ^ (2 * h.choose * n) else 0

/-- Coefficient characterization of `IsEntire.lacunarySeries` at lacunary degrees `4 ^ (s * j)`
when `1 ≤ s` and `1 ≤ j`. -/
theorem IsEntire.coeff_lacunarySeries_pow {R : Type*} [CommRing R] (c : R) {s j : ℕ}
    (hs : 1 ≤ s) (hj : 1 ≤ j) :
    coeff (4 ^ (s * j)) (IsEntire.lacunarySeries c s) = c ^ (2 * j * 4 ^ (s * j)) := by
  classical
  rw [lacunarySeries, coeff_mk]
  have hex : ∃ j' : ℕ, 1 ≤ j' ∧ 4 ^ (s * j) = 4 ^ (s * j') := ⟨j, hj, rfl⟩
  rw [dite_eq_left hex]
  have heq : s * j = s * hex.choose :=
    Nat.pow_right_injective (by decide : 2 ≤ 4) hex.choose_spec.2
  rw [← Nat.mul_left_cancel hs heq]

/-- Coefficient vanishing of `IsEntire.lacunarySeries` outside the lacunary support. -/
theorem IsEntire.coeff_lacunarySeries_of_not_exists {R : Type*} [CommRing R] (c : R) (s n : ℕ)
    (hn : ¬ ∃ j : ℕ, 1 ≤ j ∧ n = 4 ^ (s * j)) :
    coeff n (IsEntire.lacunarySeries c s) = 0 := by
  classical
  rw [lacunarySeries, coeff_mk, dite_eq_right hn]

/-- For `‖c‖ < 1` and `1 ≤ s`, the super-lacunary series `IsEntire.lacunarySeries c s` is entire. -/
theorem IsEntire.isEntire_lacunarySeries {K : Type*} [NormedField K] {c : K} (hc1 : ‖c‖ < 1)
    {s : ℕ} (hs : 1 ≤ s) : (IsEntire.lacunarySeries c s).IsEntire := by
  by_cases hc0 : c = 0
  · subst hc0
    have heq0 : IsEntire.lacunarySeries (0 : K) s = 0 := by
      ext n; classical
      by_cases h : ∃ j : ℕ, 1 ≤ j ∧ n = 4 ^ (s * j)
      · obtain ⟨j, hj1, rfl⟩ := h
        rw [coeff_lacunarySeries_pow 0 hs hj1, map_zero,
          zero_pow (Nat.mul_ne_zero (by omega) (by positivity))]
      · rw [coeff_lacunarySeries_of_not_exists 0 s n h, map_zero]
    exact heq0 ▸ isEntire_zero
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  set q : ℝ := ‖c‖⁻¹
  have hq1 : 1 < q := (one_lt_inv₀ hc_pos).mpr hc1
  refine isEntire_iff_forall_pos.mpr fun r hr ↦ (isRestricted_iff' r _).mpr ?_
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt r hq1
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc1)
  filter_upwards [eventually_gt_atTop (4 ^ (s * M))] with n hn
  classical
  by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ n = 4 ^ (s * j)
  · obtain ⟨j, hj1, rfl⟩ := hex
    have hjM : M + 1 ≤ j := by
      by_contra! hle
      have : 4 ^ (s * j) ≤ 4 ^ (s * M) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left s (Nat.lt_succ_iff.mp hle))
      omega
    rw [coeff_lacunarySeries_pow c hs hj1, norm_pow]
    have hbase : ‖c‖ ^ (2 * j) * r ≤ ‖c‖ := by
      calc ‖c‖ ^ (2 * j) * r ≤ ‖c‖ ^ (2 * (M + 1)) * q ^ M :=
            mul_le_mul (pow_le_pow_of_le_one hc_pos.le hc1.le (by omega))
              hM.le hr.le (by positivity)
        _ = (‖c‖ * q) ^ M * ‖c‖ ^ (M + 1) * ‖c‖ := by ring
        _ ≤ 1 ^ M * 1 * ‖c‖ := by
            rw [mul_inv_cancel₀ hc_pos.ne']
            gcongr; exact pow_le_one₀ hc_pos.le hc1.le
        _ = ‖c‖ := by ring
    calc ‖c‖ ^ (2 * j * 4 ^ (s * j)) * r ^ 4 ^ (s * j)
        = (‖c‖ ^ (2 * j) * r) ^ 4 ^ (s * j) := by rw [mul_pow, ← pow_mul]
      _ ≤ ‖c‖ ^ 4 ^ (s * j) := pow_le_pow_left₀ (by positivity) hbase _
  · rw [coeff_lacunarySeries_of_not_exists c s n hex, norm_zero, zero_mul]
    exact pow_nonneg hc_pos.le n

/-- Exact Gauss norm of `IsEntire.lacunarySeries c s` at the radius `‖c‖⁻¹ ^ (2 * M + 1)` for
`0 < ‖c‖ < 1`, `1 ≤ s`, and `1 ≤ M`: it equals `‖c‖⁻¹ ^ (4 ^ (s * M))`. -/
private lemma gaussNorm_lacunarySeries {K : Type*} [NormedField K] {c : K} (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) {s M : ℕ} (hs : 1 ≤ s) (hM : 1 ≤ M) :
    (IsEntire.lacunarySeries c s).gaussNorm norm (‖c‖⁻¹ ^ (2 * M + 1)) =
      ‖c‖⁻¹ ^ (4 ^ (s * M)) := by
  set q : ℝ := ‖c‖⁻¹
  have hq_pos : 0 < q := inv_pos.mpr hc0
  have hq1 : 1 < q := (one_lt_inv₀ hc0).mpr hc1
  have hcq : ‖c‖ * q = 1 := mul_inv_cancel₀ hc0.ne'
  set d₀ := 4 ^ (s * M)
  have hd₀_val : ‖(IsEntire.lacunarySeries c s).coeff d₀‖ * (q ^ (2 * M + 1)) ^ d₀ = q ^ d₀ := by
    rw [IsEntire.coeff_lacunarySeries_pow c hs hM, norm_pow]
    calc ‖c‖ ^ (2 * M * d₀) * (q ^ (2 * M + 1)) ^ d₀
        = ((‖c‖ * q) ^ (2 * M) * q) ^ d₀ := by ring
      _ = q ^ d₀ := by rw [hcq, one_pow, one_mul]
  rw [gaussNorm_eq_of_forall_le (s := d₀) fun n ↦ ?_]
  · exact hd₀_val
  · rw [hd₀_val]
    classical
    by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ n = 4 ^ (s * j)
    · obtain ⟨j, hj1, rfl⟩ := hex
      rcases lt_trichotomy j M with hjM | hj_eq | hjM
      · rw [IsEntire.coeff_lacunarySeries_pow c hs hj1, norm_pow]
        set k := M - j
        have hk1 : 1 ≤ k := by omega
        have hj_add : j + k = M := Nat.add_sub_of_le hjM.le
        have hbase_eq : ‖c‖ ^ (2 * j) * q ^ (2 * M + 1) = q ^ (2 * k + 1) := by
          rw [← hj_add]
          calc ‖c‖ ^ (2 * j) * q ^ (2 * (j + k) + 1)
              = (‖c‖ * q) ^ (2 * j) * q ^ (2 * k + 1) := by ring
            _ = q ^ (2 * k + 1) := by rw [hcq, one_pow, one_mul]
        calc ‖c‖ ^ (2 * j * 4 ^ (s * j)) * (q ^ (2 * M + 1)) ^ 4 ^ (s * j)
            = (‖c‖ ^ (2 * j) * q ^ (2 * M + 1)) ^ 4 ^ (s * j) := by rw [mul_pow, pow_mul ‖c‖]
          _ = q ^ ((2 * k + 1) * 4 ^ (s * j)) := by rw [hbase_eq, ← pow_mul]
          _ ≤ q ^ d₀ := pow_le_pow_right₀ hq1.le <| by
              calc (2 * k + 1) * 4 ^ (s * j)
                  ≤ 4 ^ (s * k) * 4 ^ (s * j) :=
                    Nat.mul_le_mul_right _ (two_mul_add_one_lt_four_pow hs hk1).le
                _ = 4 ^ (s * M) := by rw [← pow_add, ← Nat.mul_add, add_comm k j, hj_add]
      · rw [hj_eq]; exact hd₀_val.le
      · rw [IsEntire.coeff_lacunarySeries_pow c hs hj1, norm_pow]
        set t := j - (M + 1)
        have hbase_le : ‖c‖ ^ (2 * j) * q ^ (2 * M + 1) ≤ 1 := by
          rw [show j = M + 1 + t by omega]
          calc ‖c‖ ^ (2 * (M + 1 + t)) * q ^ (2 * M + 1)
              = (‖c‖ * q) ^ (2 * M + 1) * ‖c‖ ^ (2 * t + 1) := by ring
            _ = ‖c‖ ^ (2 * t + 1) := by rw [hcq, one_pow, one_mul]
            _ ≤ 1 := pow_le_one₀ hc0.le hc1.le
        calc ‖c‖ ^ (2 * j * 4 ^ (s * j)) * (q ^ (2 * M + 1)) ^ 4 ^ (s * j)
            = (‖c‖ ^ (2 * j) * q ^ (2 * M + 1)) ^ 4 ^ (s * j) := by rw [mul_pow, pow_mul ‖c‖]
          _ ≤ 1 ^ 4 ^ (s * j) := pow_le_pow_left₀ (by positivity) hbase_le _
          _ ≤ q ^ d₀ := by rw [one_pow]; exact one_le_pow₀ hq1.le
    · rw [IsEntire.coeff_lacunarySeries_of_not_exists c s n hex, norm_zero, zero_mul]
      exact pow_nonneg hq_pos.le d₀

/-- Over an ultrametric normed field `K`, for any `c : K` with `0 < ‖c‖ < 1` and any `m : ℕ`, the
`m` super-lacunary entire series `i ↦ IsEntire.lacunarySeries c (i.1 + 1)` are algebraically
independent over `K` inside `IsEntire.subring K`. -/
theorem IsEntire.algebraicIndependent_lacunarySeries_subring {K : Type*} [NormedField K]
    [IsUltrametricDist K] {c : K} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (m : ℕ) :
    AlgebraicIndependent K (fun i : Fin m ↦
      (⟨IsEntire.lacunarySeries c (i.1 + 1),
        _root_.PowerSeries.IsEntire.mem_subring.mpr
          (IsEntire.isEntire_lacunarySeries hc1 (Nat.succ_pos i.1))⟩ :
            _root_.PowerSeries.IsEntire.subring K)) := by
  set F : Fin m → _root_.PowerSeries.IsEntire.subring K := fun i ↦
    ⟨IsEntire.lacunarySeries c (i.1 + 1),
      _root_.PowerSeries.IsEntire.mem_subring.mpr
        (IsEntire.isEntire_lacunarySeries hc1 (Nat.succ_pos i.1))⟩
  rw [algebraicIndependent_iff]
  intro P hP0
  by_contra hPne
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
  set q : ℝ := ‖c‖⁻¹
  have hq_pos : 0 < q := inv_pos.mpr hc0
  have hq1 : 1 < q := (one_lt_inv₀ hc0).mpr hc1
  set D : ℕ := P.support.sup fun β ↦ ∑ i : Fin m, β i
  obtain ⟨α_min, hα_min_mem, hα_min⟩ := P.support.exists_min_image (fun α ↦ ‖P.coeff α‖) hsupp_ne
  obtain ⟨β_max, _, hβ_max⟩ := P.support.exists_max_image (fun β ↦ ‖P.coeff β‖) hsupp_ne
  have hμ_pos : 0 < ‖P.coeff α_min‖ :=
    norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hα_min_mem)
  obtain ⟨M₁, hM₁⟩ := pow_unbounded_of_one_lt (‖P.coeff β_max‖ / ‖P.coeff α_min‖) hq1
  set M : ℕ := max 1 (max (D + 1) M₁)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_geD : D + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_geM1 : M₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_lt4M : M < 4 ^ M := Nat.lt_pow_self (by decide : 1 < 4)
  have hcoord_lt {β : Fin m →₀ ℕ} (hβ : β ∈ P.support) (i : Fin m) : β i < 4 ^ M := by
    have hi_le : β i ≤ ∑ j : Fin m, β j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (β j)) (Finset.mem_univ i)
    have hsum_le : ∑ j : Fin m, β j ≤ D :=
      Finset.le_sup (f := fun γ : Fin m →₀ ℕ ↦ ∑ j : Fin m, γ j) hβ
    omega
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := P.support.exists_max_image (baseEval (4 ^ M)) hsupp_ne
  set r : ℝ := q ^ (2 * M + 1)
  have hr_pos : 0 < r := pow_pos hq_pos _
  let : Fact (0 < r) := ⟨hr_pos⟩
  let r' : Set.Ioi (0 : ℝ) := ⟨r, Set.mem_Ioi.mpr hr_pos⟩
  let ρ : _root_.PowerSeries.IsEntire.subring K →ₐ[K] IsRestricted.subring (R := K) r :=
    { toRingHom := TauCeti.PowerSeries.IsEntire.restrict r'
      commutes' := fun a ↦ by
        apply Subtype.ext
        change ((TauCeti.PowerSeries.IsEntire.restrict r'
          (algebraMap K (_root_.PowerSeries.IsEntire.subring K) a) :
            IsRestricted.subring (R := K) r) : K⟦X⟧) = _
        rw [TauCeti.PowerSeries.IsEntire.coe_restrict, IsEntire.coe_algebraMap_subring,
          coe_algebraMap_isRestrictedSubring] }
  have hρ_zero : ρ (MvPolynomial.aeval F P) = 0 := by rw [hP0, map_zero]
  let term : (Fin m →₀ ℕ) → IsRestricted.subring (R := K) r := fun β ↦
    algebraMap K _ (P.coeff β) * ∏ i : Fin m, (ρ (F i)) ^ (β i)
  have hρ_expand : ρ (MvPolynomial.aeval F P) = ∑ β ∈ P.support, term β := by
    have hcomp : MvPolynomial.aeval (ρ ∘ F) = ρ.comp (MvPolynomial.aeval F) := by ext; simp
    rw [← AlgHom.comp_apply, ← hcomp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun β _ ↦ congrArg (algebraMap K _ (P.coeff β) * ·) ?_
    exact Finset.prod_subset (Finset.subset_univ β.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hterm_norm (β : Fin m →₀ ℕ) :
      ‖term β‖ = ‖P.coeff β‖ * q ^ (4 ^ M * baseEval (4 ^ M) β) := by
    have hFi_norm (i : Fin m) : ‖ρ (F i)‖ = q ^ (4 ^ ((i.1 + 1) * M)) := by
      rw [TauCeti.PowerSeries.norm_eq_gaussNorm]
      change (TauCeti.PowerSeries.IsEntire.restrict r' (F i) : K⟦X⟧).gaussNorm norm r = _
      rw [TauCeti.PowerSeries.IsEntire.coe_restrict]
      exact gaussNorm_lacunarySeries hc0 hc1 (Nat.succ_pos i.1) hM_ge1
    have halg_eq : algebraMap K (IsRestricted.subring (R := K) r) (P.coeff β) =
        ⟨C (P.coeff β), isRestricted_C r _⟩ := Subtype.ext (by simp)
    rw [
      show term β = algebraMap K _ (P.coeff β) * ∏ i : Fin m, (ρ (F i)) ^ (β i) from rfl,
      halg_eq, norm_mul, TauCeti.PowerSeries.norm_C, norm_prod]
    congr 1
    calc ∏ i : Fin m, ‖ρ (F i) ^ β i‖
        = ∏ i : Fin m, q ^ (β i * (4 ^ M * (4 ^ M) ^ i.1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [norm_pow, hFi_norm i, ← pow_mul]
          congr 1
          rw [Nat.add_mul, one_mul, pow_add, pow_mul']
          ring
      _ = q ^ (∑ i : Fin m, β i * (4 ^ M * (4 ^ M) ^ i.1)) :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin m ↦ β i * (4 ^ M * (4 ^ M) ^ i.1)) q
      _ = q ^ (4 ^ M * baseEval (4 ^ M) β) := by
          congr 1
          simp only [baseEval, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdom (β : Fin m →₀ ℕ) (hβ : β ∈ P.support) (hβne : β ≠ α₀) :
      ‖term β‖ < ‖term α₀‖ := by
    rw [hterm_norm β, hterm_norm α₀]
    have hlt_eval : baseEval (4 ^ M) β < baseEval (4 ^ M) α₀ :=
      lt_of_le_of_ne (hα₀_max β hβ) fun heq ↦
        hβne (baseEval_eq_iff (hcoord_lt hβ) (hcoord_lt hα₀_mem) heq)
    have hexp_le : 4 ^ M + 4 ^ M * baseEval (4 ^ M) β ≤ 4 ^ M * baseEval (4 ^ M) α₀ := by
      have h1 : baseEval (4 ^ M) β + 1 ≤ baseEval (4 ^ M) α₀ := hlt_eval
      calc 4 ^ M + 4 ^ M * baseEval (4 ^ M) β = 4 ^ M * (baseEval (4 ^ M) β + 1) := by ring
        _ ≤ 4 ^ M * baseEval (4 ^ M) α₀ := Nat.mul_le_mul_left _ h1
    have hcoeff_lt : ‖P.coeff β‖ < ‖P.coeff α₀‖ * q ^ (4 ^ M) := by
      have h1 : ‖P.coeff β_max‖ < q ^ M₁ * ‖P.coeff α_min‖ := (div_lt_iff₀ hμ_pos).mp hM₁
      have h2 : q ^ M₁ ≤ q ^ (4 ^ M) := pow_le_pow_right₀ hq1.le (hM_geM1.trans hM_lt4M.le)
      have hratio : ‖P.coeff β_max‖ < ‖P.coeff α_min‖ * q ^ (4 ^ M) := by nlinarith
      exact (hβ_max β hβ).trans_lt (hratio.trans_le
        (mul_le_mul_of_nonneg_right (hα_min α₀ hα₀_mem) (by positivity)))
    calc ‖P.coeff β‖ * q ^ (4 ^ M * baseEval (4 ^ M) β)
        < (‖P.coeff α₀‖ * q ^ (4 ^ M)) * q ^ (4 ^ M * baseEval (4 ^ M) β) :=
          mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hq_pos _)
      _ = ‖P.coeff α₀‖ * q ^ (4 ^ M + 4 ^ M * baseEval (4 ^ M) β) := by rw [mul_assoc, ← pow_add]
      _ ≤ ‖P.coeff α₀‖ * q ^ (4 ^ M * baseEval (4 ^ M) α₀) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le hexp_le) (norm_nonneg _)
  have hsum_norm : ‖ρ (MvPolynomial.aeval F P)‖ = ‖term α₀‖ := by
    rw [hρ_expand]
    exact IsUltrametricDist.isNonarchimedean_norm.apply_sum_eq_of_lt _ norm_neg hα₀_mem hdom
  rw [hρ_zero, norm_zero, hterm_norm α₀] at hsum_norm
  have hpos : 0 < ‖P.coeff α₀‖ * q ^ (4 ^ M * baseEval (4 ^ M) α₀) :=
    mul_pos (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hα₀_mem)) (pow_pos hq_pos _)
  linarith

/-- Over a complete nontrivially normed ultrametric field `K`, for any `c : K` with `0 < ‖c‖ < 1`
and any `m : ℕ`, the evaluation functions `z ↦ (IsEntire.lacunarySeries c (i.1 + 1)).evalAt z`
(`i : Fin m`) are algebraically independent over `K` in `K → K`. -/
theorem IsEntire.algebraicIndependent_evalAt_lacunarySeries {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {c : K}
    (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (m : ℕ) :
    AlgebraicIndependent K
      (fun (i : Fin m) (z : K) ↦ (IsEntire.lacunarySeries c (i.1 + 1)).evalAt z) := by
  set F : Fin m → _root_.PowerSeries.IsEntire.subring K := fun i ↦
    ⟨IsEntire.lacunarySeries c (i.1 + 1),
      _root_.PowerSeries.IsEntire.mem_subring.mpr
        (IsEntire.isEntire_lacunarySeries hc1 (Nat.succ_pos i.1))⟩
  have hind : AlgebraicIndependent K F :=
    IsEntire.algebraicIndependent_lacunarySeries_subring hc0 hc1 m
  have heq : (IsEntire.evalFunAlgHom K ∘ F) =
      fun (i : Fin m) (z : K) ↦ (IsEntire.lacunarySeries c (i.1 + 1)).evalAt z :=
    funext fun i ↦ funext fun z ↦ IsEntire.evalFunAlgHom_apply (F i) z
  exact heq ▸ hind.map (IsEntire.evalFunAlgHom_injective (K := K)).injOn

/-- Over any complete nontrivially valued ultrametric normed field `K` and for any `m : ℕ`, there
exist `m` entire power series `f : Fin m → PowerSeries K` that are algebraically independent over
`K` both in `_root_.PowerSeries.IsEntire.subring K` and as `K`-valued functions
`z ↦ (f i).evalAt z`. -/
theorem IsEntire.exists_algebraicIndependent (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (m : ℕ) :
    ∃ (f : Fin m → PowerSeries K) (hf : ∀ i, (f i).IsEntire),
      AlgebraicIndependent K
        (fun i ↦ (⟨f i, _root_.PowerSeries.IsEntire.mem_subring.mpr (hf i)⟩ :
          _root_.PowerSeries.IsEntire.subring K)) ∧
      AlgebraicIndependent K (fun i (z : K) ↦ (f i).evalAt z) := by
  obtain ⟨x, hx1⟩ := NormedField.exists_one_lt_norm K
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx1
  set c : K := x⁻¹
  have hc0 : 0 < ‖c‖ := by rw [norm_inv]; exact inv_pos.mpr hx0
  have hc1 : ‖c‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx1
  exact ⟨fun i ↦ IsEntire.lacunarySeries c (i.1 + 1),
    fun i ↦ IsEntire.isEntire_lacunarySeries hc1 (Nat.succ_pos i.1),
    IsEntire.algebraicIndependent_lacunarySeries_subring hc0 hc1 m,
    IsEntire.algebraicIndependent_evalAt_lacunarySeries hc0 hc1 m⟩

end AlgIndep

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive zero-free entire witness over `ℚ_[2]`: `C (1 : ℚ_[2])` is entire and vanishes nowhere
on `ℚ_[2]`. -/
theorem isEntire_C_one_padicTwo_and_forall_evalAt_ne_zero :
    (C (1 : ℚ_[2])).IsEntire ∧ ∀ z : ℚ_[2], (C (1 : ℚ_[2])).evalAt z ≠ 0 :=
  ⟨isEntire_C 1, fun z ↦ by simp⟩

/-- Intended-domain witness for the non-Archimedean Picard theorem over `ℂ_[2]`: `C (1 : ℂ_[2])` is
entire and zero-free on `ℂ_[2]` and equals a nonzero constant series. -/
private theorem picard_padicComplexTwo_witness :
    (C (1 : ℂ_[2])).IsEntire ∧ (∀ z : ℂ_[2], (C (1 : ℂ_[2])).evalAt z ≠ 0) ∧
      ∃ c : ℂ_[2], c ≠ 0 ∧ (C (1 : ℂ_[2]) : PowerSeries ℂ_[2]) = C c := by
  have hf : (C (1 : ℂ_[2])).IsEntire := isEntire_C 1
  have hnz : ∀ z : ℂ_[2], (C (1 : ℂ_[2])).evalAt z ≠ 0 := fun z ↦ by simp
  exact ⟨hf, hnz, IsEntire.exists_eq_C_of_forall_evalAt_ne_zero hf hnz⟩

/-- Negative sharpness witness over `ℚ_[2]`: `X - C 1` is entire, vanishes at `1 : ℚ_[2]`, and is
not equal to any constant series `C c`. -/
private theorem isEntire_X_sub_C_one_padicTwo_witness :
    (X - C (1 : ℚ_[2])).IsEntire ∧ (X - C (1 : ℚ_[2])).evalAt (1 : ℚ_[2]) = 0 ∧
      ∀ c : ℚ_[2], (X - C (1 : ℚ_[2]) : PowerSeries ℚ_[2]) ≠ C c := by
  refine ⟨isEntire_X.sub (isEntire_C 1), by rw [evalAt_X_sub_C]; simp, fun c heq ↦ ?_⟩
  have h1 := congrArg (coeff 1) heq
  simp at h1

/-- Common-zero factorization witness over `ℂ_[2]`: the pair `![X * (X - C 1), X * (X - C 2)]` of
entire series has a common zero at `0` and factors into a common entire divisor `H` (vanishing at
`0`) times a common-zero-free pair `g : Fin 2 → PowerSeries ℂ_[2]`. -/
private theorem commonZeroFactor_padicComplexTwo_witness :
    let G : Fin 2 → PowerSeries ℂ_[2] :=
      ![X * (X - C (1 : ℂ_[2])), X * (X - C (2 : ℂ_[2]))]
    (∀ i, (G i).IsEntire) ∧ (∃ i, G i ≠ 0) ∧ (∀ i, (G i).evalAt (0 : ℂ_[2]) = 0) ∧
      ∃ (H : PowerSeries ℂ_[2]) (g : Fin 2 → PowerSeries ℂ_[2]),
        H.IsEntire ∧ H.evalAt (0 : ℂ_[2]) = 0 ∧ (∀ i, (g i).IsEntire) ∧
          (∀ i, G i = H * g i) ∧ ∀ z : ℂ_[2], ∃ i, (g i).evalAt z ≠ 0 := by
  intro G
  have hG : ∀ i, (G i).IsEntire := fun i ↦ by
    fin_cases i <;> exact isEntire_X.mul (isEntire_X.sub (isEntire_C _))
  have hne : ∃ i, G i ≠ 0 := ⟨0, mul_ne_zero X_ne_zero fun h ↦ by
    have hc1 := congrArg (coeff 1) h
    simp at hc1⟩
  have hzero : ∀ i, (G i).evalAt (0 : ℂ_[2]) = 0 := fun i ↦ by
    fin_cases i <;> simp [G, isEntire_X.evalAt_mul (isEntire_X.sub (isEntire_C _))]
  obtain ⟨H, g, hH, hg, hGH, hgnz⟩ := IsEntire.exists_mul_forall_exists_evalAt_ne_zero hG hne
  refine ⟨hG, hne, hzero, H, g, hH, ?_, hg, hGH, hgnz⟩
  obtain ⟨i₀, hi₀⟩ := hgnz 0
  have h0 := hzero i₀
  rw [hGH i₀, hH.evalAt_mul (hg i₀)] at h0
  exact (mul_eq_zero.mp h0).resolve_right hi₀

/-- Characteristic-`2` Frobenius iteration sharpness witness: the indeterminate `X` in
`PowerSeries (ZMod 2)` is not a `(2 ^ k)`-th power for any `k ≥ 1`. -/
theorem not_exists_eq_pow_two_pow_X_zmodTwo {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ g : PowerSeries (ZMod 2), (X : PowerSeries (ZMod 2)) = g ^ (2 ^ k) := by
  rintro ⟨g, hg⟩
  have h1 := congrArg (coeff 1) hg
  have hlt : 1 < 2 ^ k := (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hk)
  rw [coeff_X, ite_eq_left rfl, coeff_pow_char_pow_of_not_dvd (p := 2) g k
    (Nat.not_dvd_of_pos_of_lt Nat.one_pos hlt)] at h1
  exact one_ne_zero h1

/-- Concrete algebraic independence witness over `ℚ_[2]`: there exist two entire power series over
`ℚ_[2]` that are algebraically independent over `ℚ_[2]` both in
`_root_.PowerSeries.IsEntire.subring ℚ_[2]` and as `ℚ_[2]`-valued functions on `ℚ_[2]`. -/
private theorem algebraicIndependent_padicTwo_witness :
    ∃ (f : Fin 2 → PowerSeries ℚ_[2]) (hf : ∀ i, (f i).IsEntire),
      AlgebraicIndependent ℚ_[2]
        (fun i ↦ (⟨f i, _root_.PowerSeries.IsEntire.mem_subring.mpr (hf i)⟩ :
          _root_.PowerSeries.IsEntire.subring ℚ_[2])) ∧
      AlgebraicIndependent ℚ_[2] (fun i (z : ℚ_[2]) ↦ (f i).evalAt z) :=
  IsEntire.exists_algebraicIndependent ℚ_[2] 2

end Witnesses

end PaperLib.PowerSeries
