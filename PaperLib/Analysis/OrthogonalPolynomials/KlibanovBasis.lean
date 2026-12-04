module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Klibanov Exponential-Monomial Orthonormal Basis in `L²(a, b)`

Constructs Klibanov's exponential-monomial orthonormal basis
`ψ_n(θ) = P_n(θ) exp(θ - (a + b)/2)` on a bounded open interval `(a, b)` (`a < b`), where `P_n`
is obtained by applying the Gram–Schmidt orthonormalization process to the shifted monomials
`(X - (a + b)/2)^n` in `L²((a, b), exp(2(θ - (a + b)/2)) dθ)`.

Establishes exact polynomial degrees (`deg P_n = n`), interval orthonormality of both `{P_n}` and
`{ψ_n}`, `C^∞` regularity and the derivative identity
`ψ_n'(θ) = (P_n'(θ) + P_n(θ)) exp(θ - (a + b)/2)`, completeness as a `HilbertBasis` of
`MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo a b))` for any `[RCLike 𝕜]`, and
the upper-triangular unit-determinant property (`det S = 1`) of the finite-dimensional `N × N`
derivative Gram matrix `S_{m, n} = ∫_a^b ψ_m(θ) ψ_n'(θ) dθ`.

## Main declarations

* `Polynomial.klibanovMidpoint`, `Polynomial.klibanovMidpoint_def`,
  `Polynomial.klibanovWeight`, `Polynomial.klibanovWeight_def`, `Polynomial.klibanovWeight_pos`,
  `Polynomial.klibanovWeightMeasure`, `Polynomial.klibanovWeightMeasure_def`.
* `Polynomial.klibanovBasisPoly`, `Polynomial.degree_klibanovBasisPoly`,
  `Polynomial.natDegree_klibanovBasisPoly`, `Polynomial.intervalIntegral_klibanovBasisPoly_mul_exp`.
* `Polynomial.klibanovBasisFun`, `Polynomial.klibanovBasisFun_def`,
  `Polynomial.contDiff_klibanovBasisFun`, `Polynomial.hasDerivAt_klibanovBasisFun`,
  `Polynomial.deriv_klibanovBasisFun`, `Polynomial.intervalIntegral_klibanovBasisFun_mul`,
  `Polynomial.klibanovHilbertBasis`, `Polynomial.coeFn_klibanovHilbertBasis`.
* `Polynomial.klibanovDerivEntry`, `Polynomial.klibanovDerivEntry_def`,
  `Polynomial.klibanovDerivEntry_self`, `Polynomial.klibanovDerivEntry_of_lt`,
  `Polynomial.klibanovDerivMatrix`, `Polynomial.klibanovDerivMatrix_def`,
  `Polynomial.klibanovDerivMatrix_apply`, `Polynomial.klibanovDerivMatrix_eq_zero_of_lt`,
  `Polynomial.klibanovDerivMatrix_diag`, `Polynomial.det_klibanovDerivMatrix_eq_one`,
  `Polynomial.isUnit_det_klibanovDerivMatrix`.
* `Polynomial.klibanovDerivMatrix_twoPi_witness`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Nat

namespace Polynomial

section WeightAndMeasure

/-- Midpoint `(a + b) / 2` of the interval `(a, b)`. -/
@[expose] def klibanovMidpoint (a b : ℝ) : ℝ :=
  (a + b) / 2

/-- Definitional expansion of `klibanovMidpoint`. -/
theorem klibanovMidpoint_def (a b : ℝ) :
    klibanovMidpoint a b = (a + b) / 2 :=
  rfl

/-- Klibanov exponential weight `θ ↦ exp(2 * (θ - (a + b) / 2))` on `(a, b)`. -/
@[expose] def klibanovWeight (a b θ : ℝ) : ℝ :=
  Real.exp (2 * (θ - klibanovMidpoint a b))

/-- Definitional expansion of `klibanovWeight`. -/
theorem klibanovWeight_def (a b θ : ℝ) :
    klibanovWeight a b θ = Real.exp (2 * (θ - klibanovMidpoint a b)) :=
  rfl

/-- Strict positivity of `klibanovWeight a b θ` for all `a, b, θ : ℝ`. -/
theorem klibanovWeight_pos (a b θ : ℝ) :
    0 < klibanovWeight a b θ :=
  Real.exp_pos _

/-- Weighted Lebesgue measure `(volume.restrict (Ioo a b)).withDensity` with weight
`klibanovWeight a b`. -/
@[expose] def klibanovWeightMeasure (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo a b)).withDensity (fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ))

/-- Definitional expansion of `klibanovWeightMeasure`. -/
theorem klibanovWeightMeasure_def (a b : ℝ) :
    klibanovWeightMeasure a b =
      (volume.restrict (Ioo a b)).withDensity (fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ)) :=
  rfl

private lemma continuous_klibanovWeight (a b : ℝ) : Continuous (klibanovWeight a b) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))

private lemma measurable_klibanovWeight (a b : ℝ) : Measurable (klibanovWeight a b) :=
  (continuous_klibanovWeight a b).measurable

private lemma integrable_of_continuous_klibanovWeightMeasure (a b : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Integrable f (klibanovWeightMeasure a b) := by
  rw [klibanovWeightMeasure_def,
    integrable_withDensity_iff (measurable_klibanovWeight a b).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcont : Continuous fun θ : ℝ ↦ klibanovWeight a b θ * f θ :=
    (continuous_klibanovWeight a b).mul hf
  have hint : IntegrableOn (fun θ : ℝ ↦ klibanovWeight a b θ * f θ) (Ioo a b) volume :=
    (hcont.integrableOn_Icc (μ := volume) (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  refine hint.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
  rw [ENNReal.toReal_ofReal (klibanovWeight_pos a b θ).le, mul_comm]

private lemma exp_moment_klibanovWeightMeasure (a b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun θ : ℝ ↦ Real.exp (c * |θ|))
      ((volume.restrict (Ioo a b)).withDensity
        fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ)) :=
  ⟨1, one_pos, (klibanovWeightMeasure_def a b) ▸
    integrable_of_continuous_klibanovWeightMeasure a b
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))⟩

private lemma ae_klibanovWeightMeasure_iff_ae_Ioo (a b : ℝ) {p : ℝ → Prop} :
    (∀ᵐ θ ∂(klibanovWeightMeasure a b), p θ) ↔
      ∀ᵐ θ ∂(volume.restrict (Ioo a b)), p θ := by
  rw [klibanovWeightMeasure_def,
    ae_withDensity_iff (measurable_klibanovWeight a b).ennreal_ofReal]
  constructor
  · intro h
    filter_upwards [h] with θ hθ
    exact hθ (ENNReal.ofReal_pos.mpr (klibanovWeight_pos a b θ)).ne'
  · intro h
    filter_upwards [h] with θ hθ _
    exact hθ

end WeightAndMeasure

section OrthogonalPolynomials

private def klibanovShiftedMonomial (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  (X - C (klibanovMidpoint a b)) ^ n

private lemma monic_klibanovShiftedMonomial (a b : ℝ) (n : ℕ) :
    (klibanovShiftedMonomial a b n).Monic :=
  (monic_X_sub_C (klibanovMidpoint a b)).pow n

private lemma degree_klibanovShiftedMonomial (a b : ℝ) (n : ℕ) :
    (klibanovShiftedMonomial a b n).degree = (n : WithBot ℕ) := by
  have hm := monic_klibanovShiftedMonomial a b n
  have hnat : (klibanovShiftedMonomial a b n).natDegree = n := by
    simp [klibanovShiftedMonomial]
  rw [degree_eq_natDegree hm.ne_zero, hnat]

private lemma memLp_eval_klibanovWeightMeasure (a b : ℝ) (p : Polynomial ℝ) :
    MemLp p.eval 2 (klibanovWeightMeasure a b) := by
  have h := TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ)
    (exp_moment_klibanovWeightMeasure a b) p
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, ← klibanovWeightMeasure_def] using h

private noncomputable def toLpKlibanov (a b : ℝ) :
    Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 (klibanovWeightMeasure a b) where
  toFun p := (memLp_eval_klibanovWeightMeasure a b p).toLp p.eval
  map_add' p q := by
    have hev : (p + q).eval = p.eval + q.eval := by ext θ; simp only [eval_add, Pi.add_apply]
    simp_rw [hev]
    exact MemLp.toLp_add (memLp_eval_klibanovWeightMeasure a b p)
      (memLp_eval_klibanovWeightMeasure a b q)
  map_smul' r p := by
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [(memLp_eval_klibanovWeightMeasure a b (r • p)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_eval_klibanovWeightMeasure a b p).toLp p.eval),
      (memLp_eval_klibanovWeightMeasure a b p).coeFn_toLp] with θ h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, eval_smul]

private lemma toLpKlibanov_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (toLpKlibanov a b) := by
  rw [injective_iff_map_eq_zero' (toLpKlibanov a b)]
  intro p
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ map_zero _⟩
  have hae : p.eval =ᵐ[klibanovWeightMeasure a b] 0 :=
    (memLp_eval_klibanovWeightMeasure a b p).coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hp)
  have haeIoo : ∀ᵐ θ ∂(volume.restrict (Ioo a b)), p.eval θ = 0 :=
    (ae_klibanovWeightMeasure_iff_ae_Ioo a b).mp hae
  have hzero : ∀ θ ∈ Ioo a b, p.eval θ = 0 := by
    have hopen : IsOpen {θ ∈ Ioo a b | p.eval θ ≠ 0} :=
      isOpen_Ioo.inter (isOpen_ne_fun p.continuous continuous_const)
    have hmeas : volume {θ ∈ Ioo a b | p.eval θ ≠ 0} = 0 := by
      rw [ae_iff] at haeIoo
      rw [Measure.restrict_apply' measurableSet_Ioo] at haeIoo
      rwa [Set.inter_comm] at haeIoo
    have hemp : {θ ∈ Ioo a b | p.eval θ ≠ 0} = ∅ :=
      (hopen.measure_eq_zero_iff volume).mp hmeas
    intro θ hθ
    by_contra hne
    have hmem : θ ∈ ({θ ∈ Ioo a b | p.eval θ ≠ 0} : Set ℝ) := ⟨hθ, hne⟩
    rw [hemp] at hmem
    exact hmem
  exact eq_zero_of_infinite_isRoot p ((Ioo_infinite hab).mono fun θ hθ ↦ hzero θ hθ)

private lemma linearIndependent_toLpKlibanov_shiftedMonomial {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (fun n ↦ toLpKlibanov a b (klibanovShiftedMonomial a b n)) := by
  let S : Polynomial.Sequence ℝ :=
    ⟨klibanovShiftedMonomial a b, degree_klibanovShiftedMonomial a b⟩
  exact S.linearIndependent.map' (toLpKlibanov a b)
    (LinearMap.ker_eq_bot.mpr (toLpKlibanov_injective hab))

private noncomputable def klibanovUnnormedPoly (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  klibanovShiftedMonomial a b n -
    ∑ i ∈ (Finset.Iio n).attach,
      (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i.1))
          (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
        ‖toLpKlibanov a b (klibanovUnnormedPoly a b i.1)‖ ^ 2) •
      klibanovUnnormedPoly a b i.1
termination_by n
decreasing_by exact Finset.mem_Iio.mp i.2

private lemma toLpKlibanov_klibanovUnnormedPoly (a b : ℝ) (n : ℕ) :
    toLpKlibanov a b (klibanovUnnormedPoly a b n) =
      InnerProductSpace.gramSchmidt ℝ
        (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [klibanovUnnormedPoly,
      Finset.sum_attach (Finset.Iio n) fun i ↦
        (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i))
            (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
          ‖toLpKlibanov a b (klibanovUnnormedPoly a b i)‖ ^ 2) •
        klibanovUnnormedPoly a b i,
      map_sub, map_sum]
    have hgs := InnerProductSpace.gramSchmidt_def'' ℝ
      (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k)) n
    have hsub := eq_sub_of_add_eq hgs.symm
    rw [hsub]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_Iio.mp hi
    rw [map_smul, ih i hin, RCLike.ofReal_real_eq_id, id_eq]

private lemma monic_and_degree_klibanovUnnormedPoly (a b : ℝ) (n : ℕ) :
    (klibanovUnnormedPoly a b n).Monic ∧
      (klibanovUnnormedPoly a b n).degree = (n : WithBot ℕ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [klibanovUnnormedPoly,
      Finset.sum_attach (Finset.Iio n) fun i ↦
        (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i))
            (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
          ‖toLpKlibanov a b (klibanovUnnormedPoly a b i)‖ ^ 2) •
        klibanovUnnormedPoly a b i]
    have hlt :
        (∑ i ∈ Finset.Iio n,
          (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i))
              (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
            ‖toLpKlibanov a b (klibanovUnnormedPoly a b i)‖ ^ 2) •
          klibanovUnnormedPoly a b i).degree <
        (klibanovShiftedMonomial a b n).degree := by
      rw [degree_klibanovShiftedMonomial]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
      have hin : i < n := Finset.mem_Iio.mp hi
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [(ih i hin).2]
      exact WithBot.coe_lt_coe.mpr hin
    refine ⟨(monic_klibanovShiftedMonomial a b n).sub_of_left hlt, ?_⟩
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_klibanovShiftedMonomial]

private lemma degree_klibanovUnnormedPoly (a b : ℝ) (n : ℕ) :
    (klibanovUnnormedPoly a b n).degree = (n : WithBot ℕ) :=
  (monic_and_degree_klibanovUnnormedPoly a b n).2

/-- The `n`-th Klibanov orthogonal polynomial on `(a, b)`, obtained by Gram–Schmidt
orthonormalization of `(X - (a + b) / 2)^n` in `L²((a, b), exp(2(θ - (a + b) / 2)) dθ)`. -/
def klibanovBasisPoly (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  (‖toLpKlibanov a b (klibanovUnnormedPoly a b n)‖)⁻¹ • klibanovUnnormedPoly a b n

private lemma toLpKlibanov_klibanovBasisPoly (a b : ℝ) (n : ℕ) :
    toLpKlibanov a b (klibanovBasisPoly a b n) =
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k)) n := by
  unfold klibanovBasisPoly
  rw [map_smul, InnerProductSpace.gramSchmidtNormed,
    toLpKlibanov_klibanovUnnormedPoly, RCLike.ofReal_real_eq_id, id_eq]

/-- Exact degree of `klibanovBasisPoly a b n` in `WithBot ℕ` for `a < b`. -/
theorem degree_klibanovBasisPoly {a b : ℝ} (hab : a < b) (n : ℕ) :
    (klibanovBasisPoly a b n).degree = (n : WithBot ℕ) := by
  have hne : toLpKlibanov a b (klibanovUnnormedPoly a b n) ≠ 0 := by
    rw [toLpKlibanov_klibanovUnnormedPoly]
    exact InnerProductSpace.gramSchmidt_ne_zero n
      (linearIndependent_toLpKlibanov_shiftedMonomial hab)
  have hsc : (‖toLpKlibanov a b (klibanovUnnormedPoly a b n)‖)⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr hne)
  unfold klibanovBasisPoly
  rw [degree_smul_of_smul_regular _ (smul_right_injective ℝ hsc),
    degree_klibanovUnnormedPoly]

/-- Exact natural degree of `klibanovBasisPoly a b n` for `a < b`. -/
theorem natDegree_klibanovBasisPoly {a b : ℝ} (hab : a < b) (n : ℕ) :
    (klibanovBasisPoly a b n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_klibanovBasisPoly hab n)

/-- Weighted interval orthonormality of `klibanovBasisPoly a b` on `(a, b)` for `a < b`:
`∫ θ in a..b, P_m(θ) P_n(θ) exp(2 (θ - (a + b) / 2)) = δ_{m, n}`. -/
theorem intervalIntegral_klibanovBasisPoly_mul_exp {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ θ in a..b,
      (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
        Real.exp (2 * (θ - klibanovMidpoint a b)) =
      if m = n then 1 else 0 := by
  have horth : Orthonormal ℝ
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k))) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal
      (linearIndependent_toLpKlibanov_shiftedMonomial hab)
  have hinner : inner ℝ (toLpKlibanov a b (klibanovBasisPoly a b m))
      (toLpKlibanov a b (klibanovBasisPoly a b n)) = if m = n then 1 else 0 := by
    rw [toLpKlibanov_klibanovBasisPoly, toLpKlibanov_klibanovBasisPoly]
    exact orthonormal_iff_ite.mp horth m n
  rw [MeasureTheory.L2.inner_def] at hinner
  have hae : ∫ θ, inner ℝ (toLpKlibanov a b (klibanovBasisPoly a b m) θ)
      (toLpKlibanov a b (klibanovBasisPoly a b n) θ) ∂(klibanovWeightMeasure a b) =
      ∫ θ, (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ
        ∂(klibanovWeightMeasure a b) := by
    dsimp only [toLpKlibanov, LinearMap.coe_mk, AddHom.coe_mk]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_eval_klibanovWeightMeasure a b (klibanovBasisPoly a b m)).coeFn_toLp,
      (memLp_eval_klibanovWeightMeasure a b (klibanovBasisPoly a b n)).coeFn_toLp]
      with θ hθm hθn
    rw [hθm, hθn, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hae, klibanovWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_klibanovWeight a b).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hinner
  have hset : ∫ θ in Ioo a b,
      (ENNReal.ofReal (klibanovWeight a b θ)).toReal •
        ((klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ) =
      ∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b)) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [ENNReal.toReal_ofReal (klibanovWeight_pos a b θ).le, smul_eq_mul, klibanovWeight_def]
    ring
  rw [← hset, hinner]

end OrthogonalPolynomials

section KlibanovBasisFunctions

/-- The `n`-th Klibanov exponential-monomial basis function
`ψ_n(θ) = P_n(θ) exp(θ - (a + b) / 2)` on `(a, b)`. -/
@[expose] def klibanovBasisFun (a b : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (klibanovBasisPoly a b n).eval θ * Real.exp (θ - klibanovMidpoint a b)

/-- Definitional expansion of `klibanovBasisFun`. -/
theorem klibanovBasisFun_def (a b : ℝ) (n : ℕ) (θ : ℝ) :
    klibanovBasisFun a b n θ =
      (klibanovBasisPoly a b n).eval θ * Real.exp (θ - klibanovMidpoint a b) :=
  rfl

private lemma contDiff_eval_polynomial (p : Polynomial ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hev : (p + q).eval = p.eval + q.eval := by ext θ; simp only [eval_add, Pi.add_apply]
    rw [hev]
    exact hp.add hq
  | monomial n c =>
    have hev : (monomial n c).eval = fun θ : ℝ ↦ c * θ ^ n := by
      ext θ; simp only [eval_monomial]
    rw [hev]
    exact contDiff_const.mul (contDiff_id.pow n)

/-- Smoothness (`ContDiff ℝ m`) of `klibanovBasisFun a b n` for every order `m`. -/
theorem contDiff_klibanovBasisFun (a b : ℝ) (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (klibanovBasisFun a b n) :=
  (contDiff_eval_polynomial (klibanovBasisPoly a b n)).mul
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))

/-- Pointwise derivative `HasDerivAt` of `klibanovBasisFun a b n` at `θ : ℝ`. -/
theorem hasDerivAt_klibanovBasisFun (a b : ℝ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (klibanovBasisFun a b n)
      (((klibanovBasisPoly a b n).derivative.eval θ + (klibanovBasisPoly a b n).eval θ) *
        Real.exp (θ - klibanovMidpoint a b)) θ := by
  have hp := (klibanovBasisPoly a b n).hasDerivAt θ
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (t - klibanovMidpoint a b))
      (Real.exp (θ - klibanovMidpoint a b) * 1) θ :=
    HasDerivAt.exp ((hasDerivAt_id θ).sub_const (klibanovMidpoint a b))
  have hmul : HasDerivAt (klibanovBasisFun a b n)
      ((klibanovBasisPoly a b n).derivative.eval θ * Real.exp (θ - klibanovMidpoint a b) +
        (klibanovBasisPoly a b n).eval θ * (Real.exp (θ - klibanovMidpoint a b) * 1)) θ :=
    hp.mul he
  convert hmul using 1
  ring

/-- Derivative formula for `klibanovBasisFun a b n` at any `θ : ℝ`:
`deriv (klibanovBasisFun a b n) θ = (P_n'(θ) + P_n(θ)) exp(θ - (a + b) / 2)`. -/
theorem deriv_klibanovBasisFun (a b : ℝ) (n : ℕ) (θ : ℝ) :
    deriv (klibanovBasisFun a b n) θ =
      ((klibanovBasisPoly a b n).derivative.eval θ + (klibanovBasisPoly a b n).eval θ) *
        Real.exp (θ - klibanovMidpoint a b) :=
  (hasDerivAt_klibanovBasisFun a b n θ).deriv

/-- Interval orthonormality of `klibanovBasisFun a b` on `(a, b)` for `a < b`:
`∫ θ in a..b, ψ_m(θ) ψ_n(θ) = δ_{m, n}`. -/
theorem intervalIntegral_klibanovBasisFun_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ θ in a..b, klibanovBasisFun a b m θ * klibanovBasisFun a b n θ =
      if m = n then 1 else 0 := by
  have hcongr : ∫ θ in a..b, klibanovBasisFun a b m θ * klibanovBasisFun a b n θ =
      ∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [klibanovBasisFun_def, klibanovBasisFun_def,
      show 2 * (θ - klibanovMidpoint a b) =
        (θ - klibanovMidpoint a b) + (θ - klibanovMidpoint a b) by ring,
      Real.exp_add]
    ring
  rw [hcongr, intervalIntegral_klibanovBasisPoly_mul_exp hab m n]

private lemma integral_klibanovBasisPoly_mul_klibanovWeight_Ioo {a b : ℝ} (hab : a < b)
    (m n : ℕ) :
    (∫ θ in Ioo a b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          klibanovWeight a b θ) =
      if m = n then 1 else 0 := by
  rw [← intervalIntegral_klibanovBasisPoly_mul_exp hab m n,
    intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [klibanovWeight_def]

private lemma memLp_klibanovBasisPoly (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) (n : ℕ) :
    MemLp (fun θ : ℝ ↦ (algebraMap ℝ 𝕜)
        ((klibanovBasisPoly a b n).eval θ / Real.sqrt (1 : ℝ))) 2
      ((volume.restrict (Ioo a b)).withDensity
        fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ)) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜) (exp_moment_klibanovWeightMeasure a b)
    (klibanovBasisPoly a b) (fun _ ↦ (1 : ℝ)) n

/-- **Klibanov's exponential-monomial `HilbertBasis` of `L²(a, b)`**: for `a < b` and any scalar
field `[RCLike 𝕜]`, the functions `θ ↦ algebraMap ℝ 𝕜 (klibanovBasisFun a b n θ)` form a complete
orthonormal basis of `MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo a b))`. -/
def klibanovHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioo a b))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := 𝕜)
    (fun n θ ↦ (klibanovBasisPoly a b n).eval θ)
    (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall (klibanovWeight_pos a b))
    (measurable_klibanovWeight a b).aemeasurable
    (fun _ ↦ one_pos)
    (integral_klibanovBasisPoly_mul_klibanovWeight_Ioo hab)
    (memLp_klibanovBasisPoly 𝕜 a b)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜)
      (klibanovBasisPoly a b) (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
      (degree_klibanovBasisPoly hab) (fun _ ↦ one_pos)
      (exp_moment_klibanovWeightMeasure a b) (memLp_klibanovBasisPoly 𝕜 a b))

/-- **Element-level characterization of `klibanovHilbertBasis`**: the `n`-th basis vector is
represented almost everywhere on `(a, b)` by `θ ↦ algebraMap ℝ 𝕜 (klibanovBasisFun a b n θ)`. -/
theorem coeFn_klibanovHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) (n : ℕ) :
    ⇑(klibanovHilbertBasis 𝕜 hab n) =ᵐ[volume.restrict (Ioo a b)]
      fun θ ↦ algebraMap ℝ 𝕜 (klibanovBasisFun a b n θ) := by
  unfold klibanovHilbertBasis
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := 𝕜)
    (fun n θ ↦ (klibanovBasisPoly a b n).eval θ)
    (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall (klibanovWeight_pos a b))
    (measurable_klibanovWeight a b).aemeasurable
    (fun _ ↦ one_pos)
    (integral_klibanovBasisPoly_mul_klibanovWeight_Ioo hab)
    (memLp_klibanovBasisPoly 𝕜 a b)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜)
      (klibanovBasisPoly a b) (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
      (degree_klibanovBasisPoly hab) (fun _ ↦ one_pos)
      (exp_moment_klibanovWeightMeasure a b) (memLp_klibanovBasisPoly 𝕜 a b)) n] with θ hθ
  rw [hθ]
  congr 1
  rw [klibanovBasisFun_def, Real.sqrt_one, div_one, klibanovWeight_def,
    show 2 * (θ - klibanovMidpoint a b) =
      (θ - klibanovMidpoint a b) + (θ - klibanovMidpoint a b) by ring,
    Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_nonneg _)]

end KlibanovBasisFunctions

section DerivativeMatrix

private lemma intervalIntegral_klibanovBasisPoly_mul_of_degree_lt {a b : ℝ} (hab : a < b)
    {m : ℕ} {r : Polynomial ℝ} (hr : r.degree < (m : WithBot ℕ)) :
    ∫ θ in a..b,
      (klibanovBasisPoly a b m).eval θ * r.eval θ *
        Real.exp (2 * (θ - klibanovMidpoint a b)) = 0 := by
  let S : Polynomial.Sequence ℝ := ⟨klibanovBasisPoly a b, degree_klibanovBasisPoly hab⟩
  have hcoeff : ∀ i < m, IsUnit (S i).leadingCoeff := fun i _ ↦
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i))
  have hrspan : r ∈ Submodule.span ℝ (S '' Set.Iio m) := by
    rw [S.span_degreeLT hcoeff, Polynomial.mem_degreeLT]
    exact hr
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * q.eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))
      map_add' := fun p q ↦ by
        have hint_p : IntervalIntegrable
            (fun θ ↦ (klibanovBasisPoly a b m).eval θ * p.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) volume a b :=
          (((klibanovBasisPoly a b m).continuous.mul p.continuous).mul
            (continuous_klibanovWeight a b)).intervalIntegrable a b
        have hint_q : IntervalIntegrable
            (fun θ ↦ (klibanovBasisPoly a b m).eval θ * q.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) volume a b :=
          (((klibanovBasisPoly a b m).continuous.mul q.continuous).mul
            (continuous_klibanovWeight a b)).intervalIntegrable a b
        have heq : (fun θ ↦ (klibanovBasisPoly a b m).eval θ * (p + q).eval θ *
            Real.exp (2 * (θ - klibanovMidpoint a b))) =
            fun θ ↦ ((klibanovBasisPoly a b m).eval θ * p.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) +
              ((klibanovBasisPoly a b m).eval θ * q.eval θ *
                Real.exp (2 * (θ - klibanovMidpoint a b))) := by
          ext θ; rw [eval_add]; ring
        rw [heq, intervalIntegral.integral_add hint_p hint_q]
      map_smul' := fun c p ↦ by
        have heq : (fun θ ↦ (klibanovBasisPoly a b m).eval θ * (c • p).eval θ *
            Real.exp (2 * (θ - klibanovMidpoint a b))) =
            fun θ ↦ c * ((klibanovBasisPoly a b m).eval θ * p.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) := by
          ext θ; simp only [eval_smul, smul_eq_mul]; ring
        rw [RingHom.id_apply, smul_eq_mul, heq, intervalIntegral.integral_const_mul] }
  have hL : ∀ q ∈ Submodule.span ℝ (S '' Set.Iio m), L q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ (map_zero L)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [map_smul, hu, smul_zero]) hq
    rintro _ ⟨i, hi, rfl⟩
    have him : m ≠ i := (Set.mem_Iio.mp hi).ne'
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, S]
    rw [intervalIntegral_klibanovBasisPoly_mul_exp hab m i, ite_eq_right him]
  exact hL r hrspan

private lemma degree_derivative_klibanovBasisPoly_lt {a b : ℝ} (hab : a < b)
    {m n : ℕ} (hnm : n ≤ m) :
    ((klibanovBasisPoly a b n).derivative).degree < (m : WithBot ℕ) := by
  have hne : klibanovBasisPoly a b n ≠ 0 :=
    degree_ne_bot.mp (by rw [degree_klibanovBasisPoly hab n]; exact WithBot.coe_ne_bot)
  exact lt_of_lt_of_le (degree_derivative_lt hne)
    (by rw [degree_klibanovBasisPoly hab n]; exact WithBot.coe_le_coe.mpr hnm)

/-- Matrix entry `S_{m, n} = ∫ θ in a..b, ψ_m(θ) ψ_n'(θ)` of Klibanov's derivative operator in the
exponential-monomial basis on `(a, b)`. -/
@[expose] def klibanovDerivEntry (a b : ℝ) (m n : ℕ) : ℝ :=
  ∫ θ in a..b, klibanovBasisFun a b m θ * deriv (klibanovBasisFun a b n) θ

/-- Definitional expansion of `klibanovDerivEntry`. -/
theorem klibanovDerivEntry_def (a b : ℝ) (m n : ℕ) :
    klibanovDerivEntry a b m n =
      ∫ θ in a..b, klibanovBasisFun a b m θ * deriv (klibanovBasisFun a b n) θ :=
  rfl

private lemma klibanovDerivEntry_eq_add (a b : ℝ) (m n : ℕ) :
    klibanovDerivEntry a b m n =
      (∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).derivative.eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) +
      (∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) := by
  rw [klibanovDerivEntry_def]
  have heq : (fun θ : ℝ ↦ klibanovBasisFun a b m θ * deriv (klibanovBasisFun a b n) θ) =
      fun θ : ℝ ↦
        ((klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).derivative.eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) +
        ((klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) := by
    ext θ
    rw [klibanovBasisFun_def, deriv_klibanovBasisFun,
      show 2 * (θ - klibanovMidpoint a b) =
        (θ - klibanovMidpoint a b) + (θ - klibanovMidpoint a b) by ring,
      Real.exp_add]
    ring
  rw [heq]
  exact intervalIntegral.integral_add
    ((((klibanovBasisPoly a b m).continuous.mul
        (klibanovBasisPoly a b n).derivative.continuous).mul
      (continuous_klibanovWeight a b)).intervalIntegrable a b)
    ((((klibanovBasisPoly a b m).continuous.mul
        (klibanovBasisPoly a b n).continuous).mul
      (continuous_klibanovWeight a b)).intervalIntegrable a b)

/-- Diagonal entries of Klibanov's derivative matrix equal `1` whenever `a < b`. -/
theorem klibanovDerivEntry_self {a b : ℝ} (hab : a < b) (n : ℕ) :
    klibanovDerivEntry a b n n = 1 := by
  rw [klibanovDerivEntry_eq_add,
    intervalIntegral_klibanovBasisPoly_mul_of_degree_lt hab
      (degree_derivative_klibanovBasisPoly_lt hab le_rfl),
    intervalIntegral_klibanovBasisPoly_mul_exp hab n n, ite_eq_left rfl, zero_add]

/-- Strictly lower-triangular entries (`n < m`) of Klibanov's derivative matrix vanish whenever
`a < b`. -/
theorem klibanovDerivEntry_of_lt {a b : ℝ} (hab : a < b) {m n : ℕ} (hnm : n < m) :
    klibanovDerivEntry a b m n = 0 := by
  rw [klibanovDerivEntry_eq_add,
    intervalIntegral_klibanovBasisPoly_mul_of_degree_lt hab
      (degree_derivative_klibanovBasisPoly_lt hab hnm.le),
    intervalIntegral_klibanovBasisPoly_mul_exp hab m n, ite_eq_right hnm.ne', zero_add]

/-- Finite-dimensional `N × N` derivative Gram matrix `S_{i, j} = ∫ θ in a..b, ψ_i(θ) ψ_j'(θ)` in
Klibanov's exponential-monomial basis on `(a, b)`. -/
@[expose] def klibanovDerivMatrix (a b : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ klibanovDerivEntry a b i.val j.val

/-- Definitional expansion of `klibanovDerivMatrix`. -/
theorem klibanovDerivMatrix_def (a b : ℝ) (N : ℕ) :
    klibanovDerivMatrix a b N = Matrix.of fun i j ↦ klibanovDerivEntry a b i.val j.val :=
  rfl

/-- Entrywise evaluation of `klibanovDerivMatrix`. -/
@[simp, grind =]
theorem klibanovDerivMatrix_apply (a b : ℝ) (N : ℕ) (i j : Fin N) :
    klibanovDerivMatrix a b N i j = klibanovDerivEntry a b i.val j.val :=
  rfl

/-- Upper-triangularity of `klibanovDerivMatrix a b N` for `a < b`: entries with `j < i` vanish. -/
theorem klibanovDerivMatrix_eq_zero_of_lt {a b : ℝ} (hab : a < b) (N : ℕ)
    {i j : Fin N} (hji : j < i) :
    klibanovDerivMatrix a b N i j = 0 :=
  klibanovDerivEntry_of_lt hab hji

/-- Unit diagonal of `klibanovDerivMatrix a b N` for `a < b`: `S_{i, i} = 1`. -/
theorem klibanovDerivMatrix_diag {a b : ℝ} (hab : a < b) (N : ℕ) (i : Fin N) :
    klibanovDerivMatrix a b N i i = 1 :=
  klibanovDerivEntry_self hab i.val

/-- Determinant of `klibanovDerivMatrix a b N` equals `1` for all `a < b` and `N : ℕ`. -/
theorem det_klibanovDerivMatrix_eq_one {a b : ℝ} (hab : a < b) (N : ℕ) :
    (klibanovDerivMatrix a b N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := klibanovDerivMatrix a b N)
    fun i j hji ↦ klibanovDerivMatrix_eq_zero_of_lt hab N hji]
  exact Finset.prod_eq_one fun i _ ↦ klibanovDerivMatrix_diag hab N i

/-- Invertibility of `klibanovDerivMatrix a b N` (`IsUnit det`) for all `a < b` and `N : ℕ`. -/
theorem isUnit_det_klibanovDerivMatrix {a b : ℝ} (hab : a < b) (N : ℕ) :
    IsUnit (klibanovDerivMatrix a b N).det := by
  rw [det_klibanovDerivMatrix_eq_one hab N]
  exact isUnit_one

end DerivativeMatrix

section Witnesses

/-- Concrete witness on `(0, 2 * π)` for `N = 2`: the `2 × 2` Klibanov derivative matrix has
determinant `1`, diagonal entries `1`, and lower-triangular `(1, 0)` entry `0`. -/
theorem klibanovDerivMatrix_twoPi_witness :
    (klibanovDerivMatrix 0 (2 * Real.pi) 2).det = 1 ∧
      klibanovDerivMatrix 0 (2 * Real.pi) 2 0 0 = 1 ∧
      klibanovDerivMatrix 0 (2 * Real.pi) 2 1 1 = 1 ∧
      klibanovDerivMatrix 0 (2 * Real.pi) 2 1 0 = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  exact ⟨det_klibanovDerivMatrix_eq_one hpi 2,
    klibanovDerivMatrix_diag hpi 2 0,
    klibanovDerivMatrix_diag hpi 2 1,
    klibanovDerivMatrix_eq_zero_of_lt hpi 2 (by decide : (0 : Fin 2) < 1)⟩

end Witnesses

end Polynomial
