module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.CPolynomialDef

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finsupp.BigOperators
import TauCeti.Analysis.Complex.LeviForm

/-!
# Bivariate Mixed Taylor Expansion, Pluriharmonic Splitting, and Odd-Degree PSH Vanishing

standard Lean axioms Taylor truncation, derivative order bounds, bivariate mixed-polynomial
algebra,
holomorphic/pluriharmonic-free decomposition, and odd-degree plurisubharmonic vanishing on `ℂ²`.

## Main declarations

* `Complex.HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt`,
  `Complex.HasFPowerSeriesAt.fderiv_isBigO_pow_of_eq_zero_lt`,
  `Complex.HasFPowerSeriesAt.fderiv_fderiv_isBigO_pow_of_eq_zero_lt`,
  `Complex.HasFPowerSeriesAt.sub_partialSum_hasFPowerSeriesAt`:
  order bounds for power series and their first two Fréchet derivatives.
* `Complex.mulBivar`, `Complex.bivarOfMultilinear`, `Complex.pfPartPoly`, `Complex.holoPartFun`:
  exact conversion of real homogeneous multilinear forms on `ℂ²` into `BivarMixedPoly` and
  decomposition into `Re(holomorphic polynomial) + hermitianPart (pluriharmonic-free)`.
* `Complex.analyticOnNhd_hermitianPart`, `Complex.isRealHomogeneous_hermitianPart`,
  `Complex.hermitianPart_eq_zero_of_odd_psh`:
  analyticity, homogeneity, and vanishing of odd-degree pluriharmonic-free PSH polynomials.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Complex

/-! ### Power Series Truncation and Derivative Order Bounds -/

section PowerSeriesBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If a formal power series for `f` at `0` vanishes in all degrees `< N`, then
`f =O[𝓝 0] (fun z ↦ ‖z‖ ^ N)`. -/
theorem HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} {N : ℕ}
    (hf : HasFPowerSeriesAt f p 0) (hp : ∀ k < N, p k = 0) :
    f =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ N) := by
  have hps : ∀ z : E, p.partialSum N z = 0 := fun z ↦ by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hp k (Finset.mem_range.mp hk)]
    simp
  simpa [hps] using hf.isBigO_sub_partialSum_pow N

/-- If `f` has power series `p` at `0` (with complete codomain `F`), then `fderiv ℝ f` has power
series `p.derivSeries` at `0`. -/
theorem HasFPowerSeriesAt.fderiv_hasFPowerSeriesAt [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} (hf : HasFPowerSeriesAt f p 0) :
    HasFPowerSeriesAt (fderiv ℝ f) p.derivSeries 0 := by
  obtain ⟨r, hr⟩ := hf
  exact hr.fderiv.hasFPowerSeriesAt

/-- If a formal power series for `f` at `0` vanishes in all degrees `< N + 1`, then
`fderiv ℝ f =O[𝓝 0] (fun z ↦ ‖z‖ ^ N)`. -/
theorem HasFPowerSeriesAt.fderiv_isBigO_pow_of_eq_zero_lt [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} {N : ℕ}
    (hf : HasFPowerSeriesAt f p 0) (hp : ∀ k < N + 1, p k = 0) :
    fderiv ℝ f =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ N) :=
  HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt (HasFPowerSeriesAt.fderiv_hasFPowerSeriesAt hf)
    fun k hk ↦ p.derivSeries_eq_zero (hp (k + 1) (by omega))

/-- If a formal power series for `f` at `0` vanishes in all degrees `< N + 2`, then
`fderiv ℝ (fderiv ℝ f) =O[𝓝 0] (fun z ↦ ‖z‖ ^ N)`. -/
theorem HasFPowerSeriesAt.fderiv_fderiv_isBigO_pow_of_eq_zero_lt [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} {N : ℕ}
    (hf : HasFPowerSeriesAt f p 0) (hp : ∀ k < N + 2, p k = 0) :
    fderiv ℝ (fderiv ℝ f) =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ N) :=
  HasFPowerSeriesAt.fderiv_isBigO_pow_of_eq_zero_lt (HasFPowerSeriesAt.fderiv_hasFPowerSeriesAt hf)
    fun k hk ↦ p.derivSeries_eq_zero (hp (k + 1) (by omega))

/-- Subtracting the `N`-th partial sum from `f` yields a function with power series vanishing in
all degrees `< N`. -/
theorem HasFPowerSeriesAt.sub_partialSum_hasFPowerSeriesAt {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} (hf : HasFPowerSeriesAt f p 0) (N : ℕ) :
    HasFPowerSeriesAt (fun z ↦ f z - p.partialSum N z)
      (fun k ↦ if k < N then 0 else p k) 0 := by
  let pHead : FormalMultilinearSeries ℝ E F := fun k ↦ if k < N then p k else 0
  have hpHead_fin : ∀ m, N ≤ m → pHead m = 0 := fun m hm ↦ by
    simp [pHead, not_lt.mpr hm]
  have hpHead_ball : HasFPowerSeriesOnBall pHead.sum pHead 0 ⊤ :=
    (pHead.hasFiniteFPowerSeriesOnBall_of_finite hpHead_fin).toHasFPowerSeriesOnBall
  have hsum_eq : pHead.sum = p.partialSum N := by
    ext z
    rw [FormalMultilinearSeries.sum, tsum_eq_sum (s := Finset.range N) (fun k hk ↦ by
      simp [pHead, Finset.mem_range.not.mp hk])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [pHead, Finset.mem_range.mp hk]
  have hpHead_at : HasFPowerSeriesAt (p.partialSum N) pHead 0 := by
    rw [← hsum_eq]
    exact hpHead_ball.hasFPowerSeriesAt
  have hsub := hf.sub hpHead_at
  have hseries : p - pHead = fun k ↦ if k < N then 0 else p k := by
    ext k v
    change (p k - pHead k) v = _
    by_cases hk : k < N
    · simp [pHead, hk]
    · simp [pHead, hk]
  rw [hseries] at hsub
  exact hsub

/-- If `f` has power series `p` at `0`, then `f - p.partialSum N` and its first two derivatives
have exact `IsBigO` order bounds `‖z‖ ^ N`, `‖z‖ ^ (N - 1)`, and `‖z‖ ^ (N - 2)`. -/
theorem HasFPowerSeriesAt.sub_partialSum_deriv_isBigO [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} (hf : HasFPowerSeriesAt f p 0) {N : ℕ} (hN : 2 ≤ N) :
    (fun z ↦ f z - p.partialSum N z) =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ N) ∧
    fderiv ℝ (fun z ↦ f z - p.partialSum N z) =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ (N - 1)) ∧
    fderiv ℝ (fderiv ℝ (fun z ↦ f z - p.partialSum N z)) =O[𝓝 0]
      (fun z : E ↦ ‖z‖ ^ (N - 2)) := by
  have hrem := HasFPowerSeriesAt.sub_partialSum_hasFPowerSeriesAt hf N
  have hz : ∀ k < N, (fun j ↦ if j < N then (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
      else p j) k = 0 := fun k hk ↦ by simp [hk]
  refine ⟨HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt hrem hz, ?_, ?_⟩
  · exact HasFPowerSeriesAt.fderiv_isBigO_pow_of_eq_zero_lt hrem fun k hk ↦ hz k (by omega)
  · exact HasFPowerSeriesAt.fderiv_fderiv_isBigO_pow_of_eq_zero_lt hrem fun k hk ↦ hz k (by omega)

end PowerSeriesBounds

/-! ### Bivariate Mixed Polynomial Algebra and Multilinear Conversion -/

section BivarAlgebra

/-- Evaluation of a finite sum of `BivarMixedPoly` distributes over `Finset.sum`. -/
theorem mixedPolyEval_finset_sum {ι : Type*} (s : Finset ι) (g : ι → BivarMixedPoly)
    (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (∑ i ∈ s, g i) z = ∑ i ∈ s, mixedPolyEval (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, mixedPolyEval_add, ih, Finset.sum_insert ha]

/-- Real part distributes over `Finset.sum`. -/
private lemma re_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re :=
  map_sum Complex.reAddGroupHom g s

/-- Product of two bivariate mixed polynomials on `ℂ²`. -/
noncomputable def mulBivar (P Q : BivarMixedPoly) : BivarMixedPoly :=
  P.sum fun a ca ↦ Q.sum fun b cb ↦
    Finsupp.single (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2) (ca * cb)

/-- Evaluating `mulBivar P Q` multiplies the evaluations of `P` and `Q`. -/
theorem mixedPolyEval_mulBivar (P Q : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (mulBivar P Q) z = mixedPolyEval P z * mixedPolyEval Q z := by
  unfold mulBivar
  simp only [Finsupp.sum]
  rw [mixedPolyEval_finset_sum]
  calc ∑ a ∈ P.support, mixedPolyEval (∑ b ∈ Q.support,
          Finsupp.single (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
            (P a * Q b)) z
      = ∑ a ∈ P.support, ∑ b ∈ Q.support,
          (P a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
            z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2) *
          (Q b * z.ofLp 0 ^ b.1 * conj (z.ofLp 0) ^ b.2.1 *
            z.ofLp 1 ^ b.2.2.1 * conj (z.ofLp 1) ^ b.2.2.2) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mixedPolyEval_finset_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mixedPolyEval_single]
        simp only [pow_add]
        ring
    _ = (∑ a ∈ P.support, P a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
          z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2) *
        (∑ b ∈ Q.support, Q b * z.ofLp 0 ^ b.1 * conj (z.ofLp 0) ^ b.2.1 *
          z.ofLp 1 ^ b.2.2.1 * conj (z.ofLp 1) ^ b.2.2.2) := by
        rw [Finset.sum_mul_sum]
    _ = mixedPolyEval P z * mixedPolyEval Q z := rfl

/-- Support membership helper for finite sums of `BivarMixedPoly`. -/
private lemma mem_support_finset_sum_bivar {ι : Type*} {s : Finset ι} {g : ι → BivarMixedPoly}
    {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ (∑ i ∈ s, g i).support) :
    ∃ i ∈ s, a ∈ (g i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h1 | h2
    · exact ⟨j, Finset.mem_insert_self j s, h1⟩
    · obtain ⟨i, hi, ha'⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, ha'⟩

/-- Support indices of `mulBivar P Q` are pairwise sums of support indices of `P` and `Q`. -/
theorem mem_support_mulBivar {P Q : BivarMixedPoly} {c : ℕ × ℕ × ℕ × ℕ}
    (hc : c ∈ (mulBivar P Q).support) :
    ∃ a ∈ P.support, ∃ b ∈ Q.support,
      c = (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2) := by
  unfold mulBivar at hc
  simp only [Finsupp.sum] at hc
  obtain ⟨a, ha, hc1⟩ := mem_support_finset_sum_bivar hc
  obtain ⟨b, hb, hc2⟩ := mem_support_finset_sum_bivar hc1
  exact ⟨a, ha, b, hb, Finset.mem_singleton.mp (Finsupp.support_single_subset hc2)⟩

/-- Total degree of `mulBivar` of homogeneous bivariate mixed polynomials. -/
theorem deg_mulBivar {P Q : BivarMixedPoly} {d₁ d₂ : ℕ}
    (hP : ∀ a ∈ P.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d₁)
    (hQ : ∀ b ∈ Q.support, b.1 + b.2.1 + b.2.2.1 + b.2.2.2 = d₂) :
    ∀ c ∈ (mulBivar P Q).support, c.1 + c.2.1 + c.2.2.1 + c.2.2.2 = d₁ + d₂ := by
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mulBivar hc
  have h1 := hP a ha
  have h2 := hQ b hb
  dsimp only
  omega

/-- Standard 4-element real basis of `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def realBasis2 : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 0 I
  | 2 => EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 1 I

/-- Real coordinate functions corresponding to `realBasis2`. -/
def realCoord2 : Fin 4 → EuclideanSpace ℂ (Fin 2) → ℝ
  | 0, z => (z.ofLp 0).re
  | 1, z => (z.ofLp 0).im
  | 2, z => (z.ofLp 1).re
  | 3, z => (z.ofLp 1).im

/-- Expansion of any vector in `EuclideanSpace ℂ (Fin 2)` in `realBasis2`. -/
theorem eq_sum_realBasis2 (z : EuclideanSpace ℂ (Fin 2)) :
    z = ∑ i : Fin 4, realCoord2 i z • realBasis2 i := by
  ext j
  rw [Fin.sum_univ_four]
  fin_cases j <;>
    simp [realBasis2, realCoord2, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
      Complex.re_add_im]

/-- Degree-1 bivariate mixed polynomial representing each real coordinate `(realCoord2 i z : ℂ)`. -/
noncomputable def coordBivar : Fin 4 → BivarMixedPoly
  | 0 => Finsupp.single (1, 0, 0, 0) (1 / 2 : ℂ) + Finsupp.single (0, 1, 0, 0) (1 / 2 : ℂ)
  | 1 => Finsupp.single (1, 0, 0, 0) (-I / 2 : ℂ) + Finsupp.single (0, 1, 0, 0) (I / 2 : ℂ)
  | 2 => Finsupp.single (0, 0, 1, 0) (1 / 2 : ℂ) + Finsupp.single (0, 0, 0, 1) (1 / 2 : ℂ)
  | 3 => Finsupp.single (0, 0, 1, 0) (-I / 2 : ℂ) + Finsupp.single (0, 0, 0, 1) (I / 2 : ℂ)

/-- `coordBivar i` evaluates to `(realCoord2 i z : ℂ)`. -/
theorem mixedPolyEval_coordBivar (i : Fin 4) (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (coordBivar i) z = (realCoord2 i z : ℂ) := by
  fin_cases i
  · simp only [coordBivar, realCoord2, mixedPolyEval_add, mixedPolyEval_single, pow_one, pow_zero,
      mul_one]
    apply Complex.ext <;> simp; ring
  · simp only [coordBivar, realCoord2, mixedPolyEval_add, mixedPolyEval_single, pow_one, pow_zero,
      mul_one]
    apply Complex.ext <;> simp <;> ring
  · simp only [coordBivar, realCoord2, mixedPolyEval_add, mixedPolyEval_single, pow_one, pow_zero,
      mul_one]
    apply Complex.ext <;> simp; ring
  · simp only [coordBivar, realCoord2, mixedPolyEval_add, mixedPolyEval_single, pow_one, pow_zero,
      mul_one]
    apply Complex.ext <;> simp <;> ring

/-- Every monomial in `coordBivar i` has total degree `1`. -/
theorem deg_coordBivar (i : Fin 4) {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ (coordBivar i).support) :
    a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 1 := by
  fin_cases i <;>
    (rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h <;>
      (have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h); subst heq; decide))

/-- Monomials of `coordBivar 0` and `coordBivar 1` do not involve `z₁` or `z̄₁`. -/
theorem onlyFirst_coordBivar {i : Fin 4} (hi : i = 0 ∨ i = 1) {a : ℕ × ℕ × ℕ × ℕ}
    (ha : a ∈ (coordBivar i).support) : a.2.2.1 = 0 ∧ a.2.2.2 = 0 := by
  rcases hi with rfl | rfl <;>
    (rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h <;>
      (have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h); subst heq; decide))

/-- Product of `d` real-coordinate bivariate mixed polynomials indexed by `σ : Fin d → Fin 4`. -/
noncomputable def prodCoordBivar : ∀ {d : ℕ}, (Fin d → Fin 4) → BivarMixedPoly
  | 0, _ => Finsupp.single (0, 0, 0, 0) (1 : ℂ)
  | _ + 1, σ => mulBivar (coordBivar (σ 0)) (prodCoordBivar (fun j ↦ σ j.succ))

/-- Evaluation of `prodCoordBivar σ` equals the product of real coordinates. -/
theorem mixedPolyEval_prodCoordBivar : ∀ {d : ℕ} (σ : Fin d → Fin 4)
    (z : EuclideanSpace ℂ (Fin 2)),
    mixedPolyEval (prodCoordBivar σ) z = ((∏ j : Fin d, realCoord2 (σ j) z : ℝ) : ℂ)
  | 0, _, _ => by simp [prodCoordBivar]
  | _ + 1, σ, z => by
    rw [prodCoordBivar, mixedPolyEval_mulBivar, mixedPolyEval_coordBivar,
      mixedPolyEval_prodCoordBivar, Fin.prod_univ_succ, Complex.ofReal_mul]

/-- Every monomial in `prodCoordBivar σ` has total degree `d`. -/
theorem deg_prodCoordBivar : ∀ {d : ℕ} (σ : Fin d → Fin 4) {a : ℕ × ℕ × ℕ × ℕ},
    a ∈ (prodCoordBivar σ).support → a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d
  | 0, _, a, ha => by
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    subst heq; decide
  | d + 1, σ, a, ha => by
    have h := deg_mulBivar (fun _ h1 ↦ deg_coordBivar (σ 0) h1)
      (fun _ h2 ↦ deg_prodCoordBivar (fun j ↦ σ j.succ) h2) a ha
    omega

/-- If `σ` only takes values in `{0, 1}`, `prodCoordBivar σ` does not involve `z₁` or `z̄₁`. -/
theorem onlyFirst_prodCoordBivar : ∀ {d : ℕ} {σ : Fin d → Fin 4},
    (∀ j, σ j = 0 ∨ σ j = 1) →
    ∀ a ∈ (prodCoordBivar σ).support, a.2.2.1 = 0 ∧ a.2.2.2 = 0
  | 0, _, _, a, ha => by
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    subst heq; decide
  | _ + 1, σ, hσ, a, ha => by
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_support_mulBivar ha
    have h1 := onlyFirst_coordBivar (hσ 0) hb
    have h2 := onlyFirst_prodCoordBivar (fun j ↦ hσ j.succ) c hc
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Exact bivariate mixed polynomial representing a continuous real `d`-multilinear form on `ℂ²`. -/
noncomputable def bivarOfMultilinear {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin 2)) ℝ) :
    BivarMixedPoly :=
  ∑ σ : Fin d → Fin 4, ((L (fun j ↦ realBasis2 (σ j)) : ℝ) : ℂ) • prodCoordBivar σ

/-- Every monomial in `bivarOfMultilinear L` has total degree `d`. -/
theorem deg_bivarOfMultilinear {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin 2)) ℝ)
    {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ (bivarOfMultilinear L).support) :
    a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d := by
  obtain ⟨σ, _, hσ⟩ := mem_support_finset_sum_bivar ha
  exact deg_prodCoordBivar σ (Finsupp.support_smul hσ)

/-- Evaluating `bivarOfMultilinear L` at `z` yields `(L (fun _ ↦ z) : ℂ)`. -/
@[simp] theorem mixedPolyEval_bivarOfMultilinear {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin 2)) ℝ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (bivarOfMultilinear L) z = (L (fun _ ↦ z) : ℂ) := by
  have hexp : L (fun _ ↦ z) =
      ∑ σ : Fin d → Fin 4, (∏ j : Fin d, realCoord2 (σ j) z) *
        L (fun j ↦ realBasis2 (σ j)) := by
    conv_lhs =>
      rw [show (fun _ : Fin d ↦ z) = fun _ : Fin d ↦ ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        realCoord2 i z • realBasis2 i from funext fun _ ↦ eq_sum_realBasis2 z]
    rw [ContinuousMultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [L.map_smul_univ]
    simp [smul_eq_mul]
  rw [bivarOfMultilinear, mixedPolyEval_finset_sum, hexp, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mixedPolyEval_smul, mixedPolyEval_prodCoordBivar, Complex.ofReal_mul, mul_comm]

/-- The Hermitian part of `bivarOfMultilinear L` equals `L (fun _ ↦ z)`. -/
theorem hermitianPart_bivarOfMultilinear {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin 2)) ℝ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (bivarOfMultilinear L) z = L (fun _ ↦ z) := by
  rw [hermitianPart_apply, mixedPolyEval_bivarOfMultilinear, Complex.ofReal_re]

/-- If `L` vanishes whenever any argument is in `realBasis2 2` or `realBasis2 3`, then
`bivarOfMultilinear L` only contains monomials in `z₀, z̄₀`. -/
theorem onlyFirst_bivarOfMultilinear {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin 2)) ℝ)
    (hL : ∀ (v : Fin d → EuclideanSpace ℂ (Fin 2)) (j : Fin d),
      (v j = realBasis2 2 ∨ v j = realBasis2 3) → L v = 0)
    {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ (bivarOfMultilinear L).support) :
    a.2.2.1 = 0 ∧ a.2.2.2 = 0 := by
  obtain ⟨σ, _, hσ⟩ := mem_support_finset_sum_bivar ha
  have hσ_only : ∀ j, σ j = 0 ∨ σ j = 1 := fun j ↦ by
    by_contra hnot
    have h23 : σ j = 2 ∨ σ j = 3 := by
      have hj := (σ j).isLt
      have h0 : (σ j).val ≠ 0 := fun hv ↦ hnot (Or.inl (Fin.ext hv))
      have h1 : (σ j).val ≠ 1 := fun hv ↦ hnot (Or.inr (Fin.ext hv))
      have hval : (σ j).val = 2 ∨ (σ j).val = 3 := by omega
      exact hval.imp Fin.ext Fin.ext
    have hzero : L (fun k ↦ realBasis2 (σ k)) = 0 :=
      hL (fun k ↦ realBasis2 (σ k)) j (h23.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h]))
    simp [hzero] at hσ
  exact onlyFirst_prodCoordBivar hσ_only a (Finsupp.support_smul hσ)

end BivarAlgebra

/-! ### Pluriharmonic / Holomorphic Decomposition of `BivarMixedPoly` -/

section PluriharmonicSplit

/-- The pluriharmonic-free part of `P : BivarMixedPoly`, retaining only monomials with positive
holomorphic degree (`a₁ + a₃ ≥ 1`) and positive antiholomorphic degree (`a₂ + a₄ ≥ 1`). -/
noncomputable def pfPartPoly (P : BivarMixedPoly) : BivarMixedPoly :=
  P.filter fun a ↦ 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2

/-- The holomorphic polynomial whose real part equals the pluriharmonic (purely holomorphic and
purely antiholomorphic) part of `hermitianPart P`. -/
noncomputable def holoPartFun (P : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  P.sum fun a c ↦
    if a.2.1 + a.2.2.2 = 0 then c * z.ofLp 0 ^ a.1 * z.ofLp 1 ^ a.2.2.1
    else if a.1 + a.2.2.1 = 0 then conj c * z.ofLp 0 ^ a.2.1 * z.ofLp 1 ^ a.2.2.2
    else 0

/-- `pfPartPoly P` is always pluriharmonic-free. -/
theorem isPluriharmonicFreeBivarPoly_pfPartPoly (P : BivarMixedPoly) :
    IsPluriharmonicFreeBivarPoly (pfPartPoly P) := fun a ha ↦ by
  rw [pfPartPoly, Finsupp.support_filter, Finset.mem_filter] at ha
  exact ha.2

/-- The support of `pfPartPoly P` is a subset of `P.support`. -/
theorem support_pfPartPoly_subset (P : BivarMixedPoly) :
    (pfPartPoly P).support ⊆ P.support := by
  intro a ha
  rw [pfPartPoly, Finsupp.support_filter, Finset.mem_filter] at ha
  exact ha.1

/-- Exact decomposition `hermitianPart P z = (holoPartFun P z).re + hermitianPart (pfPartPoly P) z`
for every `P : BivarMixedPoly` and `z ∈ ℂ²`. -/
theorem hermitianPart_eq_re_holoPartFun_add_pfPartPoly (P : BivarMixedPoly)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart P z = (holoPartFun P z).re + hermitianPart (pfPartPoly P) z := by
  rw [hermitianPart_apply, hermitianPart_apply, mixedPolyEval_def, mixedPolyEval_def, holoPartFun]
  simp only [Finsupp.sum]
  rw [re_finset_sum, re_finset_sum, re_finset_sum, pfPartPoly, Finsupp.support_filter,
    ← Finset.sum_filter_add_sum_filter_not P.support
      (fun a ↦ 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2)]
  rw [add_comm]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not P.support
      (fun a ↦ 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2)]
    have hzero_pf : ∑ a ∈ P.support.filter (fun a ↦ 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2),
        (if a.2.1 + a.2.2.2 = 0 then P a * z.ofLp 0 ^ a.1 * z.ofLp 1 ^ a.2.2.1
          else if a.1 + a.2.2.1 = 0 then conj (P a) * z.ofLp 0 ^ a.2.1 * z.ofLp 1 ^ a.2.2.2
          else 0).re = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hp := (Finset.mem_filter.mp ha).2
      split_ifs <;> first | omega | exact Complex.zero_re
    rw [hzero_pf, zero_add]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hnot := (Finset.mem_filter.mp ha).2
    by_cases hanti : a.2.1 + a.2.2.2 = 0
    · have ha2 : a.2.1 = 0 := by omega
      have ha4 : a.2.2.2 = 0 := by omega
      split_ifs
      simp only [ha2, ha4, pow_zero, mul_one]
    · have hhol : a.1 + a.2.2.1 = 0 := by omega
      have ha1 : a.1 = 0 := by omega
      have ha3 : a.2.2.1 = 0 := by omega
      split_ifs
      simp only [ha1, ha3, pow_zero, mul_one]
      have hconj : conj (P a * conj (z.ofLp 0) ^ a.2.1 * conj (z.ofLp 1) ^ a.2.2.2) =
          conj (P a) * z.ofLp 0 ^ a.2.1 * z.ofLp 1 ^ a.2.2.2 := by
        simp [map_mul, map_pow]
      rw [← hconj, Complex.conj_re]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hp : 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2 := (Finset.mem_filter.mp ha).2
    have hfilt : Finsupp.filter (fun b : ℕ × ℕ × ℕ × ℕ ↦
        1 ≤ b.1 + b.2.2.1 ∧ 1 ≤ b.2.1 + b.2.2.2) P a = P a :=
      Finsupp.filter_apply_pos _ P hp
    rw [hfilt]

/-- `holoPartFun P` is holomorphic (`AnalyticOnNhd ℂ`) on all of `ℂ²`. -/
theorem analyticOnNhd_holoPartFun (P : BivarMixedPoly) :
    AnalyticOnNhd ℂ (holoPartFun P) univ := by
  intro z _
  unfold holoPartFun
  simp only [Finsupp.sum]
  have hp : ∀ i : Fin 2, AnalyticAt ℂ (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp i) z := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt z
  refine Finset.analyticAt_fun_sum P.support fun a _ ↦ ?_
  split_ifs
  · exact (analyticAt_const.mul ((hp 0).pow a.1)).mul ((hp 1).pow a.2.2.1)
  · exact (analyticAt_const.mul ((hp 0).pow a.2.1)).mul ((hp 1).pow a.2.2.2)
  · exact analyticAt_const

/-- Complex homogeneity of `holoPartFun P` when `P` is homogeneous of degree `d`. -/
theorem holoPartFun_smul_of_deg {P : BivarMixedPoly} {d : ℕ}
    (hP : ∀ a ∈ P.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d)
    (ζ : ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    holoPartFun P (ζ • z) = ζ ^ d * holoPartFun P z := by
  unfold holoPartFun
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hd := hP a ha
  split_ifs with h1 h2
  · have hdeg : a.1 + a.2.2.1 = d := by omega
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [← hdeg, pow_add]; ring
  · have hdeg : a.2.1 + a.2.2.2 = d := by omega
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [← hdeg, pow_add]; ring
  · ring

/-- If `P` is homogeneous of degree `d ≥ 1`, then `holoPartFun P 0 = 0`. -/
theorem holoPartFun_zero_of_deg {P : BivarMixedPoly} {d : ℕ} (hd : 1 ≤ d)
    (hP : ∀ a ∈ P.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d) :
    holoPartFun P 0 = 0 := by
  have h := holoPartFun_smul_of_deg hP 0 0
  rw [zero_smul, zero_pow (by omega : d ≠ 0), zero_mul] at h
  exact h

/-- If `P` is homogeneous of degree `d ≥ 2`, then `fderiv ℂ (holoPartFun P) 0 = 0`. -/
theorem fderiv_holoPartFun_zero_of_deg {P : BivarMixedPoly} {d : ℕ} (hd : 2 ≤ d)
    (hP : ∀ a ∈ P.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d) :
    fderiv ℂ (holoPartFun P) 0 = 0 := by
  ext v
  have hdiff : HasFDerivAt (holoPartFun P) (fderiv ℂ (holoPartFun P) 0) ((0 : ℂ) • v) := by
    simpa using (analyticOnNhd_holoPartFun P 0 (mem_univ _)).differentiableAt.hasFDerivAt
  have hsmul : HasFDerivAt (fun ζ : ℂ ↦ ζ • v)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v) (0 : ℂ) :=
    (hasFDerivAt_id (0 : ℂ)).smul_const v
  have h1 := hdiff.comp (0 : ℂ) hsmul
  have hpow : HasDerivAt (fun ζ : ℂ ↦ ζ ^ d * holoPartFun P v) 0 0 := by
    have h1 := (hasDerivAt_pow d (0 : ℂ)).mul_const (holoPartFun P v)
    have h0 : (0 : ℂ) ^ (d - 1) = 0 := zero_pow (by omega)
    simpa [h0] using h1
  have h2 : HasFDerivAt (fun ζ : ℂ ↦ ζ ^ d * holoPartFun P v) (0 : ℂ →L[ℂ] ℂ) 0 := by
    simpa using hpow.hasFDerivAt
  have heq : (holoPartFun P ∘ fun ζ : ℂ ↦ ζ • v) = fun ζ : ℂ ↦ ζ ^ d * holoPartFun P v :=
    funext fun ζ ↦ holoPartFun_smul_of_deg hP ζ v
  rw [heq] at h1
  have huniq := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) (h1.unique h2)
  simpa using huniq

/-- If `P` only involves `z₀, z̄₀`, then `holoPartFun P` ignores `z₁`. -/
theorem holoPartFun_onlyFirst {P : BivarMixedPoly}
    (hP : ∀ a ∈ P.support, a.2.2.1 = 0 ∧ a.2.2.2 = 0) (z : EuclideanSpace ℂ (Fin 2)) :
    holoPartFun P z = holoPartFun P (EuclideanSpace.single 0 (z.ofLp 0)) := by
  unfold holoPartFun
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨h3, h4⟩ := hP a ha
  simp [h3, h4]

/-- If `P` only involves `z₀, z̄₀`, then `hermitianPart P` ignores `z₁`. -/
theorem hermitianPart_onlyFirst {P : BivarMixedPoly}
    (hP : ∀ a ∈ P.support, a.2.2.1 = 0 ∧ a.2.2.2 = 0) (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart P z = hermitianPart P (EuclideanSpace.single 0 (z.ofLp 0)) := by
  rw [hermitianPart_apply, hermitianPart_apply, mixedPolyEval_def, mixedPolyEval_def]
  congr 1
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨h3, h4⟩ := hP a ha
  simp [h3, h4]

end PluriharmonicSplit

/-! ### Analyticity, Homogeneity, `IsBigO`, and Odd-Degree PSH Vanishing -/

section OddDegreePSH

/-- `hermitianPart P` is real-analytic on all of `ℂ²`. -/
theorem analyticOnNhd_hermitianPart (P : BivarMixedPoly) :
    AnalyticOnNhd ℝ (hermitianPart P) univ := by
  intro z _
  have hp : ∀ i : Fin 2, AnalyticAt ℝ (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp i) z := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).analyticAt z
  have hconj : ∀ i : Fin 2,
      AnalyticAt ℝ (fun w : EuclideanSpace ℂ (Fin 2) ↦ conj (w.ofLp i)) z := fun i ↦
    (Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ)).analyticAt z
  have hmix : AnalyticAt ℝ (mixedPolyEval P) z := by
    have hfun : mixedPolyEval P = fun w ↦ ∑ a ∈ P.support,
        P a * w.ofLp 0 ^ a.1 * conj (w.ofLp 0) ^ a.2.1 *
          w.ofLp 1 ^ a.2.2.1 * conj (w.ofLp 1) ^ a.2.2.2 :=
      funext fun w ↦ by rw [mixedPolyEval_def, Finsupp.sum]
    rw [hfun]
    refine Finset.analyticAt_fun_sum P.support fun a _ ↦ ?_
    exact (((analyticAt_const.mul ((hp 0).pow a.1)).mul ((hconj 0).pow a.2.1)).mul
      ((hp 1).pow a.2.2.1)).mul ((hconj 1).pow a.2.2.2)
  exact (Complex.reCLM.analyticAt (mixedPolyEval P z)).comp hmix

/-- If `P : BivarMixedPoly` is homogeneous of total degree `d`, then `hermitianPart P` is
real-homogeneous of degree `d`. -/
theorem isRealHomogeneous_hermitianPart {P : BivarMixedPoly} {d : ℕ}
    (hP : ∀ a ∈ P.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d) :
    IsRealHomogeneous 2 (d : ℝ) (hermitianPart P) := fun t ht z ↦ by
  have hmix : mixedPolyEval P (t • z) = ((t ^ d : ℝ) : ℂ) * mixedPolyEval P z := by
    rw [mixedPolyEval_def, mixedPolyEval_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hd := hP a ha
    have hsmul : ∀ i : Fin 2, (t • z).ofLp i = (t : ℂ) * z.ofLp i := fun i ↦ by
      rw [PiLp.smul_apply, Complex.real_smul]
    simp only [hsmul, map_mul, Complex.conj_ofReal, mul_pow, Complex.ofReal_pow]
    rw [← hd, pow_add, pow_add, pow_add]; ring
  rw [hermitianPart_apply, hermitianPart_apply, hmix, Complex.re_ofReal_mul, Real.rpow_natCast]

/-- If every monomial in `P.support` has total degree at least `d`, then
`hermitianPart P =O[𝓝 0] (fun z ↦ ‖z‖ ^ d)`. -/
theorem hermitianPart_isBigO_pow {P : BivarMixedPoly} {d : ℕ}
    (hP : ∀ a ∈ P.support, d ≤ a.1 + a.2.1 + a.2.2.1 + a.2.2.2) :
    hermitianPart P =O[𝓝 0] (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z‖ ^ d) := by
  let C : ℝ := ∑ a ∈ P.support, ‖P a‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℂ (Fin 2)) zero_lt_one] with z hz
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hcoord : ∀ i : Fin 2, ‖z.ofLp i‖ ≤ ‖z‖ := fun i ↦ PiLp.norm_apply_le z i
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) d)]
  calc |hermitianPart P z|
      ≤ ‖mixedPolyEval P z‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a ∈ P.support,
          ‖P a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
            z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ‖P a‖ * ‖z‖ ^ d := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        simp only [norm_mul, norm_pow, RCLike.norm_conj]
        have hdeg := hP a ha
        have hprod : ‖z.ofLp 0‖ ^ a.1 * ‖z.ofLp 0‖ ^ a.2.1 *
            ‖z.ofLp 1‖ ^ a.2.2.1 * ‖z.ofLp 1‖ ^ a.2.2.2 ≤ ‖z‖ ^ d := by
          calc ‖z.ofLp 0‖ ^ a.1 * ‖z.ofLp 0‖ ^ a.2.1 *
                ‖z.ofLp 1‖ ^ a.2.2.1 * ‖z.ofLp 1‖ ^ a.2.2.2
              ≤ ‖z‖ ^ a.1 * ‖z‖ ^ a.2.1 * ‖z‖ ^ a.2.2.1 * ‖z‖ ^ a.2.2.2 := by
                gcongr <;> exact hcoord _
            _ = ‖z‖ ^ (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) := by
                simp only [pow_add]
            _ ≤ ‖z‖ ^ d := pow_le_pow_of_le_one (norm_nonneg z) hz1 hdeg
        nlinarith [norm_nonneg (P a)]
    _ = C * ‖z‖ ^ d := (Finset.sum_mul _ _ _).symm

/-- For a holomorphic function `g : ℂ → ℂ`, the complex-linear extension of `fderiv ℝ (g.re) ζ`
applied to `1` equals `deriv g ζ`. -/
private lemma extendRCLike_fderiv_re_one {g : ℂ → ℂ} {ζ : ℂ} (hg : DifferentiableAt ℂ g ζ) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun w ↦ (g w).re) ζ) 1 = deriv g ζ := by
  have hfr : HasFDerivAt (fun w ↦ (g w).re)
      (Complex.reCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g ζ)).restrictScalars ℝ)) ζ :=
    Complex.reCLM.hasFDerivAt.comp ζ (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [hfr.fderiv, StrongDual.extendRCLike_apply]
  apply Complex.ext <;> simp

/-- Exact diagonal Levi form of `ζ ↦ (w * ζ ^ A * conj ζ ^ B).re` at `ζ ∈ ℂ`. -/
private lemma re_leviForm_monomial_on_line (w : ℂ) (A B : ℕ) (ζ : ℂ) :
    (TauCeti.leviForm (fun z : ℂ ↦ (w * z ^ A * conj z ^ B).re) ζ 1 1).re =
      ((A : ℂ) * (B : ℂ) * w * ζ ^ (A - 1) * conj ζ ^ (B - 1)).re := by
  let u : ℂ → ℂ := fun z ↦ w * z ^ A
  let v : ℂ → ℂ := fun z ↦ z ^ B
  have hu_an : ContDiffAt ℂ 2 u ζ :=
    contDiffAt_const.mul (contDiffAt_id.pow A)
  have hv_an : ContDiffAt ℂ 2 v ζ := contDiffAt_id.pow B
  have hu_diff : DifferentiableAt ℂ u ζ := hu_an.differentiableAt (by norm_num)
  have hv_diff : DifferentiableAt ℂ v ζ := hv_an.differentiableAt (by norm_num)
  have hiu_an : ContDiffAt ℂ 2 (fun z ↦ -I * u z) ζ := contDiffAt_const.mul hu_an
  have hiv_an : ContDiffAt ℂ 2 (fun z ↦ -I * v z) ζ := contDiffAt_const.mul hv_an
  have hiu_diff : DifferentiableAt ℂ (fun z ↦ -I * u z) ζ := hiu_an.differentiableAt (by norm_num)
  have hiv_diff : DifferentiableAt ℂ (fun z ↦ -I * v z) ζ := hiv_an.differentiableAt (by norm_num)
  have hu_re_cd : ContDiffAt ℝ 2 (fun z ↦ (u z).re) ζ :=
    Complex.reCLM.contDiff.contDiffAt.comp ζ (hu_an.restrict_scalars ℝ)
  have hv_re_cd : ContDiffAt ℝ 2 (fun z ↦ (v z).re) ζ :=
    Complex.reCLM.contDiff.contDiffAt.comp ζ (hv_an.restrict_scalars ℝ)
  have hu_im_cd : ContDiffAt ℝ 2 (fun z ↦ (u z).im) ζ :=
    Complex.imCLM.contDiff.contDiffAt.comp ζ (hu_an.restrict_scalars ℝ)
  have hv_im_cd : ContDiffAt ℝ 2 (fun z ↦ (v z).im) ζ :=
    Complex.imCLM.contDiff.contDiffAt.comp ζ (hv_an.restrict_scalars ℝ)
  have hsplit : (fun z : ℂ ↦ (w * z ^ A * conj z ^ B).re) =
      (fun z ↦ (u z).re * (v z).re) + (fun z ↦ (u z).im * (v z).im) := by
    ext z
    simp only [u, v, Pi.add_apply, Complex.mul_re, ← map_pow, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsplit, TauCeti.leviForm_add (hu_re_cd.mul hv_re_cd) (hu_im_cd.mul hv_im_cd)]
  simp only [LinearMap.add_apply, Complex.add_re]
  have h1 := TauCeti.leviForm_mul_apply hu_re_cd hv_re_cd 1 1
  have h2 := TauCeti.leviForm_mul_apply hu_im_cd hv_im_cd 1 1
  have hlu_re : TauCeti.leviForm (fun z ↦ (u z).re) ζ = 0 := TauCeti.leviForm_re_eq_zero hu_an
  have hlv_re : TauCeti.leviForm (fun z ↦ (v z).re) ζ = 0 := TauCeti.leviForm_re_eq_zero hv_an
  have hlu_im : TauCeti.leviForm (fun z ↦ (u z).im) ζ = 0 := by
    have heq : (fun z ↦ (u z).im) = fun z ↦ (-I * u z).re := by ext z; simp
    rw [heq]; exact TauCeti.leviForm_re_eq_zero hiu_an
  have hlv_im : TauCeti.leviForm (fun z ↦ (v z).im) ζ = 0 := by
    have heq : (fun z ↦ (v z).im) = fun z ↦ (-I * v z).re := by ext z; simp
    rw [heq]; exact TauCeti.leviForm_re_eq_zero hiv_an
  have hdu_re : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ (u z).re) ζ) 1 =
      deriv u ζ := extendRCLike_fderiv_re_one hu_diff
  have hdv_re : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ (v z).re) ζ) 1 =
      deriv v ζ := extendRCLike_fderiv_re_one hv_diff
  have hdu_im : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ (u z).im) ζ) 1 =
      -I * deriv u ζ := by
    have heq : (fun z ↦ (u z).im) = fun z ↦ (-I * u z).re := by ext z; simp
    rw [heq, extendRCLike_fderiv_re_one hiu_diff, deriv_const_mul _ hu_diff]
  have hdv_im : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ (v z).im) ζ) 1 =
      -I * deriv v ζ := by
    have heq : (fun z ↦ (v z).im) = fun z ↦ (-I * v z).re := by ext z; simp
    rw [heq, extendRCLike_fderiv_re_one hiv_diff, deriv_const_mul _ hv_diff]
  have hdu : deriv u ζ = (A : ℂ) * w * ζ ^ (A - 1) := by
    have hd : HasDerivAt u (w * ((A : ℂ) * ζ ^ (A - 1))) ζ :=
      (hasDerivAt_pow A ζ).const_mul w
    rw [hd.deriv]; ring
  have hdv : deriv v ζ = (B : ℂ) * ζ ^ (B - 1) := (hasDerivAt_pow B ζ).deriv
  change (TauCeti.leviForm ((fun z ↦ (u z).re) * (fun z ↦ (v z).re)) ζ 1 1).re +
      (TauCeti.leviForm ((fun z ↦ (u z).im) * (fun z ↦ (v z).im)) ζ 1 1).re = _
  rw [h1, h2, hlu_re, hlv_re, hlu_im, hlv_im, hdu_re, hdv_re, hdu_im, hdv_im, hdu, hdv]
  simp only [LinearMap.zero_apply, mul_zero, zero_add, map_mul, map_neg, Complex.conj_I, neg_neg,
    map_pow, map_natCast]
  have hre : ∀ x y : ℂ,
      ((4 : ℂ)⁻¹ * (conj x * y + conj y * x)).re +
      ((4 : ℂ)⁻¹ * (I * conj x * (-I * y) + I * conj y * (-I * x))).re = (x * conj y).re := by
    intro x y
    have h4 : (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h4, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  have hres := hre ((A : ℂ) * w * ζ ^ (A - 1)) ((B : ℂ) * ζ ^ (B - 1))
  rw [show (A : ℂ) * w * ζ ^ (A - 1) * conj ((B : ℂ) * ζ ^ (B - 1)) =
      (A : ℂ) * (B : ℂ) * w * ζ ^ (A - 1) * conj ζ ^ (B - 1) by
    simp only [map_mul, map_natCast, map_pow]; ring] at hres
  simpa [map_mul, map_natCast, map_pow] using hres

/-- Orthogonality integral `∫ θ in 0..(2 * π), exp (k * θ * I) = 0` for any nonzero `k : ℤ`. -/
private lemma integral_exp_int_mul_I_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * I)) = 0 := by
  have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have heq : (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
      fun θ : ℝ ↦ Complex.exp (((k : ℂ) * I) * (θ : ℂ)) := by
    ext θ; congr 1; ring
  rw [heq, integral_exp_mul_complex hc]
  have h2pi : Complex.exp ((k : ℂ) * I * (2 * (Real.pi : ℂ))) = 1 := by
    rw [show (k : ℂ) * I * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, h2pi, sub_self, zero_div]

/-- **Odd-degree pluriharmonic-free PSH polynomials vanish identically.** If `T : BivarMixedPoly`
is pluriharmonic-free, homogeneous of odd total degree `d`, and `hermitianPart T` is
plurisubharmonic on `ℂ²`, then `hermitianPart T z = 0` for all `z ∈ ℂ²`. -/
theorem hermitianPart_eq_zero_of_odd_psh {T : BivarMixedPoly} {d : ℕ}
    (hT_pf : IsPluriharmonicFreeBivarPoly T)
    (hT_deg : ∀ a ∈ T.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d)
    (hodd : Odd d)
    (hT_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart T z : EReal)) univ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart T z = 0 := by
  let g : ℂ → ℝ := fun ζ ↦ hermitianPart T (ζ • z)
  have hg_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (g ζ : EReal)) univ := by
    let lin : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) z
    have hcomp := hT_psh.comp_continuousLinearMap lin
    exact hcomp.congr fun ζ _ ↦ by simp [g, lin]
  have hg_cd : ContDiff ℝ ∞ g :=
    (contDiff_hermitianPart T).comp
      (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) z).restrictScalars ℝ).contDiff)
  have hL_nonneg : ∀ θ : ℝ, 0 ≤ (TauCeti.leviForm g (Complex.exp (θ * I)) 1 1).re := fun θ ↦
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
      (hg_cd.of_le (by norm_num)).contDiffOn).1 hg_psh (Complex.exp (θ * I)) (mem_univ _) 1
  -- Express `g` as a sum over `T.support`.
  let coeff (a : ℕ × ℕ × ℕ × ℕ) : ℂ :=
    T a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
      z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2
  have hg_sum : g = ∑ a ∈ T.support, fun ζ : ℂ ↦
      (coeff a * ζ ^ (a.1 + a.2.2.1) * conj ζ ^ (a.2.1 + a.2.2.2)).re := by
    ext ζ
    simp only [g, hermitianPart_apply, mixedPolyEval_def, Finsupp.sum, Finset.sum_apply]
    rw [re_finset_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    simp only [coeff, PiLp.smul_apply, smul_eq_mul, map_mul, mul_pow, pow_add]
    ring
  -- Compute the diagonal Levi form along the unit circle `ζ = exp (θ * I)`.
  let freq (a : ℕ × ℕ × ℕ × ℕ) : ℤ := (a.1 + a.2.2.1 : ℤ) - (a.2.1 + a.2.2.2 : ℤ)
  let L : ℝ → ℝ := fun θ ↦ (TauCeti.leviForm g (Complex.exp (θ * I)) 1 1).re
  have hL_formula : ∀ θ : ℝ, L θ = ∑ a ∈ T.support,
      (((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ) * coeff a *
        Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)).re := by
    intro θ
    let ζ : ℂ := Complex.exp (θ * I)
    have hcd_term : ∀ a ∈ T.support, ContDiffAt ℝ 2
        (fun w : ℂ ↦ (coeff a * w ^ (a.1 + a.2.2.1) * conj w ^ (a.2.1 + a.2.2.2)).re) ζ :=
      fun a _ ↦
        (Complex.reCLM.contDiff.comp (((contDiff_const.mul (contDiff_id.pow _)).mul
          ((Complex.conjCLE.contDiff).pow _)))).contDiffAt
    dsimp only [L]
    rw [hg_sum, TauCeti.leviForm_sum T.support hcd_term]
    simp only [LinearMap.sum_apply, re_finset_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨hA, hB⟩ := hT_pf a ha
    rw [re_leviForm_monomial_on_line (coeff a) (a.1 + a.2.2.1) (a.2.1 + a.2.2.2) ζ]
    congr 1
    have hconj_exp : conj ζ = Complex.exp (-(θ : ℂ) * I) := by
      simp only [ζ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        neg_mul]
    rw [hconj_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    have hsub : ((a.1 + a.2.2.1 - 1 : ℕ) : ℂ) - ((a.2.1 + a.2.2.2 - 1 : ℕ) : ℂ) =
        (freq a : ℂ) := by
      dsimp only [freq]
      push_cast [Nat.cast_sub hA, Nat.cast_sub hB]
      ring
    calc ((a.1 + a.2.2.1 - 1 : ℕ) : ℂ) * ((θ : ℂ) * I) +
          ((a.2.1 + a.2.2.2 - 1 : ℕ) : ℂ) * (-(θ : ℂ) * I)
        = (((a.1 + a.2.2.1 - 1 : ℕ) : ℂ) - ((a.2.1 + a.2.2.2 - 1 : ℕ) : ℂ)) *
            ((θ : ℂ) * I) := by ring
      _ = (freq a : ℂ) * (θ : ℂ) * I := by rw [hsub]; ring
  have hfreq_ne_zero : ∀ a ∈ T.support, freq a ≠ 0 := fun a ha ↦ by
    have hd := hT_deg a ha
    obtain ⟨m, rfl⟩ := hodd
    dsimp only [freq]
    omega
  have hfreq_abs_lt : ∀ a ∈ T.support, |freq a| < (d : ℤ) := fun a ha ↦ by
    have hd := hT_deg a ha
    obtain ⟨hA, hB⟩ := hT_pf a ha
    dsimp only [freq]
    rw [abs_lt]
    omega
  -- Step 1: `∫ θ in 0..(2π), L θ = 0`.
  have hL_cont : Continuous L := by
    have hform : L = fun θ : ℝ ↦ ∑ a ∈ T.support,
        (((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ) * coeff a *
          Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)).re := funext hL_formula
    rw [hform]
    fun_prop
  have hL_int_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ) = 0 := by
    have hterm_zero : ∀ a ∈ T.support,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ) * coeff a *
            Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)).re) = 0 := by
      intro a ha
      let C : ℂ := ((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ) * coeff a
      have hint_c : IntervalIntegrable
          (fun θ : ℝ ↦ C * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const))).intervalIntegrable _ _
      have hre := Complex.reCLM.intervalIntegral_comp_comm hint_c
      simp only [Complex.reCLM_apply] at hre
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), (C * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)).re = 0
      rw [hre, intervalIntegral.integral_const_mul,
        integral_exp_int_mul_I_eq_zero (hfreq_ne_zero a ha), mul_zero, Complex.zero_re]
    have hL_eq : L = fun θ : ℝ ↦ ∑ a ∈ T.support,
        (((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ) * coeff a *
          Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)).re := funext hL_formula
    rw [hL_eq]
    rw [intervalIntegral.integral_finsetSum (f := fun a (θ : ℝ) ↦
      (((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ) * coeff a *
        Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)).re) (fun a _ ↦ by
      have hc : Continuous fun θ : ℝ ↦
          (((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ) * coeff a *
            Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)).re := by fun_prop
      exact hc.intervalIntegrable _ _)]
    exact Finset.sum_eq_zero hterm_zero
  -- Step 2: `L ≥ 0` continuous with integral `0` on `[0, 2π]` implies `L θ = 0` on `[0, 2π]`.
  have hL_zero_on : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), L θ = 0 := by
    intro θ hθ
    by_contra hne
    have hpos : 0 < L θ := lt_of_le_of_ne (hL_nonneg θ) (Ne.symm hne)
    have hstrict := intervalIntegral.integral_pos (a := 0) (b := 2 * Real.pi)
      (by positivity : (0 : ℝ) < 2 * Real.pi) hL_cont.continuousOn
      (fun x _ ↦ hL_nonneg x) ⟨θ, hθ, hpos⟩
    linarith
  -- Step 3: Rewrite `L θ` as complex Fourier sum `∑ k ∈ Ioo (-d) d, ((d^2 - k^2)/4) α_k e^{i k θ}`
  -- and test against `e^{-i k θ}` to force every Fourier mode `α_k = 0`.
  let S : Finset ℤ := Finset.Ioo (-(d : ℤ)) (d : ℤ)
  let α (k : ℤ) : ℂ :=
    (2 : ℂ)⁻¹ * ((∑ a ∈ T.support.filter (fun a ↦ freq a = k), coeff a) +
      (∑ a ∈ T.support.filter (fun a ↦ -freq a = k), conj (coeff a)))
  have hfourier_h : ∀ θ : ℝ, (g (Complex.exp (θ * I)) : ℂ) =
      ∑ k ∈ S, α k * Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
    intro θ
    have hg_val : (g (Complex.exp (θ * I)) : ℂ) =
        ∑ a ∈ T.support, (2 : ℂ)⁻¹ *
          (coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I) +
            conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I)) := by
      rw [hg_sum]
      simp only [Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hconj_exp : conj (Complex.exp ((θ : ℂ) * I)) = Complex.exp (-(θ : ℂ) * I) := by
        rw [← Complex.exp_conj]; simp
      have hterm : coeff a * Complex.exp ((θ : ℂ) * I) ^ (a.1 + a.2.2.1) *
          conj (Complex.exp ((θ : ℂ) * I)) ^ (a.2.1 + a.2.2.2) =
          coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I) := by
        rw [hconj_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
        congr 2
        dsimp only [freq]; push_cast; ring
      rw [hterm, Complex.re_eq_add_conj]
      have hconj_term : conj (coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)) =
          conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I) := by
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
        ring
      rw [hconj_term]; ring
    rw [hg_val]
    have hsplit1 : (∑ a ∈ T.support, coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)) =
        ∑ k ∈ S, (∑ a ∈ T.support.filter (fun a ↦ freq a = k), coeff a) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
      have hmem : ∀ a ∈ T.support, freq a ∈ S := fun a ha ↦ by
        rw [Finset.mem_Ioo]; exact abs_lt.mp (hfreq_abs_lt a ha)
      rw [← Finset.sum_fiberwise_of_maps_to hmem]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [(Finset.mem_filter.mp ha).2]
    have hsplit2 : (∑ a ∈ T.support, conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I)) =
        ∑ k ∈ S, (∑ a ∈ T.support.filter (fun a ↦ -freq a = k), conj (coeff a)) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
      have hmem : ∀ a ∈ T.support, -freq a ∈ S := fun a ha ↦ by
        rw [Finset.mem_Ioo]; have h := abs_lt.mp (hfreq_abs_lt a ha); omega
      rw [← Finset.sum_fiberwise_of_maps_to hmem]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hk : -freq a = k := (Finset.mem_filter.mp ha).2
      rw [show (-freq a : ℂ) = (k : ℂ) by exact_mod_cast hk]
    calc ∑ a ∈ T.support, (2 : ℂ)⁻¹ *
            (coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I) +
              conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I))
        = (2 : ℂ)⁻¹ * ((∑ a ∈ T.support, coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)) +
            (∑ a ∈ T.support, conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ k ∈ S, α k * Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
          rw [hsplit1, hsplit2, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [α]; ring
  have hfourier_L : ∀ θ : ℝ, (L θ : ℂ) =
      ∑ k ∈ S, ((((d : ℤ) ^ 2 - k ^ 2 : ℤ) : ℂ) / 4) * α k *
        Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
    intro θ
    have hAB : ∀ a ∈ T.support,
        (((a.1 + a.2.2.1 : ℕ) : ℂ) * ((a.2.1 + a.2.2.2 : ℕ) : ℂ)) =
          ((((d : ℤ) ^ 2 - (freq a) ^ 2 : ℤ) : ℂ) / 4) := fun a ha ↦ by
      have hd := hT_deg a ha
      dsimp only [freq]
      have hd' : ((a.1 : ℂ) + (a.2.2.1 : ℂ)) + ((a.2.1 : ℂ) + (a.2.2.2 : ℂ)) = (d : ℂ) := by
        exact_mod_cast (show a.1 + a.2.2.1 + (a.2.1 + a.2.2.2) = d by omega)
      push_cast
      rw [← hd']
      ring
    have hL_val : (L θ : ℂ) =
        ∑ a ∈ T.support, (2 : ℂ)⁻¹ *
          (((((d : ℤ) ^ 2 - (freq a) ^ 2 : ℤ) : ℂ) / 4) *
            (coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I) +
              conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I))) := by
      rw [hL_formula θ, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hAB a ha, Complex.re_eq_add_conj]
      have hreal_fac : conj ((((d : ℤ) ^ 2 - freq a ^ 2 : ℤ) : ℂ) / 4) =
          ((((d : ℤ) ^ 2 - freq a ^ 2 : ℤ) : ℂ) / 4) := by
        simp [map_div₀, map_ofNat]
      have hconj_term : conj (coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)) =
          conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I) := by
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
        ring
      rw [mul_assoc, map_mul, hreal_fac, hconj_term]
      ring
    rw [hL_val]
    have hsplit1 : (∑ a ∈ T.support, ((((d : ℤ) ^ 2 - freq a ^ 2 : ℤ) : ℂ) / 4) * coeff a *
          Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)) =
        ∑ k ∈ S, ((((d : ℤ) ^ 2 - k ^ 2 : ℤ) : ℂ) / 4) *
          (∑ a ∈ T.support.filter (fun a ↦ freq a = k), coeff a) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
      have hmem : ∀ a ∈ T.support, freq a ∈ S := fun a ha ↦ by
        rw [Finset.mem_Ioo]; exact abs_lt.mp (hfreq_abs_lt a ha)
      rw [← Finset.sum_fiberwise_of_maps_to hmem]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [(Finset.mem_filter.mp ha).2]
    have hsplit2 : (∑ a ∈ T.support, ((((d : ℤ) ^ 2 - freq a ^ 2 : ℤ) : ℂ) / 4) * conj (coeff a) *
          Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I)) =
        ∑ k ∈ S, ((((d : ℤ) ^ 2 - k ^ 2 : ℤ) : ℂ) / 4) *
          (∑ a ∈ T.support.filter (fun a ↦ -freq a = k), conj (coeff a)) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
      have hmem : ∀ a ∈ T.support, -freq a ∈ S := fun a ha ↦ by
        rw [Finset.mem_Ioo]; have h := abs_lt.mp (hfreq_abs_lt a ha); omega
      rw [← Finset.sum_fiberwise_of_maps_to hmem]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hk : -freq a = k := (Finset.mem_filter.mp ha).2
      have hk_sq : freq a ^ 2 = k ^ 2 := by rw [← hk]; ring
      rw [hk_sq, show (-freq a : ℂ) = (k : ℂ) by exact_mod_cast hk]
    calc ∑ a ∈ T.support, (2 : ℂ)⁻¹ *
            (((((d : ℤ) ^ 2 - freq a ^ 2 : ℤ) : ℂ) / 4) *
              (coeff a * Complex.exp ((freq a : ℂ) * (θ : ℂ) * I) +
                conj (coeff a) * Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I)))
        = (2 : ℂ)⁻¹ *
            ((∑ a ∈ T.support, ((((d : ℤ) ^ 2 - freq a ^ 2 : ℤ) : ℂ) / 4) * coeff a *
              Complex.exp ((freq a : ℂ) * (θ : ℂ) * I)) +
            (∑ a ∈ T.support, ((((d : ℤ) ^ 2 - freq a ^ 2 : ℤ) : ℂ) / 4) * conj (coeff a) *
              Complex.exp ((-freq a : ℂ) * (θ : ℂ) * I))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ k ∈ S, ((((d : ℤ) ^ 2 - k ^ 2 : ℤ) : ℂ) / 4) * α k *
            Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
          rw [hsplit1, hsplit2, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [α]; ring
  -- Step 4: Every Fourier coefficient `α j` (`j ∈ S`) vanishes.
  have hα_zero : ∀ j ∈ S, α j = 0 := by
    intro j hj
    have hint0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (L θ : ℂ) * Complex.exp (-(j : ℂ) * (θ : ℂ) * I)) = 0 := by
      have hcongr : EqOn (fun θ : ℝ ↦ (L θ : ℂ) * Complex.exp (-(j : ℂ) * (θ : ℂ) * I))
          (fun _ ↦ (0 : ℂ)) (uIcc (0 : ℝ) (2 * Real.pi)) := fun θ hθ ↦ by
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        simp [hL_zero_on θ hθ]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hcalc : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (L θ : ℂ) * Complex.exp (-(j : ℂ) * (θ : ℂ) * I)) =
        (((2 * Real.pi : ℝ) : ℂ)) * (((((d : ℤ) ^ 2 - j ^ 2 : ℤ) : ℂ) / 4) * α j) := by
      have hexp : (fun θ : ℝ ↦ (L θ : ℂ) * Complex.exp (-(j : ℂ) * (θ : ℂ) * I)) =
          fun θ : ℝ ↦ ∑ k ∈ S, (((((d : ℤ) ^ 2 - k ^ 2 : ℤ) : ℂ) / 4) * α k) *
            Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * I) := by
        ext θ
        rw [hfourier_L θ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hexp]
      rw [intervalIntegral.integral_finsetSum (f := fun k (θ : ℝ) ↦
        (((((d : ℤ) ^ 2 - k ^ 2 : ℤ) : ℂ) / 4) * α k) *
          Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * I)) (fun k _ ↦ by
        have hc : Continuous fun θ : ℝ ↦
            (((((d : ℤ) ^ 2 - k ^ 2 : ℤ) : ℂ) / 4) * α k) *
              Complex.exp (((k - j : ℤ) : ℂ) * (θ : ℂ) * I) := by fun_prop
        exact hc.intervalIntegrable _ _)]
      rw [Finset.sum_eq_single j]
      · simp [intervalIntegral.integral_const_mul, sub_zero]; ring
      · intro k _ hkj
        rw [intervalIntegral.integral_const_mul,
          integral_exp_int_mul_I_eq_zero (sub_ne_zero.mpr hkj), mul_zero]
      · intro hnot; exact absurd hj hnot
    rw [hcalc] at hint0
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hd2_ne : ((((d : ℤ) ^ 2 - j ^ 2 : ℤ) : ℂ) / 4) ≠ 0 := by
      have hj_lt := Finset.mem_Ioo.mp hj
      have hpos : (0 : ℤ) < (d : ℤ) ^ 2 - j ^ 2 := by nlinarith
      exact div_ne_zero (Int.cast_ne_zero.mpr hpos.ne') (by norm_num)
    rcases mul_eq_zero.mp hint0 with h | h
    · exact absurd h h2pi_ne
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hd2_ne
      · exact h'
  -- Step 5: Evaluate `hfourier_h 0` to conclude `hermitianPart T z = 0`.
  have hg1 : (g (Complex.exp ((0 : ℝ) * I)) : ℂ) = 0 := by
    rw [hfourier_h 0]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [hα_zero k hk]
  have hg1' : g 1 = 0 := by
    have := Complex.ofReal_eq_zero.mp hg1
    simpa using this
  simpa [g] using hg1'

end OddDegreePSH

end Complex
