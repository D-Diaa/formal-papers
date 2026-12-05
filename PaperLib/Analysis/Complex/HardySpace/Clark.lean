module

public import PaperLib.Analysis.Complex.HardySpace.Sarason
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import PaperLib.Analysis.Fourier.TakenakaMalmquist
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Blaschke Preimages, Clark Orthonormal Bases, and Model-Space Conjugation

Develops unimodular-phase finite Blaschke products, the Blaschke preimage theorem on the unit
circle, the Christoffel–Darboux identity for the Takenaka–Malmquist system, boundary Clark
reproducing kernels and Clark orthonormal bases of finite-Blaschke model spaces, and the
canonical antiunitary conjugation `ModelSpace.modelSpaceConjugation` on
`TauCeti.innerModelSpace θ` for arbitrary inner multipliers `θ`.

## Main declarations

- `ModelSpace.blaschkeDisk`, `ModelSpace.blaschkeLp`, `ModelSpace.blaschkeDisk_eq_blaschkeProduct`,
  `ModelSpace.norm_blaschkeDisk_eq_one`, `ModelSpace.norm_blaschkeDisk_lt_one`,
  `ModelSpace.one_lt_norm_blaschkeDisk`, `ModelSpace.isInnerMultiplier_blaschkeLp`,
  `ModelSpace.coeFn_blaschkeLp`, `ModelSpace.innerModelSpace_blaschkeLp_eq_takenakaMalmquistSpan`,
  `ModelSpace.finrank_innerModelSpace_blaschkeLp`: unimodular-phase finite Blaschke products and
  model-space dimension.
- `ModelSpace.blaschkeNumPoly`, `ModelSpace.blaschkeDenPoly`, `ModelSpace.blaschkePreimagePoly`,
  `ModelSpace.logDeriv_blaschkeDisk_sphere`, `ModelSpace.deriv_blaschkeDisk_ne_zero_of_mem_sphere`,
  `ModelSpace.nodup_roots_blaschkePreimagePoly`, `ModelSpace.card_roots_blaschkePreimagePoly`,
  `ModelSpace.exists_injective_circle_preimage_blaschkeDisk`: the Blaschke preimage theorem.
- `ModelSpace.takenakaMalmquistEval`, `ModelSpace.christoffel_darboux_takenakaMalmquist`,
  `ModelSpace.clarkKernel`, `ModelSpace.clarkKernel_mem_innerModelSpace`,
  `ModelSpace.coeFn_clarkKernel_ae`, `ModelSpace.inner_clarkKernel_clarkKernel`,
  `ModelSpace.clarkBasis`, `ModelSpace.coe_clarkBasis`: Christoffel–Darboux, Clark kernels,
  and bases.
- `ModelSpace.modelSpaceConjugation`, `ModelSpace.coe_modelSpaceConjugation_ae`,
  `ModelSpace.isConjugation_modelSpaceConjugation`, `ModelSpace.modelSpaceConjugation_clarkKernel`:
  canonical antiunitary conjugation $(C_\theta f)(t) = \theta(t) \overline{e_1(t)} \overline{f(t)}$.
- Concrete `n = 1` and `n = 2` witnesses in `Section 5`.

## References

- D. N. Clark, *One dimensional perturbations of restricted shifts*, J. Analyse Math. 25 (1972).
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and Their Operators*,
  Cambridge University Press (2016).
- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications*, Trans. Amer. Math.
  Soc. 358 (2006), 1285–1315.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace Polynomial

namespace ModelSpace
open TauCeti

/-! ### Private circle, measure, and algebraic helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma circle_mul_conj (z : Circle) : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
  rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]

private lemma conj_circle_mul (z : Circle) : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by
  rw [mul_comm, circle_mul_conj]

private lemma ae_toC_ne_circle (ζ : Circle) : ∀ᵐ t : UnitAddCircle ∂μT, toC t ≠ (ζ : ℂ) := by
  let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let t₀ : UnitAddCircle := h.symm ζ
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective t₀
  have hpre : (((↑) : ℝ → UnitAddCircle) ⁻¹' {t₀}) =
      Set.range (fun n : ℤ ↦ x₀ + (n : ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, ← hx₀,
      QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩,
      fun ⟨n, hnx⟩ ↦ ⟨-n, by push_cast; linarith⟩⟩
  have hnull : μT {t₀} = 0 := by
    rw [← haar_vol, ← AddCircle.volume_preimage_coe_eq_zero_iff, hpre]
    exact (Set.countable_range _).measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) hnull
  have hcircle : AddCircle.toCircle t = ζ := Circle.ext (by by_contra hne; exact ht hne)
  apply h.injective; rw [AddCircle.homeomorphCircle_apply, h.apply_symm_apply]; exact hcircle

private lemma one_sub_conj_circle_mul_ne_zero {ζ₁ ζ₂ : Circle} (hne : ζ₁ ≠ ζ₂) :
    1 - starRingEnd ℂ (ζ₁ : ℂ) * (ζ₂ : ℂ) ≠ 0 := by
  intro h0
  have hmul : starRingEnd ℂ (ζ₁ : ℂ) * (ζ₂ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
  have heq : (ζ₂ : ℂ) = (ζ₁ : ℂ) := by
    calc (ζ₂ : ℂ) = ((ζ₁ : ℂ) * starRingEnd ℂ (ζ₁ : ℂ)) * (ζ₂ : ℂ) := by
          rw [circle_mul_conj, one_mul]
      _ = (ζ₁ : ℂ) * (starRingEnd ℂ (ζ₁ : ℂ) * (ζ₂ : ℂ)) := by ring
      _ = (ζ₁ : ℂ) := by rw [hmul, mul_one]
  exact hne (Circle.ext heq.symm)

private lemma one_sub_conj_circle_mul_ne_zero' {ζ : Circle} {z : ℂ} (hne : z ≠ (ζ : ℂ)) :
    1 - starRingEnd ℂ (ζ : ℂ) * z ≠ 0 := by
  intro h0
  have hmul : starRingEnd ℂ (ζ : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
  apply hne
  calc z = ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * z := by rw [circle_mul_conj, one_mul]
    _ = (ζ : ℂ) * (starRingEnd ℂ (ζ : ℂ) * z) := by ring
    _ = (ζ : ℂ) := by rw [hmul, mul_one]

private lemma linearMap_range_smul {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {c : ℂ} (hc : c ≠ 0) (T : E →ₗ[ℂ] F) :
    LinearMap.range (c • T) = LinearMap.range T := by
  ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, hx ▸ T.map_smul c x⟩,
    fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by rw [T.map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]⟩⟩

/-! ### Section 1: Unimodular-phase finite Blaschke products -/

section UnimodularBlaschke

/-- The unimodular-phase finite Blaschke product
$B_{u, a}(z) = u \prod_{j < n} b_{a_j}(z)$ on $\mathbb{C}$ associated with phase
`u : Circle` and pole tuple `a : Fin n → Metric.ball (0 : ℂ) 1`. -/
def blaschkeDisk (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (z : ℂ) : ℂ :=
  (u : ℂ) * finiteBlaschkeDisk a z

/-- Defining formula for `ModelSpace.blaschkeDisk`. -/
theorem blaschkeDisk_def (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (z : ℂ) :
    blaschkeDisk u a z = (u : ℂ) * finiteBlaschkeDisk a z := by rfl

/-- An empty unimodular-phase Blaschke product is constant with value `(u : ℂ)`. -/
@[simp, grind =]
theorem blaschkeDisk_zero (u : Circle) (a : Fin 0 → Metric.ball (0 : ℂ) 1) (z : ℂ) :
    blaschkeDisk u a z = (u : ℂ) := by
  rw [blaschkeDisk_def, finiteBlaschkeDisk_zero, mul_one]

/-- Every pole in `Finset.univ.val.map (fun j ↦ (a j : ℂ))` lies in the open unit disc. -/
theorem isUnitDiscBlaschkeZeros_map_ball {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    Complex.IsUnitDiscBlaschkeZeros (Finset.univ.val.map fun j : Fin n ↦ (a j : ℂ)) := by
  rw [Complex.isUnitDiscBlaschkeZeros_iff]
  rintro c hc; rw [Multiset.mem_map] at hc; rcases hc with ⟨j, _, rfl⟩
  exact mem_ball_zero_iff.mp (a j).2

private lemma map_ball_ne_zero {n : ℕ} (hn : 0 < n) (a : Fin n → Metric.ball (0 : ℂ) 1) :
    (Finset.univ.val.map fun j : Fin n ↦ (a j : ℂ)) ≠ 0 := by
  intro h0
  have hcard := congrArg Multiset.card h0
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    Multiset.card_zero] at hcard
  omega

/-- `ModelSpace.blaschkeDisk` coincides pointwise with `Complex.blaschkeProduct` on the multiset
of poles of `a`. -/
theorem blaschkeDisk_eq_blaschkeProduct (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (z : ℂ) :
    blaschkeDisk u a z =
      Complex.blaschkeProduct u (Finset.univ.val.map fun j : Fin n ↦ (a j : ℂ)) z := by
  have hbf (c : ℂ) : blaschkeFactorDisk c z = Complex.blaschkeFactor c z := by
    rw [blaschkeFactorDisk_def, Complex.blaschkeFactor_def]
  rw [blaschkeDisk_def, finiteBlaschkeDisk_def, Complex.blaschkeProduct_def, Multiset.map_map,
    Finset.prod_eq_multiset_prod]
  simp only [Function.comp_apply, hbf]

/-- Every unimodular-phase finite Blaschke product has modulus `1` on the unit circle. -/
theorem norm_blaschkeDisk_eq_one (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖blaschkeDisk u a z‖ = 1 := by
  rw [blaschkeDisk_eq_blaschkeProduct]
  exact Complex.norm_blaschkeProduct_eq_one u (isUnitDiscBlaschkeZeros_map_ball a)
    (mem_sphere_zero_iff_norm.mpr hz)

/-- For `0 < n`, `ModelSpace.blaschkeDisk` maps the open unit disc strictly inside itself. -/
theorem norm_blaschkeDisk_lt_one (u : Circle) {n : ℕ} (hn : 0 < n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖blaschkeDisk u a z‖ < 1 := by
  rw [blaschkeDisk_eq_blaschkeProduct]
  exact Complex.norm_blaschkeProduct_lt_one u (isUnitDiscBlaschkeZeros_map_ball a)
    (map_ball_ne_zero hn a) (mem_ball_zero_iff.mpr hz)

/-- Outside the closed unit disc away from its poles, a non-empty `ModelSpace.blaschkeDisk` has
modulus strictly greater than `1`. -/
theorem one_lt_norm_blaschkeDisk (u : Circle) {n : ℕ} (hn : 0 < n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : 1 < ‖z‖)
    (hden : ∀ j : Fin n, starRingEnd ℂ (a j : ℂ) * z ≠ 1) :
    1 < ‖blaschkeDisk u a z‖ := by
  rw [blaschkeDisk_eq_blaschkeProduct]
  refine Complex.one_lt_norm_blaschkeProduct u (isUnitDiscBlaschkeZeros_map_ball a)
    (map_ball_ne_zero hn a) hz ?_
  intro c hc; rw [Multiset.mem_map] at hc; rcases hc with ⟨j, _, rfl⟩; exact hden j

/-- On the closed unit disc, `ModelSpace.blaschkeDisk` has modulus at most `1`. -/
theorem norm_blaschkeDisk_le_one_closedBall (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖blaschkeDisk u a z‖ ≤ 1 := by
  rw [blaschkeDisk_def, norm_mul, Circle.norm_coe, one_mul]
  exact norm_finiteBlaschkeDisk_le_one_closedBall a hz

/-- `ModelSpace.blaschkeDisk` is complex-analytic on an open neighborhood of `closedBall 0 1`. -/
theorem analyticOnNhd_blaschkeDisk_closedBall (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (blaschkeDisk u a) (Metric.closedBall 0 1) := fun z hz ↦
  analyticAt_const.mul (analyticOnNhd_finiteBlaschkeDisk_closedBall a z hz)

/-- The unimodular-phase finite Blaschke product as an element of `L∞(UnitAddCircle)`. -/
def blaschkeLp (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (u : ℂ) • finiteBlaschkeLp a

/-- Defining formula for `ModelSpace.blaschkeLp`. -/
theorem blaschkeLp_def (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    blaschkeLp u a = (u : ℂ) • finiteBlaschkeLp a := by rfl

/-- Every unimodular-phase finite Blaschke multiplier is an inner multiplier. -/
theorem isInnerMultiplier_blaschkeLp (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) : IsInnerMultiplier (blaschkeLp u a) := by
  rw [blaschkeLp_def]; exact (isInnerMultiplier_finiteBlaschkeLp a).smul_circle u

/-- Almost-everywhere boundary formula for `ModelSpace.blaschkeLp`. -/
theorem coeFn_blaschkeLp (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    (blaschkeLp u a : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ blaschkeDisk u a (AddCircle.toCircle t : ℂ) := by
  rw [blaschkeLp_def]
  filter_upwards [Lp.coeFn_smul (u : ℂ) (finiteBlaschkeLp a), coeFn_finiteBlaschkeLp a]
    with t hsmul hfin
  rw [hsmul, Pi.smul_apply, hfin, smul_eq_mul, blaschkeDisk_def]

/-- Multiplying a Hardy function by `blaschkeLp u a` multiplies its disc function by
`blaschkeDisk u a`. -/
theorem diskFunction_toeplitz_blaschkeLp (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (toeplitz (blaschkeLp u a) f).diskFunction w =
      blaschkeDisk u a w * f.diskFunction w := by
  rw [blaschkeLp_def, map_smul, smul_apply, HardySpace.diskFunction_smul,
    diskFunction_toeplitz_finiteBlaschkeLp a f hw, blaschkeDisk_def, mul_assoc]

/-- The model space of `blaschkeLp u a` coincides with the Takenaka–Malmquist span
`takenakaMalmquistSpan a`. -/
theorem innerModelSpace_blaschkeLp_eq_takenakaMalmquistSpan (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    innerModelSpace (blaschkeLp u a) = takenakaMalmquistSpan a := by
  have hrange : LinearMap.range (toeplitz (blaschkeLp u a)).toLinearMap =
      LinearMap.range (toeplitz (finiteBlaschkeLp a)).toLinearMap := by
    rw [blaschkeLp_def, map_smul]
    exact linearMap_range_smul (Circle.coe_ne_zero u) (toeplitz (finiteBlaschkeLp a)).toLinearMap
  have hcomp : CompleteSpace (takenakaMalmquistSpan a) := completeSpace_takenakaMalmquistSpan a
  rw [innerModelSpace_def, hrange]
  change (toeplitz (finiteBlaschkeLp a)).rangeᗮ = takenakaMalmquistSpan a
  rw [← orthogonal_takenakaMalmquistSpan_eq_range a, Submodule.orthogonal_orthogonal]

/-- The complex dimension of the model space `innerModelSpace (blaschkeLp u a)` is `n`. -/
theorem finrank_innerModelSpace_blaschkeLp (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    Module.finrank ℂ (innerModelSpace (blaschkeLp u a)) = n := by
  rw [innerModelSpace_blaschkeLp_eq_takenakaMalmquistSpan u a]
  let v : Fin n → takenakaMalmquistSpan a := fun k ↦
    ⟨takenakaMalmquist a k, by rw [takenakaMalmquistSpan_def]; exact Submodule.subset_span ⟨k, rfl⟩⟩
  have hv_on : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp (orthonormal_takenakaMalmquist a) i j
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℂ (Set.range (takenakaMalmquist a)) := by
      rwa [← takenakaMalmquistSpan_def]
    refine Submodule.span_induction (p := fun y hy ↦
      (⟨y, by rw [takenakaMalmquistSpan_def]; exact hy⟩ : takenakaMalmquistSpan a) ∈
        Submodule.span ℂ (Set.range v)) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
    · exact Submodule.zero_mem _
    · intro _ _ _ _ hx1 hy1; exact Submodule.add_mem _ hx1 hy1
    · intro c _ _ hx1; exact Submodule.smul_mem _ c hx1
  let b : OrthonormalBasis (Fin n) ℂ (takenakaMalmquistSpan a) :=
    OrthonormalBasis.mk hv_on hv_span
  rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]

end UnimodularBlaschke

/-! ### Section 2: The Blaschke preimage theorem -/

section BlaschkePreimage

/-- Numerator polynomial $P_{u, a}(X) = u \prod_{j < n} (X - a_j)$ of `blaschkeDisk u a`. -/
def blaschkeNumPoly (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) : ℂ[X] :=
  Polynomial.C (u : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j : ℂ))

/-- Defining formula for `ModelSpace.blaschkeNumPoly`. -/
theorem blaschkeNumPoly_def (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    blaschkeNumPoly u a =
      Polynomial.C (u : ℂ) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j : ℂ)) := by rfl

/-- Denominator polynomial $Q_a(X) = \prod_{j < n} (1 - \overline{a_j} X)$ of
`blaschkeDisk u a`. -/
def blaschkeDenPoly {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) : ℂ[X] :=
  ∏ j : Fin n, (1 - Polynomial.C (starRingEnd ℂ (a j : ℂ)) * Polynomial.X)

/-- Defining formula for `ModelSpace.blaschkeDenPoly`. -/
theorem blaschkeDenPoly_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    blaschkeDenPoly a =
      ∏ j : Fin n, (1 - Polynomial.C (starRingEnd ℂ (a j : ℂ)) * Polynomial.X) := by rfl

/-- Preimage polynomial $R_{u, a, \alpha}(X) = P_{u, a}(X) - \alpha Q_a(X)$ whose roots in
$\overline{\mathbb{D}}$ are the solutions to $B_{u, a}(z) = \alpha$. -/
def blaschkePreimagePoly (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (α : Circle) : ℂ[X] :=
  blaschkeNumPoly u a - Polynomial.C (α : ℂ) * blaschkeDenPoly a

/-- Defining formula for `ModelSpace.blaschkePreimagePoly`. -/
theorem blaschkePreimagePoly_def (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (α : Circle) :
    blaschkePreimagePoly u a α =
      blaschkeNumPoly u a - Polynomial.C (α : ℂ) * blaschkeDenPoly a := by rfl

/-- Rational polynomial representation of `ModelSpace.blaschkeDisk`. -/
theorem blaschkeDisk_eq_eval_div (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (z : ℂ) : blaschkeDisk u a z = (blaschkeNumPoly u a).eval z / (blaschkeDenPoly a).eval z := by
  rw [blaschkeDisk_def, finiteBlaschkeDisk_def, blaschkeNumPoly_def, blaschkeDenPoly_def,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_prod,
    mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ by simp [blaschkeFactorDisk_def]

/-- The denominator polynomial `blaschkeDenPoly a` never vanishes on `closedBall 0 1`. -/
theorem eval_blaschkeDenPoly_ne_zero_of_mem_closedBall {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (blaschkeDenPoly a).eval z ≠ 0 := by
  rw [blaschkeDenPoly_def, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.mp hz)
    (mem_ball_zero_iff.mp (a j).2)

private lemma natDegree_le_and_coeff_denProd {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (s : Finset (Fin n)) :
    (∏ j ∈ s, (1 - Polynomial.C (starRingEnd ℂ (a j : ℂ)) * Polynomial.X)).natDegree ≤ s.card ∧
      (∏ j ∈ s, (1 - Polynomial.C (starRingEnd ℂ (a j : ℂ)) * Polynomial.X)).coeff s.card =
        ∏ j ∈ s, (-starRingEnd ℂ (a j : ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hcard : (insert j s).card = s.card + 1 := Finset.card_insert_of_notMem hj
    rw [Finset.prod_insert hj, Finset.prod_insert hj, hcard]
    let f : ℂ[X] := 1 - Polynomial.C (starRingEnd ℂ (a j : ℂ)) * Polynomial.X
    let g : ℂ[X] := ∏ i ∈ s, (1 - Polynomial.C (starRingEnd ℂ (a i : ℂ)) * Polynomial.X)
    have hf_deg : f.natDegree ≤ 1 := le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (by simp)
        (by simpa using Polynomial.natDegree_C_mul_X_pow_le (starRingEnd ℂ (a j : ℂ)) 1))
    refine ⟨(Polynomial.natDegree_mul_le).trans (by linarith [ih.1]), ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 1]
    · have hf1 : f.coeff 1 = -starRingEnd ℂ (a j : ℂ) := by simp [f, Polynomial.coeff_one]
      rw [hf1, Nat.add_sub_cancel, ih.2]
    · intro k _ hk1; dsimp only
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1),
          mul_zero]
      · have hf0 : f.coeff k = 0 := by
          simp [f, Polynomial.coeff_one, Polynomial.coeff_X, hk0, hk1.symm]
        rw [hf0, zero_mul]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma natDegree_and_coeff_numProd {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (s : Finset (Fin n)) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j : ℂ))).Monic ∧
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j : ℂ))).natDegree = s.card := by
  classical
  refine ⟨Polynomial.monic_prod_of_monic s _ fun _ _ ↦ Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic s _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp

/-- For `1 ≤ n`, the preimage polynomial `blaschkePreimagePoly u a α` has `natDegree = n`. -/
theorem natDegree_blaschkePreimagePoly (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) (α : Circle) :
    (blaschkePreimagePoly u a α).natDegree = n := by
  have hP := natDegree_and_coeff_numProd a Finset.univ
  have hQ := natDegree_le_and_coeff_denProd a Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hP hQ
  let P₀ : ℂ[X] := ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j : ℂ))
  have hP_deg : (blaschkeNumPoly u a).natDegree = n := by
    rw [blaschkeNumPoly_def, Polynomial.natDegree_C_mul (Circle.coe_ne_zero u)]; exact hP.2
  have hP_coeff : (blaschkeNumPoly u a).coeff n = (u : ℂ) := by
    rw [blaschkeNumPoly_def, Polynomial.coeff_C_mul]
    have hlead : P₀.coeff n = 1 := by rw [← hP.2]; exact hP.1.leadingCoeff
    change (u : ℂ) * P₀.coeff n = (u : ℂ); rw [hlead, mul_one]
  have hQ_deg : (Polynomial.C (α : ℂ) * blaschkeDenPoly a).natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by rw [blaschkeDenPoly_def]; exact hQ.1)
  have hle : (blaschkePreimagePoly u a α).natDegree ≤ n := by
    rw [blaschkePreimagePoly_def]
    exact Polynomial.natDegree_sub_le_iff_left hQ_deg |>.mpr hP_deg.le
  have hcoeff_ne : (blaschkePreimagePoly u a α).coeff n ≠ 0 := by
    rw [blaschkePreimagePoly_def, Polynomial.coeff_sub, hP_coeff, Polynomial.coeff_C_mul,
      blaschkeDenPoly_def, hQ.2]
    intro hzero
    have hnorm := congrArg norm (sub_eq_zero.mp hzero)
    rw [Circle.norm_coe, norm_mul, Circle.norm_coe, one_mul, norm_prod] at hnorm
    have hprod_lt : ∏ j : Fin n, ‖-starRingEnd ℂ (a j : ℂ)‖ < 1 := by
      let j₀ : Fin n := ⟨0, hn⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖-starRingEnd ℂ (a j : ℂ)‖)
        (Finset.mem_univ j₀)]
      have hj₀ : ‖-starRingEnd ℂ (a j₀ : ℂ)‖ < 1 := by
        rw [norm_neg, Complex.norm_conj]; exact mem_ball_zero_iff.mp (a j₀).2
      have hrest : ∏ j ∈ Finset.univ.erase j₀, ‖-starRingEnd ℂ (a j : ℂ)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
          rw [norm_neg, Complex.norm_conj]; exact (mem_ball_zero_iff.mp (a j).2).le
      nlinarith [norm_nonneg (-starRingEnd ℂ (a j₀ : ℂ))]
    linarith
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff_ne

/-- For `1 ≤ n`, the preimage polynomial `blaschkePreimagePoly u a α` is nonzero. -/
theorem blaschkePreimagePoly_ne_zero (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) (α : Circle) :
    blaschkePreimagePoly u a α ≠ 0 := fun h0 ↦ by
  have hdeg := natDegree_blaschkePreimagePoly u hn a α
  rw [h0, Polynomial.natDegree_zero] at hdeg; omega

/-- The denominator polynomial `blaschkeDenPoly a` never vanishes at any root of
`blaschkePreimagePoly u a α`. -/
theorem eval_blaschkeDenPoly_ne_zero_of_isRoot {u : Circle} {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {z : ℂ}
    (hz : (blaschkePreimagePoly u a α).IsRoot z) : (blaschkeDenPoly a).eval z ≠ 0 := by
  intro hQ0
  have hR0 : (blaschkeNumPoly u a).eval z = 0 := by
    have h := hz
    simp only [blaschkePreimagePoly_def, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, hQ0, mul_zero, sub_zero] at h; exact h
  rw [blaschkeDenPoly_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hQ0
  rcases hQ0 with ⟨j₀, _, hj₀⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at hj₀
  have hgt : 1 < ‖z‖ := by
    have hnorm := congrArg norm hj₀; rw [norm_one, norm_mul, Complex.norm_conj] at hnorm
    have ha_lt : ‖(a j₀ : ℂ)‖ < 1 := mem_ball_zero_iff.mp (a j₀).2
    nlinarith [norm_nonneg (a j₀ : ℂ), norm_nonneg z]
  rw [blaschkeNumPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hR0
  rcases hR0 with hu | ⟨j₁, _, hj₁⟩
  · exact Circle.coe_ne_zero u hu
  · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj₁
    have hlt : ‖z‖ < 1 := by rw [hj₁]; exact mem_ball_zero_iff.mp (a j₁).2
    linarith

/-- Every root of `blaschkePreimagePoly u a α` satisfies `blaschkeDisk u a z = (α : ℂ)`. -/
theorem blaschkeDisk_eq_of_isRoot_blaschkePreimagePoly {u : Circle} {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {z : ℂ}
    (hz : (blaschkePreimagePoly u a α).IsRoot z) : blaschkeDisk u a z = (α : ℂ) := by
  have hden := eval_blaschkeDenPoly_ne_zero_of_isRoot a hz
  have hR0 : (blaschkeNumPoly u a).eval z = (α : ℂ) * (blaschkeDenPoly a).eval z := sub_eq_zero.mp
    (by simpa only [blaschkePreimagePoly_def, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C] using hz)
  rw [blaschkeDisk_eq_eval_div, hR0, mul_div_cancel_right₀ _ hden]

/-- For `1 ≤ n`, every root of `blaschkePreimagePoly u a α` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem mem_sphere_of_isRoot_blaschkePreimagePoly {u : Circle} {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {z : ℂ}
    (hz : (blaschkePreimagePoly u a α).IsRoot z) : z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hnorm : ‖blaschkeDisk u a z‖ = 1 := by
    rw [blaschkeDisk_eq_of_isRoot_blaschkePreimagePoly a hz, Circle.norm_coe]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact absurd hnorm (norm_blaschkeDisk_lt_one u hn a hlt).ne
  · exact heq
  · have hQ := eval_blaschkeDenPoly_ne_zero_of_isRoot a hz
    have hden : ∀ j : Fin n, starRingEnd ℂ (a j : ℂ) * z ≠ 1 := fun j hj ↦ hQ <| by
      rw [blaschkeDenPoly_def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    exact absurd hnorm (one_lt_norm_blaschkeDisk u hn a hgt hden).ne'

private lemma hasDerivAt_finset_prod_logDeriv {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (df : ι → ℂ) (z : ℂ)
    (hd : ∀ j ∈ s, HasDerivAt (f j) (df j) z) (hne : ∀ j ∈ s, f j z ≠ 0) :
    HasDerivAt (fun w ↦ ∏ j ∈ s, f j w)
      ((∏ j ∈ s, f j z) * ∑ j ∈ s, df j / f j z) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty, mul_zero] using hasDerivAt_const z (1 : ℂ)
  | insert j s hj ih =>
    have hdj := hd j (Finset.mem_insert_self j s)
    have hfj := hne j (Finset.mem_insert_self j s)
    have ih' := ih (fun k hk ↦ hd k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hne k (Finset.mem_insert_of_mem hk))
    have heq : (fun w ↦ ∏ k ∈ insert j s, f k w) = fun w ↦ f j w * ∏ k ∈ s, f k w :=
      funext fun w ↦ Finset.prod_insert hj
    rw [heq]
    refine (hdj.mul ih').congr_deriv ?_
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    field_simp [hfj]

/-- Logarithmic derivative identity on the unit circle for `ModelSpace.blaschkeDisk`:
$z B'_{u, a}(z) / B_{u, a}(z) = \sum_{j < n} \frac{1 - |a_j|^2}{|z - a_j|^2}$
for every $z \in S^1$. -/
theorem logDeriv_blaschkeDisk_sphere (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    z * deriv (blaschkeDisk u a) z / blaschkeDisk u a z =
      ∑ j : Fin n, (((1 - ‖(a j : ℂ)‖ ^ 2) / ‖z - (a j : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  let uC : ℂ := (u : ℂ)
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', hz1, Complex.ofReal_one, one_pow]
  have hfac_deriv (j : Fin n) :
      HasDerivAt (blaschkeFactorDisk (a j : ℂ))
        ((1 - (‖(a j : ℂ)‖ ^ 2 : ℂ)) / (1 - starRingEnd ℂ (a j : ℂ) * z) ^ 2) z := by
    have ha_lt : ‖(a j : ℂ)‖ < 1 := mem_ball_zero_iff.mp (a j).2
    have hden : 1 - starRingEnd ℂ (a j : ℂ) * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha_lt
    have h1 : HasDerivAt (fun w : ℂ ↦ w - (a j : ℂ)) 1 z := (hasDerivAt_id z).sub_const _
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ (a j : ℂ) * w)
        (-starRingEnd ℂ (a j : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ (a j : ℂ))).const_sub 1
    have hbf : blaschkeFactorDisk (a j : ℂ) =
        fun w ↦ (w - (a j : ℂ)) / (1 - starRingEnd ℂ (a j : ℂ) * w) :=
      funext fun w ↦ blaschkeFactorDisk_def _ _
    rw [hbf]
    refine (h1.div h2 hden).congr_deriv ?_
    have hconj : (a j : ℂ) * starRingEnd ℂ (a j : ℂ) = (‖(a j : ℂ)‖ : ℂ) ^ 2 :=
      Complex.mul_conj' (a j : ℂ)
    field_simp [hden]; rw [← hconj]; ring
  have hfac_ne (j : Fin n) : blaschkeFactorDisk (a j : ℂ) z ≠ 0 := by
    have hsub := sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one
      (mem_ball_zero_iff.mp (a j).2) hz1
    rw [blaschkeFactorDisk_def, div_ne_zero_iff]
    exact hsub
  have hprod := hasDerivAt_finset_prod_logDeriv Finset.univ
    (fun j w ↦ blaschkeFactorDisk (a j : ℂ) w)
    (fun j ↦ (1 - (‖(a j : ℂ)‖ ^ 2 : ℂ)) / (1 - starRingEnd ℂ (a j : ℂ) * z) ^ 2) z
    (fun j _ ↦ hfac_deriv j) (fun j _ ↦ hfac_ne j)
  have hB_eq : blaschkeDisk u a =
      fun w ↦ uC * ∏ j : Fin n, blaschkeFactorDisk (a j : ℂ) w := by
    funext w; rw [blaschkeDisk_def, finiteBlaschkeDisk_def]
  have hB_deriv := hprod.const_mul uC
  have hB_ne : blaschkeDisk u a z ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_blaschkeDisk_eq_one u a hz1).symm ▸ one_ne_zero)
  have hder : deriv (blaschkeDisk u a) z =
      blaschkeDisk u a z * ∑ j : Fin n,
        ((1 - (‖(a j : ℂ)‖ ^ 2 : ℂ)) / (1 - starRingEnd ℂ (a j : ℂ) * z) ^ 2) /
          blaschkeFactorDisk (a j : ℂ) z := by
    rw [hB_eq, hB_deriv.deriv, mul_assoc]
  rw [hder, mul_left_comm z (blaschkeDisk u a z), mul_div_cancel_left₀ _ hB_ne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpair := sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one
    (mem_ball_zero_iff.mp (a j).2) hz1
  have hden_eq : 1 - starRingEnd ℂ (a j : ℂ) * z = z * starRingEnd ℂ (z - (a j : ℂ)) := by
    rw [map_sub]; linear_combination -hzz
  have hnormsq : (z - (a j : ℂ)) * starRingEnd ℂ (z - (a j : ℂ)) = (‖z - (a j : ℂ)‖ : ℂ) ^ 2 :=
    Complex.mul_conj' (z - (a j : ℂ))
  rw [blaschkeFactorDisk_def, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_pow]
  calc z * (((1 - (‖(a j : ℂ)‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ (a j : ℂ) * z) ^ 2) /
        ((z - (a j : ℂ)) / (1 - starRingEnd ℂ (a j : ℂ) * z)))
      = z * (1 - (‖(a j : ℂ)‖ : ℂ) ^ 2) /
          ((z - (a j : ℂ)) * (1 - starRingEnd ℂ (a j : ℂ) * z)) := by
        field_simp [hpair.2, hpair.1]
    _ = z * (1 - (‖(a j : ℂ)‖ : ℂ) ^ 2) / (z * (‖z - (a j : ℂ)‖ : ℂ) ^ 2) := by
        rw [hden_eq]; congr 1
        calc (z - (a j : ℂ)) * (z * starRingEnd ℂ (z - (a j : ℂ)))
            = z * ((z - (a j : ℂ)) * starRingEnd ℂ (z - (a j : ℂ))) := by ring
          _ = z * (‖z - (a j : ℂ)‖ : ℂ) ^ 2 := by rw [hnormsq]
    _ = (1 - (‖(a j : ℂ)‖ : ℂ) ^ 2) / (‖z - (a j : ℂ)‖ : ℂ) ^ 2 :=
        mul_div_mul_left _ _ hz_ne

/-- Positivity of the logarithmic derivative sum on the unit circle for `1 ≤ n`. -/
theorem sum_pos_one_sub_norm_sq_div_norm_sub_sq {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    0 < ∑ j : Fin n, (1 - ‖(a j : ℂ)‖ ^ 2) / ‖z - (a j : ℂ)‖ ^ 2 := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hpos (j : Fin n) : 0 < (1 - ‖(a j : ℂ)‖ ^ 2) / ‖z - (a j : ℂ)‖ ^ 2 := by
    have ha_lt : ‖(a j : ℂ)‖ < 1 := mem_ball_zero_iff.mp (a j).2
    have hsub := (sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one
      ha_lt hz1).1
    exact div_pos (one_sub_sq_norm_pos_of_norm_lt_one ha_lt) (pow_pos (norm_pos_iff.mpr hsub) 2)
  let j₀ : Fin n := ⟨0, hn⟩
  exact lt_of_lt_of_le (hpos j₀)
    (Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ j₀))

/-- For `1 ≤ n`, the derivative of `blaschkeDisk u a` is nonzero at every point of `sphere 0 1`. -/
theorem deriv_blaschkeDisk_ne_zero_of_mem_sphere (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    deriv (blaschkeDisk u a) z ≠ 0 := by
  intro hd0
  have hlog := logDeriv_blaschkeDisk_sphere u a hz
  rw [hd0, mul_zero, zero_div] at hlog
  have hpos := sum_pos_one_sub_norm_sq_div_norm_sub_sq hn a hz
  have hzero : (∑ j : Fin n, (1 - ‖(a j : ℂ)‖ ^ 2) / ‖z - (a j : ℂ)‖ ^ 2 : ℝ) = 0 :=
    Complex.ofReal_eq_zero.mp (by rw [Complex.ofReal_sum]; exact hlog.symm)
  linarith

/-- For `1 ≤ n`, the derivative polynomial of `blaschkePreimagePoly u a α` does not vanish at
any root of `blaschkePreimagePoly u a α`. -/
theorem derivative_eval_ne_zero_of_isRoot_blaschkePreimagePoly {u : Circle} {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {z : ℂ}
    (hz : (blaschkePreimagePoly u a α).IsRoot z) :
    (blaschkePreimagePoly u a α).derivative.eval z ≠ 0 := by
  have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_of_isRoot_blaschkePreimagePoly hn a hz
  have hBval : blaschkeDisk u a z = (α : ℂ) :=
    blaschkeDisk_eq_of_isRoot_blaschkePreimagePoly a hz
  have hQne : (blaschkeDenPoly a).eval z ≠ 0 :=
    eval_blaschkeDenPoly_ne_zero_of_mem_closedBall a (sphere_subset_closedBall hzs)
  let U : Set ℂ := {w : ℂ | (blaschkeDenPoly a).eval w ≠ 0}
  have hU_open : IsOpen U :=
    (isClosed_eq (blaschkeDenPoly a).continuous continuous_const).isOpen_compl
  have hev : (fun w ↦ (blaschkePreimagePoly u a α).eval w) =ᶠ[𝓝 z]
      fun w ↦ (blaschkeDisk u a w - (α : ℂ)) * (blaschkeDenPoly a).eval w := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hQne, fun w hw ↦ ?_⟩
    dsimp only
    simp only [blaschkePreimagePoly_def, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, blaschkeDisk_eq_eval_div, sub_mul, div_mul_cancel₀ _ hw]
  have hdB : DifferentiableAt ℂ (blaschkeDisk u a) z :=
    (analyticOnNhd_blaschkeDisk_closedBall u a z (sphere_subset_closedBall hzs)).differentiableAt
  have hdQ : DifferentiableAt ℂ (fun w ↦ (blaschkeDenPoly a).eval w) z :=
    (blaschkeDenPoly a).differentiableAt
  have hR_deriv := ((hdB.hasDerivAt.sub_const (α : ℂ)).mul hdQ.hasDerivAt).congr_of_eventuallyEq
    hev
  have hpoly_deriv : (blaschkePreimagePoly u a α).derivative.eval z =
      deriv (blaschkeDisk u a) z * (blaschkeDenPoly a).eval z := by
    have h2 := hR_deriv.unique ((blaschkePreimagePoly u a α).hasDerivAt z)
    rw [hBval, sub_self, zero_mul, add_zero] at h2; exact h2.symm
  rw [hpoly_deriv]
  exact mul_ne_zero (deriv_blaschkeDisk_ne_zero_of_mem_sphere u hn a hzs) hQne

/-- For `1 ≤ n`, all roots of `blaschkePreimagePoly u a α` are simple (`roots.Nodup`). -/
theorem nodup_roots_blaschkePreimagePoly (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) (α : Circle) :
    (blaschkePreimagePoly u a α).roots.Nodup := by
  classical
  let R := blaschkePreimagePoly u a α
  have hR0 : R ≠ 0 := blaschkePreimagePoly_ne_zero u hn a α
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  by_cases hz : z ∈ R.roots
  · have hroot : R.IsRoot z := (Polynomial.mem_roots hR0).mp hz
    have hd_ne : R.derivative.eval z ≠ 0 :=
      derivative_eval_ne_zero_of_isRoot_blaschkePreimagePoly hn a hroot
    rw [Polynomial.count_roots, Polynomial.rootMultiplicity_le_iff hR0]
    rintro ⟨S, hS⟩
    apply hd_ne
    have hder := congrArg Polynomial.derivative hS
    have hev := congrArg (Polynomial.eval z) hder
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul,
      zero_pow (by omega : 1 + 1 - 1 ≠ 0), zero_pow (by omega : 1 + 1 ≠ 0), add_zero] at hev
    exact hev
  · rw [Multiset.count_eq_zero.mpr hz]; exact zero_le_one

/-- For `1 ≤ n`, `blaschkePreimagePoly u a α` has `n` roots counted with multiplicity. -/
theorem card_roots_blaschkePreimagePoly (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) (α : Circle) :
    (blaschkePreimagePoly u a α).roots.card = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_blaschkePreimagePoly u hn a α]

/-- **Blaschke Preimage Theorem.** For `1 ≤ n`, any unimodular phase `u : Circle`, any pole
tuple `a : Fin n → Metric.ball (0 : ℂ) 1`, and any target value `α : Circle`, there exists an
injective tuple `ζ : Fin n → Circle` whose image is precisely the preimage of `(α : ℂ)` under
`blaschkeDisk u a` in the closed unit disc. -/
theorem exists_injective_circle_preimage_blaschkeDisk {n : ℕ} (hn : 1 ≤ n) (u : Circle)
    (a : Fin n → Metric.ball (0 : ℂ) 1) (α : Circle) :
    ∃ ζ : Fin n → Circle, Function.Injective ζ ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, blaschkeDisk u a z = (α : ℂ) ↔ ∃ i, z = (ζ i : ℂ) := by
  classical
  let R := blaschkePreimagePoly u a α
  have hR0 : R ≠ 0 := blaschkePreimagePoly_ne_zero u hn a α
  have hnodup : R.roots.Nodup := nodup_roots_blaschkePreimagePoly u hn a α
  have hcard : R.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, card_roots_blaschkePreimagePoly u hn a α]
  let e : R.roots.toFinset ≃ Fin n := R.roots.toFinset.equivFinOfCardEq hcard
  have hmem_sphere (z : R.roots.toFinset) : (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_of_isRoot_blaschkePreimagePoly hn a
      ((Polynomial.mem_roots hR0).mp (Multiset.mem_toFinset.mp z.2))
  let ζ : Fin n → Circle := fun i ↦ ⟨(e.symm i : ℂ), hmem_sphere (e.symm i)⟩
  refine ⟨ζ, fun i j hij ↦ e.symm.injective (Subtype.ext (congrArg (fun c : Circle ↦ (c : ℂ))
    hij)), fun z hz ↦ ?_⟩
  constructor
  · intro hB
    have hR : R.IsRoot z := by
      dsimp only [R]
      rw [Polynomial.IsRoot, blaschkePreimagePoly_def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C]
      have hQ := eval_blaschkeDenPoly_ne_zero_of_mem_closedBall a hz
      rw [blaschkeDisk_eq_eval_div, div_eq_iff hQ] at hB
      exact sub_eq_zero.mpr (by rw [hB, mul_comm])
    have hz_fin : z ∈ R.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr hR)
    refine ⟨e ⟨z, hz_fin⟩, ?_⟩
    change z = ((e.symm (e ⟨z, hz_fin⟩) : R.roots.toFinset) : ℂ)
    rw [e.symm_apply_apply]
  · rintro ⟨i, rfl⟩
    exact blaschkeDisk_eq_of_isRoot_blaschkePreimagePoly a
      ((Polynomial.mem_roots hR0).mp (Multiset.mem_toFinset.mp (e.symm i).2))

end BlaschkePreimage

/-! ### Section 3: Christoffel–Darboux identity, Clark kernels, and Clark orthonormal bases -/

section ClarkKernelsAndBasis

/-- The continuous/analytic extension on `closedBall 0 1` of the $k$-th Takenaka–Malmquist
function `takenakaMalmquistCircle a k`. -/
def takenakaMalmquistEval {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n)
    (z : ℂ) : ℂ :=
  finiteBlaschkeDisk (fun j : Fin k.1 ↦ a (Fin.castLE k.isLt.le j)) z *
    ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (a k : ℂ) * z)⁻¹)

/-- Defining formula for `ModelSpace.takenakaMalmquistEval`. -/
theorem takenakaMalmquistEval_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n)
    (z : ℂ) :
    takenakaMalmquistEval a k z =
      finiteBlaschkeDisk (fun j : Fin k.1 ↦ a (Fin.castLE k.isLt.le j)) z *
        ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (a k : ℂ) * z)⁻¹) := by rfl

/-- On the unit circle via `AddCircle.toCircle`, `takenakaMalmquistEval` agrees with
`takenakaMalmquistCircle`. -/
@[simp]
theorem takenakaMalmquistEval_toCircle {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n)
    (t : UnitAddCircle) :
    takenakaMalmquistEval a k (AddCircle.toCircle t : ℂ) = takenakaMalmquistCircle a k t := by
  rw [takenakaMalmquistEval_def, takenakaMalmquistCircle_apply]

/-- On the open unit disc, `takenakaMalmquistEval` agrees with the disc function of
`takenakaMalmquist`. -/
theorem diskFunction_takenakaMalmquist_eq_eval {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (k : Fin n) {z : ℂ} (hz : ‖z‖ < 1) :
    (takenakaMalmquist a k).diskFunction z = takenakaMalmquistEval a k z :=
  diskFunction_takenakaMalmquist a k hz

/-- Appending a pole at the right preserves earlier `takenakaMalmquistEval` functions. -/
theorem takenakaMalmquistEval_snoc_castSucc {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) (k : Fin n) (z : ℂ) :
    takenakaMalmquistEval (Fin.snoc a b) k.castSucc z = takenakaMalmquistEval a k z := by
  rw [takenakaMalmquistEval_def, takenakaMalmquistEval_def, Fin.snoc_castSucc]
  congr 1
  rw [finiteBlaschkeDisk_def, finiteBlaschkeDisk_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hidx : Fin.castLE k.castSucc.isLt.le j = (Fin.castLE k.isLt.le j).castSucc := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

/-- The last `takenakaMalmquistEval` function of `Fin.snoc a b`. -/
theorem takenakaMalmquistEval_snoc_last {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) (z : ℂ) :
    takenakaMalmquistEval (Fin.snoc a b) (Fin.last n) z =
      finiteBlaschkeDisk a z *
        ((√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (b : ℂ) * z)⁻¹) := by
  rw [takenakaMalmquistEval_def, Fin.snoc_last]
  congr 1
  rw [finiteBlaschkeDisk_def, finiteBlaschkeDisk_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : Fin.castLE (Fin.last n).isLt.le j = j.castSucc := Fin.ext rfl
  rw [hj, Fin.snoc_castSucc]

private lemma christoffel_darboux_finiteBlaschkeDisk {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {w z : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 - starRingEnd ℂ w * z) *
        ∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k w) * takenakaMalmquistEval a k z =
      1 - starRingEnd ℂ (finiteBlaschkeDisk a w) * finiteBlaschkeDisk a z := by
  induction n with
  | zero => simp [finiteBlaschkeDisk_zero]
  | succ n ih =>
    let a' : Fin n → Metric.ball (0 : ℂ) 1 := Fin.init a
    let b : Metric.ball (0 : ℂ) 1 := a (Fin.last n)
    rw [← Fin.snoc_init_self a]
    change (1 - starRingEnd ℂ w * z) * ∑ k : Fin (n + 1),
        starRingEnd ℂ (takenakaMalmquistEval (Fin.snoc a' b) k w) *
          takenakaMalmquistEval (Fin.snoc a' b) k z =
      1 - starRingEnd ℂ (finiteBlaschkeDisk (Fin.snoc a' b) w) *
        finiteBlaschkeDisk (Fin.snoc a' b) z
    rw [Fin.sum_univ_castSucc]
    simp_rw [takenakaMalmquistEval_snoc_castSucc]
    rw [mul_add, ih a', finiteBlaschkeDisk_snoc, finiteBlaschkeDisk_snoc]
    have hb_lt : ‖(b : ℂ)‖ < 1 := mem_ball_zero_iff.mp b.2
    have hden_w : 1 - starRingEnd ℂ (b : ℂ) * w ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.mp hw) hb_lt
    have hden_z : 1 - starRingEnd ℂ (b : ℂ) * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.mp hz) hb_lt
    have hden_wc : 1 - (b : ℂ) * starRingEnd ℂ w ≠ 0 := by
      simpa only [map_sub, map_one, map_mul, starRingEnd_self_apply] using
        (map_ne_zero (starRingEnd ℂ)).mpr hden_w
    have hden_prod : (1 - (b : ℂ) * starRingEnd ℂ w) * (1 - starRingEnd ℂ (b : ℂ) * z) ≠ 0 :=
      mul_ne_zero hden_wc hden_z
    have hsqrt : starRingEnd ℂ (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) =
        1 - (b : ℂ) * starRingEnd ℂ (b : ℂ) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (one_sub_sq_norm_pos_of_norm_lt_one hb_lt).le, Complex.mul_conj']
      push_cast; ring
    have hcore :
        (1 - starRingEnd ℂ w * z) * (1 - (b : ℂ) * starRingEnd ℂ (b : ℂ)) /
          ((1 - (b : ℂ) * starRingEnd ℂ w) * (1 - starRingEnd ℂ (b : ℂ) * z)) =
        1 - ((starRingEnd ℂ w - starRingEnd ℂ (b : ℂ)) / (1 - (b : ℂ) * starRingEnd ℂ w)) *
          ((z - (b : ℂ)) / (1 - starRingEnd ℂ (b : ℂ) * z)) := by
      rw [div_mul_div_comm, one_sub_div hden_prod]
      congr 1; ring
    have hlast :
        (1 - starRingEnd ℂ w * z) *
          (starRingEnd ℂ (takenakaMalmquistEval (Fin.snoc a' b) (Fin.last n) w) *
            takenakaMalmquistEval (Fin.snoc a' b) (Fin.last n) z) =
          (starRingEnd ℂ (finiteBlaschkeDisk a' w) * finiteBlaschkeDisk a' z) *
            (1 - starRingEnd ℂ (blaschkeFactorDisk (b : ℂ) w) *
              blaschkeFactorDisk (b : ℂ) z) := by
      rw [takenakaMalmquistEval_snoc_last, takenakaMalmquistEval_snoc_last,
        blaschkeFactorDisk_def, blaschkeFactorDisk_def]
      simp only [map_mul, map_inv₀, map_sub, map_one, starRingEnd_self_apply, map_div₀]
      have hinv := (mul_inv (1 - (b : ℂ) * starRingEnd ℂ w) (1 - starRingEnd ℂ (b : ℂ) * z)).symm
      calc (1 - starRingEnd ℂ w * z) *
            (starRingEnd ℂ (finiteBlaschkeDisk a' w) *
              (starRingEnd ℂ (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (1 - (b : ℂ) * starRingEnd ℂ w)⁻¹) *
              (finiteBlaschkeDisk a' z *
                ((√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (b : ℂ) * z)⁻¹)))
          = (starRingEnd ℂ (finiteBlaschkeDisk a' w) * finiteBlaschkeDisk a' z) *
              ((1 - starRingEnd ℂ w * z) *
                (starRingEnd ℂ (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ)) *
                ((1 - (b : ℂ) * starRingEnd ℂ w)⁻¹ * (1 - starRingEnd ℂ (b : ℂ) * z)⁻¹)) := by
            ring
        _ = (starRingEnd ℂ (finiteBlaschkeDisk a' w) * finiteBlaschkeDisk a' z) *
              ((1 - starRingEnd ℂ w * z) * (1 - (b : ℂ) * starRingEnd ℂ (b : ℂ)) /
                ((1 - (b : ℂ) * starRingEnd ℂ w) * (1 - starRingEnd ℂ (b : ℂ) * z))) := by
            rw [hinv, div_eq_mul_inv, hsqrt]
        _ = _ := by rw [hcore]
    rw [hlast, map_mul]; ring

/-- **Christoffel–Darboux identity for the Takenaka–Malmquist system.** For any unimodular phase
`u : Circle`, pole tuple `a`, and points `w, z ∈ closedBall 0 1`,
$(1 - \overline{w} z) \sum_{k < n} \overline{\varphi_k(w)} \varphi_k(z) =
1 - \overline{B_{u, a}(w)} B_{u, a}(z)$. -/
theorem christoffel_darboux_takenakaMalmquist (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {w z : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 - starRingEnd ℂ w * z) *
        ∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k w) * takenakaMalmquistEval a k z =
      1 - starRingEnd ℂ (blaschkeDisk u a w) * blaschkeDisk u a z := by
  have h1 := christoffel_darboux_finiteBlaschkeDisk a hw hz
  have hu : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := conj_circle_mul u
  rw [h1, blaschkeDisk_def, blaschkeDisk_def, map_mul]
  calc 1 - starRingEnd ℂ (finiteBlaschkeDisk a w) * finiteBlaschkeDisk a z
      = 1 - (starRingEnd ℂ (u : ℂ) * (u : ℂ)) *
          (starRingEnd ℂ (finiteBlaschkeDisk a w) * finiteBlaschkeDisk a z) := by rw [hu, one_mul]
    _ = _ := by ring

/-- The boundary Clark reproducing kernel at `ζ : Circle` in the finite-Blaschke model space:
$k_{a, \zeta} = \sum_{k < n} \overline{\varphi_k(\zeta)} \varphi_k \in H^2(\mathbb{T})$. -/
def clarkKernel {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) : HardySpace :=
  ∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k (ζ : ℂ)) • takenakaMalmquist a k

/-- Defining formula for `ModelSpace.clarkKernel`. -/
theorem clarkKernel_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    clarkKernel a ζ =
      ∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k (ζ : ℂ)) • takenakaMalmquist a k := by
  rfl

/-- Every Clark reproducing kernel `clarkKernel a ζ` belongs to `innerModelSpace (blaschkeLp u a)`
for any unimodular phase `u : Circle`. -/
theorem clarkKernel_mem_innerModelSpace (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    clarkKernel a ζ ∈ innerModelSpace (blaschkeLp u a) := by
  rw [innerModelSpace_blaschkeLp_eq_takenakaMalmquistSpan u a, clarkKernel_def,
    takenakaMalmquistSpan_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Pairing `clarkKernel a ζ` with a Takenaka–Malmquist basis vector evaluates it at `(ζ : ℂ)`. -/
theorem inner_clarkKernel_takenakaMalmquist {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (ζ : Circle) (k : Fin n) :
    ⟪clarkKernel a ζ, takenakaMalmquist a k⟫_ℂ = takenakaMalmquistEval a k (ζ : ℂ) := by
  rw [clarkKernel_def, sum_inner]
  have hon := orthonormal_iff_ite.mp (orthonormal_takenakaMalmquist a)
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_left, starRingEnd_self_apply, hon k k, ite_eq_left rfl, mul_one]
  · intro j _ hjk; rw [inner_smul_left, hon j k, ite_eq_right hjk, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Inner product of two Clark kernels as a Takenaka–Malmquist sum. -/
theorem inner_clarkKernel_clarkKernel_eq_sum {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (ζ₁ ζ₂ : Circle) :
    ⟪clarkKernel a ζ₁, clarkKernel a ζ₂⟫_ℂ =
      ∑ k : Fin n,
        starRingEnd ℂ (takenakaMalmquistEval a k (ζ₂ : ℂ)) *
          takenakaMalmquistEval a k (ζ₁ : ℂ) := by
  conv_lhs => rw [clarkKernel_def a ζ₂]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, inner_clarkKernel_takenakaMalmquist]

/-- Christoffel–Darboux pairing formula for two Clark reproducing kernels. -/
theorem mul_inner_clarkKernel_clarkKernel (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ₁ ζ₂ : Circle) :
    (1 - starRingEnd ℂ (ζ₂ : ℂ) * (ζ₁ : ℂ)) * ⟪clarkKernel a ζ₁, clarkKernel a ζ₂⟫_ℂ =
      1 - starRingEnd ℂ (blaschkeDisk u a (ζ₂ : ℂ)) * blaschkeDisk u a (ζ₁ : ℂ) := by
  rw [inner_clarkKernel_clarkKernel_eq_sum]
  exact christoffel_darboux_takenakaMalmquist u a
    (mem_closedBall_zero_iff.mpr (Circle.norm_coe ζ₂).le)
    (mem_closedBall_zero_iff.mpr (Circle.norm_coe ζ₁).le)

/-- Two Clark kernels at distinct circle points with the same `blaschkeDisk u a` value are
orthogonal. -/
theorem inner_clarkKernel_clarkKernel (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {ζ₁ ζ₂ : Circle} (hne : ζ₁ ≠ ζ₂)
    (heq : blaschkeDisk u a (ζ₁ : ℂ) = blaschkeDisk u a (ζ₂ : ℂ)) :
    ⟪clarkKernel a ζ₁, clarkKernel a ζ₂⟫_ℂ = 0 := by
  have hcd := mul_inner_clarkKernel_clarkKernel u a ζ₁ ζ₂
  have hrhs : 1 - starRingEnd ℂ (blaschkeDisk u a (ζ₂ : ℂ)) * blaschkeDisk u a (ζ₁ : ℂ) = 0 := by
    rw [← heq, Complex.conj_mul', norm_blaschkeDisk_eq_one u a (Circle.norm_coe ζ₁),
      Complex.ofReal_one, one_pow, sub_self]
  rw [hrhs, mul_eq_zero] at hcd
  exact hcd.resolve_left (one_sub_conj_circle_mul_ne_zero hne.symm)

/-- Explicit squared norm of `clarkKernel a ζ`. -/
theorem norm_sq_clarkKernel {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    ‖clarkKernel a ζ‖ ^ 2 =
      ∑ k : Fin n, (1 - ‖(a k : ℂ)‖ ^ 2) / ‖(ζ : ℂ) - (a k : ℂ)‖ ^ 2 := by
  have hinner : ((‖clarkKernel a ζ‖ ^ 2 : ℝ) : ℂ) = ⟪clarkKernel a ζ, clarkKernel a ζ⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [inner_clarkKernel_clarkKernel_eq_sum] at hinner
  have hreal : ((‖clarkKernel a ζ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k : Fin n, (1 - ‖(a k : ℂ)‖ ^ 2) / ‖(ζ : ℂ) - (a k : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hinner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, takenakaMalmquistEval_def, norm_mul, norm_mul]
    have hB1 := norm_finiteBlaschkeDisk_eq_one
      (fun j : Fin k.1 ↦ a (Fin.castLE k.isLt.le j)) (Circle.norm_coe ζ)
    have ha_lt : ‖(a k : ℂ)‖ < 1 := mem_ball_zero_iff.mp (a k).2
    have hden_norm : ‖1 - starRingEnd ℂ (a k : ℂ) * (ζ : ℂ)‖ = ‖(ζ : ℂ) - (a k : ℂ)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hid := norm_sq_one_sub_conj_mul_sub_norm_sq_sub (ζ : ℂ) (a k : ℂ)
      rw [Circle.norm_coe, one_pow, sub_self, zero_mul, sub_eq_zero] at hid; exact hid
    rw [hB1, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_inv,
      hden_norm, mul_pow, Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one ha_lt).le, inv_pow,
      ← div_eq_mul_inv]
  exact Complex.ofReal_injective hreal

/-- For `1 ≤ n`, every Clark kernel `clarkKernel a ζ` has strictly positive norm. -/
theorem norm_clarkKernel_pos {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Metric.ball (0 : ℂ) 1)
    (ζ : Circle) : 0 < ‖clarkKernel a ζ‖ := by
  have hsq : 0 < ‖clarkKernel a ζ‖ ^ 2 := by
    rw [norm_sq_clarkKernel]
    exact sum_pos_one_sub_norm_sq_div_norm_sub_sq hn a
      (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ))
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq))

/-- For `1 ≤ n`, every Clark kernel `clarkKernel a ζ` is nonzero. -/
theorem clarkKernel_ne_zero {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Metric.ball (0 : ℂ) 1)
    (ζ : Circle) : clarkKernel a ζ ≠ 0 :=
  norm_pos_iff.mp (norm_clarkKernel_pos hn a ζ)

private def clarkKernelCircle {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    C(UnitAddCircle, ℂ) :=
  ∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k (ζ : ℂ)) • takenakaMalmquistCircle a k

private lemma coe_clarkKernel_eq_toLp {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    ((clarkKernel a ζ : HardySpace) : L2T) =
      ContinuousMap.toLp (E := ℂ) 2 μT ℂ (clarkKernelCircle a ζ) := by
  rw [clarkKernel_def, clarkKernelCircle, Submodule.coe_sum, map_sum]
  simp_rw [Submodule.coe_smul, map_smul, coe_takenakaMalmquist]

/-- Pointwise Takenaka–Malmquist sum evaluation on `closedBall 0 1` away from `(ζ : ℂ)`. -/
theorem sum_conj_takenakaMalmquistEval_mul_eq_div (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hz_ne : z ≠ (ζ : ℂ)) :
    (∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k (ζ : ℂ)) *
        takenakaMalmquistEval a k z) =
      (1 - starRingEnd ℂ (blaschkeDisk u a (ζ : ℂ)) * blaschkeDisk u a z) /
        (1 - starRingEnd ℂ (ζ : ℂ) * z) :=
  eq_div_of_mul_eq (one_sub_conj_circle_mul_ne_zero' hz_ne) (by
    rw [mul_comm]
    exact christoffel_darboux_takenakaMalmquist u a
      (mem_closedBall_zero_iff.mpr (Circle.norm_coe ζ).le) hz)

/-- Pointwise evaluation of the continuous circle representative of `clarkKernel a ζ` at every
`t : UnitAddCircle` with `AddCircle.toCircle t ≠ ζ`. -/
theorem clarkKernel_boundary_formula (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) (t : UnitAddCircle)
    (ht : (AddCircle.toCircle t : ℂ) ≠ (ζ : ℂ)) :
    (∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k (ζ : ℂ)) *
        takenakaMalmquistCircle a k t) =
      (1 - starRingEnd ℂ (blaschkeDisk u a (ζ : ℂ)) *
          blaschkeDisk u a (AddCircle.toCircle t : ℂ)) /
        (1 - starRingEnd ℂ (ζ : ℂ) * (AddCircle.toCircle t : ℂ)) := by
  simp_rw [← takenakaMalmquistEval_toCircle]
  exact sum_conj_takenakaMalmquistEval_mul_eq_div u a ζ
    (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le) ht

/-- Almost-everywhere boundary formula for `clarkKernel a ζ`:
$k_{a, \zeta}(t) = \frac{1 - \overline{B_{u, a}(\zeta)} B_{u, a}(e^{2\pi i t})}
{1 - \overline{\zeta} e^{2\pi i t}}$ for almost every $t \in \mathbb{T}$. -/
theorem coeFn_clarkKernel_ae (u : Circle) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (ζ : Circle) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      ((clarkKernel a ζ : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        (1 - starRingEnd ℂ (blaschkeDisk u a (ζ : ℂ)) *
            blaschkeDisk u a (AddCircle.toCircle t : ℂ)) /
          (1 - starRingEnd ℂ (ζ : ℂ) * (AddCircle.toCircle t : ℂ)) := by
  have hcoe := coe_clarkKernel_eq_toLp a ζ
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μT
      (clarkKernelCircle a ζ),
    ae_toC_ne_circle ζ] with t htoLp ht
  rw [hcoe, htoLp]
  change (∑ k : Fin n, starRingEnd ℂ (takenakaMalmquistEval a k (ζ : ℂ)) •
    takenakaMalmquistCircle a k) t = _
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact clarkKernel_boundary_formula u a ζ t ht

/-- **Clark orthonormal basis** of `innerModelSpace (blaschkeLp u a)` attached to `n` distinct
circle preimages `ζ : Fin n → Circle` of a unimodular value `α : Circle`. -/
def clarkBasis (u : Circle) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Metric.ball (0 : ℂ) 1)
    {α : Circle} {ζ : Fin n → Circle} (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) :
    OrthonormalBasis (Fin n) ℂ (innerModelSpace (blaschkeLp u a)) :=
  let v : Fin n → innerModelSpace (blaschkeLp u a) := fun i ↦
    NormedSpace.normalize ⟨clarkKernel a (ζ i), clarkKernel_mem_innerModelSpace u a (ζ i)⟩
  have hv_on : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
      have hne : (⟨clarkKernel a (ζ i), clarkKernel_mem_innerModelSpace u a (ζ i)⟩ :
          innerModelSpace (blaschkeLp u a)) ≠ 0 := fun h0 ↦
        clarkKernel_ne_zero hn a (ζ i) (congrArg Subtype.val h0)
      rw [NormedSpace.norm_normalize_eq_one_iff.mpr hne]; norm_num
    · rw [ite_eq_right hij]
      have hsub (k : Fin n) : (v k : HardySpace) =
          ((‖clarkKernel a (ζ k)‖⁻¹ : ℝ) : ℂ) • clarkKernel a (ζ k) := by
        change (‖(⟨clarkKernel a (ζ k), clarkKernel_mem_innerModelSpace u a (ζ k)⟩ :
            innerModelSpace (blaschkeLp u a))‖⁻¹ : ℝ) • clarkKernel a (ζ k) = _
        have hnrm : ‖(⟨clarkKernel a (ζ k), clarkKernel_mem_innerModelSpace u a (ζ k)⟩ :
            innerModelSpace (blaschkeLp u a))‖ = ‖clarkKernel a (ζ k)‖ := rfl
        rw [hnrm]; exact (Complex.coe_smul _ _).symm
      change ⟪(v i : HardySpace), (v j : HardySpace)⟫_ℂ = 0
      rw [hsub i, hsub j, inner_smul_left, inner_smul_right,
        inner_clarkKernel_clarkKernel u a (fun h ↦ hij (hζ_inj h))
          ((hζ_eq i).trans (hζ_eq j).symm),
        mul_zero, mul_zero]
  have hfd : FiniteDimensional ℂ (innerModelSpace (blaschkeLp u a)) := by
    rw [innerModelSpace_blaschkeLp_eq_takenakaMalmquistSpan u a, takenakaMalmquistSpan_def]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) =
        Module.finrank ℂ (innerModelSpace (blaschkeLp u a)) := by
      rw [finrank_span_eq_card hv_on.linearIndependent, Fintype.card_fin,
        finrank_innerModelSpace_blaschkeLp u a]
    exact (Submodule.eq_top_of_finrank_eq hcard).symm.le
  OrthonormalBasis.mk hv_on hv_span

/-- Each vector of `ModelSpace.clarkBasis` is the normalized Clark reproducing kernel at `ζ i`. -/
@[simp]
theorem coe_clarkBasis (u : Circle) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Metric.ball (0 : ℂ) 1)
    {α : Circle} {ζ : Fin n → Circle} (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (i : Fin n) :
    (clarkBasis u hn a hζ_inj hζ_eq i : HardySpace) =
      NormedSpace.normalize (clarkKernel a (ζ i)) := by
  dsimp only [clarkBasis]; rw [OrthonormalBasis.coe_mk]; simp [NormedSpace.normalize]

/-- In `innerModelSpace (blaschkeLp u a)`, `clarkBasis` evaluates to the normalized Clark kernel. -/
theorem clarkBasis_apply (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {ζ : Fin n → Circle}
    (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (i : Fin n) :
    clarkBasis u hn a hζ_inj hζ_eq i =
      NormedSpace.normalize ⟨clarkKernel a (ζ i), clarkKernel_mem_innerModelSpace u a (ζ i)⟩ :=
  Subtype.ext (by rw [coe_clarkBasis]; simp [NormedSpace.normalize])

end ClarkKernelsAndBasis

/-! ### Section 4: Canonical conjugation on arbitrary inner model spaces -/

section ModelSpaceConjugation

private lemma coeFn_fourier_neg_one (t : UnitAddCircle) :
    fourier (T := 1) (-1) t = starRingEnd ℂ (toC t) := by
  rw [fourier_apply, neg_one_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

private lemma fourier_neg_one_smul_star_mem_hardySubmodule_orthogonal (f : HardySpace) :
    (fourierLp (T := 1) ∞ (-1) • star (f : L2T) : L2T) ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff]
  intro m
  rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star,
    HardySpace.fourierCoeff_eq_zero f (by omega), star_zero]

private lemma ae_norm_mul_fourier_neg_one {θ : LinfT} (hθ : IsInnerMultiplier θ) :
    ∀ᵐ t : UnitAddCircle ∂μT, ‖(θ * fourierLp (T := 1) ∞ (-1)) t‖ = 1 := by
  filter_upwards [Lp.coeFn_mul θ (fourierLp (T := 1) ∞ (-1)), hθ.ae_norm_eq_one,
    ae_norm_fourierLp_eq_one (T := 1) ∞ (-1)] with t hmul hθt hft
  rw [hmul, Pi.mul_apply, norm_mul, hθt, hft, mul_one]

private lemma modelSpaceConj_ambient_mem_hardySubmodule
    {θ : LinfT} (hθ : IsInnerMultiplier θ) {f : HardySpace} (hf : f ∈ innerModelSpace θ) :
    ((θ * fourierLp (T := 1) ∞ (-1)) • star (f : L2T) : L2T) ∈ hardySubmodule := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
  rw [innerModelSpace_def] at hf
  have hinner0 : ⟪f, toeplitz θ (hardyBasis k)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hf _ ⟨hardyBasis k, rfl⟩)
  have hcoe_toe : ((toeplitz θ (hardyBasis k) : HardySpace) : L2T) =ᵐ[μT]
      fun t ↦ θ t * fourier (T := 1) (k : ℤ) t := by
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
    filter_upwards [Lp.multiplicationOperator_ae θ ((hardyBasis k : HardySpace) : L2T),
      coeFn_fourierLp (T := 1) 2 (k : ℤ)] with t hmul hfk
    rw [hmul, coe_hardyBasis, coe_fourierBasis, hfk, smul_eq_mul]
  have hL2_inner : ⟪(f : L2T), ((toeplitz θ (hardyBasis k) : HardySpace) : L2T)⟫_ℂ = 0 := hinner0
  rw [L2.inner_def] at hL2_inner
  rw [← hL2_inner, fourierCoeff_congr_ae (Lp.coeFn_lpSMul (r := 2)
      (θ * fourierLp (T := 1) ∞ (-1)) (star (f : L2T))), fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_mul θ (fourierLp (T := 1) ∞ (-1)),
    coeFn_fourierLp (T := 1) ∞ (-1), Lp.coeFn_star (f : L2T), hcoe_toe]
    with t hmul hf1 hstar htoe
  rw [htoe, Pi.smul_apply', hmul, Pi.mul_apply, hf1, hstar, Pi.star_apply,
    RCLike.inner_apply, RCLike.star_def, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    mul_right_comm ((fourier (-n)) t), ← fourier_add, show -n + (-1 : ℤ) = (k : ℤ) by omega]
  ring

private lemma modelSpaceConj_ambient_mem_innerModelSpace
    {θ : LinfT} (hθ : IsInnerMultiplier θ) {f : HardySpace} (hf : f ∈ innerModelSpace θ) :
    (⟨(θ * fourierLp (T := 1) ∞ (-1)) • star (f : L2T),
      modelSpaceConj_ambient_mem_hardySubmodule hθ hf⟩ : HardySpace) ∈ innerModelSpace θ := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal]
  rintro _ ⟨h, rfl⟩
  change ⟪((toeplitz θ h : HardySpace) : L2T),
    (θ * fourierLp (T := 1) ∞ (-1)) • star (f : L2T)⟫_ℂ = 0
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
  have hsplit : (θ * fourierLp (T := 1) ∞ (-1)) • star (f : L2T) =
      Lp.multiplicationOperator θ (fourierLp (T := 1) ∞ (-1) • star (f : L2T)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * fourierLp (T := 1) ∞ (-1)) (star (f : L2T)),
      Lp.coeFn_mul θ (fourierLp (T := 1) ∞ (-1)),
      Lp.multiplicationOperator_ae θ (fourierLp (T := 1) ∞ (-1) • star (f : L2T)),
      Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ (-1)) (star (f : L2T))]
      with t h1 hmul h2 h3
    rw [h1, Pi.smul_apply', hmul, Pi.mul_apply, h2, h3, Pi.smul_apply', smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [hsplit]
  have hinner : ⟪Lp.multiplicationOperator (E := ℂ) θ (h : L2T),
      Lp.multiplicationOperator (E := ℂ) θ (fourierLp (T := 1) ∞ (-1) • star (f : L2T))⟫_ℂ =
      ⟪(h : L2T), fourierLp (T := 1) ∞ (-1) • star (f : L2T)⟫_ℂ :=
    ({ toLinearMap := (Lp.multiplicationOperator (E := ℂ) θ).toLinearMap
       norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
         hθ.ae_norm_eq_one } : L2T →ₗᵢ[ℂ] L2T).inner_map_map _ _
  rw [hinner]
  exact (Submodule.mem_orthogonal _ _).mp
    (fourier_neg_one_smul_star_mem_hardySubmodule_orthogonal f) (h : L2T) h.2

private lemma modelSpaceConj_ambient_involutive {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (g : L2T) :
    (θ * fourierLp (T := 1) ∞ (-1)) • star ((θ * fourierLp (T := 1) ∞ (-1)) • star g) = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * fourierLp (T := 1) ∞ (-1))
      (star ((θ * fourierLp (T := 1) ∞ (-1)) • star g)),
    Lp.coeFn_star ((θ * fourierLp (T := 1) ∞ (-1)) • star g),
    Lp.coeFn_lpSMul (r := 2) (θ * fourierLp (T := 1) ∞ (-1)) (star g),
    Lp.coeFn_star g, ae_norm_mul_fourier_neg_one hθ] with t h1 h2 h3 h4 hn
  simp only [h1, Pi.smul_apply', h2, Pi.star_apply, h3, h4, smul_eq_mul, star_mul,
    Complex.star_def, Complex.conj_conj]
  have hunit : (θ * fourierLp (T := 1) ∞ (-1)) t *
      starRingEnd ℂ ((θ * fourierLp (T := 1) ∞ (-1)) t) = 1 := by
    rw [Complex.mul_conj', hn, Complex.ofReal_one, one_pow]
  linear_combination (g t) * hunit

private lemma modelSpaceConj_ambient_norm {θ : LinfT} (hθ : IsInnerMultiplier θ) (g : L2T) :
    ‖(θ * fourierLp (T := 1) ∞ (-1)) • star g‖ = ‖g‖ := by
  rw [← Lp.multiplicationOperator_apply,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (ae_norm_mul_fourier_neg_one hθ),
    norm_star]

/-- The canonical antiunitary conjugation $C_\theta : K_\theta \simeq_{\mathrm{li}}^* K_\theta$
on the model space `TauCeti.innerModelSpace θ` for any inner multiplier `θ`, acting in
$L^2(\mathbb{T})$ by $(C_\theta f)(t) = \theta(t) \overline{e_1(t)} \overline{f(t)}$. -/
def modelSpaceConjugation (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) : innerModelSpace θ ≃ₗᵢ⋆[ℂ] innerModelSpace θ :=
  let J : innerModelSpace θ →ₗ⋆[ℂ] innerModelSpace θ :=
    { toFun f := ⟨⟨(θ * fourierLp (T := 1) ∞ (-1)) • star ((f : HardySpace) : L2T),
        modelSpaceConj_ambient_mem_hardySubmodule hθ f.2⟩,
        modelSpaceConj_ambient_mem_innerModelSpace hθ f.2⟩
      map_add' f g := Subtype.ext <| Subtype.ext <| by
        have hadd : (((f + g : innerModelSpace θ) : HardySpace) : L2T) =
            ((f : HardySpace) : L2T) + ((g : HardySpace) : L2T) := rfl
        have hrhs (a b : innerModelSpace θ) :
            (((a + b : innerModelSpace θ) : HardySpace) : L2T) =
              ((a : HardySpace) : L2T) + ((b : HardySpace) : L2T) := rfl
        change (θ * fourierLp (T := 1) ∞ (-1)) •
            star (((f + g : innerModelSpace θ) : HardySpace) : L2T) = _
        rw [hadd, hrhs, star_add]
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * fourierLp (T := 1) ∞ (-1))
            (star ((f : HardySpace) : L2T) + star ((g : HardySpace) : L2T)),
          Lp.coeFn_add (star ((f : HardySpace) : L2T)) (star ((g : HardySpace) : L2T)),
          Lp.coeFn_add ((θ * fourierLp (T := 1) ∞ (-1)) • star ((f : HardySpace) : L2T))
            ((θ * fourierLp (T := 1) ∞ (-1)) • star ((g : HardySpace) : L2T)),
          Lp.coeFn_lpSMul (r := 2) (θ * fourierLp (T := 1) ∞ (-1)) (star ((f : HardySpace) : L2T)),
          Lp.coeFn_lpSMul (r := 2) (θ * fourierLp (T := 1) ∞ (-1)) (star ((g : HardySpace) : L2T))]
          with t h1 h2 h3 h4 h5
        rw [h1, Pi.smul_apply', h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply', h5,
          Pi.smul_apply', smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add]
      map_smul' c f := Subtype.ext <| Subtype.ext <| by
        have hsmul : (((c • f : innerModelSpace θ) : HardySpace) : L2T) =
            c • ((f : HardySpace) : L2T) := rfl
        have hrhs (d : ℂ) (a : innerModelSpace θ) :
            (((d • a : innerModelSpace θ) : HardySpace) : L2T) = d • ((a : HardySpace) : L2T) :=
          rfl
        change (θ * fourierLp (T := 1) ∞ (-1)) •
            star (((c • f : innerModelSpace θ) : HardySpace) : L2T) = _
        rw [hsmul, hrhs, star_smul, Complex.star_def, ← Lp.smul_comm] }
  InnerProductSpace.conjugationOfInvolutiveIsometry J
    (fun f ↦ Subtype.ext <| Subtype.ext <| modelSpaceConj_ambient_involutive hθ _)
    (fun f ↦ modelSpaceConj_ambient_norm hθ _)

/-- Ambient `L²` equality for `ModelSpace.modelSpaceConjugation`. -/
theorem coe_modelSpaceConjugation_eq
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ)
    (f : innerModelSpace θ) :
    ((modelSpaceConjugation θ hθ f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (θ * fourierLp (T := 1) ∞ (-1)) •
        star ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by rfl

/-- Almost-everywhere boundary formula for `ModelSpace.modelSpaceConjugation`:
$(C_\theta f)(t) = \theta(t)\, \overline{e^{2\pi i t}}\, \overline{f(t)}$ for almost every
$t \in \mathbb{T}$. -/
theorem coe_modelSpaceConjugation_ae
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ)
    (f : innerModelSpace θ) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      ((modelSpaceConjugation θ hθ f : HardySpace) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        θ t * starRingEnd ℂ (AddCircle.toCircle t : ℂ) *
          starRingEnd ℂ (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  rw [coe_modelSpaceConjugation_eq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * fourierLp (T := 1) ∞ (-1))
      (star ((f : HardySpace) : L2T)),
    Lp.coeFn_mul θ (fourierLp (T := 1) ∞ (-1)),
    coeFn_fourierLp (T := 1) ∞ (-1), Lp.coeFn_star ((f : HardySpace) : L2T)]
    with t hsmul hmul hf1 hstar
  rw [hsmul, Pi.smul_apply', hmul, Pi.mul_apply, hf1, coeFn_fourier_neg_one, hstar,
    Pi.star_apply, Complex.star_def, smul_eq_mul]

/-- `ModelSpace.modelSpaceConjugation θ hθ` is an antiunitary involution (`IsConjugation`) on
`innerModelSpace θ`. -/
theorem isConjugation_modelSpaceConjugation
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ) :
    InnerProductSpace.IsConjugation (modelSpaceConjugation θ hθ) :=
  InnerProductSpace.isConjugation_conjugationOfInvolutiveIsometry _ _ _

/-- Action of the canonical conjugation on the Clark reproducing kernel:
$C_{B_{u, a}} k_{a, \zeta} = (\overline{\zeta} B_{u, a}(\zeta))\, k_{a, \zeta}$. -/
theorem modelSpaceConjugation_clarkKernel (u : Circle) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    modelSpaceConjugation (blaschkeLp u a) (isInnerMultiplier_blaschkeLp u a)
        ⟨clarkKernel a ζ, clarkKernel_mem_innerModelSpace u a ζ⟩ =
      (starRingEnd ℂ (ζ : ℂ) * blaschkeDisk u a (ζ : ℂ)) •
        ⟨clarkKernel a ζ, clarkKernel_mem_innerModelSpace u a ζ⟩ := by
  apply Subtype.ext; apply Subtype.ext; apply Lp.ext
  filter_upwards [coe_modelSpaceConjugation_ae (blaschkeLp u a)
      (isInnerMultiplier_blaschkeLp u a)
      ⟨clarkKernel a ζ, clarkKernel_mem_innerModelSpace u a ζ⟩,
    coeFn_blaschkeLp u a, coeFn_clarkKernel_ae u a ζ,
    Lp.coeFn_smul (starRingEnd ℂ (ζ : ℂ) * blaschkeDisk u a (ζ : ℂ))
      ((clarkKernel a ζ : HardySpace) : L2T),
    ae_toC_ne_circle ζ] with t hconj hB hc hsmul ht_ne
  change ((modelSpaceConjugation (blaschkeLp u a) (isInnerMultiplier_blaschkeLp u a)
      ⟨clarkKernel a ζ, clarkKernel_mem_innerModelSpace u a ζ⟩ : HardySpace) : L2T) t =
    (((starRingEnd ℂ (ζ : ℂ) * blaschkeDisk u a (ζ : ℂ)) •
      (clarkKernel a ζ : HardySpace) : HardySpace) : L2T) t
  rw [Submodule.coe_smul, hconj, hsmul, Pi.smul_apply, smul_eq_mul, hB, hc]
  have htt : (AddCircle.toCircle t : ℂ) * starRingEnd ℂ (AddCircle.toCircle t : ℂ) = 1 :=
    circle_mul_conj (AddCircle.toCircle t)
  have hBB : blaschkeDisk u a (AddCircle.toCircle t : ℂ) *
      starRingEnd ℂ (blaschkeDisk u a (AddCircle.toCircle t : ℂ)) = 1 := by
    rw [Complex.mul_conj', norm_blaschkeDisk_eq_one u a (Circle.norm_coe _), Complex.ofReal_one,
      one_pow]
  have hBζ : blaschkeDisk u a (ζ : ℂ) * starRingEnd ℂ (blaschkeDisk u a (ζ : ℂ)) = 1 := by
    rw [Complex.mul_conj', norm_blaschkeDisk_eq_one u a (Circle.norm_coe _), Complex.ofReal_one,
      one_pow]
  have hden1 : 1 - starRingEnd ℂ (ζ : ℂ) * (AddCircle.toCircle t : ℂ) ≠ 0 :=
    one_sub_conj_circle_mul_ne_zero' ht_ne
  have hden2 : 1 - (ζ : ℂ) * starRingEnd ℂ (AddCircle.toCircle t : ℂ) ≠ 0 := by
    simpa only [map_sub, map_one, map_mul, starRingEnd_self_apply] using
      (map_ne_zero (starRingEnd ℂ)).mpr hden1
  simp only [map_div₀, map_sub, map_one, map_mul, starRingEnd_self_apply]
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hden2 hden1]
  have h1 : blaschkeDisk u a (AddCircle.toCircle t : ℂ) *
      starRingEnd ℂ (AddCircle.toCircle t : ℂ) *
      (1 - blaschkeDisk u a (ζ : ℂ) * starRingEnd ℂ (blaschkeDisk u a (AddCircle.toCircle t : ℂ))) *
      (1 - starRingEnd ℂ (ζ : ℂ) * (AddCircle.toCircle t : ℂ)) =
      (blaschkeDisk u a (AddCircle.toCircle t : ℂ) - blaschkeDisk u a (ζ : ℂ)) *
        (starRingEnd ℂ (AddCircle.toCircle t : ℂ) - starRingEnd ℂ (ζ : ℂ)) := by
    calc _ = (blaschkeDisk u a (AddCircle.toCircle t : ℂ) - blaschkeDisk u a (ζ : ℂ) *
            (blaschkeDisk u a (AddCircle.toCircle t : ℂ) *
              starRingEnd ℂ (blaschkeDisk u a (AddCircle.toCircle t : ℂ)))) *
          (starRingEnd ℂ (AddCircle.toCircle t : ℂ) - starRingEnd ℂ (ζ : ℂ) *
            ((AddCircle.toCircle t : ℂ) * starRingEnd ℂ (AddCircle.toCircle t : ℂ))) := by ring
      _ = _ := by rw [hBB, htt, mul_one, mul_one]
  have h2 : starRingEnd ℂ (ζ : ℂ) * blaschkeDisk u a (ζ : ℂ) *
      (1 - starRingEnd ℂ (blaschkeDisk u a (ζ : ℂ)) * blaschkeDisk u a (AddCircle.toCircle t : ℂ)) *
      (1 - (ζ : ℂ) * starRingEnd ℂ (AddCircle.toCircle t : ℂ)) =
      (blaschkeDisk u a (AddCircle.toCircle t : ℂ) - blaschkeDisk u a (ζ : ℂ)) *
        (starRingEnd ℂ (AddCircle.toCircle t : ℂ) - starRingEnd ℂ (ζ : ℂ)) := by
    calc _ = (blaschkeDisk u a (ζ : ℂ) - (blaschkeDisk u a (ζ : ℂ) *
            starRingEnd ℂ (blaschkeDisk u a (ζ : ℂ))) *
              blaschkeDisk u a (AddCircle.toCircle t : ℂ)) *
          (starRingEnd ℂ (ζ : ℂ) - starRingEnd ℂ (AddCircle.toCircle t : ℂ) *
            ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ))) := by ring
      _ = _ := by rw [hBζ, circle_mul_conj ζ, one_mul, mul_one]; ring
  rw [h1, h2]

/-- Action of `ModelSpace.modelSpaceConjugation` on each vector of `ModelSpace.clarkBasis`. -/
theorem modelSpaceConjugation_clarkBasis (u : Circle) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Metric.ball (0 : ℂ) 1) {α : Circle} {ζ : Fin n → Circle}
    (hζ_inj : Function.Injective ζ)
    (hζ_eq : ∀ i, blaschkeDisk u a (ζ i : ℂ) = (α : ℂ)) (i : Fin n) :
    modelSpaceConjugation (blaschkeLp u a) (isInnerMultiplier_blaschkeLp u a)
        (clarkBasis u hn a hζ_inj hζ_eq i) =
      (starRingEnd ℂ (ζ i : ℂ) * (α : ℂ)) • clarkBasis u hn a hζ_inj hζ_eq i := by
  have hnrm : ‖(⟨clarkKernel a (ζ i), clarkKernel_mem_innerModelSpace u a (ζ i)⟩ :
      innerModelSpace (blaschkeLp u a))‖ = ‖clarkKernel a (ζ i)‖ := rfl
  have hsmul :
      (NormedSpace.normalize ⟨clarkKernel a (ζ i), clarkKernel_mem_innerModelSpace u a (ζ i)⟩ :
          innerModelSpace (blaschkeLp u a)) =
        ((‖clarkKernel a (ζ i)‖⁻¹ : ℝ) : ℂ) •
          ⟨clarkKernel a (ζ i), clarkKernel_mem_innerModelSpace u a (ζ i)⟩ := by
    simp only [NormedSpace.normalize, hnrm]; exact (Complex.coe_smul _ _).symm
  rw [clarkBasis_apply, hsmul, map_smulₛₗ, Complex.conj_ofReal, modelSpaceConjugation_clarkKernel,
    hζ_eq i, smul_comm]

end ModelSpaceConjugation

/-! ### Section 5: Concrete `n = 1` and `n = 2` witnesses -/

section Witnesses

private lemma neg_one_smul_ne_self {E : Type*} [AddCommGroup E] [Module ℂ E] {x : E}
    (hx : x ≠ 0) : (-1 : ℂ) • x ≠ x := by
  intro heq
  have h2 : (2 : ℂ) • x = 0 := by
    calc (2 : ℂ) • x = ((1 : ℂ) - (-1 : ℂ)) • x := by norm_num
      _ = x - (-1 : ℂ) • x := by rw [sub_smul, one_smul]
      _ = 0 := sub_eq_zero.mpr heq.symm
  exact hx ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Concrete `n = 1` witness at pole `a = ![1 / 2]`, `u = 1`, `α = 1`, `ζ = ![1]`: constructs
the Clark orthonormal basis of `innerModelSpace (blaschkeLp 1 a)`, verifies `‖clarkKernel a 1‖ ^ 2
= 3`, and verifies that `modelSpaceConjugation` acts as an involution fixing the basis vector. -/
theorem clarkBasis_one_half_witness :
    let a : Fin 1 → Metric.ball (0 : ℂ) 1 := ![⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩]
    let ζ : Fin 1 → Circle := ![1]
    ∃ (hζ_inj : Function.Injective ζ)
      (hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ)),
      let b := clarkBasis 1 (by omega) a hζ_inj hζ_eq
      let C := modelSpaceConjugation (blaschkeLp 1 a) (isInnerMultiplier_blaschkeLp 1 a)
      ‖clarkKernel a 1‖ ^ 2 = 3 ∧ ‖b 0‖ = 1 ∧ C (b 0) = b 0 ∧ C (C (b 0)) = b 0 := by
  intro a ζ
  have hζ_inj : Function.Injective ζ := fun i j _ ↦ Subsingleton.elim i j
  have hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ) := fun i ↦ by
    fin_cases i
    rw [blaschkeDisk_def, finiteBlaschkeDisk_def, Fin.prod_univ_one]
    simp [a, ζ, blaschkeFactorDisk_def, map_inv₀, Complex.conj_ofNat]
    norm_num
  refine ⟨hζ_inj, hζ_eq, ?_, ?_, ?_, ?_⟩
  · rw [norm_sq_clarkKernel, Fin.sum_univ_one]; simp only [a, Matrix.cons_val_zero, Circle.coe_one]
    norm_num
  · exact (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal.1 0
  · rw [modelSpaceConjugation_clarkBasis]; simp [ζ]
  · exact isConjugation_modelSpaceConjugation _ _ _

/-- Concrete `n = 1` non-identity eigenvalue witness: for `u = -1`, `a = ![0]`, and `ζ = 1`,
`modelSpaceConjugation` maps `clarkKernel ![0] 1` to `-clarkKernel ![0] 1` while still acting
involutively. -/
theorem modelSpaceConjugation_clarkKernel_neg_one_witness :
    let a : Fin 1 → Metric.ball (0 : ℂ) 1 := ![0]
    let k : innerModelSpace (blaschkeLp (-1) a) :=
      ⟨clarkKernel a 1, clarkKernel_mem_innerModelSpace (-1) a 1⟩
    let C := modelSpaceConjugation (blaschkeLp (-1) a) (isInnerMultiplier_blaschkeLp (-1) a)
    C k = (-1 : ℂ) • k ∧ C k ≠ k ∧ C (C k) = k := by
  intro a k C
  have hk_ne : k ≠ 0 := fun h0 ↦ clarkKernel_ne_zero (by omega) a 1 (congrArg Subtype.val h0)
  have hCk : C k = (-1 : ℂ) • k := by
    dsimp only [C, k]; rw [modelSpaceConjugation_clarkKernel]
    have hB : blaschkeDisk (-1) a ((1 : Circle) : ℂ) = (-1 : ℂ) := by
      rw [blaschkeDisk_def, finiteBlaschkeDisk_def, Fin.prod_univ_one]; simp [a]
    rw [hB, Circle.coe_one, map_one, one_mul]
  exact ⟨hCk, hCk ▸ neg_one_smul_ne_self hk_ne, isConjugation_modelSpaceConjugation _ _ k⟩

/-- Concrete `n = 2` Walsh–Hadamard Clark basis witness on $K_{z^2}$ (`u = 1`, `a = ![0, 0]`,
`α = 1`, `ζ = ![1, -1]`): verifies orthonormality, non-unit kernel norm squared `2`, distinct
`+1` and `-1` conjugation eigenvalues, and involutivity of `modelSpaceConjugation`. -/
theorem clarkBasis_two_zero_walsh_witness :
    let a : Fin 2 → Metric.ball (0 : ℂ) 1 := ![0, 0]
    let ζ : Fin 2 → Circle := ![1, -1]
    ∃ (hζ_inj : Function.Injective ζ)
      (hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ)),
      let b := clarkBasis 1 (by omega) a hζ_inj hζ_eq
      let C := modelSpaceConjugation (blaschkeLp 1 a) (isInnerMultiplier_blaschkeLp 1 a)
      ⟪b 0, b 1⟫_ℂ = 0 ∧ ‖b 0‖ = 1 ∧ ‖b 1‖ = 1 ∧
      ‖clarkKernel a 1‖ ^ 2 = 2 ∧ ‖clarkKernel a (-1)‖ ^ 2 = 2 ∧
      C (b 0) = b 0 ∧ C (b 1) = (-1 : ℂ) • b 1 ∧ C (b 1) ≠ b 1 ∧ C (C (b 1)) = b 1 := by
  intro a ζ
  have hζ_inj : Function.Injective ζ := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (Circle.neg_ne_self 1).symm
    · exact absurd hij (Circle.neg_ne_self 1)
    · rfl
  have hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ) := fun i ↦ by
    fin_cases i <;> · rw [blaschkeDisk_def, finiteBlaschkeDisk_def, Fin.prod_univ_two]; simp [a, ζ]
  have hb1_ne : clarkBasis 1 (by omega) a hζ_inj hζ_eq 1 ≠ 0 := fun h0 ↦ by
    have hn := (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal.1 1
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨hζ_inj, hζ_eq,
    (orthonormal_iff_ite.mp (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal 0 1).trans
      (by simp),
    (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal.1 0,
    (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal.1 1,
    by rw [norm_sq_clarkKernel, Fin.sum_univ_two]; simp [a]; norm_num,
    by rw [norm_sq_clarkKernel, Fin.sum_univ_two]; simp [a]; norm_num,
    by rw [modelSpaceConjugation_clarkBasis]; simp [ζ],
    by rw [modelSpaceConjugation_clarkBasis]; simp [ζ],
    by rw [modelSpaceConjugation_clarkBasis]; simpa [ζ] using neg_one_smul_ne_self hb1_ne,
    isConjugation_modelSpaceConjugation _ _ _⟩

/-- Concrete `n = 2` distinct-pole witness (`u = 1`, `a = ![0, 1 / 2]`, `α = 1`) using
`ModelSpace.exists_injective_circle_preimage_blaschkeDisk` to obtain a Clark orthonormal basis of
`innerModelSpace (blaschkeLp 1 a)` and verifying model-space dimension `2` and conjugation
involutivity. -/
theorem clarkBasis_two_distinct_witness :
    let a : Fin 2 → Metric.ball (0 : ℂ) 1 :=
      ![0, ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩]
    ∃ (ζ : Fin 2 → Circle) (hζ_inj : Function.Injective ζ)
      (hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ)),
      let b := clarkBasis 1 (by omega) a hζ_inj hζ_eq
      let C := modelSpaceConjugation (blaschkeLp 1 a) (isInnerMultiplier_blaschkeLp 1 a)
      Module.finrank ℂ (innerModelSpace (blaschkeLp 1 a)) = 2 ∧
      ⟪b 0, b 1⟫_ℂ = 0 ∧ ‖b 0‖ = 1 ∧ ‖b 1‖ = 1 ∧
      InnerProductSpace.IsConjugation C ∧ ∀ i, C (C (b i)) = b i := by
  intro a
  obtain ⟨ζ, hζ_inj, hζ_iff⟩ :=
    exists_injective_circle_preimage_blaschkeDisk (n := 2) (by omega) 1 a 1
  have hζ_eq : ∀ i, blaschkeDisk 1 a (ζ i : ℂ) = ((1 : Circle) : ℂ) := fun i ↦
    (hζ_iff (ζ i : ℂ) (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)).mpr ⟨i, rfl⟩
  refine ⟨ζ, hζ_inj, hζ_eq, finrank_innerModelSpace_blaschkeLp 1 a,
    (orthonormal_iff_ite.mp (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal 0 1).trans
      (by simp),
    (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal.1 0,
    (clarkBasis 1 (by omega) a hζ_inj hζ_eq).orthonormal.1 1,
    isConjugation_modelSpaceConjugation _ _,
    fun i ↦ isConjugation_modelSpaceConjugation _ _ _⟩

end Witnesses

end ModelSpace
