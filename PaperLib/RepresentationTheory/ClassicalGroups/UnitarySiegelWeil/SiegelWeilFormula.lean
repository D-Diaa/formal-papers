module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelWeil.HermitianWittOrbits
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelWeil.ConvergentSiegelWeil
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelWeil.DifferentialRegularizedTheta
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelWeil.FirstTermIdentity

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Unified Unitary Siegel--Weil Regime Classification and Regularized Foundations

Paper-independent synthesis of the four structural layers for the unitary Siegel--Weil theory
pairing a nondegenerate Hermitian space $(V, B)$ of dimension $m$ and Witt index $r_V$ with the
split unitary group $U(n, n)$, verified under standard Lean axioms.

## Main definitions

* `PaperLib.UnitarySiegelWeil.SiegelWeilRegime`,
  `PaperLib.UnitarySiegelWeil.classifySiegelWeilRegime`:
  complete four-regime partition into `convergent`, maximally split `boundary`, sub-boundary
  divergent `firstTerm`, and complementary `secondTermDual`.

## Main results

* `PaperLib.UnitarySiegelWeil.wittIndex_eq_of_boundary_regime`,
  `PaperLib.UnitarySiegelWeil.re_siegelWeilBasePoint_of_firstTerm_regime`,
  `PaperLib.UnitarySiegelWeil.re_siegelWeilDualBasePoint_nonneg_of_secondTermDual`:
  exact parameter characterizations across all four regimes.
* `PaperLib.UnitarySiegelWeil.thetaFiniteSum_parabolic_comm_isometry`,
  `PaperLib.UnitarySiegelWeil.wittOrbitStabilizerPackage`:
  parabolic Weil representation equivariance and Witt-orbit stabilizer factorization.
* `PaperLib.UnitarySiegelWeil.regularizedThetaBoundaryOperatorLaw`,
  `PaperLib.UnitarySiegelWeil.kappaScaledFirstTermResidue`:
  unimodular intertwining, $z$-parameter scale invariance for the Kudla--Rallis boundary-killing
  operator $D_d$, and $\kappa$-scaled simple-pole residue transfer.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87.
* S. S. Kudla and S. Rallis, *A regularized Siegel–Weil formula: the first term identity*, Ann. of
  Math. (2) 140 (1994), 1–80.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004), 241–277.
* W. T. Gan, Y. Qiu, and S. Takeda, *The regularized Siegel–Weil formula (the second term
  identity) and the Rallis inner product formula*, Invent. Math. 198 (2014), 739–831.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math. 196 (2014),
  651–732.
-/

public section

noncomputable section

open Filter MeasureTheory Module Topology
open scoped NNReal SchwartzMap

namespace PaperLib.UnitarySiegelWeil

/-! ### 1. Complete Four-Regime Classification for Unitary Siegel--Weil Pairs -/

section RegimeClassification

/-- The four regimes in the unitary Siegel--Weil theory for a Hermitian space $(V, B)$ of
dimension $m$ and Witt index $r_V$ paired with $U(n, n)$:
* `convergent`: theta integral is convergent ($r_V = 0$ or $n < m - r_V$).
* `boundary`: maximally split boundary of the convergent range ($m = 2n$, $r_V = n > 0$).
* `firstTerm`: sub-boundary divergent first-term range ($r_V > 0$, $m - r_V \le n < m < 2n$).
* `secondTermDual`: complementary dual range ($r_V > 0$, $m \le n$). -/
inductive SiegelWeilRegime : Type
  | convergent
  | boundary
  | firstTerm
  | secondTermDual
  deriving DecidableEq, Repr

/-- Complete classification map sending `(m, r_V, n)` to its unitary Siegel--Weil regime. -/
@[expose]
def classifySiegelWeilRegime (m r_V n : ℕ) : SiegelWeilRegime :=
  if r_V = 0 ∨ n < m - r_V then .convergent
  else if m = 2 * n then .boundary
  else if n < m then .firstTerm
  else .secondTermDual

/-- Exact characterization of the `convergent` regime. -/
@[simp, grind =]
theorem classifySiegelWeilRegime_eq_convergent_iff {m r_V n : ℕ} :
    classifySiegelWeilRegime m r_V n = .convergent ↔ IsWeilConvergent m r_V n := by
  unfold classifySiegelWeilRegime
  rw [isWeilConvergent_iff]
  split_ifs <;> simp_all

/-- Exact characterization of the `boundary` regime. -/
@[grind =]
theorem classifySiegelWeilRegime_eq_boundary_iff {m r_V n : ℕ} :
    classifySiegelWeilRegime m r_V n = .boundary ↔
      ¬ IsWeilConvergent m r_V n ∧ m = 2 * n := by
  unfold classifySiegelWeilRegime
  rw [isWeilConvergent_iff]
  split_ifs <;> simp_all

/-- Exact characterization of the `firstTerm` regime. -/
@[grind =]
theorem classifySiegelWeilRegime_eq_firstTerm_iff {m r_V n : ℕ} :
    classifySiegelWeilRegime m r_V n = .firstTerm ↔
      ¬ IsWeilConvergent m r_V n ∧ m ≠ 2 * n ∧ n < m := by
  unfold classifySiegelWeilRegime
  rw [isWeilConvergent_iff]
  split_ifs <;> simp_all

/-- Exact characterization of the `secondTermDual` regime. -/
@[grind =]
theorem classifySiegelWeilRegime_eq_secondTermDual_iff {m r_V n : ℕ} :
    classifySiegelWeilRegime m r_V n = .secondTermDual ↔
      ¬ IsWeilConvergent m r_V n ∧ m ≠ 2 * n ∧ m ≤ n := by
  unfold classifySiegelWeilRegime
  rw [isWeilConvergent_iff]
  split_ifs with h1 h2 h3
  · simp [h1]
  · simp [h2]
  · simp [not_le.mpr h3]
  · exact ⟨fun _ ↦ ⟨h1, h2, not_lt.mp h3⟩, fun _ ↦ rfl⟩

/-- Under the Witt-index bound `2 * r_V ≤ m`, the `boundary` regime forces exact maximal splitting
`m = 2 * n`, `r_V = n > 0`, basepoint `s₀ = n / 2`, and boundary multiplicity `κ = 2`. -/
theorem wittIndex_eq_of_boundary_regime {m r_V n : ℕ} (hr : 2 * r_V ≤ m)
    (hreg : classifySiegelWeilRegime m r_V n = .boundary) :
    m = 2 * n ∧ r_V = n ∧ 0 < n ∧
      siegelWeilBasePoint m n = (n : ℂ) / 2 ∧ siegelWeilRegimeKappa m n = 2 := by
  rw [classifySiegelWeilRegime_eq_boundary_iff, isWeilConvergent_iff] at hreg
  rcases hreg with ⟨hnot, hm⟩
  push Not at hnot
  rcases hnot with ⟨hr0, hle⟩
  have hr_eq : r_V = n := by omega
  have hn : 0 < n := by omega
  refine ⟨hm, hr_eq, hn, ?_, ?_⟩
  · rw [siegelWeilBasePoint_def, hm]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [hm, siegelWeilRegimeKappa_boundary_two_mul]

/-- Consistency of the boundary multiplicity constant `siegelWeilRegimeKappa` across regimes. -/
theorem siegelWeilRegimeKappa_eq_of_regime {m r_V n : ℕ} :
    (classifySiegelWeilRegime m r_V n = .boundary → siegelWeilRegimeKappa m n = 2) ∧
    (classifySiegelWeilRegime m r_V n = .firstTerm → siegelWeilRegimeKappa m n = 1) ∧
    (2 * r_V ≤ m → classifySiegelWeilRegime m r_V n = .convergent → 2 * n < m →
      siegelWeilRegimeKappa m n = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [classifySiegelWeilRegime_eq_boundary_iff] at h
    rw [h.2, siegelWeilRegimeKappa_boundary_two_mul]
  · intro h
    rw [classifySiegelWeilRegime_eq_firstTerm_iff] at h
    rcases h with ⟨_, hne, hlt⟩
    rw [siegelWeilRegimeKappa_def]
    exact ite_eq_right_iff.mpr fun hbad ↦ by rcases hbad with rfl | rfl <;> omega
  · intro _ _ hmn
    exact siegelWeilRegimeKappa_of_two_mul_lt hmn

/-- In the `firstTerm` regime under `2 * r_V ≤ m`, the dimensions satisfy `n < m < 2 * n` with
`0 < r_V`, the basepoint satisfies `0 < Re(s₀) < n / 2`, and `κ(m, n) = 1`. -/
theorem re_siegelWeilBasePoint_of_firstTerm_regime {m r_V n : ℕ} (hr : 2 * r_V ≤ m)
    (hreg : classifySiegelWeilRegime m r_V n = .firstTerm) :
    0 < r_V ∧ n < m ∧ m < 2 * n ∧
      0 < (siegelWeilBasePoint m n).re ∧ (siegelWeilBasePoint m n).re < (n : ℝ) / 2 ∧
      siegelWeilRegimeKappa m n = 1 := by
  have h1 := hreg
  rw [classifySiegelWeilRegime_eq_firstTerm_iff, isWeilConvergent_iff] at h1
  rcases h1 with ⟨hnot, hne, hnm⟩
  have hnot_lt_2n : ¬ 2 * n < m := fun h2 ↦
    hnot ((isWeilConvergent_iff).mp (isWeilConvergent_of_two_mul_lt hr h2))
  have hm2n : m < 2 * n := by omega
  push Not at hnot
  have hr0 : 0 < r_V := Nat.pos_of_ne_zero hnot.1
  have hre : (siegelWeilBasePoint m n).re = ((m : ℝ) - (n : ℝ)) / 2 := by
    rw [siegelWeilBasePoint_def]
    simp
  have hnm_real : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  have hm2n_real : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hm2n
  have hkap := siegelWeilRegimeKappa_eq_of_regime.2.1 hreg
  refine ⟨hr0, hnm, hm2n, ?_, ?_, hkap⟩ <;> linarith

/-- In the `secondTermDual` regime, `0 < r_V` and `m ≤ n`, so the dual basepoint satisfies
`Re(s₀*) ≥ 0`, with `s₀* = 0` and `κ(m, n) = 2` precisely at equal rank `m = n`. -/
theorem re_siegelWeilDualBasePoint_nonneg_of_secondTermDual {m r_V n : ℕ}
    (hreg : classifySiegelWeilRegime m r_V n = .secondTermDual) :
    0 < r_V ∧ m ≤ n ∧ 0 ≤ (siegelWeilDualBasePoint m n).re ∧
      (m = n ↔ siegelWeilDualBasePoint m n = 0 ∧ siegelWeilRegimeKappa m n = 2) := by
  rw [classifySiegelWeilRegime_eq_secondTermDual_iff, isWeilConvergent_iff] at hreg
  rcases hreg with ⟨hnot, _, hmn⟩
  push Not at hnot
  have hr0 : 0 < r_V := Nat.pos_of_ne_zero hnot.1
  have hre : (siegelWeilDualBasePoint m n).re = ((n : ℝ) - (m : ℝ)) / 2 := by
    rw [siegelWeilDualBasePoint_def]
    simp
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  refine ⟨hr0, hmn, by linarith, ?_⟩
  constructor
  · rintro rfl
    refine ⟨?_, siegelWeilRegimeKappa_self m⟩
    rw [siegelWeilDualBasePoint_eq_neg, siegelWeilBasePoint_self, neg_zero]
  · rintro ⟨hs0, _⟩
    rw [siegelWeilDualBasePoint_def] at hs0
    simp only [div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hs0
    have hmn_c : (n : ℂ) = (m : ℂ) := sub_eq_zero.mp hs0
    exact (Nat.cast_injective (R := ℂ) hmn_c).symm

end RegimeClassification

/-! ### 2. Unified Equivariance, Witt Orbits, Boundary-Killing Operators, and Residues -/

section UnifiedTheorems

/-- **Equivariant Theta-Sum Parabolic Intertwining**: for any `U(V, B)`-invariant finite set
`S ⊆ V^n` and any `h ∈ U(V, B)`, the finite theta sum satisfies
`Θ_S(h · (ω(m(a)) ω(n(b)) Φ)) = Θ_S(ω(n(a b a^*)) ω(m(a)) Φ)`. -/
theorem thetaFiniteSum_parabolic_comm_isometry {E : Type*} [Field E] {σ : E →+* E}
    {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ}
    (m_V : ℕ) (χ : Eˣ →* ℂˣ) (absDet : Eˣ →* ℝ≥0ˣ) (ψ : E → ℂ)
    {B : V →ₛₗ[σ] V →ₗ[E] E} {S : Finset (Fin n → V)} (h : LinearMap.sesqIsometryGroup B)
    (hS : ∀ x ∈ S, (fun i ↦ ((h⁻¹ : LinearMap.sesqIsometryGroup B) : V ≃ₗ[E] V) (x i)) ∈ S)
    (a : GL (Fin n) E) (b : Matrix (Fin n) (Fin n) E) (Φ : (Fin n → V) → ℂ) :
    thetaFiniteSum S
        (isometryActTuple h
          (parabolicWeilLeviAct m_V χ absDet a (parabolicWeilUnipotentAct ψ B b Φ))) =
      thetaFiniteSum S
        (parabolicWeilUnipotentAct ψ B (a.1 * b * sigmaConjTranspose σ a.1)
          (parabolicWeilLeviAct m_V χ absDet a Φ)) := by
  rw [thetaFiniteSum_isometryActTuple h hS,
    parabolicWeilLeviAct_parabolicWeilUnipotentAct m_V χ absDet ψ B a b Φ]

/-- **Witt Orbit and Stabilizer Factorization Package**: for a finite-dimensional nondegenerate
Hermitian space `(V, B)` over `(E, σ)` with involutive `σ ≠ id` and a regular tuple
`x : Fin n → V` (`det β(x) ≠ 0`), summarizes:
1. the Witt index bound `2 * r_V ≤ dim V`,
2. orthogonal complementation `span(x) ⊕ x^⊥ = V` with `dim x^⊥ + n = dim V`,
3. stabilizer factorization `Stab_B(x) ≃* U(x^⊥, B|_{x^⊥})`, and
4. Witt transitivity on the regular Gram fiber `β(y) = β(x)`. -/
theorem wittOrbitStabilizerPackage {E : Type*} [Field E] {σ : E →+* E}
    {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingHom.id E)
    {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {n : ℕ} (x : Fin n → V) (hdet : (gramMatrixTuple B x).det ≠ 0) :
    2 * hermitianWittIndex B ≤ Module.finrank E V ∧
      IsCompl (Submodule.span E (Set.range x)) (tupleOrthoCompl B x) ∧
      Module.finrank E (tupleOrthoCompl B x) + n = Module.finrank E V ∧
      Nonempty (tupleStabilizer B x ≃*
        LinearMap.sesqIsometryGroup
          (B.domRestrict₁₂ (tupleOrthoCompl B x) (tupleOrthoCompl B x))) ∧
      (∀ y : Fin n → V, gramMatrixTuple B x = gramMatrixTuple B y →
        ∃ g ∈ LinearMap.sesqIsometryGroup B, ∀ i : Fin n, g (x i) = y i) := by
  obtain ⟨hcompl, hdim⟩ := isCompl_span_tupleOrthoCompl hσ hnd hdet
  refine ⟨two_mul_hermitianWittIndex_le_finrank hσ hnd, hcompl, hdim,
    ⟨tupleStabilizerEquivOrthoIsometry hσ hB hnd hdet⟩, fun y hgram ↦ ?_⟩
  exact exists_sesqIsometryGroup_tuple_eq_of_det_ne_zero hσ hσ_ne hB hnd hdet hgram

/-- **Regularized Theta Boundary-Killing Operator Law**: for any finite-dimensional real normed
space `V` with additive Haar measure `μ`, unimodular automorphism `U : V ≃L[ℝ] V`
(`|det U| = 1`), and Schwartz function `φ : 𝓢(V, ℂ)`:
1. `D_d φ` has zero Haar integral (`d = finrank ℝ V`),
2. `D_d` commutes with pullback by `U`,
3. `D_d (U^* φ)` also has zero Haar integral,
4. the normalized dilated integral `e^{td} ∫ φ(e^t x) dμ` equals `∫ φ dμ` for all `t : ℝ`, and
5. its `t`-derivative vanishes identically. -/
theorem regularizedThetaBoundaryOperatorLaw {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
    [μ.IsAddHaarMeasure] (U : V ≃L[ℝ] V) (hdet : |LinearMap.det (U : V →ₗ[ℝ] V)| = 1)
    (φ : 𝓢(V, ℂ)) :
    ∫ x : V, krBoundaryKillingOp (Module.finrank ℝ V : ℂ) φ x ∂μ = 0 ∧
      krBoundaryKillingOp (Module.finrank ℝ V : ℂ)
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ) =
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U
          (krBoundaryKillingOp (Module.finrank ℝ V : ℂ) φ) ∧
      ∫ x : V, krBoundaryKillingOp (Module.finrank ℝ V : ℂ)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ) x ∂μ = 0 ∧
      (∀ t : ℝ,
        (Real.exp (t * (Module.finrank ℝ V : ℝ)) : ℂ) * ∫ x : V, φ (Real.exp t • x) ∂μ =
          ∫ x : V, φ x ∂μ) ∧
      (∀ t : ℝ,
        deriv
          (fun u : ℝ ↦
            ∫ x : V, (Real.exp (u * (Module.finrank ℝ V : ℝ)) : ℂ) * φ (Real.exp u • x) ∂μ)
          t = 0) := by
  have hint := krRegularizedOperatorIntertwining (μ := μ) U hdet (Module.finrank ℝ V : ℂ) φ
  have hz := krRegularizedZIndependent (μ := μ) φ
  have hzero : ∫ x : V, krBoundaryKillingOp (Module.finrank ℝ V : ℂ) φ x ∂μ = 0 :=
    integral_krBoundaryKillingOp_zero φ
  refine ⟨hzero, hint.1, ?_, hz.2.2, hz.2.1⟩
  rw [hint.2.2, hzero]

/-- **Multiplicity-Scaled First-Term Residue Transfer**: combining `siegelWeilRegimeKappa`,
`firstTermResidueTransfer`, and `hasSimplePoleResidue_meromorphicOrderAt_ge_neg_one`. -/
theorem kappaScaledFirstTermResidue (m n : ℕ) {c E : ℂ → ℂ} {s₀ R : ℂ}
    (hc : ContinuousAt c s₀) (hE_mero : MeromorphicAt E s₀)
    (hE_res : HasSimplePoleResidue E s₀ R) :
    HasSimplePoleResidue (fun s ↦ (siegelWeilRegimeKappa m n : ℂ) * c s * E s) s₀
        ((siegelWeilRegimeKappa m n : ℂ) * c s₀ * R) ∧
      (-1 : WithTop ℤ) ≤ meromorphicOrderAt E s₀ := by
  refine ⟨?_, hasSimplePoleResidue_meromorphicOrderAt_ge_neg_one hE_mero hE_res⟩
  have hc' : ContinuousAt (fun s : ℂ ↦ (siegelWeilRegimeKappa m n : ℂ) * c s) s₀ :=
    continuousAt_const.mul hc
  simpa only [mul_assoc] using firstTermResidueTransfer hc' hE_res

end UnifiedTheorems

/-! ### 3. Unconditional Multi-Regime Non-Degenerate Witness -/

section MultiRegimeWitness

/-- **Unified Multi-Regime Witness**: verifies all four Siegel--Weil regimes unconditionally on
canonical Hermitian spaces over $\mathbb{Q}(\sqrt{-3})$ paired with split unitary groups
$U(n, n)$ and on the Gaussian boundary operator on $\mathbb{R}^2$:
1. Convergent indefinite $U(2, 1) \times U(1, 1)$ (`sig21Space`): $m = 3, r_V = 1, n = 1$,
   basepoint $s_0 = 1$, $\kappa = 1$, and regular norm-$7$ tuple witness.
2. Convergent anisotropic equal-rank $U(1) \times U(1, 1)$ (`anisoU1Space`): $m = 1, r_V = 0,
   n = 1$, basepoint $s_0 = 0$, $\kappa(1, 1) = 2$, residue $2$ at $s = 0$, and simply transitive
   norm-$7$ $U_1$-orbit.
3. Split boundary $U(1, 1) \times U(1, 1)$ (`sig11Space`): $m = 2, r_V = 1, n = 1$, basepoint
   $s_0 = 1/2$, $\kappa = 2$, together with the $\mathbb{R}^2$ Gaussian boundary-killing witness
   $D_2 g$.
4. Sub-boundary first-term $U(2, 1) \times U(2, 2)$: $m = 3, r_V = 1, n = 2$, basepoint
   $s_0 = 1/2 \in (0, 1)$, $\kappa = 1$.
5. Complementary dual $U(1, 1) \times U(2, 2)$: $m = 2, r_V = 1, n = 2$, dual basepoint
   $s_0^* = 0$, $\kappa = 2$. -/
example :
    let B21 := sesqFormOfHermitianSpace sig21Space
    let B11 := sesqFormOfHermitianSpace sig11Space
    let B10 := sesqFormOfHermitianSpace anisoU1Space
    (hermitianWittIndex B21 = 1 ∧
      classifySiegelWeilRegime 3 (hermitianWittIndex B21) 1 = .convergent ∧
      siegelWeilBasePoint 3 1 = 1 ∧ siegelWeilRegimeKappa 3 1 = 1 ∧
      ∃ x : Fin 1 → (Fin 3 → quadNeg3),
        gramMatrixTuple B21 x = !![algebraMap ℚ quadNeg3 7]) ∧
    (hermitianWittIndex B10 = 0 ∧
      classifySiegelWeilRegime 1 (hermitianWittIndex B10) 1 = .convergent ∧
      siegelWeilBasePoint 1 1 = 0 ∧
      siegelWeilRegimeKappa 1 1 = 2 ∧
      HasSimplePoleResidue (fun s : ℂ ↦ (siegelWeilRegimeKappa 1 1 : ℂ) / s) 0 2 ∧
      (∀ y ∈ normFiber quadNeg3 conjNeg3 (algebraMap ℚ quadNeg3 7),
        ∃! u : normOneUnitaryGroup quadNeg3 conjNeg3,
          (u.1 : quadNeg3) * (⟨2, 1⟩ : quadNeg3) = y)) ∧
    (hermitianWittIndex B11 = 1 ∧
      classifySiegelWeilRegime 2 (hermitianWittIndex B11) 1 = .boundary ∧
      siegelWeilBasePoint 2 1 = (1 : ℂ) / 2 ∧ siegelWeilRegimeKappa 2 1 = 2 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
        krBoundaryKillingOp 2
          (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2))
            (by norm_num : (0 : ℝ) < (1 : ℂ).re)) x = 0) ∧
    (classifySiegelWeilRegime 3 (hermitianWittIndex B21) 2 = .firstTerm ∧
      siegelWeilBasePoint 3 2 = (1 : ℂ) / 2 ∧ siegelWeilRegimeKappa 3 2 = 1) ∧
    (classifySiegelWeilRegime 2 (hermitianWittIndex B11) 2 = .secondTermDual ∧
      siegelWeilDualBasePoint 2 2 = 0 ∧ siegelWeilRegimeKappa 2 2 = 2) := by
  let B21 := sesqFormOfHermitianSpace sig21Space
  let B11 := sesqFormOfHermitianSpace sig11Space
  let B10 := sesqFormOfHermitianSpace anisoU1Space
  have hw21 := sig21Space_isWeilConvergent_u11
  have hr21 : hermitianWittIndex B21 = 1 := hw21.2.2.2.1
  have hr10 : hermitianWittIndex B10 = 0 := hermitianWittIndex_anisoU1Space
  have hv11_iso : B11 (![1, 1] : Fin 2 → quadNeg3) (![1, 1] : Fin 2 → quadNeg3) = 0 := by
    change sig11Space.form ![1, 1] ![1, 1] = 0
    rw [sig11Space_def, diagHermitianSpace_form, Fin.sum_univ_two]
    simp
  have hv11_ne : (![1, 1] : Fin 2 → quadNeg3) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp at h00
  have h1_le_11 : 1 ≤ hermitianWittIndex B11 := by
    let W := Submodule.span quadNeg3 ({(![1, 1] : Fin 2 → quadNeg3)} : Set (Fin 2 → quadNeg3))
    have hW_iso : W.IsTotallyIsotropic B11 := by
      rw [Submodule.isTotallyIsotropic_iff]
      intro x hx y hy
      rw [Submodule.mem_span_singleton] at hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hv11_iso, mul_zero]
    have hW_dim : Module.finrank quadNeg3 W = 1 :=
      finrank_span_singleton hv11_ne
    simpa [W, hW_dim] using finrank_le_hermitianWittIndex hW_iso
  have h11_le : 2 * hermitianWittIndex B11 ≤ 2 := by
    simpa [Module.finrank_fin_fun] using
      two_mul_hermitianWittIndex_le_finrank conjNeg3_involutive
        (nondegenerate_sesqFormOfHermitianSpace sig11Space)
  have hr11 : hermitianWittIndex B11 = 1 := by omega
  have ha7 :
      ∀ y ∈ normFiber quadNeg3 conjNeg3 (algebraMap ℚ quadNeg3 7),
        ∃! u : normOneUnitaryGroup quadNeg3 conjNeg3,
          (u.1 : quadNeg3) * (⟨2, 1⟩ : quadNeg3) = y := by
    obtain ⟨hω_sq, hconj_ω⟩ := quadNeg3_omega_props
    let x7 : quadNeg3 := ⟨2, 1⟩
    have hx_eq : x7 = algebraMap ℚ quadNeg3 2 + QuadraticAlgebra.omega := by
      change (⟨2, 1⟩ : quadNeg3) = _
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, one_smul]
    have hconj_x : conjNeg3 x7 = algebraMap ℚ quadNeg3 2 - QuadraticAlgebra.omega := by
      rw [hx_eq, map_add, AlgEquiv.commutes, hconj_ω, sub_eq_add_neg]
    have hx_mem : x7 ∈ normFiber quadNeg3 conjNeg3 (algebraMap ℚ quadNeg3 7) := by
      rw [mem_normFiber_iff]
      change x7 * conjNeg3 x7 = algebraMap ℚ quadNeg3 7
      rw [hconj_x, hx_eq]
      calc (algebraMap ℚ quadNeg3 2 + QuadraticAlgebra.omega) *
            (algebraMap ℚ quadNeg3 2 - QuadraticAlgebra.omega)
          = algebraMap ℚ quadNeg3 2 ^ 2 - (QuadraticAlgebra.omega : quadNeg3) ^ 2 := by ring
        _ = algebraMap ℚ quadNeg3 4 - algebraMap ℚ quadNeg3 (-3) := by
            rw [hω_sq, ← map_pow]; norm_num
        _ = algebraMap ℚ quadNeg3 7 := by rw [← map_sub]; norm_num
    have h7_ne : algebraMap ℚ quadNeg3 7 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ quadNeg3).injective).mpr (by norm_num)
    exact fun y hy ↦ normOneUnitaryGroup_simplyTransitive_normFiber h7_ne hx_mem hy
  have hkap : HasSimplePoleResidue (fun s : ℂ ↦ (siegelWeilRegimeKappa 1 1 : ℂ) / s) 0 2 := by
    have hkap' : (siegelWeilRegimeKappa 1 1 : ℂ) = 2 := by
      rw [siegelWeilRegimeKappa_self 1]; norm_num
    have hfun : (fun s : ℂ ↦ (siegelWeilRegimeKappa 1 1 : ℂ) / s) =
        fun s : ℂ ↦ (2 : ℂ) / (s - 0) := by
      ext s; rw [hkap', sub_zero]
    rw [hfun]
    exact hasSimplePoleResidue_of_continuousAt_div (s₀ := (0 : ℂ))
      (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (2 : ℂ)) 0)
  have hg :
      ∫ x : EuclideanSpace ℝ (Fin 2),
        krBoundaryKillingOp 2
          (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2))
            (by norm_num : (0 : ℝ) < (1 : ℂ).re)) x = 0 := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    simpa only [hfin, Nat.cast_ofNat] using integral_krBoundaryKillingOp_zero (μ := volume)
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2))
        (by norm_num : (0 : ℝ) < (1 : ℂ).re))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hr21, ?_, hw21.2.2.2.2.2.1, hw21.2.2.2.2.2.2.1, hw21.2.2.2.2.2.2.2⟩
    rw [classifySiegelWeilRegime_eq_convergent_iff]
    exact hw21.2.2.2.2.1
  · refine ⟨hr10, ?_, siegelWeilBasePoint_self 1, siegelWeilRegimeKappa_self 1, hkap, ha7⟩
    rw [hr10, classifySiegelWeilRegime_eq_convergent_iff]
    exact isWeilConvergent_of_anisotropic 1 1
  · refine ⟨hr11, ?_, ?_, siegelWeilRegimeKappa_boundary_two_mul 1, hg⟩
    · rw [hr11, classifySiegelWeilRegime_eq_boundary_iff]
      exact ⟨not_isWeilConvergent_split_boundary one_pos, rfl⟩
    · rw [siegelWeilBasePoint_def]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [hr21, classifySiegelWeilRegime_eq_firstTerm_iff]
      refine ⟨?_, by decide, by decide⟩
      rw [isWeilConvergent_iff]
      decide
    · rw [siegelWeilBasePoint_def]
      norm_num
    · rw [siegelWeilRegimeKappa_def, ite_eq_right_iff]
      intro h; exfalso; revert h; decide
  · have hdual0 : siegelWeilDualBasePoint 2 2 = 0 := by
      rw [siegelWeilDualBasePoint_eq_neg, siegelWeilBasePoint_self, neg_zero]
    refine ⟨?_, hdual0, siegelWeilRegimeKappa_self 2⟩
    rw [hr11, classifySiegelWeilRegime_eq_secondTermDual_iff]
    refine ⟨?_, by decide, by decide⟩
    rw [isWeilConvergent_iff]
    decide

end MultiRegimeWitness

end PaperLib.UnitarySiegelWeil

end
