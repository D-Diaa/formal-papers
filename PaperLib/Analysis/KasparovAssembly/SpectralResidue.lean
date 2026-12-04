/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.Summability
public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import TauCeti.Analysis.Contour.Residue.SimplePole
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Periodic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Spectral Dimension, Meromorphic Residues, Connes–Moscovici Local Cochains, and Spectral Invariance

Analytic and algebraic infrastructure for Connes–Moscovici local index theory built on
`TauCeti.SpectralTriple`, `TauCeti.EvenSpectralTriple`, `TauCeti.normalizedPeriodicCochains`,
`StarProjection.OrderedK0`, and `TauCeti.Contour.residue`.

## Main declarations

* Spectral dimension & zeta continuations: `PaperLib.hilbertTrace`, `PaperLib.IsTraceClass`,
  `PaperLib.IsSmoothFor`, `PaperLib.SpectralTriple.HasSpectralDimensionLe`,
  `PaperLib.SpectralTriple.IsRegular`, `PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum`,
  `PaperLib.SpectralTriple.HasSimpleDimensionSpectrum`, `PaperLib.EvenSpectralTriple.cmZeroTerm`.
* Local cocycle & Chern–Connes pairing: `PaperLib.cmMultiIndexCoeff`,
  `PaperLib.IsConnesMoscoviciCocycle`, `PaperLib.matrixTraceExtend`, `PaperLib.chernConnesPairing`,
  `PaperLib.chernConnesPairing_dim_two_eq`.
* Spectral invariance & Sz.-Nagy stability: `PaperLib.IsMatrixSpectrallyInvariant`,
  `PaperLib.IsDenseMatrixSpectrallyInvariantSubalgebra`, `PaperLib.k0OfProj_eq_of_norm_sub_lt_one`.
* Base cases & sharpness: `PaperLib.zeroDiracFinTwoEvenTriple`,
  `PaperLib.posGradingFinOneEvenTriple`,
  `PaperLib.exists_isConnesMoscoviciCocycle_posGradingFinOne`,
  `PaperLib.not_hasCompactResolvent_zero_l2`.

## References

* Alain Connes, *Non-commutative differential geometry*, Publ. Math. IHÉS **62** (1985), 257–360.
* Alain Connes and Henri Moscovici, *The local index formula in noncommutative geometry*,
  Geom. Funct. Anal. **5** (1995), 174–243.
* José M. Gracia-Bondía, Joseph C. Várilly, and Héctor Figueroa,
  *Elements of Noncommutative Geometry*, Birkhäuser, 2001.
* Masoud Khalkhali, *Basic Noncommutative Geometry*, EMS Press, 2013.
-/

public section
noncomputable section
open Complex Filter Topology ContinuousLinearMap TauCeti
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder Matrix lp
namespace PaperLib
/-! ### 1. Spectral Dimension, Regularity, Hilbert Trace, and Dimension Spectrum -/
section TraceAndPMapOps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Diagonal sum `∑' i, ⟪b i, T (b i)⟫_ℂ` of a bounded operator `T` along a Hilbert basis `b`. -/
def operatorTraceOn {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℂ :=
  ∑' i : ι, ⟪b i, T (b i)⟫_ℂ
theorem operatorTraceOn_def {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    operatorTraceOn b T = ∑' i : ι, ⟪b i, T (b i)⟫_ℂ := by rw [operatorTraceOn]
@[simp] theorem operatorTraceOn_zero {ι : Type*} (b : HilbertBasis ι ℂ H) :
    operatorTraceOn b (0 : H →L[ℂ] H) = 0 := by simp [operatorTraceOn]
/-- Maximal-domain composition `P ∘ Q` of partial linear operators `P, Q : H →ₗ.[ℂ] H`. -/
def pmapMaxComp (P Q : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  let D := (Submodule.comap Q.toFun P.domain).map Q.domain.subtype
  P.comp (Q.domRestrict D) fun x ↦ by
    obtain ⟨⟨y, hy⟩, hy', hxy⟩ := x.2.1
    exact (LinearPMap.domRestrict_apply hxy.symm : Q.domRestrict D x = Q ⟨y, hy⟩) ▸ hy'
@[simp] theorem mem_pmapMaxComp_domain {P Q : H →ₗ.[ℂ] H} {x : H} :
    x ∈ (pmapMaxComp P Q).domain ↔ ∃ hx : x ∈ Q.domain, Q ⟨x, hx⟩ ∈ P.domain := by
  change x ∈ (Submodule.comap Q.toFun P.domain).map Q.domain.subtype ⊓ Q.domain ↔ _
  exact ⟨fun ⟨⟨⟨_, hy⟩, h, rfl⟩, _⟩ ↦ ⟨hy, h⟩, fun ⟨hx, h⟩ ↦ ⟨⟨⟨x, hx⟩, h, rfl⟩, hx⟩⟩
@[simp] theorem pmapMaxComp_apply {P Q : H →ₗ.[ℂ] H} {x : H}
    (hxQ : x ∈ Q.domain) (hxP : Q ⟨x, hxQ⟩ ∈ P.domain) :
    pmapMaxComp P Q ⟨x, mem_pmapMaxComp_domain.mpr ⟨hxQ, hxP⟩⟩ = P ⟨Q ⟨x, hxQ⟩, hxP⟩ := by rfl
@[simp] theorem pmapMaxComp_toPMap_top (S T : H →L[ℂ] H) :
    pmapMaxComp ((S : H →ₗ[ℂ] H).toPMap ⊤) ((T : H →ₗ[ℂ] H).toPMap ⊤) =
      (((S * T : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) :=
  LinearPMap.ext (Submodule.ext fun _ ↦ by simp) fun _ _ _ ↦ rfl
/-- `T : H →L[ℂ] H` lies in the **smooth domain** `⋂_{k ≥ 0} dom(δ_L^k)` of `δ_L(X) = [L, X]`. -/
def IsSmoothFor (L : H →ₗ.[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  ∃ seq : ℕ → (H →L[ℂ] H), seq 0 = T ∧
    ∀ k : ℕ, ∃ h : L.IsOperatorLipschitz (seq k),
      ∀ x : L.domain, L ⟨seq k x, h.map_mem_domain x⟩ - seq k (L x) = seq (k + 1) x
@[grind =] theorem isSmoothFor_iff (L : H →ₗ.[ℂ] H) (T : H →L[ℂ] H) :
    IsSmoothFor L T ↔ ∃ seq : ℕ → (H →L[ℂ] H), seq 0 = T ∧
      ∀ k : ℕ, ∃ h : L.IsOperatorLipschitz (seq k),
        ∀ x : L.domain, L ⟨seq k x, h.map_mem_domain x⟩ - seq k (L x) = seq (k + 1) x := Iff.rfl
/-- Every bounded operator `T` is smooth for a bounded everywhere-defined operator `F`. -/
theorem isSmoothFor_toPMap_top (F T : H →L[ℂ] H) :
    IsSmoothFor ((F : H →ₗ[ℂ] H).toPMap ⊤) T :=
  ⟨Nat.rec T (fun _ X ↦ F * X - X * F), rfl, fun _ ↦
    ⟨LinearPMap.IsOperatorLipschitz.toPMap_top F _, fun ⟨_, _⟩ ↦ by simp⟩⟩
/-- The identity operator `1` is smooth for every partial linear operator `L`. -/
theorem isSmoothFor_one (L : H →ₗ.[ℂ] H) : IsSmoothFor L (1 : H →L[ℂ] H) := by
  refine ⟨Nat.rec 1 (fun _ _ ↦ 0), rfl, fun k ↦ ?_⟩
  rcases k with _ | k
  · exact ⟨LinearPMap.IsOperatorLipschitz.one L, fun _ ↦ by simp⟩
  · refine ⟨LinearPMap.IsOperatorLipschitz.zero L, fun x ↦ ?_⟩
    have h0 : (⟨(0 : H →L[ℂ] H) x,
        (LinearPMap.IsOperatorLipschitz.zero L).map_mem_domain x⟩ : L.domain) = 0 :=
      Subtype.ext (by simp)
    dsimp only; rw [h0]; simp
variable [CompleteSpace H]
/-- `T : H →L[ℂ] H` is **trace-class** when it lies in `OperatorIdealFamily.traceClass ℂ`. -/
def IsTraceClass (T : H →L[ℂ] H) : Prop :=
  T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule
@[grind =] theorem isTraceClass_iff (T : H →L[ℂ] H) :
    IsTraceClass T ↔ Summable T.singularValue :=
  OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff T
@[simp] theorem isTraceClass_zero : IsTraceClass (0 : H →L[ℂ] H) :=
  ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule.zero_mem
/-- On a finite-dimensional Hilbert space, every bounded operator lies in every Schatten class. -/
theorem mem_finiteSubmodule_schatten_of_finiteDimensional [FiniteDimensional ℂ H]
    (q : ℝ) (hq : 1 ≤ q) (T : H →L[ℂ] H) :
    T ∈ ((OperatorIdealFamily.schatten ℂ q hq).operatorGauge H H).finiteSubmodule := by
  rw [OperatorIdealFamily.mem_finiteSubmodule_schatten_iff]
  refine summable_of_ne_finset_zero (s := Finset.range (Module.finrank ℂ H)) fun n hn ↦ ?_
  rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_domain_le T (by
    rw [← Module.finrank_eq_rank]; exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)),
    NNReal.zero_rpow (by linarith)]
/-- Every bounded operator on a finite-dimensional Hilbert space is trace-class. -/
theorem isTraceClass_of_finiteDimensional [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    IsTraceClass T := by
  rw [IsTraceClass, ← OperatorIdealFamily.schatten_one]
  exact mem_finiteSubmodule_schatten_of_finiteDimensional 1 le_rfl T
/-- Canonical Hilbert-space operator trace `Tr_H(T) = ∑' i, ⟪e_i, T e_i⟫_ℂ`. -/
def hilbertTrace (T : H →L[ℂ] H) : ℂ :=
  operatorTraceOn (exists_hilbertBasis ℂ H).choose_spec.choose T
theorem hilbertTrace_def (T : H →L[ℂ] H) :
    hilbertTrace T = operatorTraceOn (exists_hilbertBasis ℂ H).choose_spec.choose T := by
  rw [hilbertTrace]
@[simp] theorem hilbertTrace_zero : hilbertTrace (0 : H →L[ℂ] H) = 0 := by
  rw [hilbertTrace, operatorTraceOn_zero]
omit [CompleteSpace H] in
/-- On a finite-dimensional Hilbert space, `operatorTraceOn b T = LinearMap.trace ℂ H T`. -/
theorem operatorTraceOn_eq_linearMap_trace [FiniteDimensional ℂ H] {ι : Type*}
    (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    operatorTraceOn b T = LinearMap.trace ℂ H (T : H →ₗ[ℂ] H) := by
  classical
  have : Finite ι := b.orthonormal.linearIndependent.finite
  let _ : Fintype ι := Fintype.ofFinite ι; let ob := b.toOrthonormalBasis
  rw [operatorTraceOn, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
    LinearMap.trace_eq_matrix_trace ℂ ob.toBasis (T : H →ₗ[ℂ] H), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ob.coe_toBasis_repr_apply, ob.repr_apply_apply]
  simp [ob, HilbertBasis.coe_toOrthonormalBasis]
/-- On a finite-dimensional Hilbert space, `hilbertTrace T` equals `LinearMap.trace ℂ H T`. -/
theorem hilbertTrace_eq_linearMap_trace [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    hilbertTrace T = LinearMap.trace ℂ H (T : H →ₗ[ℂ] H) := operatorTraceOn_eq_linearMap_trace _ T
end TraceAndPMapOps

section SpectralDimensionAndSpectrum
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace SpectralTriple
/-- Positive inverse square root `Q_D = (1 + D²)⁻¹/² : H →L[ℂ] H`. -/
def invSqrtOneAddSq (S : TauCeti.SpectralTriple A H) : H →L[ℂ] H := CFC.sqrt S.resolventWeight
theorem invSqrtOneAddSq_def (S : TauCeti.SpectralTriple A H) :
    invSqrtOneAddSq S = CFC.sqrt S.resolventWeight := by rw [invSqrtOneAddSq]
/-- `S` has **spectral dimension `≤ p`** (`0 ≤ p`) if `S.IsCompact` and `(1 + D²)⁻¹/²` is
`s`-summable (i.e. `∑ n, (s_n((1 + D²)⁻¹/²))^s < ∞`) for every `s > p`. -/
def HasSpectralDimensionLe (S : TauCeti.SpectralTriple A H) (p : ℝ) : Prop :=
  0 ≤ p ∧ S.IsCompact ∧
    ∀ (s : ℝ), p < s → Summable (fun n : ℕ ↦ ((invSqrtOneAddSq S).singularValue n : ℝ) ^ s)
@[grind =] theorem hasSpectralDimensionLe_iff (S : TauCeti.SpectralTriple A H) (p : ℝ) :
    HasSpectralDimensionLe S p ↔ 0 ≤ p ∧ S.IsCompact ∧
      ∀ (s : ℝ), p < s → Summable (fun n : ℕ ↦ ((invSqrtOneAddSq S).singularValue n : ℝ) ^ s) :=
  Iff.rfl
/-- Spectral dimension bounds are monotone in the dimension parameter `p`. -/
theorem HasSpectralDimensionLe.mono {S : TauCeti.SpectralTriple A H} {p q : ℝ}
    (hpq : p ≤ q) (h : HasSpectralDimensionLe S p) : HasSpectralDimensionLe S q :=
  ⟨h.1.trans hpq, h.2.1, fun s hqs ↦ h.2.2 s (hpq.trans_lt hqs)⟩
private lemma invSqrtOneAddSq_conj {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (S : TauCeti.SpectralTriple A H)
    (U : H ≃ₗᵢ[ℂ] H') :
    invSqrtOneAddSq (S.conj U) = U.conjStarAlgEquiv (invSqrtOneAddSq S) := by
  have hpos : ∀ {T : H →L[ℂ] H}, T.IsPositive → (U.conjStarAlgEquiv T).IsPositive := fun {T} hT ↦
    ⟨fun x y ↦ calc
      ⟪(U.conjStarAlgEquiv T) x, y⟫_ℂ
          = ⟪T (U.symm x), U.symm y⟫_ℂ := U.inner_map_eq_flip _ _
      _ = ⟪U.symm x, T (U.symm y)⟫_ℂ := hT.1 (U.symm x) (U.symm y)
      _ = ⟪U (U.symm x), U (T (U.symm y))⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪x, (U.conjStarAlgEquiv T) y⟫_ℂ := by simp,
     fun x ↦ by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.inner_map_eq_flip]
      exact hT.2 (U.symm x)⟩
  rw [invSqrtOneAddSq, invSqrtOneAddSq, S.conj_resolventWeight U]
  exact (CFC.sqrt_eq_iff _ _
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hpos S.isPositive_resolventWeight))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (hpos (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg S.resolventWeight))))).mpr (by
    rw [← map_mul, CFC.sqrt_mul_sqrt_self S.resolventWeight
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr S.isPositive_resolventWeight)])
@[simp] theorem hasSpectralDimensionLe_conj_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (S : TauCeti.SpectralTriple A H)
    (U : H ≃ₗᵢ[ℂ] H') (p : ℝ) :
    HasSpectralDimensionLe (S.conj U) p ↔ HasSpectralDimensionLe S p := by
  simp only [hasSpectralDimensionLe_iff, S.isCompact_conj_iff U, invSqrtOneAddSq_conj]
  have hsv : (U.conjStarAlgEquiv (invSqrtOneAddSq S)).singularValue =
      (invSqrtOneAddSq S).singularValue :=
    funext ((sameSingularValues_iff _ _).mp
      (sameSingularValues_comp_linearIsometryEquiv (invSqrtOneAddSq S) U.symm U))
  simp only [hsv]
/-- Every finite-dimensional spectral triple has spectral dimension `≤ p` for any `p ≥ 0`. -/
theorem hasSpectralDimensionLe_of_finiteDimensional [FiniteDimensional ℂ H]
    (S : TauCeti.SpectralTriple A H) {p : ℝ} (hp : 0 ≤ p) : HasSpectralDimensionLe S p := by
  have hc : S.IsCompact :=
    LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
      S.isSelfAdjoint_dirac.I_mem_resolventSet (isCompactOperator_of_locallyCompactSpace_dom _)
  refine ⟨hp, hc, fun s hs ↦
    summable_of_ne_finset_zero (s := Finset.range (Module.finrank ℂ H)) fun n hn ↦ ?_⟩
  rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_domain_le (invSqrtOneAddSq S) (by
    rw [← Module.finrank_eq_rank]; exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)),
    NNReal.coe_zero, Real.zero_rpow (by linarith)]
private lemma norm_invSqrtOneAddSq_eq_norm_resolvent_I (S : TauCeti.SpectralTriple A H) (y : H) :
    ‖invSqrtOneAddSq S y‖ ^ 2 = ‖S.dirac.resolvent I y‖ ^ 2 := by
  have hQ_sa : (invSqrtOneAddSq S).adjoint = invSqrtOneAddSq S := by
    rw [← ContinuousLinearMap.star_eq_adjoint, invSqrtOneAddSq]
    exact (CFC.sqrt_nonneg S.resolventWeight).isSelfAdjoint.star_eq
  have hQ_sq : invSqrtOneAddSq S * invSqrtOneAddSq S = S.resolventWeight :=
    CFC.sqrt_mul_sqrt_self S.resolventWeight
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr S.isPositive_resolventWeight)
  have h1 : ⟪invSqrtOneAddSq S y, invSqrtOneAddSq S y⟫_ℂ =
      ⟪S.dirac.resolvent I y, S.dirac.resolvent I y⟫_ℂ := by
    rw [← adjoint_inner_left, hQ_sa, ← mul_apply_eq_comp, hQ_sq,
      TauCeti.SpectralTriple.resolventWeight_def,
      S.isSelfAdjoint_dirac.invOneAddSq_eq_adjoint_comp, comp_apply, adjoint_inner_left]
  simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re] using congrArg Complex.re h1
private lemma norm_invSqrtOneAddSq_dirac_le (S : TauCeti.SpectralTriple A H) (x : S.dirac.domain) :
    ‖invSqrtOneAddSq S (S.dirac x)‖ ≤ 1 * ‖(x : H)‖ := by
  set u : S.dirac.domain :=
    ⟨S.dirac.resolvent I x, S.dirac.resolvent_mem_domain S.isSelfAdjoint_dirac.I_mem_resolventSet x⟩
  have hres : I • (u : H) - S.dirac u = (x : H) :=
    S.dirac.smul_sub_apply_resolvent S.isSelfAdjoint_dirac.I_mem_resolventSet x
  have hRD : S.dirac.resolvent I (S.dirac x) = S.dirac u := by
    have hsub : I • (u : H) - S.dirac.resolvent I (S.dirac x) = (x : H) := by
      rw [← map_smul, ← map_sub]
      exact S.dirac.resolvent_smul_sub_apply S.isSelfAdjoint_dirac.I_mem_resolventSet x
    exact sub_right_inj.mp (hsub.trans hres.symm)
  have hsym : ⟪(u : H), S.dirac u⟫_ℂ = ⟪S.dirac u, (u : H)⟫_ℂ :=
    (S.isSelfAdjoint_dirac.isFormalAdjoint u u).symm
  have hcross : (⟪I • (u : H), S.dirac u⟫_ℂ).re = 0 := by
    rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re]
    have hconj := congrArg Complex.im (inner_conj_symm (S.dirac u) (u : H))
    rw [hsym, Complex.conj_im] at hconj; rw [hsym]; linarith
  have hpyth : ‖(u : H)‖ ^ 2 + ‖S.dirac u‖ ^ 2 = ‖(x : H)‖ ^ 2 := by
    rw [← hres, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul,
      RCLike.re_to_complex, hcross]; ring
  have hsq : ‖invSqrtOneAddSq S (S.dirac x)‖ ^ 2 ≤ ‖(x : H)‖ ^ 2 := by
    rw [norm_invSqrtOneAddSq_eq_norm_resolvent_I, hRD]; nlinarith [sq_nonneg ‖(u : H)‖]
  rw [one_mul]; nlinarith [norm_nonneg (invSqrtOneAddSq S (S.dirac x)), norm_nonneg (x : H)]
/-- The **bounded transform** `F_D = D (1 + D²)⁻¹/² : H →L[ℂ] H` of a spectral triple. -/
def boundedTransform (S : TauCeti.SpectralTriple A H) : H →L[ℂ] H :=
  (LinearMap.mkContinuous
    { toFun x := invSqrtOneAddSq S (S.dirac x)
      map_add' x y := by rw [LinearPMap.map_add, map_add]
      map_smul' c x := by rw [LinearPMap.map_smul, map_smul]; rfl }
    1 (norm_invSqrtOneAddSq_dirac_le S)).extend S.dirac.domain.subtypeL
@[simp, grind =] theorem boundedTransform_apply_domain (S : TauCeti.SpectralTriple A H)
    (x : S.dirac.domain) : boundedTransform S (x : H) = invSqrtOneAddSq S (S.dirac x) :=
  ContinuousLinearMap.extend_eq _ S.dense_domain.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing x
/-- The **unbounded modulus** `|D| = (D²)¹/² : H →ₗ.[ℂ] H` on `S.dirac.domain`. -/
@[expose] def absDirac (S : TauCeti.SpectralTriple A H) : H →ₗ.[ℂ] H where
  domain := S.dirac.domain
  toFun :=
    { toFun x := CFC.sqrt (1 - S.resolventWeight)
        (invSqrtOneAddSq S (x : H) + boundedTransform S (S.dirac x))
      map_add' x y := by
        simp only [Submodule.coe_add, LinearPMap.map_add, map_add]; rw [add_add_add_comm]
      map_smul' c x := by
        simp only [SetLike.val_smul, LinearPMap.map_smul, map_smul, RingHom.id_apply, ← smul_add] }
@[simp] theorem absDirac_domain (S : TauCeti.SpectralTriple A H) :
    (absDirac S).domain = S.dirac.domain := rfl
@[simp, grind =] theorem absDirac_apply (S : TauCeti.SpectralTriple A H) (x : S.dirac.domain) :
    absDirac S x = CFC.sqrt (1 - S.resolventWeight)
      (invSqrtOneAddSq S (x : H) + boundedTransform S (S.dirac x)) := rfl
/-- `S` is **regular** if every `S.rep a` and `S.commutator a` lies in `⋂_{k ≥ 0} dom(δ^k)`. -/
def IsRegular (S : TauCeti.SpectralTriple A H) : Prop :=
  ∀ a : A, IsSmoothFor (absDirac S) (S.rep a) ∧ IsSmoothFor (absDirac S) (S.commutator a)
@[grind =] theorem isRegular_iff (S : TauCeti.SpectralTriple A H) :
    IsRegular S ↔ ∀ a : A,
      IsSmoothFor (absDirac S) (S.rep a) ∧ IsSmoothFor (absDirac S) (S.commutator a) := Iff.rfl
/-- Every finite-dimensional spectral triple is regular. -/
theorem isRegular_ofFiniteDimensional [FiniteDimensional ℂ H] (π : A →⋆ₙₐ[ℂ] H →L[ℂ] H)
    (D₀ : H →L[ℂ] H) (hD₀ : IsSelfAdjoint D₀) :
    IsRegular (TauCeti.SpectralTriple.ofFiniteDimensional π D₀ hD₀) := by
  set S := TauCeti.SpectralTriple.ofFiniteDimensional π D₀ hD₀
  set F : H →L[ℂ] H :=
    CFC.sqrt (1 - S.resolventWeight) * (invSqrtOneAddSq S + boundedTransform S * D₀)
  have habs : absDirac S = (F : H →ₗ[ℂ] H).toPMap ⊤ :=
    LinearPMap.ext rfl fun x hx _ ↦ by
      rw [show (⟨x, hx⟩ : (absDirac S).domain) = (⟨x, hx⟩ : S.dirac.domain) from rfl,
        absDirac_apply]
      simp [F, S, TauCeti.SpectralTriple.ofFiniteDimensional_dirac, map_add]
  intro a; rw [habs]; exact ⟨isSmoothFor_toPMap_top F _, isSmoothFor_toPMap_top F _⟩
private lemma isClosed_dirac_ker (S : TauCeti.SpectralTriple A H) :
    IsClosed (S.dirac.ker : Set H) := by
  have heq : (S.dirac.ker : Set H) =
      (fun x : H ↦ (x, (0 : H))) ⁻¹' (S.dirac.graph : Set (H × H)) := by
    ext x; simp only [SetLike.mem_coe, LinearPMap.ker, Submodule.mem_map, LinearMap.mem_ker,
      Submodule.coe_subtype, Set.mem_preimage, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨⟨y, hy⟩, h0, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx, h0⟩,
      fun ⟨⟨y, hy⟩, hyx, h0⟩ ↦ ⟨⟨y, hy⟩, h0, hyx⟩⟩
  rw [heq]
  exact (LinearPMap.isClosed_of_mem_resolventSet S.isSelfAdjoint_dirac.I_mem_resolventSet).preimage
    (continuous_id.prodMk continuous_const)
/-- Orthogonal projection `P_{ker D} : H →L[ℂ] H` onto the closed kernel `ker(D)` of `S.dirac`. -/
def diracKernelProj (S : TauCeti.SpectralTriple A H) : H →L[ℂ] H :=
  let _ : CompleteSpace S.dirac.ker := (isClosed_dirac_ker S).completeSpace_coe
  S.dirac.ker.starProjection
theorem diracKernelProj_apply_mem (S : TauCeti.SpectralTriple A H) {v : H}
    (hv : v ∈ S.dirac.ker) : diracKernelProj S v = v := by
  let _ : CompleteSpace S.dirac.ker := (isClosed_dirac_ker S).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr hv
theorem diracKernelProj_apply_orthogonal (S : TauCeti.SpectralTriple A H) {v : H}
    (hv : v ∈ S.dirac.kerᗮ) : diracKernelProj S v = 0 := by
  let _ : CompleteSpace S.dirac.ker := (isClosed_dirac_ker S).completeSpace_coe
  exact S.dirac.ker.starProjection_apply_eq_zero_iff.mpr hv
/-- Complex power `|D|⁻ᶻ : H →L[ℂ] H` on `(ker D)ᗮ` (zero on `ker D`; continuous on
`σ(S.resolventWeight)` for `0 < z.re` when `S.IsCompact`, totalized to `0` otherwise). -/
def diracNegComplexPower (S : TauCeti.SpectralTriple A H) (z : ℂ) : H →L[ℂ] H :=
  cfc (fun w : ℂ ↦ if 0 < w.re ∧ w.re < 1 then ((w.re / (1 - w.re) : ℝ) : ℂ) ^ (z / 2) else 0)
    S.resolventWeight
theorem diracNegComplexPower_def (S : TauCeti.SpectralTriple A H) (z : ℂ) :
    diracNegComplexPower S z =
      cfc (fun w : ℂ ↦ if 0 < w.re ∧ w.re < 1 then ((w.re / (1 - w.re) : ℝ) : ℂ) ^ (z / 2) else 0)
        S.resolventWeight := by rw [diracNegComplexPower]
/-- The unbounded Laplacian `D² = D† D : H →ₗ.[ℂ] H`. -/
def laplacian (S : TauCeti.SpectralTriple A H) : H →ₗ.[ℂ] H := S.dirac.adjointComp
theorem laplacian_def (S : TauCeti.SpectralTriple A H) :
    laplacian S = S.dirac.adjointComp := by rw [laplacian]
/-- The Laplacian derivation `∇(P) = [D², P]`. -/
def nablaOp (S : TauCeti.SpectralTriple A H) (P : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  pmapMaxComp (laplacian S) P - pmapMaxComp P (laplacian S)
theorem nablaOp_def (S : TauCeti.SpectralTriple A H) (P : H →ₗ.[ℂ] H) :
    nablaOp S P = pmapMaxComp (laplacian S) P - pmapMaxComp P (laplacian S) := by rw [nablaOp]
/-- Iterated Laplacian commutator `P^{[k]} = ∇ᵏ(P)`. -/
def nablaIter (S : TauCeti.SpectralTriple A H) : ℕ → (H →ₗ.[ℂ] H) → (H →ₗ.[ℂ] H)
  | 0, P => P
  | k + 1, P => nablaOp S (nablaIter S k P)
@[simp] theorem nablaIter_zero (S : TauCeti.SpectralTriple A H) (P : H →ₗ.[ℂ] H) :
    nablaIter S 0 P = P := by rfl
@[simp] theorem nablaIter_succ (S : TauCeti.SpectralTriple A H) (k : ℕ) (P : H →ₗ.[ℂ] H) :
    nablaIter S (k + 1) P = nablaOp S (nablaIter S k P) := by rfl
/-- Ordered product `[D, π(a₁)]^{[k₁]} ⋯ [D, π(aₘ)]^{[kₘ]}` of iterated Laplacian commutators. -/
def nablaCommutatorProd (S : TauCeti.SpectralTriple A H) :
    (m : ℕ) → (Fin m → A) → (Fin m → ℕ) → (H →ₗ.[ℂ] H)
  | 0, _, _ => ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤
  | m + 1, a, k =>
      pmapMaxComp (nablaIter S (k 0) ((S.commutator (a 0) : H →ₗ[ℂ] H).toPMap ⊤))
        (nablaCommutatorProd S m (fun i ↦ a i.succ) (fun i ↦ k i.succ))
@[simp] theorem nablaCommutatorProd_zero (S : TauCeti.SpectralTriple A H)
    (a : Fin 0 → A) (k : Fin 0 → ℕ) :
    nablaCommutatorProd S 0 a k = ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤ := by rfl
@[simp] theorem nablaCommutatorProd_succ (S : TauCeti.SpectralTriple A H) (m : ℕ)
    (a : Fin (m + 1) → A) (k : Fin (m + 1) → ℕ) :
    nablaCommutatorProd S (m + 1) a k =
      pmapMaxComp (nablaIter S (k 0) ((S.commutator (a 0) : H →ₗ[ℂ] H).toPMap ⊤))
        (nablaCommutatorProd S m (fun i ↦ a i.succ) (fun i ↦ k i.succ)) := by rfl
/-- The **smooth Connes–Moscovici operator predicate** `InSmoothCMAlgebra S extra B`:
`B : H →L[ℂ] H` belongs to the subalgebra of `H →L[ℂ] H` generated by `1`, the represented algebra
`S.rep a`, the commutators `S.commutator a`, and all iterated bounded derivations `δ_{|D|}^k`
(together with an optional commuting grading operator `γ` in `extra` for even spectral triples).
Restricting zeta-function continuations to `InSmoothCMAlgebra` (rather than all bounded operators
on `H`) matches Connes–Moscovici Def. II.1 and avoids vacuity on infinite-dimensional Hilbert
spaces. -/
inductive InSmoothCMAlgebra (S : TauCeti.SpectralTriple A H) (extra : Set (H →L[ℂ] H)) :
    (H →L[ℂ] H) → Prop
  | one : InSmoothCMAlgebra S extra 1
  | ofExtra {B : H →L[ℂ] H} (hB : B ∈ extra) : InSmoothCMAlgebra S extra B
  | ofRep (a : A) : InSmoothCMAlgebra S extra (S.rep a)
  | ofCommutator (a : A) : InSmoothCMAlgebra S extra (S.commutator a)
  | ofSmoothDeriv {B B' : H →L[ℂ] H} (hB : InSmoothCMAlgebra S extra B)
      (hLip : (absDirac S).IsOperatorLipschitz B)
      (hcomm : ∀ x : (absDirac S).domain,
        absDirac S ⟨B x, hLip.map_mem_domain x⟩ - B (absDirac S x) = B' x) :
      InSmoothCMAlgebra S extra B'
  | smul (c : ℂ) {B : H →L[ℂ] H} (hB : InSmoothCMAlgebra S extra B) :
      InSmoothCMAlgebra S extra (c • B)
  | add {B₁ B₂ : H →L[ℂ] H} (h₁ : InSmoothCMAlgebra S extra B₁)
      (h₂ : InSmoothCMAlgebra S extra B₂) : InSmoothCMAlgebra S extra (B₁ + B₂)
  | mul {B₁ B₂ : H →L[ℂ] H} (h₁ : InSmoothCMAlgebra S extra B₁)
      (h₂ : InSmoothCMAlgebra S extra B₂) : InSmoothCMAlgebra S extra (B₁ * B₂)
/-- Inductive pseudodifferential order filtration generated by `|D|`, operators in
`InSmoothCMAlgebra S extra`, and `∇ = [D², ·]`. -/
inductive HasPsiOrderLe (S : TauCeti.SpectralTriple A H) (extra : Set (H →L[ℂ] H)) :
    (H →ₗ.[ℂ] H) → ℕ → Prop
  | ofSmooth {B : H →L[ℂ] H} (hB : InSmoothCMAlgebra S extra B) :
      HasPsiOrderLe S extra ((B : H →ₗ[ℂ] H).toPMap ⊤) 0
  | absDirac : HasPsiOrderLe S extra (absDirac S) 1
  | smul (c : ℂ) {P : H →ₗ.[ℂ] H} {r : ℕ} (hP : HasPsiOrderLe S extra P r) :
      HasPsiOrderLe S extra (c • P) r
  | add {P Q : H →ₗ.[ℂ] H} {r : ℕ} (hP : HasPsiOrderLe S extra P r)
      (hQ : HasPsiOrderLe S extra Q r) : HasPsiOrderLe S extra (P + Q) r
  | maxComp {P Q : H →ₗ.[ℂ] H} {r₁ r₂ : ℕ} (hP : HasPsiOrderLe S extra P r₁)
      (hQ : HasPsiOrderLe S extra Q r₂) : HasPsiOrderLe S extra (pmapMaxComp P Q) (r₁ + r₂)
  | nabla {P : H →ₗ.[ℂ] H} {r : ℕ} (hP : HasPsiOrderLe S extra P r) :
      HasPsiOrderLe S extra (nablaOp S P) (r + 1)
  | mono {P : H →ₗ.[ℂ] H} {r₁ r₂ : ℕ} (hP : HasPsiOrderLe S extra P r₁) (hle : r₁ ≤ r₂) :
      HasPsiOrderLe S extra P r₂
/-- Iterating `∇` `k` times increases pseudodifferential order by at most `k`. -/
theorem hasPsiOrderLe_nablaIter {S : TauCeti.SpectralTriple A H} {extra : Set (H →L[ℂ] H)}
    {P : H →ₗ.[ℂ] H} {r : ℕ} (hP : HasPsiOrderLe S extra P r) (k : ℕ) :
    HasPsiOrderLe S extra (nablaIter S k P) (r + k) := by
  induction k with
  | zero => simpa [nablaIter] using hP
  | succ k ih => simpa [nablaIter, Nat.add_assoc] using HasPsiOrderLe.nabla ih
/-- `nablaCommutatorProd S m a k` has pseudodifferential order at most `∑ i, k i`. -/
theorem hasPsiOrderLe_nablaCommutatorProd (S : TauCeti.SpectralTriple A H)
    (extra : Set (H →L[ℂ] H)) :
    ∀ (m : ℕ) (a : Fin m → A) (k : Fin m → ℕ),
      HasPsiOrderLe S extra (nablaCommutatorProd S m a k) (∑ i, k i)
  | 0, _, _ => by simpa [nablaCommutatorProd] using HasPsiOrderLe.ofSmooth InSmoothCMAlgebra.one
  | m + 1, a, k => by
      rw [Fin.sum_univ_succ]
      have h0 : HasPsiOrderLe S extra (nablaIter S (k 0)
          (((S.commutator (a 0) : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤)) (k 0) := by
        simpa using hasPsiOrderLe_nablaIter
          (HasPsiOrderLe.ofSmooth (S := S) (extra := extra) (InSmoothCMAlgebra.ofCommutator (a 0)))
          (k 0)
      exact HasPsiOrderLe.maxComp h0
        (hasPsiOrderLe_nablaCommutatorProd S extra m (fun i ↦ a i.succ) (fun i ↦ k i.succ))
/-- `f : ℂ → ℂ` is a **spectral zeta continuation** of `(S, P)` if `f` is meromorphic in normal
form on `ℂ` and agrees with `Tr_{(ker D)ᗮ}(P |D|⁻ʷ)` on a right half-plane `{w | R < w.re}`. -/
def IsSpectralZetaContinuation (S : TauCeti.SpectralTriple A H) (P : H →ₗ.[ℂ] H)
    (f : ℂ → ℂ) : Prop :=
  MeromorphicNFOn f Set.univ ∧ ∃ R : ℝ, ∀ w : ℂ, R < w.re →
    AnalyticAt ℂ f w ∧ ∃ K : H →L[ℂ] H, IsTraceClass K ∧
      (∀ v : H, ∃ hv : diracNegComplexPower S w v ∈ P.domain,
        K v = (1 - diracKernelProj S) (P ⟨diracNegComplexPower S w v, hv⟩)) ∧
      ∀ (s : Set H) (b : HilbertBasis s ℂ H),
        Summable (fun i ↦ ⟪b i, K (b i)⟫_ℂ) ∧ f w = operatorTraceOn b K
theorem isSpectralZetaContinuation_iff (S : TauCeti.SpectralTriple A H) (P : H →ₗ.[ℂ] H)
    (f : ℂ → ℂ) :
    IsSpectralZetaContinuation S P f ↔ MeromorphicNFOn f Set.univ ∧ ∃ R : ℝ, ∀ w : ℂ, R < w.re →
      AnalyticAt ℂ f w ∧ ∃ K : H →L[ℂ] H, IsTraceClass K ∧
        (∀ v : H, ∃ hv : diracNegComplexPower S w v ∈ P.domain,
          K v = (1 - diracKernelProj S) (P ⟨diracNegComplexPower S w v, hv⟩)) ∧
        ∀ (s : Set H) (b : HilbertBasis s ℂ H),
          Summable (fun i ↦ ⟪b i, K (b i)⟫_ℂ) ∧ f w = operatorTraceOn b K := Iff.rfl
/-- Canonical meromorphic spectral zeta function `ζ_P(z) = Tr_{(ker D)ᗮ}(P |D|⁻ᶻ)` of `(S, P)`. -/
def spectralZeta (S : TauCeti.SpectralTriple A H) (P : H →ₗ.[ℂ] H) : ℂ → ℂ := by
  classical exact if h : ∃ f : ℂ → ℂ, IsSpectralZetaContinuation S P f then h.choose else 0
/-- `S` has **discrete dimension spectrum `spec ⊆ ℂ`** of spectral dimension `≤ p` (with respect to
auxiliary commuting bounded operators `extra`, such as `{E.grading}` for an even spectral triple).
Every pseudodifferential operator `B ∘ P` with `P` of order `≤ r` and `B ∈ InSmoothCMAlgebra S`
admits a meromorphic spectral zeta continuation holomorphic off `⋃ j ≤ r, spec + j` and on
`{w | p + r < Re w}`. -/
def HasDiscreteDimensionSpectrum (S : TauCeti.SpectralTriple A H) (p : ℝ) (spec : Set ℂ)
    (extra : Set (H →L[ℂ] H) := ∅) : Prop :=
  IsRegular S ∧ HasSpectralDimensionLe S p ∧ IsClosed spec ∧ DiscreteTopology spec ∧
    ∀ {P : H →ₗ.[ℂ] H} {r : ℕ}, HasPsiOrderLe S extra P r →
      ∀ {B : H →L[ℂ] H}, InSmoothCMAlgebra S extra B →
      let Q := pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P
      IsSpectralZetaContinuation S Q (spectralZeta S Q) ∧
        (∀ z : ℂ, (∀ j : ℕ, j ≤ r → z - (j : ℂ) ∉ spec) → AnalyticAt ℂ (spectralZeta S Q) z) ∧
        ∀ w : ℂ, p + (r : ℝ) < w.re → AnalyticAt ℂ (spectralZeta S Q) w
@[grind =] theorem hasDiscreteDimensionSpectrum_iff (S : TauCeti.SpectralTriple A H) (p : ℝ)
    (spec : Set ℂ) (extra : Set (H →L[ℂ] H) := ∅) :
    HasDiscreteDimensionSpectrum S p spec extra ↔ IsRegular S ∧ HasSpectralDimensionLe S p ∧
      IsClosed spec ∧ DiscreteTopology spec ∧
      ∀ {P : H →ₗ.[ℂ] H} {r : ℕ}, HasPsiOrderLe S extra P r →
        ∀ {B : H →L[ℂ] H}, InSmoothCMAlgebra S extra B →
        let Q := pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P
        IsSpectralZetaContinuation S Q (spectralZeta S Q) ∧
          (∀ z : ℂ, (∀ j : ℕ, j ≤ r → z - (j : ℂ) ∉ spec) → AnalyticAt ℂ (spectralZeta S Q) z) ∧
          ∀ w : ℂ, p + (r : ℝ) < w.re → AnalyticAt ℂ (spectralZeta S Q) w := Iff.rfl
/-- Discrete dimension spectrum is monotone in the spectral dimension bound `p`. -/
theorem HasDiscreteDimensionSpectrum.mono {S : TauCeti.SpectralTriple A H} {p q : ℝ}
    {spec : Set ℂ} {extra : Set (H →L[ℂ] H)} (hpq : p ≤ q)
    (h : HasDiscreteDimensionSpectrum S p spec extra) :
    HasDiscreteDimensionSpectrum S q spec extra :=
  ⟨h.1, h.2.1.mono hpq, h.2.2.1, h.2.2.2.1, fun {_} {_} hP {_} hB ↦
    let hQ := h.2.2.2.2 hP hB; ⟨hQ.1, hQ.2.1, fun w hw ↦ hQ.2.2 w (by linarith)⟩⟩
/-- `S` has **simple discrete dimension spectrum `spec ⊆ ℂ`** of spectral dimension `≤ p`:
every pole of `ζ_{B ∘ P}` (`P` of order `≤ r`, `B ∈ InSmoothCMAlgebra`) is at most simple. -/
def HasSimpleDimensionSpectrum (S : TauCeti.SpectralTriple A H) (p : ℝ) (spec : Set ℂ)
    (extra : Set (H →L[ℂ] H) := ∅) : Prop :=
  HasDiscreteDimensionSpectrum S p spec extra ∧
    ∀ {P : H →ₗ.[ℂ] H} {r : ℕ}, HasPsiOrderLe S extra P r →
      ∀ {B : H →L[ℂ] H}, InSmoothCMAlgebra S extra B → ∀ (z : ℂ),
      ((-1 : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (spectralZeta S (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)) z
@[grind =] theorem hasSimpleDimensionSpectrum_iff (S : TauCeti.SpectralTriple A H) (p : ℝ)
    (spec : Set ℂ) (extra : Set (H →L[ℂ] H) := ∅) :
    HasSimpleDimensionSpectrum S p spec extra ↔ HasDiscreteDimensionSpectrum S p spec extra ∧
      ∀ {P : H →ₗ.[ℂ] H} {r : ℕ}, HasPsiOrderLe S extra P r →
        ∀ {B : H →L[ℂ] H}, InSmoothCMAlgebra S extra B → ∀ (z : ℂ),
        ((-1 : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt (spectralZeta S (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)) z :=
  Iff.rfl
end SpectralTriple

namespace EvenSpectralTriple
/-- An even spectral triple has spectral dimension at most `p` when its underlying spectral triple
does. -/
def HasSpectralDimensionLe (E : TauCeti.EvenSpectralTriple A H) (p : ℝ) : Prop :=
  SpectralTriple.HasSpectralDimensionLe E.toSpectralTriple p
@[grind =] theorem hasSpectralDimensionLe_iff (E : TauCeti.EvenSpectralTriple A H) (p : ℝ) :
    HasSpectralDimensionLe E p ↔ SpectralTriple.HasSpectralDimensionLe E.toSpectralTriple p :=
  Iff.rfl
/-- An even spectral triple `E` has **discrete dimension spectrum `spec ⊆ ℂ`** of spectral
dimension `≤ p` when its underlying spectral triple does with `E.grading` included in the smooth
Connes–Moscovici algebra. -/
def HasDiscreteDimensionSpectrum (E : TauCeti.EvenSpectralTriple A H) (p : ℝ) (spec : Set ℂ) :
    Prop := SpectralTriple.HasDiscreteDimensionSpectrum E.toSpectralTriple p spec {E.grading}
@[grind =] theorem hasDiscreteDimensionSpectrum_iff (E : TauCeti.EvenSpectralTriple A H) (p : ℝ)
    (spec : Set ℂ) :
    HasDiscreteDimensionSpectrum E p spec ↔
      SpectralTriple.HasDiscreteDimensionSpectrum E.toSpectralTriple p spec {E.grading} :=
  Iff.rfl
/-- Discrete dimension spectrum of an even spectral triple is monotone in `p`. -/
theorem HasDiscreteDimensionSpectrum.mono {E : TauCeti.EvenSpectralTriple A H} {p q : ℝ}
    {spec : Set ℂ} (hpq : p ≤ q) (h : HasDiscreteDimensionSpectrum E p spec) :
    HasDiscreteDimensionSpectrum E q spec :=
  SpectralTriple.HasDiscreteDimensionSpectrum.mono hpq h
/-- An even spectral triple `E` has **simple discrete dimension spectrum `spec ⊆ ℂ`** of spectral
dimension `≤ p`. -/
def HasSimpleDimensionSpectrum (E : TauCeti.EvenSpectralTriple A H) (p : ℝ) (spec : Set ℂ) : Prop :=
  SpectralTriple.HasSimpleDimensionSpectrum E.toSpectralTriple p spec {E.grading}
@[grind =] theorem hasSimpleDimensionSpectrum_iff (E : TauCeti.EvenSpectralTriple A H) (p : ℝ)
    (spec : Set ℂ) :
    HasSimpleDimensionSpectrum E p spec ↔
      SpectralTriple.HasSimpleDimensionSpectrum E.toSpectralTriple p spec {E.grading} :=
  Iff.rfl
@[simp] theorem hasSpectralDimensionLe_conj_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (E : TauCeti.EvenSpectralTriple A H)
    (U : H ≃ₗᵢ[ℂ] H') (p : ℝ) :
    HasSpectralDimensionLe (E.conj U) p ↔ HasSpectralDimensionLe E p :=
  SpectralTriple.hasSpectralDimensionLe_conj_iff E.toSpectralTriple U p
end EvenSpectralTriple
end SpectralDimensionAndSpectrum

/-! ### 2. Connes–Moscovici Multi-Index Coefficients, Local Cochains, and Chern–Connes Pairing -/
section ConnesMoscoviciAndChernConnes
/-- Combinatorial Connes–Moscovici multi-index coefficient
`c(k) = (∏ j, k_j! · ((∑_{i ≤ j} k_i) + j + 1))⁻¹` for `k : Fin (2 * q) → ℕ`. -/
def cmMultiIndexCoeff {q : ℕ} (k : Fin (2 * q) → ℕ) : ℂ :=
  (∏ j : Fin (2 * q), ((k j).factorial : ℂ) *
    ((∑ i ∈ Finset.univ.filter (· ≤ j), k i) + j.1 + 1 : ℂ))⁻¹
theorem cmMultiIndexCoeff_def {q : ℕ} (k : Fin (2 * q) → ℕ) :
    cmMultiIndexCoeff k = (∏ j : Fin (2 * q), ((k j).factorial : ℂ) *
      ((∑ i ∈ Finset.univ.filter (· ≤ j), k i) + j.1 + 1 : ℂ))⁻¹ := by rw [cmMultiIndexCoeff]
/-- Every Connes–Moscovici multi-index coefficient `cmMultiIndexCoeff k` is nonzero. -/
theorem cmMultiIndexCoeff_ne_zero {q : ℕ} (k : Fin (2 * q) → ℕ) : cmMultiIndexCoeff k ≠ 0 := by
  rw [cmMultiIndexCoeff]
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_)
  rw [show ((∑ i ∈ Finset.univ.filter (· ≤ j), k i) + j.1 + 1 : ℂ) =
      (((∑ i ∈ Finset.univ.filter (· ≤ j), k i) + j.1 + 1 : ℕ) : ℂ) by push_cast; rfl]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
@[simp] theorem cmMultiIndexCoeff_zero_zero :
    cmMultiIndexCoeff (q := 0) (fun _ ↦ 0) = 1 := by simp [cmMultiIndexCoeff]
@[simp] theorem cmMultiIndexCoeff_zero_one :
    cmMultiIndexCoeff (q := 1) (fun _ ↦ 0) = 2⁻¹ := by
  rw [cmMultiIndexCoeff, show 2 * 1 = 2 from rfl, Fin.prod_univ_two]; norm_num
/-- Even-degree index `⟨2 * q, _⟩ : {n : ℕ // (n : ZMod 2) = 0}` for even periodic cochains. -/
abbrev evenPeriodicDeg (q : ℕ) : {n : ℕ // (n : ZMod 2) = 0} :=
  ⟨2 * q, by rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]⟩
/-- The even periodic degree embedding `q ↦ 2 * q` is injective. -/
theorem evenPeriodicDeg_injective : Function.Injective evenPeriodicDeg := fun _ _ h ↦ by
  have := congrArg Subtype.val h; dsimp [evenPeriodicDeg] at this; omega
/-- Every even periodic degree equals `evenPeriodicDeg (n.1 / 2)`. -/
theorem eq_evenPeriodicDeg_div_two (n : {n : ℕ // (n : ZMod 2) = 0}) :
    n = evenPeriodicDeg (n.1 / 2) :=
  Subtype.ext (Nat.mul_div_cancel' ((ZMod.natCast_eq_zero_iff n.1 2).mp n.2)).symm
/-- Extensionality for even normalized periodic cochains via their even-degree components. -/
theorem normalizedPeriodicCochains_zero_ext {A : Type*} [AddCommMonoid A] [One A] [Module ℂ A]
    {φ₁ φ₂ : normalizedPeriodicCochains ℂ A ℂ 0}
    (h : ∀ (q : ℕ) (a : Fin (2 * q + 1) → A),
      (φ₁ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) a =
        (φ₂ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) a) :
    φ₁ = φ₂ :=
  DFinsupp.ext fun n ↦ by
    rw [eq_evenPeriodicDeg_div_two n]; exact Subtype.ext (MultilinearMap.ext (h (n.1 / 2)))
section ConnesMoscoviciComponents
variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Degree-`0` Connes–Moscovici local residue functional
`φ₀(a₀) = Res_{z=0}(Γ(z) ζ_{γ π(a₀)}(2z)) + Tr_H(γ π(a₀) P_{ker D})`. -/
def EvenSpectralTriple.cmZeroTerm (E : EvenSpectralTriple A H) (a0 : A) : ℂ :=
  let B : H →L[ℂ] H := E.grading * E.rep a0
  Contour.residue (fun z ↦ Complex.Gamma z *
    SpectralTriple.spectralZeta E.toSpectralTriple ((B : H →ₗ[ℂ] H).toPMap ⊤) (2 * z)) 0 +
    hilbertTrace (B * SpectralTriple.diracKernelProj E.toSpectralTriple)
theorem EvenSpectralTriple.cmZeroTerm_def (E : TauCeti.EvenSpectralTriple A H) (a0 : A) :
    EvenSpectralTriple.cmZeroTerm E a0 = Contour.residue (fun z ↦ Complex.Gamma z *
      SpectralTriple.spectralZeta E.toSpectralTriple
        (((E.grading * E.rep a0 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) (2 * z)) 0 +
      hilbertTrace ((E.grading * E.rep a0) *
        SpectralTriple.diracKernelProj E.toSpectralTriple) := by rw [cmZeroTerm]
/-- Multi-index summand in degree `2q` of the Connes–Moscovici local residue cocycle. -/
def EvenSpectralTriple.cmHigherSummand (E : EvenSpectralTriple A H) (q : ℕ)
    (a : Fin (2 * q + 1) → A) (k : Fin (2 * q) → ℕ) : ℂ :=
  let B : H →L[ℂ] H := E.grading * E.rep (a 0)
  let P : H →ₗ.[ℂ] H :=
    SpectralTriple.nablaCommutatorProd E.toSpectralTriple (2 * q) (fun i ↦ a i.succ) k
  let normK : ℕ := ∑ i : Fin (2 * q), k i
  (-1 : ℂ) ^ normK * cmMultiIndexCoeff k *
    Contour.residue (fun z ↦ Complex.Gamma (z + (q : ℂ) + (normK : ℂ)) *
      SpectralTriple.spectralZeta E.toSpectralTriple (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)
        ((2 * q : ℂ) + 2 * (normK : ℂ) + 2 * z)) 0
theorem EvenSpectralTriple.cmHigherSummand_def (E : TauCeti.EvenSpectralTriple A H) (q : ℕ)
    (a : Fin (2 * q + 1) → A) (k : Fin (2 * q) → ℕ) :
    EvenSpectralTriple.cmHigherSummand E q a k =
      let B : H →L[ℂ] H := E.grading * E.rep (a 0)
      let P : H →ₗ.[ℂ] H :=
        SpectralTriple.nablaCommutatorProd E.toSpectralTriple (2 * q) (fun i ↦ a i.succ) k
      let normK : ℕ := ∑ i : Fin (2 * q), k i
      (-1 : ℂ) ^ normK * cmMultiIndexCoeff k *
        Contour.residue (fun z ↦ Complex.Gamma (z + (q : ℂ) + (normK : ℂ)) *
          SpectralTriple.spectralZeta E.toSpectralTriple
            (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)
            ((2 * q : ℂ) + 2 * (normK : ℂ) + 2 * z)) 0 := by rw [cmHigherSummand]
/-- Degree-`2q` Connes–Moscovici local residue sum over multi-indices `k : Fin (2 * q) → ℕ`. -/
def EvenSpectralTriple.cmHigherTerm (E : EvenSpectralTriple A H) (q : ℕ)
    (a : Fin (2 * q + 1) → A) : ℂ :=
  ∑ᶠ k : Fin (2 * q) → ℕ, EvenSpectralTriple.cmHigherSummand E q a k
theorem EvenSpectralTriple.cmHigherTerm_def (E : TauCeti.EvenSpectralTriple A H) (q : ℕ)
    (a : Fin (2 * q + 1) → A) :
    EvenSpectralTriple.cmHigherTerm E q a =
      ∑ᶠ k : Fin (2 * q) → ℕ, EvenSpectralTriple.cmHigherSummand E q a k := by rw [cmHigherTerm]
/-- Predicate characterizing an even normalized periodic cochain `φ` whose components match the
Connes–Moscovici local residue formulas for `(E, p)`. -/
def IsConnesMoscoviciCocycle (E : EvenSpectralTriple A H) (p : ℝ)
    (φ : normalizedPeriodicCochains ℂ A ℂ 0) : Prop :=
  (∀ q : ℕ, p < (2 * q : ℝ) → φ (evenPeriodicDeg q) = 0) ∧
    (∀ a : Fin 1 → A,
      (φ (evenPeriodicDeg 0) : (Fin 1 → A) →ₘₗ[ℂ] ℂ) a =
        EvenSpectralTriple.cmZeroTerm E (a 0)) ∧
    ∀ (q : ℕ), 1 ≤ q → (2 * q : ℝ) ≤ p → ∀ a : Fin (2 * q + 1) → A,
      (Function.support (EvenSpectralTriple.cmHigherSummand E q a)).Finite ∧
        (φ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) a =
          EvenSpectralTriple.cmHigherTerm E q a
@[grind =] theorem isConnesMoscoviciCocycle_iff (E : EvenSpectralTriple A H) (p : ℝ)
    (φ : normalizedPeriodicCochains ℂ A ℂ 0) :
    IsConnesMoscoviciCocycle E p φ ↔
      (∀ q : ℕ, p < (2 * q : ℝ) → φ (evenPeriodicDeg q) = 0) ∧
        (∀ a : Fin 1 → A,
          (φ (evenPeriodicDeg 0) : (Fin 1 → A) →ₘₗ[ℂ] ℂ) a =
            EvenSpectralTriple.cmZeroTerm E (a 0)) ∧
        ∀ (q : ℕ), 1 ≤ q → (2 * q : ℝ) ≤ p → ∀ a : Fin (2 * q + 1) → A,
          (Function.support (EvenSpectralTriple.cmHigherSummand E q a)).Finite ∧
            (φ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) a =
              EvenSpectralTriple.cmHigherTerm E q a := Iff.rfl
/-- **Uniqueness of the Connes–Moscovici local residue cochain**. -/
theorem eq_of_isConnesMoscoviciCocycle {E : EvenSpectralTriple A H} {p : ℝ}
    {φ₁ φ₂ : normalizedPeriodicCochains ℂ A ℂ 0}
    (h₁ : IsConnesMoscoviciCocycle E p φ₁) (h₂ : IsConnesMoscoviciCocycle E p φ₂) : φ₁ = φ₂ := by
  refine normalizedPeriodicCochains_zero_ext fun q a ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · exact (h₁.2.1 a).trans (h₂.2.1 a).symm
  · rcases le_or_gt (2 * q : ℝ) p with hle | hgt
    · exact (h₁.2.2 q (Nat.one_le_iff_ne_zero.mpr hq0) hle a).2.trans
        (h₂.2.2 q (Nat.one_le_iff_ne_zero.mpr hq0) hle a).2.symm
    · rw [h₁.1 q hgt, h₂.1 q hgt]
/-- In spectral dimension `≤ 2` with discrete dimension spectrum `spec`, every degree-`2`
Connes–Moscovici summand with nonzero multi-index (`1 ≤ ∑ k_i`) vanishes identically. -/
theorem EvenSpectralTriple.cmHigherSummand_eq_zero_of_dim_two_pos (E : EvenSpectralTriple A H)
    {spec : Set ℂ} (hdisc : EvenSpectralTriple.HasDiscreteDimensionSpectrum E 2 spec)
    (a : Fin 3 → A) {k : Fin 2 → ℕ} (hk : 1 ≤ ∑ i, k i) :
    EvenSpectralTriple.cmHigherSummand E 1 a k = 0 := by
  dsimp only [cmHigherSummand]
  set B : H →L[ℂ] H := E.grading * E.rep (a 0)
  set P : H →ₗ.[ℂ] H :=
    SpectralTriple.nablaCommutatorProd E.toSpectralTriple 2 (fun i ↦ a i.succ) k
  have hP := SpectralTriple.hasPsiOrderLe_nablaCommutatorProd E.toSpectralTriple
    {E.grading} 2 (fun i ↦ a i.succ) k
  have hB : SpectralTriple.InSmoothCMAlgebra E.toSpectralTriple {E.grading} B :=
    SpectralTriple.InSmoothCMAlgebra.mul
      (SpectralTriple.InSmoothCMAlgebra.ofExtra (Set.mem_singleton E.grading))
      (SpectralTriple.InSmoothCMAlgebra.ofRep (a 0))
  have hkR : (1 : ℝ) ≤ ((∑ i, k i : ℕ) : ℝ) := by exact_mod_cast hk
  have hzeta_an : AnalyticAt ℂ
      (fun z ↦ SpectralTriple.spectralZeta E.toSpectralTriple
        (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)
        ((2 * (1 : ℕ) : ℂ) + 2 * ((∑ i, k i : ℕ) : ℂ) + 2 * z)) 0 :=
    AnalyticAt.comp (g := SpectralTriple.spectralZeta E.toSpectralTriple _)
      (f := fun z ↦ (2 * (1 : ℕ) : ℂ) + 2 * ((∑ i, k i : ℕ) : ℂ) + 2 * z)
      ((hdisc.2.2.2.2 hP hB).2.2 _ (by
        simp only [Nat.cast_one, mul_one, mul_zero, add_zero, Complex.add_re, Complex.mul_re,
          Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]; linarith))
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hgam_an : AnalyticAt ℂ
      (fun z ↦ Complex.Gamma (z + ((1 : ℕ) : ℂ) + ((∑ i, k i : ℕ) : ℂ))) 0 := by
    set w₀ : ℂ := (0 : ℂ) + ((1 : ℕ) : ℂ) + ((∑ i, k i : ℕ) : ℂ)
    have hdiff : DifferentiableOn ℂ Complex.Gamma (Metric.ball w₀ (1 / 2)) := fun w hw ↦
      (Complex.differentiableAt_Gamma w fun m hm ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hle : w₀.re - w.re ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_re] using (neg_le_abs (w - w₀).re).trans (Complex.abs_re_le_norm _)
        have hmre : w.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
        have hw0 : w₀.re = 1 + ((∑ i, k i : ℕ) : ℝ) := by simp [w₀]
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    exact AnalyticAt.comp (g := Complex.Gamma)
      (f := fun z ↦ z + ((1 : ℕ) : ℂ) + ((∑ i, k i : ℕ) : ℂ))
      (hdiff.analyticAt (Metric.ball_mem_nhds w₀ (by norm_num)))
      ((analyticAt_id.add analyticAt_const).add analyticAt_const)
  have hres : Contour.residue (fun z ↦ Complex.Gamma (z + ((1 : ℕ) : ℂ) + ((∑ i, k i : ℕ) : ℂ))
      * SpectralTriple.spectralZeta E.toSpectralTriple (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤) P)
          ((2 * (1 : ℕ) : ℂ) + 2 * ((∑ i, k i : ℕ) : ℂ) + 2 * z)) 0 = 0 :=
    Contour.residue_eq_zero_of_analyticAt (hgam_an.mul hzeta_an)
  rw [hres, mul_zero]
end ConnesMoscoviciComponents
section MatrixTraceAndChernConnes
variable {A : Type*}
/-- Matrix cup-trace extension `(ψ # Tr_r)(X₀, …, Xₙ)`. -/
def matrixTraceExtend [AddCommMonoid A] [Module ℂ A] {n : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[ℂ] ℂ) (r : ℕ)
    (X : Fin (n + 1) → Matrix (Fin r) (Fin r) A) : ℂ :=
  ∑ idx : Fin (n + 1) → Fin r, ψ fun j ↦ X j (idx j) (idx (j + 1))
theorem matrixTraceExtend_def [AddCommMonoid A] [Module ℂ A] {n : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[ℂ] ℂ) (r : ℕ)
    (X : Fin (n + 1) → Matrix (Fin r) (Fin r) A) :
    matrixTraceExtend ψ r X =
      ∑ idx : Fin (n + 1) → Fin r, ψ fun j ↦ X j (idx j) (idx (j + 1)) := by rw [matrixTraceExtend]
@[simp] theorem matrixTraceExtend_zero [AddCommMonoid A] [Module ℂ A] {n : ℕ} (r : ℕ)
    (X : Fin (n + 1) → Matrix (Fin r) (Fin r) A) :
    matrixTraceExtend (0 : (Fin (n + 1) → A) →ₘₗ[ℂ] ℂ) r X = 0 := by simp [matrixTraceExtend]
@[simp] theorem matrixTraceExtend_fin_zero [AddCommMonoid A] [Module ℂ A] {n : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[ℂ] ℂ) (X : Fin (n + 1) → Matrix (Fin 0) (Fin 0) A) :
    matrixTraceExtend ψ 0 X = 0 := by simp [matrixTraceExtend]
private lemma multilinear_fin1_add [AddCommMonoid A] [Module ℂ A]
    (ψ : (Fin 1 → A) →ₘₗ[ℂ] ℂ) (x y : A) :
    ψ (fun _ ↦ x + y) = ψ (fun _ ↦ x) + ψ (fun _ ↦ y) := by
  have h : ∀ z : A, (fun _ : Fin 1 ↦ z) = Function.update (fun _ : Fin 1 ↦ (0 : A)) 0 z :=
    fun z ↦ funext fun j ↦ by rw [Fin.eq_zero j]; simp
  rw [h (x + y), ψ.map_update_add, ← h x, ← h y]

/-- In degree `0`, `matrixTraceExtend ψ r X` evaluates `ψ` on `Matrix.trace (X 0)`. -/
theorem matrixTraceExtend_deg_zero [AddCommMonoid A] [Module ℂ A]
    (ψ : (Fin 1 → A) →ₘₗ[ℂ] ℂ) (r : ℕ)
    (X : Fin 1 → Matrix (Fin r) (Fin r) A) :
    matrixTraceExtend ψ r X = ψ (fun _ ↦ Matrix.trace (X 0)) := by
  classical
  rw [matrixTraceExtend, Matrix.trace]
  let e : (Fin 1 → Fin r) ≃ Fin r :=
    ⟨fun f ↦ f 0, fun i _ ↦ i, fun f ↦ funext fun j ↦ by rw [Fin.eq_zero j], fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e _ (fun i ↦ ψ (fun _ ↦ X 0 i i)) fun _ ↦ by
    congr 1; ext j; rw [Fin.eq_zero j]; rfl]
  refine Finset.induction_on (Finset.univ : Finset (Fin r))
    (by simpa using (ψ.map_coord_zero (0 : Fin 1) rfl).symm) fun a t hat ih ↦ by
      rw [Finset.sum_insert hat, Finset.sum_insert hat, ih, multilinear_fin1_add]; rfl
/-- **Block-diagonal additivity of `matrixTraceExtend`**. -/
theorem matrixTraceExtend_finBlockDiag [AddCommMonoid A] [Module ℂ A] {n r₁ r₂ : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[ℂ] ℂ)
    (Y : Fin (n + 1) → Matrix (Fin r₁) (Fin r₁) A)
    (Z : Fin (n + 1) → Matrix (Fin r₂) (Fin r₂) A) :
    matrixTraceExtend ψ (r₁ + r₂) (fun j ↦ Matrix.finBlockDiag (Y j) (Z j)) =
      matrixTraceExtend ψ r₁ Y + matrixTraceExtend ψ r₂ Z := by
  classical rw [matrixTraceExtend, matrixTraceExtend, matrixTraceExtend]
  let S₁ : Finset (Fin (n + 1) → Fin (r₁ + r₂)) :=
    Finset.univ.image fun f : Fin (n + 1) → Fin r₁ ↦ fun j ↦ Fin.castAdd r₂ (f j)
  let S₂ : Finset (Fin (n + 1) → Fin (r₁ + r₂)) :=
    Finset.univ.image fun g : Fin (n + 1) → Fin r₂ ↦ fun j ↦ Fin.natAdd r₁ (g j)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨f, -, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨g, -, hfg⟩
    have h0 := congrArg Fin.val (congrFun hfg 0); simp at h0; omega
  have hzero : ∀ idx ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (r₁ + r₂))), idx ∉ S₁ ∪ S₂ →
      ψ (fun j ↦ Matrix.finBlockDiag (Y j) (Z j) (idx j) (idx (j + 1))) = 0 := fun idx _ hnot ↦ by
    rw [Finset.mem_union, not_or] at hnot
    have hex_ge : ∃ j, r₁ ≤ (idx j).1 := by
      by_contra hall; push Not at hall; exact hnot.1 (Finset.mem_image.mpr
        ⟨fun j ↦ ⟨(idx j).1, hall j⟩, Finset.mem_univ _, funext fun _ ↦ Fin.ext rfl⟩)
    have hex_lt : ∃ j, (idx j).1 < r₁ := by
      by_contra hall; push Not at hall; exact hnot.2 (Finset.mem_image.mpr
        ⟨fun j ↦ ⟨(idx j).1 - r₁, by have := (idx j).isLt; omega⟩, Finset.mem_univ _,
          funext fun j ↦ Fin.ext (by simp; have := hall j; omega)⟩)
    have hex_step : ∃ j : Fin (n + 1), (idx j).1 < r₁ ∧ r₁ ≤ (idx (j + 1)).1 := by
      by_contra hnone; push Not at hnone; obtain ⟨j₀, hj₀⟩ := hex_lt
      have hstep : ∀ m : ℕ, (idx (j₀ + Fin.ofNat (n + 1) m)).1 < r₁ := fun m ↦ by
        induction m with
        | zero => simpa using hj₀
        | succ m ih =>
          have h1 := hnone (j₀ + Fin.ofNat (n + 1) m) ih
          rwa [show j₀ + Fin.ofNat (n + 1) (m + 1) = j₀ + Fin.ofNat (n + 1) m + 1 from by
            rw [add_assoc]; congr 1; exact Fin.ext (by simp [Fin.val_add])]
      obtain ⟨j₁, hj₁⟩ := hex_ge; have := hstep (j₁ - j₀).1
      rw [show Fin.ofNat (n + 1) (j₁ - j₀).1 = j₁ - j₀ from
        Fin.ext (Nat.mod_eq_of_lt (j₁ - j₀).isLt), add_sub_cancel] at this; omega
    obtain ⟨j, h1, h2⟩ := hex_step; refine ψ.map_coord_zero j ?_
    rw [show idx j = Fin.castAdd r₂ ⟨(idx j).1, h1⟩ from Fin.ext rfl,
      show idx (j + 1) = Fin.natAdd r₁ ⟨(idx (j + 1)).1 - r₁, by have := (idx (j + 1)).isLt; omega⟩
        from Fin.ext (by simp; omega), Matrix.finBlockDiag_castAdd_natAdd]
  rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)) hzero, Finset.sum_union hdisj]; congr 1
  · rw [Finset.sum_image fun _ _ _ _ h ↦ funext fun j ↦ Fin.castAdd_injective r₁ r₂ (congrFun h j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; ext j; exact Matrix.finBlockDiag_castAdd_castAdd ..
  · rw [Finset.sum_image fun _ _ _ _ h ↦ funext fun j ↦ Fin.natAdd_injective r₂ r₁ (congrFun h j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; ext j; exact Matrix.finBlockDiag_natAdd_natAdd ..
/-- **Chern–Connes pairing** of an even normalized periodic cochain `φ` with a matrix `e`:
`φ₀(Tr_r(e)) + ∑_{q ≥ 1} (-1)^q ((2q)!/q!) (φ_{2q} # Tr_r)(e - ½ 1_r, e, …, e)`. -/
def chernConnesPairing [Ring A] [Algebra ℂ A] (φ : normalizedPeriodicCochains ℂ A ℂ 0)
    {r : ℕ} (e : Matrix (Fin r) (Fin r) A) : ℂ := by
  classical
  exact (φ (evenPeriodicDeg 0) : (Fin 1 → A) →ₘₗ[ℂ] ℂ) (fun _ ↦ Matrix.trace e) +
    ∑ n ∈ φ.support.erase (evenPeriodicDeg 0),
      let q := n.1 / 2
      ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
        matrixTraceExtend (φ n : (Fin (n.1 + 1) → A) →ₘₗ[ℂ] ℂ) r
          (Fin.cons (e - (2⁻¹ : ℂ) • (1 : Matrix (Fin r) (Fin r) A)) fun _ ↦ e)
/-- Expansion of `chernConnesPairing φ e` as a finite sum over `q ∈ Icc 1 M` when `φ` vanishes
above degree `2 M`. -/
theorem chernConnesPairing_eq_sum_Icc [Ring A] [Algebra ℂ A]
    (φ : normalizedPeriodicCochains ℂ A ℂ 0) (M : ℕ)
    (hM : ∀ q : ℕ, M < q → φ (evenPeriodicDeg q) = 0) {r : ℕ} (e : Matrix (Fin r) (Fin r) A) :
    chernConnesPairing φ e =
      (φ (evenPeriodicDeg 0) : (Fin 1 → A) →ₘₗ[ℂ] ℂ) (fun _ ↦ Matrix.trace e) +
        ∑ q ∈ Finset.Icc 1 M,
          ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
            matrixTraceExtend (φ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) r
              (Fin.cons (e - (2⁻¹ : ℂ) • (1 : Matrix (Fin r) (Fin r) A)) fun _ ↦ e) := by
  classical
  dsimp only [chernConnesPairing]; congr 1
  have hsub : φ.support.erase (evenPeriodicDeg 0) ⊆ (Finset.Icc 1 M).image evenPeriodicDeg := by
    intro n hn; rw [Finset.mem_erase] at hn
    refine Finset.mem_image.mpr
      ⟨n.1 / 2, Finset.mem_Icc.mpr ⟨?_, ?_⟩, (eq_evenPeriodicDeg_div_two n).symm⟩
    · by_contra hlt; exact hn.1 (by rw [eq_evenPeriodicDeg_div_two n, show n.1 / 2 = 0 by omega])
    · by_contra hgt; exact (DFinsupp.mem_support_toFun φ n).mp hn.2
        (by rw [eq_evenPeriodicDeg_div_two n]; exact hM _ (Nat.lt_of_not_ge hgt))
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ evenPeriodicDeg_injective h]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · intro n hn hnot
    rcases eq_or_ne n (evenPeriodicDeg 0) with rfl | hne
    · rcases Finset.mem_image.mp hn with ⟨q, hq, hq0⟩
      have := evenPeriodicDeg_injective hq0; rw [Finset.mem_Icc] at hq; omega
    · have h0 : φ n = 0 := by_contra fun hne0 ↦
        hnot (Finset.mem_erase.mpr ⟨hne, (DFinsupp.mem_support_toFun φ n).mpr hne0⟩)
      simp [h0]
@[simp] theorem chernConnesPairing_zero [Ring A] [Algebra ℂ A]
    (φ : normalizedPeriodicCochains ℂ A ℂ 0) (r : ℕ) :
    chernConnesPairing φ (0 : Matrix (Fin r) (Fin r) A) = 0 := by
  classical dsimp only [chernConnesPairing]
  rw [Matrix.trace_zero,
    (φ (evenPeriodicDeg 0) : (Fin 1 → A) →ₘₗ[ℂ] ℂ).map_coord_zero 0 rfl, zero_add]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hpos : 0 < n.1 := by
    by_contra h0; exact (Finset.mem_erase.mp hn).1 (Subtype.ext (Nat.eq_zero_of_le_zero (by omega)))
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
    (φ n : (Fin (n.1 + 1) → A) →ₘₗ[ℂ] ℂ).map_coord_zero ⟨1, by omega⟩ ?_)
  have h1 : (⟨1, by omega⟩ : Fin (n.1 + 1)) = (⟨0, hpos⟩ : Fin n.1).succ := rfl
  rw [h1, Fin.cons_succ]; rfl
/-- **Block-sum additivity**:
`chernConnesPairing φ (e ⊕ f) = chernConnesPairing φ e + chernConnesPairing φ f`. -/
theorem chernConnesPairing_finBlockDiag [Ring A] [Algebra ℂ A]
    (φ : normalizedPeriodicCochains ℂ A ℂ 0) {r₁ r₂ : ℕ}
    (e : Matrix (Fin r₁) (Fin r₁) A) (f : Matrix (Fin r₂) (Fin r₂) A) :
    chernConnesPairing φ (Matrix.finBlockDiag e f) =
      chernConnesPairing φ e + chernConnesPairing φ f := by
  classical dsimp only [chernConnesPairing]
  have htr : Matrix.trace (Matrix.finBlockDiag e f) = Matrix.trace e + Matrix.trace f := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ Matrix.finBlockDiag_castAdd_castAdd e f i i)
      (Finset.sum_congr rfl fun j _ ↦ Matrix.finBlockDiag_natAdd_natAdd e f j j)
  have hshift : Matrix.finBlockDiag e f -
      (2⁻¹ : ℂ) • (1 : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) A) =
      Matrix.finBlockDiag (e - (2⁻¹ : ℂ) • (1 : Matrix (Fin r₁) (Fin r₁) A))
        (f - (2⁻¹ : ℂ) • (1 : Matrix (Fin r₂) (Fin r₂) A)) := by
    ext i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp [Matrix.finBlockDiag_castAdd_castAdd, Matrix.one_apply, Fin.castAdd_inj]
    · simp [Matrix.finBlockDiag_castAdd_natAdd, show Fin.castAdd r₂ i₁ ≠ Fin.natAdd r₁ j₂ from
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
    · simp [Matrix.finBlockDiag_natAdd_castAdd, show Fin.natAdd r₁ i₂ ≠ Fin.castAdd r₂ j₁ from
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
    · simp [Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj]
  have hsum : ∀ n,
      matrixTraceExtend (φ n : (Fin (n.1 + 1) → A) →ₘₗ[ℂ] ℂ) (r₁ + r₂)
        (Fin.cons (Matrix.finBlockDiag e f - (2⁻¹ : ℂ) • 1) fun _ ↦ Matrix.finBlockDiag e f) =
      matrixTraceExtend (φ n : (Fin (n.1 + 1) → A) →ₘₗ[ℂ] ℂ) r₁
        (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e) +
      matrixTraceExtend (φ n : (Fin (n.1 + 1) → A) →ₘₗ[ℂ] ℂ) r₂
        (Fin.cons (f - (2⁻¹ : ℂ) • 1) fun _ ↦ f) := fun n ↦ by
    rw [← matrixTraceExtend_finBlockDiag]; congr 1; funext j; exact Fin.cases hshift (fun _ ↦ rfl) j
  rw [htr, multilinear_fin1_add]; simp_rw [hsum, mul_add]; rw [Finset.sum_add_distrib]; ring
/-- A periodic cochain supported in degree `0` pairs with `e` via `φ₀(Tr_r(e))`. -/
theorem chernConnesPairing_of_degZero [Ring A] [Algebra ℂ A]
    {φ : normalizedPeriodicCochains ℂ A ℂ 0} (hφ : ∀ q : ℕ, 1 ≤ q → φ (evenPeriodicDeg q) = 0)
    {r : ℕ} (e : Matrix (Fin r) (Fin r) A) :
    chernConnesPairing φ e =
      (φ (evenPeriodicDeg 0) : (Fin 1 → A) →ₘₗ[ℂ] ℂ) (fun _ ↦ Matrix.trace e) := by
  rw [chernConnesPairing_eq_sum_Icc φ 0 (fun q hq ↦ hφ q hq) e]; simp
/-- A degree-`0` periodic cochain pairs additively with matrices under matrix addition. -/
theorem chernConnesPairing_add_of_degZero [Ring A] [Algebra ℂ A]
    {φ : normalizedPeriodicCochains ℂ A ℂ 0} (hφ : ∀ q : ℕ, 1 ≤ q → φ (evenPeriodicDeg q) = 0)
    {r : ℕ} (e f : Matrix (Fin r) (Fin r) A) :
    chernConnesPairing φ (e + f) = chernConnesPairing φ e + chernConnesPairing φ f := by
  rw [chernConnesPairing_of_degZero hφ, chernConnesPairing_of_degZero hφ,
    chernConnesPairing_of_degZero hφ, Matrix.trace_add, multilinear_fin1_add]
/-- **Exact two-term Connes–Moscovici formula in spectral dimension `≤ 2`**:
all degrees `q ≥ 2` and all multi-indices `k ≠ 0` at `q = 1` vanish, and `(-2) * 2⁻¹ = -1`. -/
theorem chernConnesPairing_dim_two_eq {H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : TauCeti.EvenSpectralTriple A H} {spec : Set ℂ} {φ : normalizedPeriodicCochains ℂ A ℂ 0}
    (hdisc : EvenSpectralTriple.HasDiscreteDimensionSpectrum E 2 spec)
    (hcoc : IsConnesMoscoviciCocycle E 2 φ) {r : ℕ} (e : Matrix (Fin r) (Fin r) A) :
    chernConnesPairing φ e = EvenSpectralTriple.cmZeroTerm E (Matrix.trace e) -
      ∑ idx : Fin 3 → Fin r,
        Contour.residue (fun z ↦ Complex.Gamma (z + 1) *
          SpectralTriple.spectralZeta E.toSpectralTriple
            (((E.grading * E.rep ((e - (2⁻¹ : ℂ) • 1) (idx 0) (idx 1)) *
              (E.toSpectralTriple.commutator (e (idx 1) (idx 2)) *
                E.toSpectralTriple.commutator (e (idx 2) (idx 0))) : H →L[ℂ] H) :
              H →ₗ[ℂ] H).toPMap ⊤) (2 + 2 * z)) 0 := by
  rw [chernConnesPairing_eq_sum_Icc φ 1 (fun q hq ↦ hcoc.1 q (by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith)) e, Finset.Icc_self, Finset.sum_singleton, hcoc.2.1]
  have hfac : ((-1 : ℂ) ^ 1 * (((2 * 1).factorial : ℂ) / ((1 : ℕ).factorial : ℂ))) = -2 := by
    norm_num
  rw [hfac, matrixTraceExtend, Finset.mul_sum,
    sub_eq_add_neg (EvenSpectralTriple.cmZeroTerm E _), ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  set a : Fin 3 → A := fun j ↦ (Fin.cons (α := fun _ ↦ Matrix (Fin r) (Fin r) A)
      (e - (2⁻¹ : ℂ) • (1 : Matrix (Fin r) (Fin r) A)) fun _ ↦ e) j (idx j) (idx (j + 1))
  change (-2 : ℂ) * (φ (evenPeriodicDeg 1) : (Fin 3 → A) →ₘₗ[ℂ] ℂ) a = _
  rw [(hcoc.2.2 1 le_rfl (by norm_num) a).2, EvenSpectralTriple.cmHigherTerm,
    finsum_eq_single _ (fun _ : Fin 2 ↦ (0 : ℕ)) fun k hk ↦ ?_]
  · dsimp only [EvenSpectralTriple.cmHigherSummand]
    have hprod : SpectralTriple.nablaCommutatorProd E.toSpectralTriple 2
        (fun i ↦ a i.succ) (fun _ ↦ 0) =
        (((E.toSpectralTriple.commutator (a 1) * E.toSpectralTriple.commutator (a 2) : H →L[ℂ] H) :
          H →ₗ[ℂ] H).toPMap ⊤) := by
      simp only [SpectralTriple.nablaCommutatorProd, SpectralTriple.nablaIter,
        pmapMaxComp_toPMap_top, mul_one]; rfl
    simp only [Finset.sum_const_zero, pow_zero, one_mul, cmMultiIndexCoeff_zero_one, Nat.cast_zero,
      add_zero, mul_zero, Nat.cast_one, mul_one, hprod, pmapMaxComp_toPMap_top,
      show a 0 = (e - (2⁻¹ : ℂ) • 1) (idx 0) (idx 1) from rfl,
      show a 1 = e (idx 1) (idx 2) from rfl, show a 2 = e (idx 2) (idx 0) from rfl]; ring
  · exact EvenSpectralTriple.cmHigherSummand_eq_zero_of_dim_two_pos E hdisc a
      (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk (funext fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h0.le)))
end MatrixTraceAndChernConnes
end ConnesMoscoviciAndChernConnes

/-! ### 3. Dense Matrix Spectral Invariance and Sz.-Nagy Projection Stability on `OrderedK0` -/
section SpectralInvarianceAndSzNagy
/-- A unital `ℂ`-algebra homomorphism `ι : 𝒜 →ₐ[ℂ] A` is **matrix spectrally invariant** if
invertibility of `ι.mapMatrix X` in `Matrix (Fin r) (Fin r) A` implies invertibility of `X`. -/
def IsMatrixSpectrallyInvariant {𝒜 A : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Ring A] [Algebra ℂ A]
    (ι : 𝒜 →ₐ[ℂ] A) : Prop :=
  ∀ (r : ℕ) (X : Matrix (Fin r) (Fin r) 𝒜), IsUnit (ι.mapMatrix X) → IsUnit X
@[grind =] theorem isMatrixSpectrallyInvariant_iff {𝒜 A : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    [Ring A] [Algebra ℂ A] (ι : 𝒜 →ₐ[ℂ] A) :
    IsMatrixSpectrallyInvariant ι ↔
      ∀ (r : ℕ) (X : Matrix (Fin r) (Fin r) 𝒜), IsUnit (ι.mapMatrix X) → IsUnit X := Iff.rfl
/-- A unital `⋆`-algebra homomorphism `ι : 𝒜 →⋆ₐ[ℂ] A` into a unital `C⋆`-algebra `A` identifies
`𝒜` as a **dense matrix-spectrally-invariant `⋆`-subalgebra** of `A` (i.e. injective with dense
range and `M_r(𝒜)` closed under inversion in `M_r(A)` for every `r : ℕ`; in particular, every
`⋆`-representation of `𝒜` is contractive for the `C⋆`-norm of `A` and extends continuously to `A`).
-/
def IsDenseMatrixSpectrallyInvariantSubalgebra {𝒜 A : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [CStarAlgebra A] (ι : 𝒜 →⋆ₐ[ℂ] A) : Prop :=
  Function.Injective ι ∧ DenseRange ι ∧ IsMatrixSpectrallyInvariant ι.toAlgHom
@[grind =] theorem isDenseMatrixSpectrallyInvariantSubalgebra_iff {𝒜 A : Type*} [Ring 𝒜]
    [StarRing 𝒜] [Algebra ℂ 𝒜] [CStarAlgebra A] (ι : 𝒜 →⋆ₐ[ℂ] A) :
    IsDenseMatrixSpectrallyInvariantSubalgebra ι ↔ Function.Injective ι ∧ DenseRange ι ∧
      ∀ (r : ℕ) (X : Matrix (Fin r) (Fin r) 𝒜), IsUnit (ι.toAlgHom.mapMatrix X) → IsUnit X :=
  Iff.rfl
/-- Matrix spectral invariance implies `1 × 1` spectral invariance: `IsUnit (ι a) → IsUnit a`. -/
theorem IsMatrixSpectrallyInvariant.isUnit_of_apply {𝒜 A : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    [Ring A] [Algebra ℂ A] {ι : 𝒜 →ₐ[ℂ] A} (hι : IsMatrixSpectrallyInvariant ι) {a : 𝒜}
    (ha : IsUnit (ι a)) : IsUnit a := by
  let X : Matrix (Fin 1) (Fin 1) 𝒜 := Matrix.of fun _ _ ↦ a
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hι 1 X ⟨⟨Matrix.of fun _ _ ↦ (u : A), Matrix.of fun _ _ ↦ (↑u⁻¹ : A),
      by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply, u.mul_inv],
      by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply, u.inv_mul]⟩,
      by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [X, hu]⟩
  exact ⟨⟨(v : Matrix (Fin 1) (Fin 1) 𝒜) 0 0, (↑v⁻¹ : Matrix (Fin 1) (Fin 1) 𝒜) 0 0,
    by simpa [Matrix.mul_apply] using congrFun (congrFun v.mul_inv 0) 0,
    by simpa [Matrix.mul_apply] using congrFun (congrFun v.inv_mul 0) 0⟩,
    by simpa [X] using congrFun (congrFun hv 0) 0⟩
/-- A dense matrix-spectrally-invariant subalgebra preserves spectra: `σ_A(ι a) = σ_𝒜(a)`. -/
theorem IsDenseMatrixSpectrallyInvariantSubalgebra.spectrum_eq {𝒜 A : Type*} [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [CStarAlgebra A] {ι : 𝒜 →⋆ₐ[ℂ] A}
    (hι : IsDenseMatrixSpectrallyInvariantSubalgebra ι) (a : 𝒜) :
    spectrum ℂ (ι a) = spectrum ℂ a := by
  ext z; simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_iff_not]
  exact ⟨fun h ↦ hι.2.2.isUnit_of_apply (by simpa [map_sub, map_smul, map_one] using h),
    fun h ↦ by simpa [map_sub, map_smul, map_one] using h.map ι.toAlgHom⟩
/-- The identity on any unital `C*`-algebra is a dense matrix-spectrally-invariant subalgebra. -/
theorem isDenseMatrixSpectrallyInvariantSubalgebra_id (A : Type*) [CStarAlgebra A] :
    IsDenseMatrixSpectrallyInvariantSubalgebra (StarAlgHom.id ℂ A) :=
  ⟨Function.injective_id, denseRange_id, fun _ X hX ↦ by
    rwa [show (StarAlgHom.id ℂ A).toAlgHom.mapMatrix X = X from by ext _ _; rfl] at hX⟩
private theorem exists_unitary_of_isUnit_commute_star_mul_self {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {z p q : E} (hz : IsUnit z) (hzq : z * q = p * z)
    (hcomm : Commute (star z * z) q) :
    ∃ w : E, star w * w = 1 ∧ w * star w = 1 ∧ w * q = p * w := by
  obtain ⟨uz, rfl⟩ := hz; set a : E := star (uz : E) * (uz : E)
  obtain ⟨ua, hua⟩ : IsUnit a := uz.isUnit.star.mul uz.isUnit
  have hsqa : CFC.sqrt a * CFC.sqrt a = a := CFC.sqrt_mul_sqrt_self a (star_mul_self_nonneg _)
  obtain ⟨us, hus⟩ : IsUnit (CFC.sqrt a) := by
    have hr : CFC.sqrt a * (CFC.sqrt a * ↑ua⁻¹) = 1 := by rw [← mul_assoc, hsqa, ← hua, ua.mul_inv]
    have hl : (↑ua⁻¹ * CFC.sqrt a) * CFC.sqrt a = 1 := by rw [mul_assoc, hsqa, ← hua, ua.inv_mul]
    have hlr : ↑ua⁻¹ * CFC.sqrt a = CFC.sqrt a * ↑ua⁻¹ := by
      rw [← mul_one (↑ua⁻¹ * CFC.sqrt a), ← hr, ← mul_assoc, ← mul_assoc, hl, one_mul]
    exact ⟨⟨CFC.sqrt a, CFC.sqrt a * ↑ua⁻¹, hr, hlr ▸ hl⟩, rfl⟩
  have h_inv_comm : q * ↑us⁻¹ = ↑us⁻¹ * q := us.mul_right_inj.mp (by
    rw [← mul_assoc, hus, CFC.sqrt, (hcomm.cfcₙ_nnreal NNReal.sqrt).eq, ← CFC.sqrt, ← hus,
      mul_assoc, Units.mul_inv, mul_one, us.mul_inv_cancel_left])
  set w : E := (uz : E) * ↑us⁻¹
  have hst : star (↑us⁻¹ : E) = ↑us⁻¹ := us.mul_right_inj.mp (by
    calc (us : E) * star (↑us⁻¹ : E) = star (↑us⁻¹ * (us : E)) := by
          rw [star_mul, hus, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq]
      _ = (us : E) * ↑us⁻¹ := by rw [Units.inv_mul, star_one, Units.mul_inv])
  have hw1 : star w * w = 1 := by
    calc star w * w = ↑us⁻¹ * (CFC.sqrt a * CFC.sqrt a) * ↑us⁻¹ := by
          simp only [w, hsqa, a, star_mul, hst, mul_assoc]
      _ = (↑us⁻¹ * (us : E)) * ((us : E) * ↑us⁻¹) := by rw [← hus]; noncomm_ring
      _ = 1 := by rw [Units.inv_mul, Units.mul_inv, mul_one]
  have hw2 : w * star w = 1 := by
    obtain ⟨uw, huw⟩ : IsUnit w := uz.isUnit.mul us⁻¹.isUnit
    have hw1' : star (uw : E) * (uw : E) = 1 := huw ▸ hw1
    rw [← huw, Units.eq_inv_of_mul_eq_one_right hw1', Units.mul_inv]
  exact ⟨w, hw1, hw2, by rw [mul_assoc, ← h_inv_comm, ← mul_assoc, hzq, mul_assoc]⟩
/-- **Sz.-Nagy unitary intertwiner**: star projections `p, q` with `‖p - q‖ < 1` admit a unitary
`w` with `w^* w = 1`, `w w^* = 1`, and `w q = p w`. -/
theorem exists_unitary_intertwiner_of_norm_sub_lt_one {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {p q : E} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    ∃ w : E, star w * w = 1 ∧ w * star w = 1 ∧ w * q = p * w := by
  by_cases htriv : Subsingleton E
  · exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp htriv
  set z : E := p * q + (1 - p) * (1 - q)
  have h1z : 1 - z = ((2 : ℂ) • p - 1) * (p - q) := by
    calc 1 - z = 1 - (p * q + (1 - p) * (1 - q)) + (2 : ℂ) • (p * p - p) := by
          rw [hp.isIdempotentElem.eq, sub_self, smul_zero, add_zero]
      _ = ((2 : ℂ) • p - 1) * (p - q) := by simp only [Algebra.smul_def, map_ofNat]; noncomm_ring
  have h2p : ((2 : ℂ) • p - 1) * ((2 : ℂ) • p - 1) = 1 := by
    calc ((2 : ℂ) • p - 1) * ((2 : ℂ) • p - 1)
        = (4 : ℂ) • (p * p - p) + 1 := by simp only [Algebra.smul_def, map_ofNat]; noncomm_ring
      _ = 1 := by rw [hp.isIdempotentElem.eq, sub_self, smul_zero, zero_add]
  have hn2p : ‖(2 : ℂ) • p - 1‖ ≤ 1 := by
    have hsa : star ((2 : ℂ) • p - 1) = (2 : ℂ) • p - 1 := by
      rw [star_sub, star_one, star_smul, hp.isSelfAdjoint.star_eq, star_ofNat]
    nlinarith [norm_nonneg ((2 : ℂ) • p - 1), (CStarRing.norm_star_mul_self
      (x := (2 : ℂ) • p - 1)).symm.trans (by rw [hsa, h2p, norm_one])]
  have hlt1 : ‖1 - z‖ < 1 := h1z ▸ (norm_mul_le _ _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) hn2p).trans_lt h)
  have hzq : z * q = p * z := by
    calc z * q = p * (q * q) + (1 - p) * (q - q * q) := by simp only [z]; noncomm_ring
      _ = (p * p) * q + (p - p * p) * (1 - q) := by
          rw [hq.isIdempotentElem.eq, hp.isIdempotentElem.eq, sub_self, sub_self, mul_zero,
            zero_mul]
      _ = p * z := by simp only [z]; noncomm_ring
  have hqz : q * star z = star z * p := by
    simpa [hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hzq
  exact exists_unitary_of_isUnit_commute_star_mul_self
    (by simpa [sub_sub_cancel] using (Units.oneSub (1 - z) hlt1).isUnit) hzq
    ((mul_assoc (star z) z q).trans (by rw [hzq, ← mul_assoc, ← hqz, mul_assoc]))
/-- Two self-adjoint projections with `‖p - q‖ < 1` are Murray–von Neumann equivalent. -/
theorem murrayVonNeumannEquiv_of_norm_sub_lt_one {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {p q : E} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ‖p - q‖ < 1) : StarProjection.MurrayVonNeumannEquiv p q := by
  obtain ⟨w, hw1, hw2, hwq⟩ := exists_unitary_intertwiner_of_norm_sub_lt_one hp hq h
  refine ⟨q * star w, ?_, ?_⟩
  · calc star (q * star w) * (q * star w) = (w * (q * q)) * star w := by
          rw [star_mul, star_star, hq.isSelfAdjoint.star_eq]; noncomm_ring
      _ = p := by rw [hq.isIdempotentElem.eq, hwq, mul_assoc, hw2, mul_one]
  · calc (q * star w) * star (q * star w) = q * (star w * w) * q := by
          rw [star_mul, star_star, hq.isSelfAdjoint.star_eq]; noncomm_ring
      _ = q := by rw [hw1, mul_one, hq.isIdempotentElem.eq]

/-- **Sz.-Nagy projection stability on `StarProjection.OrderedK0`**. -/
theorem k0OfProj_eq_of_norm_sub_lt_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {r : ℕ} {p q : Matrix (Fin r) (Fin r) A} (hp : IsStarProjection p)
    (hq : IsStarProjection q)
    (h : ‖(CStarMatrix.ofMatrix p : CStarMatrix (Fin r) (Fin r) A) - CStarMatrix.ofMatrix q‖ < 1) :
    StarProjection.k0OfProj p hp = StarProjection.k0OfProj q hq := by
  let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin r) (A := A)
  obtain ⟨V, hVP, hVQ⟩ := murrayVonNeumannEquiv_of_norm_sub_lt_one
    (⟨by rw [IsIdempotentElem, ← map_mul, hp.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, hp.isSelfAdjoint.star_eq]⟩ : IsStarProjection (e p))
    (⟨by rw [IsIdempotentElem, ← map_mul, hq.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, hq.isSelfAdjoint.star_eq]⟩ : IsStarProjection (e q)) h
  exact StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ⟨e.symm V,
    by simpa [map_mul, map_star] using congrArg e.symm hVP,
    by simpa [map_mul, map_star] using congrArg e.symm hVQ⟩
/-- Coordinate function `z ↦ (z : ℂ)` in `C(Circle, ℂ)`. -/
def circleCoord : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtype_val⟩
@[simp] theorem circleCoord_apply (z : Circle) : circleCoord z = (z : ℂ) := by rw [circleCoord]; rfl
/-- Evaluation homomorphism `Polynomial ℂ →ₐ[ℂ] C(Circle, ℂ)`. -/
def polynomialCircleEval : Polynomial ℂ →ₐ[ℂ] C(Circle, ℂ) := Polynomial.aeval circleCoord
@[simp] theorem polynomialCircleEval_apply (p : Polynomial ℂ) (z : Circle) :
    polynomialCircleEval p z = p.eval (z : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c => simp [polynomialCircleEval, Polynomial.aeval_monomial]
/-- **Sharpness counterexample (`IsMatrixSpectrallyInvariant`)**: `Polynomial ℂ →ₐ[ℂ] C(Circle, ℂ)`
fails spectral invariance at `Polynomial.X`. -/
theorem not_isMatrixSpectrallyInvariant_polynomialCircleEval :
    ¬ IsMatrixSpectrallyInvariant polynomialCircleEval := fun hinv ↦
  Polynomial.not_isUnit_X (hinv.isUnit_of_apply
    ⟨⟨circleCoord, ⟨fun z ↦ (z : ℂ)⁻¹, continuous_subtype_val.inv₀ Circle.coe_ne_zero⟩,
      by ext z; exact mul_inv_cancel₀ (Circle.coe_ne_zero z),
      by ext z; exact inv_mul_cancel₀ (Circle.coe_ne_zero z)⟩, by ext z; simp⟩)
/-- Trigonometric polynomial `⋆`-subalgebra of `C(Circle, ℂ)` generated by `circleCoord`. -/
def trigPolyCircle : StarSubalgebra ℂ C(Circle, ℂ) := StarAlgebra.adjoin ℂ {circleCoord}
private lemma exists_laurent_form_of_mem_trigPolyCircle {f : C(Circle, ℂ)}
    (hf : f ∈ trigPolyCircle) :
    ∃ (N : ℕ) (p : Polynomial ℂ), ∀ z : Circle, f z = (z : ℂ) ^ (-(N : ℤ)) * p.eval (z : ℂ) := by
  refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hf
  · rintro _ rfl; exact ⟨0, Polynomial.X, fun z ↦ by simp⟩
  · intro c; exact ⟨0, Polynomial.C c, fun z ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
  · rintro _ _ _ _ ⟨N₁, p₁, h₁⟩ ⟨N₂, p₂, h₂⟩
    refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * p₁ + Polynomial.X ^ N₁ * p₂, fun z ↦ ?_⟩
    have hz := Circle.coe_ne_zero z
    simp only [ContinuousMap.add_apply, h₁ z, h₂ z, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, mul_add]
    congr 1 <;> (rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz]; congr 2; omega)
  · rintro _ _ _ _ ⟨N₁, p₁, h₁⟩ ⟨N₂, p₂, h₂⟩
    refine ⟨N₁ + N₂, p₁ * p₂, fun z ↦ ?_⟩
    simp only [ContinuousMap.mul_apply, h₁ z, h₂ z, Polynomial.eval_mul]
    rw [show (-(↑(N₁ + N₂) : ℤ)) = -(N₁ : ℤ) + -(N₂ : ℤ) by omega,
      zpow_add₀ (Circle.coe_ne_zero z)]; ring
  · rintro _ _ ⟨N, p, h⟩
    let d := p.natDegree
    let q : Polynomial ℂ :=
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (star (p.coeff k)) * Polynomial.X ^ (d - k)
    refine ⟨d, Polynomial.X ^ N * q, fun z ↦ ?_⟩
    have hz := Circle.coe_ne_zero z
    have hstar_z : star (z : ℂ) = (z : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow])
    have hstar_p : star (p.eval (z : ℂ)) = (z : ℂ) ^ (-(d : ℤ)) * q.eval (z : ℂ) := by
      have hq_eval : q.eval (z : ℂ) = ∑ k ∈ Finset.range (d + 1),
          (Polynomial.C (star (p.coeff k)) * Polynomial.X ^ (d - k)).eval (z : ℂ) :=
        map_sum (Polynomial.evalRingHom (z : ℂ)) _ _
      rw [Polynomial.eval_eq_sum_range, star_sum, hq_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        star_mul, star_pow, hstar_z, inv_pow]
      rw [mul_left_comm, ← zpow_natCast (z : ℂ) (d - k), ← zpow_add₀ hz,
        show -(d : ℤ) + ((d - k : ℕ) : ℤ) = -(k : ℤ) by omega, zpow_neg, zpow_natCast]; ring
    rw [ContinuousMap.star_apply, h z, star_mul, star_zpow₀, hstar_z, inv_zpow, ← zpow_neg,
      neg_neg, zpow_natCast, hstar_p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
/-- **Sharpness counterexample (`IsDenseMatrixSpectrallyInvariantSubalgebra`)**: `trigPolyCircle`
inside `C(Circle, ℂ)` is not matrix spectrally invariant because `2 + circleCoord` is invertible
in `C(Circle, ℂ)` but not in `trigPolyCircle`. -/
theorem not_isDenseMatrixSpectrallyInvariantSubalgebra_polynomial_circle :
    ¬ IsDenseMatrixSpectrallyInvariantSubalgebra trigPolyCircle.subtype := by
  intro hhol
  let x : trigPolyCircle :=
    2 + ⟨circleCoord, StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton circleCoord)⟩
  have hx_ne : ∀ z : Circle, (2 : ℂ) + (z : ℂ) ≠ 0 := fun z h0 ↦ by
    have := congrArg norm (eq_neg_of_add_eq_zero_right h0); simp [Circle.norm_coe] at this
  have hunitC : IsUnit (trigPolyCircle.subtype x) :=
    ⟨⟨(2 : C(Circle, ℂ)) + circleCoord,
      ⟨fun z ↦ ((2 : ℂ) + (z : ℂ))⁻¹, (continuous_const.add continuous_subtype_val).inv₀ hx_ne⟩,
      by ext z; exact mul_inv_cancel₀ (hx_ne z), by ext z; exact inv_mul_cancel₀ (hx_ne z)⟩, rfl⟩
  obtain ⟨u, hu⟩ := hhol.2.2.isUnit_of_apply hunitC
  obtain ⟨N, p, hp⟩ := exists_laurent_form_of_mem_trigPolyCircle (↑u⁻¹ : trigPolyCircle).2
  set q : Polynomial ℂ := (Polynomial.C 2 + Polynomial.X) * p - Polynomial.X ^ N
  have hq_zero : ∀ z : Circle, q.eval (z : ℂ) = 0 := fun z ↦ by
    have hmul : ((2 : ℂ) + (z : ℂ)) * ((z : ℂ) ^ (-(N : ℤ)) * p.eval (z : ℂ)) = 1 := by
      have h1 : (x * (↑u⁻¹ : trigPolyCircle)).1 z = 1 :=
        DFunLike.congr_fun (congrArg Subtype.val (hu ▸ u.mul_inv)) z
      rw [← hp z]; simpa [x, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        show ((2 : trigPolyCircle) : C(Circle, ℂ)) z = 2 from rfl] using h1
    have hcancel : (z : ℂ) ^ N * ((z : ℂ) ^ (-(N : ℤ))) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (Circle.coe_ne_zero z), add_neg_cancel, zpow_zero]
    have heq : ((2 : ℂ) + (z : ℂ)) * p.eval (z : ℂ) = (z : ℂ) ^ N := by
      have := congrArg ((z : ℂ) ^ N * ·) hmul
      linear_combination this - ((2 : ℂ) + (z : ℂ)) * p.eval (z : ℂ) * hcancel
    simp [q, heq]
  have hq0 : q = 0 := by
    classical by_contra hqne
    let pts : Fin (q.natDegree + 1) → ℂ := fun k ↦
      (Circle.exp ((k.1 : ℝ) / (q.natDegree + 1 : ℝ)) : ℂ)
    have hinj : Function.Injective pts := fun i j hij ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (by simpa [pts, Circle.coe_exp] using hij :
          Complex.exp ((((i.1 : ℝ) / (q.natDegree + 1 : ℝ) : ℝ) : ℂ) * I) =
            Complex.exp ((((j.1 : ℝ) / (q.natDegree + 1 : ℝ) : ℝ) : ℂ) * I))
      have hre : (i.1 : ℝ) / (q.natDegree + 1 : ℝ) =
          (j.1 : ℝ) / (q.natDegree + 1 : ℝ) + m * (2 * Real.pi) := by
        simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re,
          Complex.intCast_im, show ((2 : ℂ) * ↑Real.pi).re = 2 * Real.pi by simp] using
          congrArg Complex.im hm
      have hpos : (0 : ℝ) < (q.natDegree + 1 : ℝ) := by positivity
      have hm0 : m = 0 := by
        have := (div_lt_one hpos).mpr (show (i.1 : ℝ) < q.natDegree + 1 by exact_mod_cast i.isLt)
        have := (div_lt_one hpos).mpr (show (j.1 : ℝ) < q.natDegree + 1 by exact_mod_cast j.isLt)
        have := Real.pi_gt_three; by_contra hmne; rcases lt_or_gt_of_ne hmne with hlt | hgt
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) i.1) hpos.le]
        · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j.1) hpos.le]
      rw [hm0, Int.cast_zero, zero_mul, add_zero, div_left_inj₀ hpos.ne'] at hre
      exact Fin.ext (by exact_mod_cast hre)
    have hsub : Finset.univ.image pts ⊆ q.roots.toFinset := fun _ hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨_, -, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr (hq_zero _))
    have hcard : q.natDegree + 1 ≤ q.roots.card := by
      rw [← Finset.card_fin (q.natDegree + 1), ← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    exact not_lt_of_ge hcard (Nat.lt_succ_of_le (Polynomial.card_roots' q))
  have hev := congrArg (Polynomial.eval (-2 : ℂ)) hq0
  simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero, add_neg_cancel, zero_mul,
    zero_sub, neg_eq_zero] at hev
  exact pow_ne_zero N (by norm_num : (-2 : ℂ) ≠ 0) hev
end SpectralInvarianceAndSzNagy

/-! ### 4. Base Cases and Sharpness Counterexamples -/
section BaseCasesAndCounterexamples
private lemma resolvent_I_zero_toPMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ((0 : H →ₗ[ℂ] H).toPMap ⊤).resolvent I = I⁻¹ • (1 : H →L[ℂ] H) :=
  LinearPMap.resolvent_eq_of_isResolventAt ⟨fun _ ↦ Submodule.mem_top,
    fun _ ↦ by simp [smul_smul], fun ⟨_, _⟩ ↦ by simp [smul_smul]⟩
private lemma resolventWeight_eq_one_of_dirac_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : TauCeti.SpectralTriple ℂ H)
    (hD : S.dirac = (0 : H →ₗ[ℂ] H).toPMap ⊤) : S.resolventWeight = 1 := by
  rw [TauCeti.SpectralTriple.resolventWeight_def, S.isSelfAdjoint_dirac.invOneAddSq_eq_adjoint_comp,
    hD, resolvent_I_zero_toPMap, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one]
  ext x; simp [smul_smul]
private lemma diracKernelProj_eq_one_of_dirac_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : TauCeti.SpectralTriple ℂ H)
    (hD : S.dirac = (0 : H →ₗ[ℂ] H).toPMap ⊤) : SpectralTriple.diracKernelProj S = 1 := by
  let _ : CompleteSpace S.dirac.ker := (SpectralTriple.isClosed_dirac_ker S).completeSpace_coe
  have hker : S.dirac.ker = ⊤ := by
    rw [hD]; ext x; exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ⟨⟨x, Submodule.mem_top⟩, rfl, rfl⟩⟩
  ext x; dsimp only [SpectralTriple.diracKernelProj]
  rw [one_apply_eq_self, Submodule.starProjection_eq_self_iff, hker]; exact Submodule.mem_top
private lemma diracNegComplexPower_eq_zero_of_dirac_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : TauCeti.SpectralTriple ℂ H)
    (hD : S.dirac = (0 : H →ₗ[ℂ] H).toPMap ⊤) (w : ℂ) :
    SpectralTriple.diracNegComplexPower S w = 0 := by
  rw [SpectralTriple.diracNegComplexPower, resolventWeight_eq_one_of_dirac_zero S hD]
  have heq : (spectrum ℂ (1 : H →L[ℂ] H)).EqOn
      (fun u : ℂ ↦ if 0 < u.re ∧ u.re < 1 then ((u.re / (1 - u.re) : ℝ) : ℂ) ^ (w / 2) else 0)
      (fun _ ↦ 0) := fun u hu ↦ by
    have hu1 : u = 1 := by_contra fun hne ↦ hu
      ⟨⟨(u - 1) • 1, (u - 1)⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul],
        by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]⟩,
        by simp [Algebra.algebraMap_eq_smul_one, sub_smul]⟩
    simp [hu1]
  rw [cfc_congr heq, cfc_const_zero]
private lemma meromorphicNFOn_eq_zero_of_eq_zero_rightHalfPlane {f : ℂ → ℂ}
    (hnf : MeromorphicNFOn f Set.univ) (R : ℝ) (h0 : ∀ w : ℂ, R < w.re → f w = 0) : f = 0 := by
  have hev₀ : f =ᶠ[𝓝 ((R + 1 : ℝ) : ℂ)] 0 := Filter.eventually_of_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : R < ((R + 1 : ℝ) : ℂ).re)) fun w hw ↦ h0 w hw
  have hall : ∀ z : ℂ, meromorphicOrderAt f z = ⊤ :=
    (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_forall
      (meromorphicOn_univ.mp hnf.meromorphicOn)).mp
      ⟨_, meromorphicOrderAt_eq_top_iff.mpr (hev₀.filter_mono nhdsWithin_le_nhds)⟩
  funext z
  rcases meromorphicNFAt_iff_analyticAt_or.mp (hnf (Set.mem_univ z)) with han | ⟨_, _, hz0⟩
  · have hne : f =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp (hall z)
    exact tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hne.symm)
  · exact hz0
private lemma isSpectralZetaContinuation_zero_of_dirac_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : TauCeti.SpectralTriple ℂ H)
    (hD : S.dirac = (0 : H →ₗ[ℂ] H).toPMap ⊤) (P : H →ₗ.[ℂ] H) :
    SpectralTriple.IsSpectralZetaContinuation S P 0 :=
  ⟨(analyticOnNhd_const (v := (0 : ℂ))).meromorphicNFOn, 0, fun w _ ↦
    ⟨analyticAt_const, 0, isTraceClass_zero,
      fun _ ↦ ⟨by rw [diracNegComplexPower_eq_zero_of_dirac_zero S hD, zero_apply]
                  exact P.domain.zero_mem,
        by simp [diracKernelProj_eq_one_of_dirac_zero S hD]⟩,
      fun _ _ ↦ ⟨by simp, by simp⟩⟩⟩
private lemma spectralZeta_eq_zero_of_dirac_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : TauCeti.SpectralTriple ℂ H)
    (hD : S.dirac = (0 : H →ₗ[ℂ] H).toPMap ⊤) (P : H →ₗ.[ℂ] H) :
    SpectralTriple.spectralZeta S P = 0 := by
  classical
  have hex : ∃ f : ℂ → ℂ, SpectralTriple.IsSpectralZetaContinuation S P f :=
    ⟨0, isSpectralZetaContinuation_zero_of_dirac_zero S hD P⟩
  obtain ⟨hnf, R, hR⟩ : SpectralTriple.IsSpectralZetaContinuation S P
      (SpectralTriple.spectralZeta S P) := by
    rw [SpectralTriple.spectralZeta, dite_eq_left hex]; exact hex.choose_spec
  refine meromorphicNFOn_eq_zero_of_eq_zero_rightHalfPlane hnf R fun w hw ↦ ?_
  obtain ⟨_, K, _, hKv, htr⟩ := hR w hw
  have hK0 : K = 0 := by
    ext v; obtain ⟨_, hKv'⟩ := hKv v
    rw [hKv', diracKernelProj_eq_one_of_dirac_zero S hD, sub_self, zero_apply, zero_apply]
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H; rw [(htr s b).2, hK0, operatorTraceOn_zero]
private lemma cmZeroTerm_of_dirac_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (E : TauCeti.EvenSpectralTriple ℂ H)
    (hD : E.toSpectralTriple.dirac = (0 : H →ₗ[ℂ] H).toPMap ⊤) (c : ℂ) :
    EvenSpectralTriple.cmZeroTerm E c =
      LinearMap.trace ℂ H ((E.grading * E.rep c : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  dsimp only [EvenSpectralTriple.cmZeroTerm]
  rw [spectralZeta_eq_zero_of_dirac_zero _ hD, diracKernelProj_eq_one_of_dirac_zero _ hD, mul_one,
    show Contour.residue (fun z ↦ Complex.Gamma z * (0 : ℂ → ℂ) (2 * z)) 0 = 0 by
      simpa using Contour.residue_eq_zero_of_analyticAt (analyticAt_const (v := (0 : ℂ))),
    zero_add, hilbertTrace_eq_linearMap_trace]
/-- Finite-dimensional even spectral triple on `EuclideanSpace ℂ (Fin 2)` with `D = 0`,
`γ = diag(1, -1)`. -/
def zeroDiracFinTwoEvenTriple : TauCeti.EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 2)) :=
  TauCeti.EvenSpectralTriple.ofFiniteDimensional
    (StarAlgHom.ofId ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] _)).toNonUnitalStarAlgHom
    0 (IsSelfAdjoint.zero _)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]))
    (IsSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2))
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]))
    (by rw [← map_mul, Matrix.diagonal_mul_diagonal, show Matrix.diagonal (fun i : Fin 2 ↦
          (![1, -1] : Fin 2 → ℂ) i * ![1, -1] i) = 1 from by
          ext i j; fin_cases i <;> fin_cases j <;> simp, map_one])
    (fun a ↦ (Algebra.commutes a _).symm) (by simp)
/-- `zeroDiracFinTwoEvenTriple` has spectral dimension at most `p` for every `p ≥ 0`. -/
theorem hasSpectralDimensionLe_zeroDiracFinTwoEvenTriple {p : ℝ} (hp : 0 ≤ p) :
    EvenSpectralTriple.HasSpectralDimensionLe zeroDiracFinTwoEvenTriple p :=
  SpectralTriple.hasSpectralDimensionLe_of_finiteDimensional _ hp
/-- `zeroDiracFinTwoEvenTriple` is regular. -/
theorem isRegular_zeroDiracFinTwoEvenTriple :
    SpectralTriple.IsRegular zeroDiracFinTwoEvenTriple.toSpectralTriple :=
  SpectralTriple.isRegular_ofFiniteDimensional _ 0 (IsSelfAdjoint.zero _)
/-- `zeroDiracFinTwoEvenTriple` has empty simple dimension spectrum of dimension `≤ 0`. -/
theorem hasSimpleDimensionSpectrum_zeroDiracFinTwoEvenTriple :
    EvenSpectralTriple.HasSimpleDimensionSpectrum zeroDiracFinTwoEvenTriple 0 ∅ := by
  have hD : zeroDiracFinTwoEvenTriple.toSpectralTriple.dirac =
      (0 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤ := rfl
  refine ⟨⟨isRegular_zeroDiracFinTwoEvenTriple,
    hasSpectralDimensionLe_zeroDiracFinTwoEvenTriple le_rfl, isClosed_empty,
    inferInstance, fun {P} _ _ {B} _ ↦ ?_⟩, fun {P} _ _ {B} _ z ↦ ?_⟩
  · dsimp only; rw [spectralZeta_eq_zero_of_dirac_zero _ hD]
    exact ⟨isSpectralZetaContinuation_zero_of_dirac_zero _ hD _,
      fun _ _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const⟩
  · rw [spectralZeta_eq_zero_of_dirac_zero _ hD]; simp
/-- The degree-`0` Connes–Moscovici term vanishes identically on `zeroDiracFinTwoEvenTriple`. -/
theorem cmZeroTerm_zeroDiracFinTwoEvenTriple (c : ℂ) :
    EvenSpectralTriple.cmZeroTerm zeroDiracFinTwoEvenTriple c = 0 := by
  rw [cmZeroTerm_of_dirac_zero _ rfl]
  have hmat : zeroDiracFinTwoEvenTriple.grading * zeroDiracFinTwoEvenTriple.rep c =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (c • Matrix.diagonal ![1, -1]) := by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]) * (c • 1) = _
    rw [mul_smul_comm, mul_one, map_smul]
  rw [hmat, LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
    Matrix.trace, Fin.sum_univ_two]; simp [Matrix.toEuclideanCLM, Matrix.diagonal]
/-- Finite-dimensional even spectral triple on `EuclideanSpace ℂ (Fin 1)` with `D = 0`, `γ = 1`. -/
def posGradingFinOneEvenTriple : TauCeti.EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 1)) :=
  TauCeti.EvenSpectralTriple.ofFiniteDimensional
    (StarAlgHom.ofId ℂ (EuclideanSpace ℂ (Fin 1) →L[ℂ] _)).toNonUnitalStarAlgHom
    0 (IsSelfAdjoint.zero _) 1 (IsSelfAdjoint.one _) (mul_one 1)
    (fun _ ↦ Commute.one_left _) (by simp)
/-- The degree-`0` Connes–Moscovici term on `posGradingFinOneEvenTriple` is the identity on `ℂ`. -/
theorem cmZeroTerm_posGradingFinOneEvenTriple (c : ℂ) :
    EvenSpectralTriple.cmZeroTerm posGradingFinOneEvenTriple c = c := by
  rw [cmZeroTerm_of_dirac_zero _ rfl,
    show posGradingFinOneEvenTriple.grading * posGradingFinOneEvenTriple.rep c = c • 1 from
      show (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) * (c • 1) = c • 1 from
        one_mul _]
  change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 1)) (c • LinearMap.id) = c
  rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin]; simp
/-- Explicit witness of `IsConnesMoscoviciCocycle posGradingFinOneEvenTriple 0 φ`, whose
Chern–Connes pairing with `1_r` equals the rank `r`. -/
theorem exists_isConnesMoscoviciCocycle_posGradingFinOne :
    ∃ φ : normalizedPeriodicCochains ℂ ℂ ℂ 0,
      IsConnesMoscoviciCocycle posGradingFinOneEvenTriple 0 φ ∧
        ∀ r : ℕ, chernConnesPairing φ (1 : Matrix (Fin r) (Fin r) ℂ) = (r : ℂ) := by
  let ψ0 : normalizedHochschildCochains ℂ ℂ ℂ 0 :=
    ⟨{ toFun a := a 0
       map_update_add' _ i _ _ := by rw [Fin.eq_zero i]; simp
       map_update_smul' _ i _ _ := by rw [Fin.eq_zero i]; simp },
     mem_normalizedHochschildCochains_iff.mpr fun _ i hi _ ↦ absurd (Fin.eq_zero i) hi⟩
  let φ : normalizedPeriodicCochains ℂ ℂ ℂ 0 := DFinsupp.single (evenPeriodicDeg 0) ψ0
  have hvan : ∀ q : ℕ, 1 ≤ q → φ (evenPeriodicDeg q) = 0 := fun q hq ↦
    DFinsupp.single_eq_of_ne fun h ↦ by have := evenPeriodicDeg_injective h; omega
  refine ⟨φ, ⟨fun q hq ↦ hvan q (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq),
    fun a ↦ by rw [cmZeroTerm_posGradingFinOneEvenTriple]; simp [φ, ψ0],
    fun q hq hle _ ↦ False.elim (by have : (1 : ℝ) ≤ q := mod_cast hq; linarith)⟩,
    fun r ↦ by rw [chernConnesPairing_of_degZero hvan]; simp [φ, ψ0, Matrix.trace_one]⟩
private def sqrtHarmonicEntry (n : ℕ) : ℝ≥0 := ⟨Real.sqrt ((n : ℝ) + 1)⁻¹, Real.sqrt_nonneg _⟩
private lemma sqrtHarmonicEntry_antitone : Antitone sqrtHarmonicEntry := fun _ _ hmn ↦
  Real.sqrt_le_sqrt (inv_anti₀ (by positivity) (by gcongr))
private lemma singularValue_invSqrtOneAddSq_sqrtDiag (n : ℕ) :
    ((SpectralTriple.invSqrtOneAddSq sqrtDiagSpectralTriple).singularValue n : ℝ) =
      Real.sqrt ((n : ℝ) + 1)⁻¹ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set Q := lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ sqrtHarmonicEntry_antitone)
  have hQ_pos : Q.IsPositive := ⟨fun x y ↦ by
    change ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ; rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [Q, lp.diagonalCLM_apply, lp.ofAntitone_apply, ← smul_eq_mul, inner_smul_left,
      inner_smul_right, Complex.coe_algebraMap, Complex.conj_ofReal],
    fun x ↦ by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, lp.inner_eq_tsum, RCLike.re_eq_complex_re,
        Complex.re_tsum (lp.summable_inner (Q x) x)]
      refine tsum_nonneg fun k ↦ ?_
      have hk : (Q x : ℕ → ℂ) k = ((sqrtHarmonicEntry k : ℝ) : ℂ) * x k := by
        simp [Q, lp.diagonalCLM_apply, lp.ofAntitone_apply]
      rw [hk, ← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      simp only [Complex.re_ofReal_mul, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re]; positivity⟩
  have hQ_sq : Q * Q = sqrtDiagSpectralTriple.resolventWeight := by
    rw [resolventWeight_sqrtDiagSpectralTriple]
    refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ ?_)
    change (Q (Q x)) k = harmonicDiagonalCLM x k
    rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, lp.ofAntitone_apply, harmonicDiagonalCLM_apply]
    have hsq : ((sqrtHarmonicEntry k : ℝ) : ℂ) * ((sqrtHarmonicEntry k : ℝ) : ℂ) =
        ((k : ℂ) + 1)⁻¹ := by
      rw [← Complex.ofReal_mul, show (sqrtHarmonicEntry k : ℝ) * (sqrtHarmonicEntry k : ℝ) =
        ((k : ℝ) + 1)⁻¹ from Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    change ((sqrtHarmonicEntry k : ℝ) : ℂ) * (((sqrtHarmonicEntry k : ℝ) : ℂ) * x k) =
      ((k : ℂ) + 1)⁻¹ * x k; rw [← mul_assoc, hsq]
  have hQ_eq : SpectralTriple.invSqrtOneAddSq sqrtDiagSpectralTriple = Q :=
    (CFC.sqrt_eq_iff _ _
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        sqrtDiagSpectralTriple.isPositive_resolventWeight)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hQ_pos)).mpr hQ_sq
  rw [hQ_eq]
  have hdiff := Q.kyFanGauge_succ n
  rw [lp.kyFanGauge_diagonalCLM_ofAntitone (p := 2) sqrtHarmonicEntry_antitone,
    Finset.sum_range_succ,
    ← lp.kyFanGauge_diagonalCLM_ofAntitone (p := 2) (𝕜 := ℂ) sqrtHarmonicEntry_antitone] at hdiff
  exact congrArg NNReal.toReal (add_left_cancel hdiff.symm)
private lemma singularValue_invSqrtOneAddSq_sqrtDiag_rpow (s : ℝ) (n : ℕ) :
    ((SpectralTriple.invSqrtOneAddSq sqrtDiagSpectralTriple).singularValue n : ℝ) ^ s =
      1 / |(n : ℝ) + 1| ^ (s / 2) := by
  rw [singularValue_invSqrtOneAddSq_sqrtDiag, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (inv_nonneg.2 (by positivity)), Real.inv_rpow (by positivity), ← one_div,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), one_div_mul_eq_div]
/-- The diagonal `√n` spectral triple on `ℓ²(ℕ, ℂ)` has spectral dimension at most `2`. -/
theorem hasSpectralDimensionLe_sqrtDiagSpectralTriple :
    SpectralTriple.HasSpectralDimensionLe sqrtDiagSpectralTriple 2 :=
  ⟨by norm_num, isTwoInftySummable_sqrtDiagSpectralTriple.isCompact, fun s hs ↦ by
    simp_rw [singularValue_invSqrtOneAddSq_sqrtDiag_rpow]
    exact (Real.summable_one_div_nat_add_rpow 1 (s / 2)).2 (by linarith)⟩
/-- Sharpness: `sqrtDiagSpectralTriple` does not have spectral dimension `≤ 1`. -/
theorem not_hasSpectralDimensionLe_one_sqrtDiagSpectralTriple :
    ¬ SpectralTriple.HasSpectralDimensionLe sqrtDiagSpectralTriple 1 := by
  rintro ⟨-, -, hsum⟩; have h32 := hsum (3 / 2) (by norm_num)
  simp_rw [singularValue_invSqrtOneAddSq_sqrtDiag_rpow,
    show (3 : ℝ) / 2 / 2 = 3 / 4 by norm_num] at h32
  linarith [(Real.summable_one_div_nat_add_rpow 1 (3 / 4)).1 h32]
/-- **Non-compact-resolvent sharpness counterexample**: `D = 0` on `ℓ²(ℕ, ℂ)` is self-adjoint yet
fails `HasCompactResolvent`. -/
theorem not_hasCompactResolvent_zero_l2 :
    ¬ ((0 : ℓ^2(ℕ, ℂ) →ₗ[ℂ] ℓ^2(ℕ, ℂ)).toPMap ⊤).HasCompactResolvent := fun hcomp ↦ by
  have hD : IsSelfAdjoint ((0 : ℓ^2(ℕ, ℂ) →ₗ[ℂ] ℓ^2(ℕ, ℂ)).toPMap ⊤) :=
    LinearPMap.isSelfAdjoint_toPMap_top (T := (0 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)))
      (IsSelfAdjoint.zero _)
  have hid_comp : IsCompactOperator (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) := by
    have hR := hcomp.isCompactOperator_resolvent hD.I_mem_resolventSet
    rw [resolvent_I_zero_toPMap] at hR; simpa [smul_smul] using hR.smul (I : ℂ)
  have : FiniteDimensional ℂ ℓ^2(ℕ, ℂ) :=
    FiniteDimensional.of_isCompactOperator_id (by simpa using hid_comp)
  have : Finite ℕ := (linearIndependent_iff'.mpr fun s c hc m hm ↦ by
    have h0 := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ f m) hc
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at h0
    rwa [Finset.sum_eq_single m (fun n _ hnm ↦ by rw [lp.single_apply_ne _ _ _ hnm.symm, mul_zero])
      (fun h ↦ absurd hm h), lp.single_apply_self, mul_one] at h0 :
    LinearIndependent ℂ (fun n : ℕ ↦ lp.single 2 n (1 : ℂ))).finite
  exact not_finite ℕ
/-- **Trivial-grading sharpness counterexample**: if `E.grading = 1`, then `E.dirac = 0`. -/
theorem EvenSpectralTriple.dirac_eq_zero_of_grading_eq_one {A H : Type*}
    [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : TauCeti.EvenSpectralTriple A H)
    (hγ : E.grading = 1) (x : E.dirac.domain) : E.dirac x = 0 := by
  have h := E.dirac_grading x
  rw [show (⟨E.grading x, E.grading_mem_domain x⟩ : E.dirac.domain) = x from
    Subtype.ext (by simp [hγ]), hγ, one_apply_eq_self] at h
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h :
    (2 : ℂ) • E.dirac x = 0)).resolve_left two_ne_zero
end BaseCasesAndCounterexamples
end PaperLib
end
