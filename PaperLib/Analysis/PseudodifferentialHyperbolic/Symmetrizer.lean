module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Pseudodifferential.Elliptic

/-!
# Hyperbolic Principal Symbols, Lagrange Projectors, and Kreiss Symmetrizers

Self-adjoint and skew-adjoint homogeneous symbols on complex Hilbert bundles, Friedrichs–Kreiss
hyperbolic symmetrizers, automatic ellipticity, purely imaginary spectral necessity, the
Lax–Mizohata Jordan-block obstruction, Lagrange spectral projectors for strictly hyperbolic
principal symbols, and Taylor's global Gram symmetrizer with universal coercivity `1 / m`.

## Main declarations

- `TauCeti.HomogeneousSymbol.IsSelfAdjoint`, `TauCeti.HomogeneousSymbol.IsSkewAdjoint`: pointwise
  self-adjoint (`a† = a`) and skew-adjoint (`a† = -a`) symbols, quadratic criteria, derivative
  and commutator closure, and witnesses `advectionSymbol`, `-normRpow X E V 1`, and
  `not_isSelfAdjoint_I_smul_id`.
- `TauCeti.HomogeneousSymbol.IsHyperbolicSymmetrizer`,
  `TauCeti.HomogeneousSymbol.IsSymmetrizableHyperbolic`: Friedrichs–Kreiss symmetrizers `R` for
  degree-one principal symbols `L₁`, compact inverse bounds, automatic ellipticity, convex-cone
  closure, purely imaginary eigenvalue necessity, `not_isHyperbolicSymmetrizer_zero`, and the
  `2 × 2` Lax–Mizohata obstruction (`jordanNilpotentSymbol`,
  `not_isSymmetrizableHyperbolic_jordanNilpotentSymbol`).
- `TauCeti.HomogeneousSymbol.scalarValue`, `TauCeti.HomogeneousSymbol.realScalarValue`,
  `TauCeti.HomogeneousSymbol.IsStrictlyHyperbolicWith`,
  `TauCeti.HomogeneousSymbol.lagrangeProjector`, `TauCeti.HomogeneousSymbol.gramSymmetrizer`:
  strict hyperbolicity with real root symbols, Lagrange spectral projectors, Taylor's Gram
  symmetrizer, `not_isStrictlyHyperbolicWith_neg_I_smul_jordanNilpotentSymbol`, and strict
  separation from skew-adjoint symbols (`upperTriangularHyperbolicSymbol`,
  `not_isSkewAdjoint_I_smul_upperTriangularHyperbolicSymbol`).
-/

public section
open Set Polynomial
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace TauCeti.HomogeneousSymbol

section AdjointCalculus
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] {m m' : ℝ}

private lemma clm_adjoint_eq_self_iff (T : V →L[ℂ] V) :
    ContinuousLinearMap.adjoint T = T ↔ ∀ v : V, (⟪T v, v⟫_ℂ).im = 0 := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact (LinearMap.isSymmetric_iff_inner_map_self_real (T : V →ₗ[ℂ] V)).trans
    (forall_congr' fun _ ↦ Complex.conj_eq_iff_im)

private lemma clm_adjoint_eq_neg_iff (T : V →L[ℂ] V) :
    ContinuousLinearMap.adjoint T = -T ↔ ∀ v : V, (⟪T v, v⟫_ℂ).re = 0 := by
  have hI : ContinuousLinearMap.adjoint T = -T ↔
      ContinuousLinearMap.adjoint (Complex.I • T) = Complex.I • T := by
    rw [map_smulₛₗ ContinuousLinearMap.adjoint, starRingEnd_apply, Complex.star_def,
      Complex.conj_I, neg_smul]; refine ⟨fun h ↦ by rw [h, smul_neg, neg_neg], fun h ↦ ?_⟩
    simpa [smul_smul, Complex.I_mul_I] using congrArg (fun S : V →L[ℂ] V ↦ Complex.I • S) h
  rw [hI, clm_adjoint_eq_self_iff]; exact forall_congr' fun _ ↦ by simp [inner_smul_left]

private lemma adjoint_smul_symbol (c : ℂ) (a : HomogeneousSymbol X E V V m) :
    (c • a).adjoint = star c • a.adjoint := by
  ext1; funext p; simp [map_smulₛₗ ContinuousLinearMap.adjoint]

private lemma adjoint_fderiv_comm (a : HomogeneousSymbol X E V V m) {x : X} {ξ : E}
    (hξ : ξ ≠ 0) (q : X × E) :
    ContinuousLinearMap.adjoint (fderiv ℝ a.coefficient (x, ξ) q) =
      fderiv ℝ a.adjoint.coefficient (x, ξ) q := by
  have hd := ContinuousLinearMap.adjointRealCLM.hasFDerivAt.comp (x, ξ)
    (a.differentiableAt_coefficient (p := (x, ξ)) hξ).hasFDerivAt
  have hcomp : a.adjoint.coefficient = ContinuousLinearMap.adjointRealCLM ∘ a.coefficient := by
    funext p; simp
  rw [← hcomp] at hd; rw [hd.fderiv]; simp

/-- A homogeneous symbol `a` on a complex Hilbert space `V` is *self-adjoint* if `a.adjoint = a`. -/
def IsSelfAdjoint (a : HomogeneousSymbol X E V V m) : Prop := a.adjoint = a

/-- Definitional unfolding of `IsSelfAdjoint`. -/
lemma isSelfAdjoint_def (a : HomogeneousSymbol X E V V m) :
    a.IsSelfAdjoint ↔ a.adjoint = a := Iff.rfl

/-- Pointwise characterization of self-adjoint homogeneous symbols. -/
@[grind =] theorem isSelfAdjoint_iff {a : HomogeneousSymbol X E V V m} : a.IsSelfAdjoint ↔
    ∀ p : X × E, ContinuousLinearMap.adjoint (a.coefficient p) = a.coefficient p := by
  rw [isSelfAdjoint_def, HomogeneousSymbol.ext_iff, funext_iff]; simp

/-- The adjoint of a self-adjoint homogeneous symbol equals itself. -/
theorem IsSelfAdjoint.adjoint_eq {a : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint) :
    a.adjoint = a := ha

/-- A homogeneous symbol `a` on `V` is *skew-adjoint* if `a.adjoint = -a`. -/
def IsSkewAdjoint (a : HomogeneousSymbol X E V V m) : Prop := a.adjoint = -a

/-- Definitional unfolding of `IsSkewAdjoint`. -/
lemma isSkewAdjoint_def (a : HomogeneousSymbol X E V V m) :
    a.IsSkewAdjoint ↔ a.adjoint = -a := Iff.rfl

/-- Pointwise characterization of skew-adjoint homogeneous symbols. -/
@[grind =] theorem isSkewAdjoint_iff {a : HomogeneousSymbol X E V V m} : a.IsSkewAdjoint ↔
    ∀ p : X × E, ContinuousLinearMap.adjoint (a.coefficient p) = -a.coefficient p := by
  rw [isSkewAdjoint_def, HomogeneousSymbol.ext_iff, funext_iff]; simp

/-- The adjoint of a skew-adjoint homogeneous symbol equals its negation. -/
theorem IsSkewAdjoint.adjoint_eq {a : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint) :
    a.adjoint = -a := ha

/-- **Quadratic characterization of self-adjoint symbols**: `Im ⟪a(x, ξ) v, v⟫ = 0`. -/
theorem isSelfAdjoint_iff_im_inner_eq_zero {a : HomogeneousSymbol X E V V m} : a.IsSelfAdjoint ↔
    ∀ (x : X) (ξ : E) (v : V), (⟪a.coefficient (x, ξ) v, v⟫_ℂ).im = 0 := by
  rw [isSelfAdjoint_iff, Prod.forall]
  exact forall₂_congr fun x ξ ↦ clm_adjoint_eq_self_iff (a.coefficient (x, ξ))

/-- **Quadratic characterization of skew-adjoint symbols**: `Re ⟪a(x, ξ) v, v⟫ = 0`. -/
theorem isSkewAdjoint_iff_re_inner_eq_zero {a : HomogeneousSymbol X E V V m} : a.IsSkewAdjoint ↔
    ∀ (x : X) (ξ : E) (v : V), (⟪a.coefficient (x, ξ) v, v⟫_ℂ).re = 0 := by
  rw [isSkewAdjoint_iff, Prod.forall]
  exact forall₂_congr fun x ξ ↦ clm_adjoint_eq_neg_iff (a.coefficient (x, ξ))

/-- Scalar multiplication by `Complex.I` carries self-adjoint symbols to skew-adjoint symbols. -/
@[simp] theorem isSkewAdjoint_I_smul_iff {a : HomogeneousSymbol X E V V m} :
    (Complex.I • a).IsSkewAdjoint ↔ a.IsSelfAdjoint := by
  rw [isSkewAdjoint_def, isSelfAdjoint_def, adjoint_smul_symbol, Complex.star_def, Complex.conj_I,
    neg_smul, neg_inj]
  exact ⟨fun h ↦ by simpa [smul_smul] using congrArg ((-Complex.I) • ·) h,
    fun h ↦ by rw [h]⟩

/-- Scalar multiplication by `Complex.I` carries skew-adjoint symbols to self-adjoint symbols. -/
@[simp] theorem isSelfAdjoint_I_smul_iff {a : HomogeneousSymbol X E V V m} :
    (Complex.I • a).IsSelfAdjoint ↔ a.IsSkewAdjoint := by
  rw [isSelfAdjoint_def, isSkewAdjoint_def, adjoint_smul_symbol, Complex.star_def, Complex.conj_I,
    neg_smul]
  exact ⟨fun h ↦ by simpa [smul_smul] using congrArg (Complex.I • ·) h,
    fun h ↦ by rw [h, smul_neg, neg_neg]⟩

/-- The zero homogeneous symbol is self-adjoint. -/
@[simp] theorem isSelfAdjoint_zero : (0 : HomogeneousSymbol X E V V m).IsSelfAdjoint := adjoint_zero

/-- The zero homogeneous symbol is skew-adjoint. -/
@[simp] theorem isSkewAdjoint_zero : (0 : HomogeneousSymbol X E V V m).IsSkewAdjoint := by
  rw [isSkewAdjoint_def, adjoint_zero, neg_zero]

variable (X E V) in
/-- The degree-zero identity homogeneous symbol is self-adjoint. -/
@[simp] theorem isSelfAdjoint_id : (id X E V).IsSelfAdjoint := adjoint_id X E V

variable (X E V) in
/-- Non-tautology witness for `IsSelfAdjoint`: on nontrivial spaces `E` and `V`, the purely
imaginary degree-zero symbol `Complex.I • id X E V` is not self-adjoint. -/
theorem not_isSelfAdjoint_I_smul_id [Nontrivial E] [Nontrivial V] :
    ¬(Complex.I • id X E V).IsSelfAdjoint := by
  rw [isSelfAdjoint_I_smul_iff, isSkewAdjoint_iff_re_inner_eq_zero]
  intro h
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hval := h 0 ξ v
  rw [coefficient_id hξ, ContinuousLinearMap.id_apply, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq (𝕜 := ℂ)] at hval
  exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hval))

/-- Sums of self-adjoint homogeneous symbols are self-adjoint. -/
theorem IsSelfAdjoint.add {a b : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint)
    (hb : b.IsSelfAdjoint) : (a + b).IsSelfAdjoint := by
  rw [isSelfAdjoint_def, adjoint_add, ha.adjoint_eq, hb.adjoint_eq]

/-- Negation preserves self-adjointness of homogeneous symbols. -/
theorem IsSelfAdjoint.neg {a : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint) :
    (-a).IsSelfAdjoint := by rw [isSelfAdjoint_def, adjoint_neg, ha.adjoint_eq]

/-- Differences of self-adjoint homogeneous symbols are self-adjoint. -/
theorem IsSelfAdjoint.sub {a b : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint)
    (hb : b.IsSelfAdjoint) : (a - b).IsSelfAdjoint := by
  rw [isSelfAdjoint_def, adjoint_sub, ha.adjoint_eq, hb.adjoint_eq]

/-- Real scalar multiplication preserves self-adjointness of homogeneous symbols. -/
theorem IsSelfAdjoint.real_smul {a : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint) (r : ℝ) :
    (r • a).IsSelfAdjoint := by
  rw [show r • a = (r : ℂ) • a by ext1; funext p; ext v; rfl, isSelfAdjoint_def,
    adjoint_smul_symbol, Complex.star_def, Complex.conj_ofReal, ha.adjoint_eq]

/-- Degree casting preserves self-adjointness of homogeneous symbols. -/
theorem IsSelfAdjoint.castDegree {a : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint)
    (h : m = m') : (a.castDegree h).IsSelfAdjoint := by
  rw [isSelfAdjoint_def, adjoint_castDegree, ha.adjoint_eq]

/-- Sums of skew-adjoint homogeneous symbols are skew-adjoint. -/
theorem IsSkewAdjoint.add {a b : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint)
    (hb : b.IsSkewAdjoint) : (a + b).IsSkewAdjoint := by
  rw [isSkewAdjoint_def, adjoint_add, ha.adjoint_eq, hb.adjoint_eq, neg_add]

/-- Negation preserves skew-adjointness of homogeneous symbols. -/
theorem IsSkewAdjoint.neg {a : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint) :
    (-a).IsSkewAdjoint := by rw [isSkewAdjoint_def, adjoint_neg, ha.adjoint_eq]

/-- Differences of skew-adjoint homogeneous symbols are skew-adjoint. -/
theorem IsSkewAdjoint.sub {a b : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint)
    (hb : b.IsSkewAdjoint) : (a - b).IsSkewAdjoint := by
  rw [isSkewAdjoint_def, adjoint_sub, ha.adjoint_eq, hb.adjoint_eq, neg_sub_neg, neg_sub]

/-- Real scalar multiplication preserves skew-adjointness of homogeneous symbols. -/
theorem IsSkewAdjoint.real_smul {a : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint) (r : ℝ) :
    (r • a).IsSkewAdjoint := by
  rw [show r • a = (r : ℂ) • a by ext1; funext p; ext v; rfl, isSkewAdjoint_def,
    adjoint_smul_symbol, Complex.star_def, Complex.conj_ofReal, ha.adjoint_eq, smul_neg]

/-- Degree casting preserves skew-adjointness of homogeneous symbols. -/
theorem IsSkewAdjoint.castDegree {a : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint)
    (h : m = m') : (a.castDegree h).IsSkewAdjoint := by
  rw [isSkewAdjoint_def, adjoint_castDegree, ha.adjoint_eq, castDegree_neg]

/-- Directional spatial derivatives preserve self-adjointness. -/
theorem IsSelfAdjoint.spatialDeriv {a : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint)
    (h : X) : (a.spatialDeriv h).IsSelfAdjoint := ext_of_ne_zero fun _ _ hξ ↦ by
  rw [coefficient_adjoint, coefficient_spatialDeriv_eq_fderiv _ _,
    adjoint_fderiv_comm a hξ (h, 0), ha.adjoint_eq]

/-- Directional frequency derivatives preserve self-adjointness. -/
theorem IsSelfAdjoint.frequencyDeriv {a : HomogeneousSymbol X E V V m} (ha : a.IsSelfAdjoint)
    (w : E) : (a.frequencyDeriv w).IsSelfAdjoint := ext_of_ne_zero fun _ _ hξ ↦ by
  rw [coefficient_adjoint, coefficient_frequencyDeriv_eq_fderiv _ _ hξ,
    adjoint_fderiv_comm a hξ (0, w), ha.adjoint_eq]

/-- Directional spatial derivatives preserve skew-adjointness. -/
theorem IsSkewAdjoint.spatialDeriv {a : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint)
    (h : X) : (a.spatialDeriv h).IsSkewAdjoint := ext_of_ne_zero fun _ _ hξ ↦ by
  rw [coefficient_adjoint, coefficient_spatialDeriv_eq_fderiv _ _,
    adjoint_fderiv_comm a hξ (h, 0), ha.adjoint_eq,
    ← coefficient_spatialDeriv_eq_fderiv _ _, neg_spatialDeriv, coefficient_neg, Pi.neg_apply]

/-- Directional frequency derivatives preserve skew-adjointness. -/
theorem IsSkewAdjoint.frequencyDeriv {a : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint)
    (w : E) : (a.frequencyDeriv w).IsSkewAdjoint := ext_of_ne_zero fun _ _ hξ ↦ by
  rw [coefficient_adjoint, coefficient_frequencyDeriv_eq_fderiv _ _ hξ,
    adjoint_fderiv_comm a hξ (0, w), ha.adjoint_eq,
    ← coefficient_frequencyDeriv_eq_fderiv _ _ hξ, neg_frequencyDeriv, coefficient_neg,
    Pi.neg_apply]

/-- The commutator `a ∘ b - b ∘ a` of skew-adjoint symbols of degrees `m'` and `m` is
skew-adjoint of degree `m' + m`. -/
theorem IsSkewAdjoint.commutator_castDegree {a : HomogeneousSymbol X E V V m'}
    {b : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint) (hb : b.IsSkewAdjoint) :
    (a.comp b - (b.comp a).castDegree (add_comm m m')).IsSkewAdjoint :=
  isSkewAdjoint_iff.mpr fun p ↦ by
    simp [ContinuousLinearMap.adjoint_comp, isSkewAdjoint_iff.mp ha p, isSkewAdjoint_iff.mp hb p,
      neg_sub]

/-- The commutator `a ∘ b - b ∘ a` of same-degree skew-adjoint symbols is skew-adjoint. -/
theorem IsSkewAdjoint.commutator {a b : HomogeneousSymbol X E V V m} (ha : a.IsSkewAdjoint)
    (hb : b.IsSkewAdjoint) : (a.comp b - b.comp a).IsSkewAdjoint := by
  simpa using ha.commutator_castDegree hb
end AdjointCalculus

section AdvectionWitness
/-- Directional advection symbol `a_w(x, ξ) = i ⟪ξ, w⟫_ℝ id_V` (`0` at `ξ = 0`). -/
noncomputable def advectionSymbol (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (w : E) : HomogeneousSymbol X E V V 1 :=
  mk' (fun p ↦ (Complex.I * (⟪p.2, w⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ V) (by
      have hi : ContDiff ℝ ∞ fun p : X × E ↦ ⟪p.2, w⟫_ℝ :=
        contDiff_snd.inner ℝ contDiff_const
      refine (hi.contDiffOn.smul (contDiffOn_const (c := Complex.I • .id ℂ V))).congr
        fun p _ ↦ ?_
      ext v; let r := ⟪p.2, w⟫_ℝ
      have hr : r • (Complex.I • v) = ((r : ℂ) * Complex.I) • v := by
        change (r : ℂ) • (Complex.I • v) = _; rw [smul_smul]
      change (Complex.I * (r : ℂ)) • v = r • (Complex.I • v); rw [hr, mul_comm])
    (fun _ ξ _ t _ ↦ by
      ext v; simp only [real_inner_smul_left, Real.rpow_one, smul_apply,
        ContinuousLinearMap.id_apply, Complex.ofReal_mul]
      change (Complex.I * ((t : ℂ) * (⟪ξ, w⟫_ℝ : ℂ))) • v =
        (t : ℂ) • ((Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) • v); rw [smul_smul, mul_left_comm])
section AdvectionAPI
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- Coefficient of `advectionSymbol X V w` at nonzero frequency `ξ ≠ 0`. -/
@[simp, grind =] theorem coefficient_advectionSymbol_of_ne_zero (w : E) (x : X) {ξ : E}
    (hξ : ξ ≠ 0) : (advectionSymbol X V w).coefficient (x, ξ) =
      (Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) • .id ℂ V := coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Pointwise evaluation of `advectionSymbol X V w` on `v : V`. -/
@[simp] theorem coefficient_advectionSymbol_apply (w : E) (x : X) (ξ : E) (v : V) :
    (advectionSymbol X V w).coefficient (x, ξ) v =
      (Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) • v := by by_cases hξ : ξ = 0 <;> simp [hξ]

/-- For any `w ≠ 0` on a nontrivial space `V`, `advectionSymbol X V w` is nonzero. -/
theorem advectionSymbol_ne_zero [Nontrivial V] {w : E} (hw : w ≠ 0) :
    advectionSymbol X V w ≠ 0 := by
  intro h0; obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have heval := DFunLike.congr_fun (congrFun (congrArg coefficient h0) (0, w)) v
  simp only [coefficient_advectionSymbol_apply, coefficient_zero, Pi.zero_apply, zero_apply,
    real_inner_self_eq_norm_sq] at heval
  have hsc : Complex.I * ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))
  exact hv ((smul_eq_zero.mp heval).resolve_left hsc)
end AdvectionAPI
section AdvectionHilbert
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]
/-- For every direction `w ∈ E`, `advectionSymbol X V w` is skew-adjoint. -/
theorem isSkewAdjoint_advectionSymbol (w : E) : (advectionSymbol X V w).IsSkewAdjoint := by
  rw [isSkewAdjoint_iff]; rintro ⟨x, ξ⟩
  by_cases hξ : ξ = 0 <;>
    simp [hξ, map_smulₛₗ ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_id, neg_smul]

variable (E) in
/-- The radial symbol `normRpow X E V m` is self-adjoint for every degree `m ∈ ℝ`. -/
theorem isSelfAdjoint_normRpow (m : ℝ) : (normRpow X E V m).IsSelfAdjoint := by
  rw [isSelfAdjoint_iff]; rintro ⟨x, ξ⟩; rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hcoe : ‖ξ‖ ^ m • ContinuousLinearMap.id ℂ V =
        ((‖ξ‖ ^ m : ℝ) : ℂ) • .id ℂ V := by ext v; rfl
    rw [coefficient_normRpow_of_ne_zero X V m hξ, hcoe, map_smulₛₗ ContinuousLinearMap.adjoint,
      ContinuousLinearMap.adjoint_id, Complex.conj_ofReal]

variable (E) in
/-- The radial dissipative symbol `-normRpow X E V 1` is self-adjoint of degree `1`. -/
theorem isSelfAdjoint_neg_normRpow : (-normRpow X E V 1).IsSelfAdjoint :=
  (isSelfAdjoint_normRpow X E V 1).neg

variable (E) in
/-- On nontrivial spaces `E` and `V`, `-normRpow X E V 1` is not skew-adjoint. -/
theorem not_isSkewAdjoint_neg_normRpow [Nontrivial E] [Nontrivial V] :
    ¬(-normRpow X E V 1).IsSkewAdjoint := by
  rw [isSkewAdjoint_iff_re_inner_eq_zero]; intro h
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E); obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hval := h 0 ξ v
  have happ : (-normRpow X E V 1).coefficient (0, ξ) v = -((‖ξ‖ : ℂ) • v) := by
    rw [coefficient_neg, Pi.neg_apply, neg_apply, coefficient_normRpow_of_ne_zero X V 1 hξ,
      Real.rpow_one, smul_apply, ContinuousLinearMap.id_apply]; rfl
  rw [happ, inner_neg_left, inner_smul_left, Complex.conj_ofReal, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq (𝕜 := ℂ)] at hval
  linarith [mul_pos (norm_pos_iff.mpr hξ) (pow_pos (norm_pos_iff.mpr hv) 2)]
end AdvectionHilbert
end AdvectionWitness

section Symmetrizer
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private lemma clm_isInvertible_and_norm_inverse_le (T : V →L[ℂ] V) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ (⟪T v, v⟫_ℂ).re) :
    T.IsInvertible ∧ ‖T.inverse‖ ≤ c⁻¹ := by
  have hnorm : ∀ v : V, ‖v‖ ≤ c⁻¹ * ‖T v‖ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [le_inv_mul_iff₀ hc]; refine (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp ?_
      exact (by ring : c * ‖v‖ * ‖v‖ = c * ‖v‖ ^ 2).trans_le
        ((hcoer v).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm (T v) v)))
  have hinj : Function.Injective (ContinuousLinearMap.adjoint T) := fun u w huw ↦ by
    have h0 : ContinuousLinearMap.adjoint T (u - w) = 0 := by rw [map_sub, huw, sub_self]
    have h1 := hcoer (u - w)
    rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re, h0,
      inner_zero_left, Complex.zero_re] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (sq_nonneg _))))
  obtain ⟨⟨u, rfl⟩, hle⟩ :=
    ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le
      (inv_nonneg.mpr hc.le) hnorm hinj
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at hle
  exact ⟨⟨ContinuousLinearEquiv.unitsEquiv ℂ V u, rfl⟩, hle⟩

/-- A degree-zero symbol `R` is a *Friedrichs–Kreiss hyperbolic symmetrizer* for `L₁` if `R` is
self-adjoint, coercive on compact sets away from `ξ = 0`, and `R ∘ L₁` is skew-adjoint. -/
def IsHyperbolicSymmetrizer (R : HomogeneousSymbol X E V V 0)
    (L₁ : HomogeneousSymbol X E V V 1) : Prop :=
  R.IsSelfAdjoint ∧ (∀ K : Set X, IsCompact K → ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ K, ∀ ξ : E, ξ ≠ 0 → ∀ v : V,
      c * ‖v‖ ^ 2 ≤ (⟪R.coefficient (x, ξ) v, v⟫_ℂ).re) ∧ (R.comp L₁).IsSkewAdjoint

/-- Definitional unfolding of `IsHyperbolicSymmetrizer`. -/
lemma isHyperbolicSymmetrizer_def (R : HomogeneousSymbol X E V V 0)
    (L₁ : HomogeneousSymbol X E V V 1) : IsHyperbolicSymmetrizer R L₁ ↔ R.IsSelfAdjoint ∧
      (∀ K : Set X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : E, ξ ≠ 0 →
        ∀ v : V, c * ‖v‖ ^ 2 ≤ (⟪R.coefficient (x, ξ) v, v⟫_ℂ).re) ∧
      (R.comp L₁).IsSkewAdjoint := Iff.rfl

/-- Pointwise operator-equation characterization of `IsHyperbolicSymmetrizer`:
`R(x, ξ) L₁(x, ξ) + L₁(x, ξ)† R(x, ξ) = 0`. -/
@[simp, grind =] theorem isHyperbolicSymmetrizer_iff {R : HomogeneousSymbol X E V V 0}
    {L₁ : HomogeneousSymbol X E V V 1} : IsHyperbolicSymmetrizer R L₁ ↔ R.IsSelfAdjoint ∧
      (∀ K : Set X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : E, ξ ≠ 0 →
        ∀ v : V, c * ‖v‖ ^ 2 ≤ (⟪R.coefficient (x, ξ) v, v⟫_ℂ).re) ∧
      ∀ (x : X) (ξ : E), (R.coefficient (x, ξ)).comp (L₁.coefficient (x, ξ)) +
        (ContinuousLinearMap.adjoint (L₁.coefficient (x, ξ))).comp
          (R.coefficient (x, ξ)) = 0 := by
  rw [isHyperbolicSymmetrizer_def]; refine and_congr_right fun hR ↦ and_congr_right fun _ ↦ ?_
  rw [isSkewAdjoint_iff, Prod.forall]; exact forall₂_congr fun x ξ ↦ by
    rw [coefficient_comp, ContinuousLinearMap.adjoint_comp, isSelfAdjoint_iff.mp hR (x, ξ),
      eq_neg_iff_add_eq_zero, add_comm]

/-- Non-tautology witness for `IsHyperbolicSymmetrizer`: on nontrivial spaces `E` and `V`, the
zero degree-zero symbol is not a Friedrichs–Kreiss symmetrizer for any degree-one symbol `L₁`. -/
theorem not_isHyperbolicSymmetrizer_zero [Nontrivial E] [Nontrivial V]
    (L₁ : HomogeneousSymbol X E V V 1) :
    ¬IsHyperbolicSymmetrizer (0 : HomogeneousSymbol X E V V 0) L₁ := by
  rintro ⟨-, hcoer, -⟩
  obtain ⟨c, hc, hbound⟩ := hcoer {0} isCompact_singleton
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := hbound 0 (mem_singleton 0) ξ hξ v
  simp only [coefficient_zero, Pi.zero_apply, zero_apply, inner_zero_left, Complex.zero_re] at h1
  linarith [mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)]

/-- A degree-one symbol `L₁` is *symmetrizable hyperbolic* if it has a symmetrizer `R`. -/
def IsSymmetrizableHyperbolic (L₁ : HomogeneousSymbol X E V V 1) : Prop :=
  ∃ R : HomogeneousSymbol X E V V 0, IsHyperbolicSymmetrizer R L₁

/-- Characterization of `IsSymmetrizableHyperbolic` by existence of a symmetrizer. -/
@[simp, grind =] theorem isSymmetrizableHyperbolic_iff {L₁ : HomogeneousSymbol X E V V 1} :
    L₁.IsSymmetrizableHyperbolic ↔ ∃ R, IsHyperbolicSymmetrizer R L₁ := Iff.rfl

/-- **Automatic invertibility and uniform inverse norm bound**: on every compact `K ⊆ X`,
`∃ c > 0` with `R(x, ξ)` invertible and `‖R(x, ξ)⁻¹‖ ≤ c⁻¹` on `K`. -/
theorem IsHyperbolicSymmetrizer.exists_isInvertible_and_norm_inverse_le
    {R : HomogeneousSymbol X E V V 0} {L₁ : HomogeneousSymbol X E V V 1}
    (h : IsHyperbolicSymmetrizer R L₁) {K : Set X} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : E, ξ ≠ 0 →
      (R.coefficient (x, ξ)).IsInvertible ∧
        ‖(R.coefficient (x, ξ)).inverse‖ ≤ c⁻¹ := by
  obtain ⟨c, hc, hcoer⟩ := h.2.1 K hK
  exact ⟨c, hc, fun x hx ξ hξ ↦
    clm_isInvertible_and_norm_inverse_le _ hc (hcoer x hx ξ hξ)⟩

/-- **Automatic ellipticity**: every Friedrichs–Kreiss hyperbolic symmetrizer `R` is elliptic. -/
theorem IsHyperbolicSymmetrizer.isElliptic {R : HomogeneousSymbol X E V V 0}
    {L₁ : HomogeneousSymbol X E V V 1} (h : IsHyperbolicSymmetrizer R L₁) : R.IsElliptic :=
  isElliptic_iff.mpr fun x ξ hξ ↦
    let ⟨_, _, hinv⟩ := h.exists_isInvertible_and_norm_inverse_le (isCompact_singleton (x := x))
    (hinv x (mem_singleton x) ξ hξ).1

/-- Every skew-adjoint homogeneous symbol `L₁` of degree `1` is symmetrized by `id X E V`. -/
theorem IsSkewAdjoint.isHyperbolicSymmetrizer_id {L₁ : HomogeneousSymbol X E V V 1}
    (hL : L₁.IsSkewAdjoint) : IsHyperbolicSymmetrizer (id X E V) L₁ := by
  refine ⟨isSelfAdjoint_id X E V, fun _ _ ↦ ⟨1, one_pos, fun _ _ _ hξ v ↦ ?_⟩, ?_⟩
  · rw [coefficient_id hξ, ContinuousLinearMap.id_apply, one_mul,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  · rw [id_comp]; exact hL.castDegree (zero_add 1).symm

/-- Every skew-adjoint homogeneous symbol `L₁` of degree `1` is symmetrizable hyperbolic. -/
theorem IsSkewAdjoint.isSymmetrizableHyperbolic {L₁ : HomogeneousSymbol X E V V 1}
    (hL : L₁.IsSkewAdjoint) : L₁.IsSymmetrizableHyperbolic :=
  ⟨id X E V, hL.isHyperbolicSymmetrizer_id⟩

/-- **Convex-cone stability**: if `R₁` and `R₂` symmetrize `L₁` and `α > 0`, `β ≥ 0`, then
`α • R₁ + β • R₂` symmetrizes `L₁`. -/
theorem IsHyperbolicSymmetrizer.combo {R₁ R₂ : HomogeneousSymbol X E V V 0}
    {L₁ : HomogeneousSymbol X E V V 1} (h₁ : IsHyperbolicSymmetrizer R₁ L₁)
    (h₂ : IsHyperbolicSymmetrizer R₂ L₁) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    IsHyperbolicSymmetrizer (α • R₁ + β • R₂) L₁ := by
  refine ⟨(h₁.1.real_smul α).add (h₂.1.real_smul β), fun K hK ↦ ?_, ?_⟩
  · obtain ⟨c₁, hc₁, hco₁⟩ := h₁.2.1 K hK
    obtain ⟨c₂, hc₂, hco₂⟩ := h₂.2.1 K hK
    refine ⟨α * c₁ + β * c₂, by positivity, fun x hx ξ hξ v ↦ ?_⟩
    have ha : (α • R₁).coefficient (x, ξ) v = (α : ℂ) • R₁.coefficient (x, ξ) v := rfl
    have hb : (β • R₂).coefficient (x, ξ) v = (β : ℂ) • R₂.coefficient (x, ξ) v := rfl
    rw [coefficient_add, Pi.add_apply, add_apply, ha, hb, inner_add_left, inner_smul_left,
      inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hco₁ x hx ξ hξ v) hα.le)
      (mul_le_mul_of_nonneg_left (hco₂ x hx ξ hξ v) hβ)
  · have hlin :
        (α • R₁ + β • R₂).comp L₁ = α • R₁.comp L₁ + β • R₂.comp L₁ := by
      ext1; funext p; ext v; simp
    rw [hlin]; exact (h₁.2.2.real_smul α).add (h₂.2.2.real_smul β)

/-- **Purely imaginary spectral necessity**: if `L₁` is symmetrizable hyperbolic and `v ≠ 0`
satisfies `L₁(x, ξ) v = μ • v` (`ξ ≠ 0`), then `μ.re = 0`. -/
theorem IsSymmetrizableHyperbolic.re_eigenvalue_eq_zero {L₁ : HomogeneousSymbol X E V V 1}
    (hL : L₁.IsSymmetrizableHyperbolic) {x : X} {ξ : E} (hξ : ξ ≠ 0) {v : V} (hv : v ≠ 0)
    {μ : ℂ} (heig : L₁.coefficient (x, ξ) v = μ • v) : μ.re = 0 := by
  obtain ⟨R, hR⟩ := hL; obtain ⟨c, hc, hcoer⟩ := hR.2.1 {x} (isCompact_singleton (x := x))
  have hpos : 0 < (⟪R.coefficient (x, ξ) v, v⟫_ℂ).re :=
    lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2))
      (hcoer x (mem_singleton x) ξ hξ v)
  have hskew := isSkewAdjoint_iff_re_inner_eq_zero.mp hR.2.2 x ξ v
  have himR := isSelfAdjoint_iff_im_inner_eq_zero.mp hR.1 x ξ v
  rw [coefficient_comp, ContinuousLinearMap.comp_apply, heig, map_smul, inner_smul_left,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, himR, mul_zero, sub_zero] at hskew
  exact (mul_eq_zero.mp hskew).resolve_right hpos.ne'
end Symmetrizer

section JordanObstruction
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
variable (X E) in
/-- The `2 × 2` Lax–Mizohata nilpotent Jordan-block homogeneous symbol of degree `1` on
`EuclideanSpace ℂ (Fin 2)` sending `(v₀, v₁) ↦ (i ‖ξ‖ v₁, 0)` (`0` at `ξ = 0`). -/
noncomputable def jordanNilpotentSymbol :
    HomogeneousSymbol X E (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1 :=
  (Complex.I • InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) • normRpow X E (EuclideanSpace ℂ (Fin 2)) 1

variable (X E) in
/-- Definitional unfolding of `jordanNilpotentSymbol`. -/
lemma jordanNilpotentSymbol_def : jordanNilpotentSymbol X E =
    (Complex.I • InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) •
      normRpow X E (EuclideanSpace ℂ (Fin 2)) 1 := by rfl

/-- Pointwise evaluation of `jordanNilpotentSymbol X E` on `v : EuclideanSpace ℂ (Fin 2)`. -/
@[simp, grind =] theorem coefficient_jordanNilpotentSymbol_apply (x : X) (ξ : E)
    (v : EuclideanSpace ℂ (Fin 2)) : (jordanNilpotentSymbol X E).coefficient (x, ξ) v =
      EuclideanSpace.single 0 (Complex.I * (‖ξ‖ : ℂ) * v 1) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · ext i; fin_cases i <;> simp
  · rw [jordanNilpotentSymbol_def]; ext i; fin_cases i <;>
      simp [hξ, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
        Complex.real_smul, mul_assoc, mul_left_comm]

variable (X E) in
/-- The Lax–Mizohata Jordan-block symbol satisfies `N₁ ∘ N₁ = 0`. -/
@[simp] theorem jordanNilpotentSymbol_comp_self :
    (jordanNilpotentSymbol X E).comp (jordanNilpotentSymbol X E) = 0 := by
  ext1; funext ⟨x, ξ⟩; ext v i; simp [PiLp.single_apply]

/-- Every eigenvalue of `jordanNilpotentSymbol X E` at any `(x, ξ)` is `0 ∈ i ℝ`. -/
theorem eigenvalue_jordanNilpotentSymbol_eq_zero {x : X} {ξ : E}
    {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) {μ : ℂ}
    (heig : (jordanNilpotentSymbol X E).coefficient (x, ξ) v = μ • v) : μ = 0 := by
  have hsq : ((jordanNilpotentSymbol X E).comp (jordanNilpotentSymbol X E)).coefficient (x, ξ) v =
      (μ ^ 2) • v := by
    rw [coefficient_comp, ContinuousLinearMap.comp_apply, heig, map_smul, heig, smul_smul, sq]
  rw [jordanNilpotentSymbol_comp_self, coefficient_zero, Pi.zero_apply, zero_apply,
    eq_comm, smul_eq_zero] at hsq
  exact sq_eq_zero_iff.mp (hsq.resolve_right hv)

variable (X E) in
/-- **Lax–Mizohata Jordan-block obstruction**: over nontrivial `E`, `jordanNilpotentSymbol X E`
has eigenvalue `0` everywhere yet is *not* symmetrizable hyperbolic. -/
theorem not_isSymmetrizableHyperbolic_jordanNilpotentSymbol [Nontrivial E] :
    ¬(jordanNilpotentSymbol X E).IsSymmetrizableHyperbolic := by
  rintro ⟨R, hR⟩; obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
  obtain ⟨c, hc, hcoer⟩ := hR.2.1 {0} (isCompact_singleton (x := (0 : X)))
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hpos : 0 < (⟪R.coefficient (0, ξ₀) e₀, e₀⟫_ℂ).re := by
    have h1 := hcoer 0 (mem_singleton 0) ξ₀ hξ₀ e₀
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0, one_pow, mul_one] at h1
    exact lt_of_lt_of_le hc h1
  let N₀ := (jordanNilpotentSymbol X E).coefficient (0, ξ₀)
  have hpair : ⟪((R.coefficient (0, ξ₀)).comp N₀ +
      (ContinuousLinearMap.adjoint N₀).comp
        (R.coefficient (0, ξ₀))) e₀, e₁⟫_ℂ = 0 := by
    rw [DFunLike.congr_fun ((isHyperbolicSymmetrizer_iff.mp hR).2.2 0 ξ₀) e₀, zero_apply,
      inner_zero_left]
  have he₀ : N₀ e₀ = 0 := by ext i; fin_cases i <;> simp [N₀, e₀]
  have he₁ : N₀ e₁ = (Complex.I * (‖ξ₀‖ : ℂ)) • e₀ := by
    ext i; fin_cases i <;> simp [N₀, e₀, e₁]
  rw [add_apply, ContinuousLinearMap.comp_apply, he₀, map_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, he₁,
    inner_smul_right] at hpair
  have hsc : Complex.I * (‖ξ₀‖ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ₀))
  rw [(mul_eq_zero.mp hpair).resolve_left hsc, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
end JordanObstruction

section ScalarSymbols
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {d : ℝ}

/-- Complex scalar value `a(x, ξ)(1)` of a scalar symbol `a : HomogeneousSymbol X E ℂ ℂ d`. -/
def scalarValue (a : HomogeneousSymbol X E ℂ ℂ d) (x : X) (ξ : E) : ℂ :=
  a.coefficient (x, ξ) 1

/-- Definitional unfolding of `scalarValue`. -/
lemma scalarValue_def (a : HomogeneousSymbol X E ℂ ℂ d) (x : X) (ξ : E) :
    scalarValue a x ξ = a.coefficient (x, ξ) 1 := by rfl

/-- Real part `Re(a(x, ξ)(1))` of a scalar symbol `a : HomogeneousSymbol X E ℂ ℂ d`. -/
def realScalarValue (a : HomogeneousSymbol X E ℂ ℂ d) (x : X) (ξ : E) : ℝ :=
  (a.coefficient (x, ξ) 1).re

/-- Definitional unfolding of `realScalarValue`. -/
lemma realScalarValue_def (a : HomogeneousSymbol X E ℂ ℂ d) (x : X) (ξ : E) :
    realScalarValue a x ξ = (a.coefficient (x, ξ) 1).re := by rfl

/-- Every scalar homogeneous symbol has scalar value `0` at the zero covector `ξ = 0`. -/
@[simp, grind =] theorem scalarValue_zero_covector (a : HomogeneousSymbol X E ℂ ℂ d) (x : X) :
    scalarValue a x 0 = 0 := by simp [scalarValue_def]

/-- Every scalar homogeneous symbol has real scalar value `0` at the zero covector `ξ = 0`. -/
@[simp, grind =] theorem realScalarValue_zero_covector (a : HomogeneousSymbol X E ℂ ℂ d)
    (x : X) : realScalarValue a x 0 = 0 := by simp [realScalarValue_def]

/-- Every scalar homogeneous symbol acts on `ℂ` as multiplication by `scalarValue a x ξ`. -/
theorem coefficient_eq_scalarValue_smul_id (a : HomogeneousSymbol X E ℂ ℂ d) (x : X) (ξ : E) :
    a.coefficient (x, ξ) = scalarValue a x ξ • ContinuousLinearMap.id ℂ ℂ := by
  ext; simp [scalarValue_def]

/-- For a self-adjoint scalar symbol `a`, `(scalarValue a x ξ).im = 0`. -/
theorem IsSelfAdjoint.im_scalarValue_eq_zero {a : HomogeneousSymbol X E ℂ ℂ d}
    (ha : a.IsSelfAdjoint) (x : X) (ξ : E) : (scalarValue a x ξ).im = 0 := by
  simpa [scalarValue_def] using isSelfAdjoint_iff_im_inner_eq_zero.mp ha x ξ 1

/-- For a self-adjoint scalar symbol `a`, `scalarValue a x ξ = realScalarValue a x ξ`. -/
theorem IsSelfAdjoint.scalarValue_eq_realScalarValue {a : HomogeneousSymbol X E ℂ ℂ d}
    (ha : a.IsSelfAdjoint) (x : X) (ξ : E) : scalarValue a x ξ = (realScalarValue a x ξ : ℂ) :=
  Complex.ext rfl (by simp [ha.im_scalarValue_eq_zero x ξ])

/-- For a self-adjoint scalar symbol `a`, `conj (scalarValue a x ξ) = scalarValue a x ξ`. -/
theorem IsSelfAdjoint.conj_scalarValue {a : HomogeneousSymbol X E ℂ ℂ d}
    (ha : a.IsSelfAdjoint) (x : X) (ξ : E) : conj (scalarValue a x ξ) = scalarValue a x ξ :=
  Complex.conj_eq_iff_im.mpr (ha.im_scalarValue_eq_zero x ξ)

private lemma contDiffOn_scalarValue (a : HomogeneousSymbol X E ℂ ℂ d) :
    ContDiffOn ℝ ∞ (fun p : X × E ↦ scalarValue a p.1 p.2) {p | p.2 ≠ 0} :=
  ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).contDiff.comp_contDiffOn
    a.contDiffOn_coefficient
end ScalarSymbols

section LagrangeHelpers
variable {X E W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma contDiffOn_complex_smul_clm {U : Set (X × E)} {c : X × E → ℂ}
    {f : X × E → W →L[ℂ] W} (hc : ContDiffOn ℝ ∞ c U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun p ↦ c p • f p) U := by
  refine ((Complex.reCLM.contDiff.comp_contDiffOn hc).smul hf |>.add
    ((Complex.imCLM.contDiff.comp_contDiffOn hc).smul
      (hf.const_smul Complex.I))).congr fun p _ ↦ ?_
  ext v; have hre : ((c p).re : ℝ) • f p v = ((c p).re : ℂ) • f p v := rfl
  have him : ((c p).im : ℝ) • (Complex.I • f p v) = ((c p).im * Complex.I) • f p v := by
    change ((c p).im : ℂ) • (Complex.I • f p v) = _; rw [smul_smul]
  change c p • f p v = ((c p).re : ℝ) • f p v + ((c p).im : ℝ) • (Complex.I • f p v)
  rw [hre, him, ← add_smul, Complex.re_add_im]

private lemma contDiffOn_list_prod {U : Set (X × E)} (l : List (X × E → W →L[ℂ] W))
    (hl : ∀ f ∈ l, ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun p ↦ (l.map fun f ↦ f p).prod) U := by
  induction l with
  | nil => exact contDiffOn_const
  | cons f fs ih =>
    let compR := (ContinuousLinearMap.compL ℂ W W W).bilinearRestrictScalars ℝ
    exact ((compR.contDiff.comp_contDiffOn (hl f List.mem_cons_self)).clm_apply
      (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))).congr fun _ _ ↦ rfl

private lemma list_ofFn_prod_eq_aeval {m : ℕ} (T : W →L[ℂ] W) (z : Fin m → ℂ) :
    (List.ofFn fun j : Fin m ↦ T - z j • .id ℂ W).prod =
      aeval T (∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))) := by
  induction m with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, map_mul, ← ih]
    simp [Algebra.algebraMap_eq_smul_one, ← ContinuousLinearMap.one_def]

private lemma list_finRange_filter_prod_eq_aeval {m : ℕ} (T : W →L[ℂ] W) (z : Fin m → ℂ)
    (k : Fin m) : (((List.finRange m).filter (· ≠ k)).map fun j ↦
      (z k - z j)⁻¹ • (T - z j • .id ℂ W)).prod =
        aeval T (Lagrange.basis Finset.univ z k) := by
  let g : Fin m → ℂ[X] := fun j ↦ Lagrange.basisDivisor (z k) (z j)
  have h1 : (((List.finRange m).filter (· ≠ k)).map fun j ↦
      (z k - z j)⁻¹ • (T - z j • .id ℂ W)) =
      (((List.finRange m).filter (· ≠ k)).map g).map (aeval T) := by
    rw [List.map_map]; exact List.map_congr_left fun j _ ↦ by
      simp [g, Lagrange.basisDivisor, Algebra.algebraMap_eq_smul_one,
        ← ContinuousLinearMap.one_def]
  have hset : ((List.finRange m).filter (· ≠ k)).toFinset = Finset.univ.erase k := by
    ext j; simp [Finset.mem_erase]
  rw [h1, ← map_list_prod, Lagrange.basis, ← hset,
    List.prod_toFinset g ((List.nodup_finRange m).filter _)]

private lemma x_sub_c_mul_lagrange_basis {m : ℕ} (z : Fin m → ℂ) (k : Fin m) :
    (Polynomial.X - Polynomial.C (z k)) * Lagrange.basis Finset.univ z k =
      Polynomial.C (Lagrange.nodalWeight Finset.univ z k) *
        ∏ j : Fin m, (Polynomial.X - Polynomial.C (z j)) := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ k),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ k),
    mul_left_comm, ← Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ k), Lagrange.nodal_eq]
end LagrangeHelpers

section StrictlyHyperbolicDefs
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A degree-one symbol `A` on `V` is *strictly hyperbolic with characteristic root symbols*
`lam` (`m ≥ 1`) if each `lam k` is self-adjoint, the roots are distinct for `ξ ≠ 0`, and
`∏_{j=1}^m (A(x, ξ) - λ_j(x, ξ) id_V) = 0` for `ξ ≠ 0`. -/
def IsStrictlyHyperbolicWith (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) : Prop :=
  0 < m ∧ (∀ k : Fin m, (lam k).IsSelfAdjoint) ∧
    (∀ (x : X) (ξ : E), ξ ≠ 0 → Function.Injective fun k ↦ scalarValue (lam k) x ξ) ∧
    ∀ (x : X) (ξ : E), ξ ≠ 0 → (List.ofFn fun j : Fin m ↦
      A.coefficient (x, ξ) - scalarValue (lam j) x ξ • ContinuousLinearMap.id ℂ V).prod = 0

/-- Definitional unfolding of `IsStrictlyHyperbolicWith`. -/
lemma isStrictlyHyperbolicWith_def (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) : A.IsStrictlyHyperbolicWith lam ↔
      0 < m ∧ (∀ k : Fin m, (lam k).IsSelfAdjoint) ∧
        (∀ (x : X) (ξ : E), ξ ≠ 0 →
          Function.Injective fun k ↦ scalarValue (lam k) x ξ) ∧
        ∀ (x : X) (ξ : E), ξ ≠ 0 → (List.ofFn fun j : Fin m ↦
          A.coefficient (x, ξ) - scalarValue (lam j) x ξ • .id ℂ V).prod = 0 := Iff.rfl

/-- Polynomial `aeval` characterization of `IsStrictlyHyperbolicWith`. -/
@[simp, grind =] theorem isStrictlyHyperbolicWith_iff_aeval {A : HomogeneousSymbol X E V V 1}
    {m : ℕ} {lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1} : A.IsStrictlyHyperbolicWith lam ↔
      0 < m ∧ (∀ k : Fin m, (lam k).IsSelfAdjoint) ∧
        (∀ (x : X) (ξ : E), ξ ≠ 0 →
          Function.Injective fun k ↦ scalarValue (lam k) x ξ) ∧
        ∀ (x : X) (ξ : E), ξ ≠ 0 → aeval (A.coefficient (x, ξ))
          (∏ j : Fin m, (Polynomial.X - Polynomial.C (scalarValue (lam j) x ξ))) = 0 := by
  rw [isStrictlyHyperbolicWith_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₃_congr fun _ _ _ ↦ by rw [list_ofFn_prod_eq_aeval]

/-- The *`k`-th Lagrange spectral projector symbol* `P_k` of degree `0` associated to a strictly
hyperbolic principal symbol `A` with characteristic root symbols `lam`. -/
noncomputable def lagrangeProjector (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (k : Fin m) : HomogeneousSymbol X E V V 0 :=
  mk' (fun p ↦ aeval (A.coefficient p)
      (Lagrange.basis Finset.univ (fun j : Fin m ↦ scalarValue (lam j) p.1 p.2) k)) (by
      let fac (j : Fin m) (p : X × E) : V →L[ℂ] V :=
        (scalarValue (lam k) p.1 p.2 - scalarValue (lam j) p.1 p.2)⁻¹ •
          (A.coefficient p - scalarValue (lam j) p.1 p.2 • .id ℂ V)
      refine (contDiffOn_list_prod (((List.finRange m).filter (· ≠ k)).map fac)
        fun f hf ↦ ?_).congr fun p _ ↦ by
          rw [← list_finRange_filter_prod_eq_aeval, List.map_map]; rfl
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
      have hjk : j ≠ k := of_decide_eq_true (List.mem_filter.mp hj).2
      have hsub := (contDiffOn_scalarValue (lam k)).sub (contDiffOn_scalarValue (lam j))
      refine contDiffOn_complex_smul_clm (fun p hp ↦
        (contDiffAt_inv ℝ (sub_ne_zero.mpr fun h ↦
          hjk.symm (hA.2.2.1 p.1 p.2 hp h))).comp_contDiffWithinAt p (hsub p hp))
        (A.contDiffOn_coefficient.sub
          (contDiffOn_complex_smul_clm (contDiffOn_scalarValue (lam j)) contDiffOn_const)))
    (fun x ξ _ t ht ↦ by
      rw [Real.rpow_zero, one_smul, ← list_finRange_filter_prod_eq_aeval,
        ← list_finRange_filter_prod_eq_aeval]; congr 1; refine List.map_congr_left fun j _ ↦ ?_
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hsc (i : Fin m) :
          scalarValue (lam i) x (t • ξ) = (t : ℂ) * scalarValue (lam i) x ξ := by
        simp [scalarValue_def, (lam i).homogeneous x ξ t ht, Complex.real_smul]
      have hAt : A.coefficient (x, t • ξ) = (t : ℂ) • A.coefficient (x, ξ) := by
        rw [A.homogeneous x ξ t ht, Real.rpow_one]; ext v; rfl
      dsimp only; rw [hsc k, hsc j, hAt, ← mul_sub, mul_inv]
      have hsub_t : (t : ℂ) • A.coefficient (x, ξ) -
          ((t : ℂ) * scalarValue (lam j) x ξ) • .id ℂ V =
          (t : ℂ) • (A.coefficient (x, ξ) - scalarValue (lam j) x ξ • .id ℂ V) := by
        rw [mul_smul, smul_sub]
      rw [hsub_t, smul_smul]; congr 1; set d := scalarValue (lam k) x ξ - scalarValue (lam j) x ξ
      calc (t : ℂ)⁻¹ * d⁻¹ * t = ((t : ℂ)⁻¹ * t) * d⁻¹ := by ring
        _ = d⁻¹ := by rw [inv_mul_cancel₀ ht0, one_mul])

/-- Coefficient of `lagrangeProjector A lam hA k` at nonzero frequency `ξ ≠ 0`. -/
@[simp, grind =] theorem coefficient_lagrangeProjector_of_ne_zero
    (A : HomogeneousSymbol X E V V 1) {m : ℕ} (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1)
    (hA : A.IsStrictlyHyperbolicWith lam) (k : Fin m) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (lagrangeProjector A lam hA k).coefficient (x, ξ) = aeval (A.coefficient (x, ξ))
      (Lagrange.basis Finset.univ (fun j : Fin m ↦ scalarValue (lam j) x ξ) k) :=
  coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Explicit ordered-product formula for `(lagrangeProjector A lam hA k)(x, ξ)` over `j ≠ k`. -/
theorem coefficient_lagrangeProjector_eq_list_prod (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (k : Fin m) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (lagrangeProjector A lam hA k).coefficient (x, ξ) =
      (((List.finRange m).filter (· ≠ k)).map fun j ↦
        (scalarValue (lam k) x ξ - scalarValue (lam j) x ξ)⁻¹ •
          (A.coefficient (x, ξ) - scalarValue (lam j) x ξ • .id ℂ V)).prod := by
  rw [coefficient_lagrangeProjector_of_ne_zero A lam hA k hξ,
    ← list_finRange_filter_prod_eq_aeval]

/-- **Left eigenprojector identity**: `A(x, ξ) ∘ P_k(x, ξ) = λ_k(x, ξ) • P_k(x, ξ)`. -/
theorem comp_lagrangeProjector (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (k : Fin m) (x : X) (ξ : E) :
    (A.coefficient (x, ξ)).comp ((lagrangeProjector A lam hA k).coefficient (x, ξ)) =
      scalarValue (lam k) x ξ • (lagrangeProjector A lam hA k).coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have h1 := congrArg (aeval (A.coefficient (x, ξ)))
      (x_sub_c_mul_lagrange_basis (fun j ↦ scalarValue (lam j) x ξ) k)
    rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, map_mul,
      (isStrictlyHyperbolicWith_iff_aeval.mp hA).2.2.2 x ξ hξ, mul_zero, sub_mul, smul_mul_assoc,
      one_mul, sub_eq_zero] at h1
    simpa [ContinuousLinearMap.mul_def, hξ] using h1

/-- **Right eigenprojector identity**: `P_k(x, ξ) ∘ A(x, ξ) = λ_k(x, ξ) • P_k(x, ξ)`. -/
theorem lagrangeProjector_comp (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (k : Fin m) (x : X) (ξ : E) :
    ((lagrangeProjector A lam hA k).coefficient (x, ξ)).comp (A.coefficient (x, ξ)) =
      scalarValue (lam k) x ξ • (lagrangeProjector A lam hA k).coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hc := (Commute.all
      (Lagrange.basis Finset.univ (fun j : Fin m ↦ scalarValue (lam j) x ξ) k)
      Polynomial.X).map (aeval (A.coefficient (x, ξ)))
    have hcomm : ((lagrangeProjector A lam hA k).coefficient (x, ξ)).comp (A.coefficient (x, ξ)) =
        (A.coefficient (x, ξ)).comp ((lagrangeProjector A lam hA k).coefficient (x, ξ)) := by
      simpa [ContinuousLinearMap.mul_def, hξ] using hc.eq
    rw [hcomm, comp_lagrangeProjector]

/-- **Spectral completeness (pointwise)**: `∑ k, P_k(x, ξ) = id_V` for `ξ ≠ 0`. -/
theorem sum_coefficient_lagrangeProjector (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (x : X) {ξ : E} (hξ : ξ ≠ 0) :
    ∑ k : Fin m, (lagrangeProjector A lam hA k).coefficient (x, ξ) = .id ℂ V := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hA.1)
  simp_rw [coefficient_lagrangeProjector_of_ne_zero A lam hA _ hξ]
  rw [← map_sum, Lagrange.sum_basis (hA.2.2.1 x ξ hξ).injOn huniv, map_one,
    ContinuousLinearMap.one_def]

/-- **Spectral completeness (symbol form)**: `∑ k, lagrangeProjector A lam hA k = id X E V`. -/
@[simp] theorem sum_lagrangeProjector (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam) :
    ∑ k : Fin m, lagrangeProjector A lam hA k = id X E V := ext_of_ne_zero fun x _ hξ ↦ by
  rw [coefficient_sum, Finset.sum_apply, sum_coefficient_lagrangeProjector A lam hA x hξ,
    coefficient_id hξ]

/-- **Mutual annihilation of Lagrange projectors**: `P_k ∘ P_l = 0` whenever `k ≠ l`. -/
theorem lagrangeProjector_comp_of_ne (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    {k l : Fin m} (hkl : k ≠ l) :
    (lagrangeProjector A lam hA k).comp (lagrangeProjector A lam hA l) = 0 := by
  refine ext_of_ne_zero fun x ξ hξ ↦ ?_; let z (j : Fin m) : ℂ := scalarValue (lam j) x ξ
  have hdvd : Polynomial.X - Polynomial.C (z k) ∣ Lagrange.basis Finset.univ z l := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ l),
      ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ l)]
    exact dvd_mul_of_dvd_right
      (Lagrange.X_sub_C_dvd_nodal z (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩)) _
  obtain ⟨q, hq⟩ := hdvd
  have h1 := congrArg (aeval (A.coefficient (x, ξ)))
    (show Lagrange.basis Finset.univ z k * Lagrange.basis Finset.univ z l =
      q * (Polynomial.C (Lagrange.nodalWeight Finset.univ z k) *
        ∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))) by
      rw [hq, ← mul_assoc, mul_comm (Lagrange.basis Finset.univ z k), x_sub_c_mul_lagrange_basis,
        mul_comm])
  have hann :
      aeval (A.coefficient (x, ξ)) (∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))) = 0 :=
    (isStrictlyHyperbolicWith_iff_aeval.mp hA).2.2.2 x ξ hξ
  rw [map_mul, map_mul, map_mul, hann, mul_zero, mul_zero] at h1
  simpa [ContinuousLinearMap.mul_def, hξ] using h1

/-- **Idempotence of Lagrange projectors**: `P_k ∘ P_k = P_k`. -/
@[simp] theorem lagrangeProjector_comp_self (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (k : Fin m) : ((lagrangeProjector A lam hA k).comp (lagrangeProjector A lam hA k)).castDegree
      (add_zero 0) = lagrangeProjector A lam hA k := by
  refine ext_of_ne_zero fun x ξ hξ ↦ ?_; rw [coefficient_castDegree, coefficient_comp]
  calc ((lagrangeProjector A lam hA k).coefficient (x, ξ)).comp
        ((lagrangeProjector A lam hA k).coefficient (x, ξ))
      = ∑ l : Fin m, ((lagrangeProjector A lam hA k).coefficient (x, ξ)).comp
          ((lagrangeProjector A lam hA l).coefficient (x, ξ)) := by
        symm
        refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) fun hk ↦ (hk (Finset.mem_univ k)).elim
        simpa using congrFun (congrArg coefficient
          (lagrangeProjector_comp_of_ne A lam hA hlk.symm)) (x, ξ)
    _ = ((lagrangeProjector A lam hA k).coefficient (x, ξ)).comp
          (∑ l : Fin m, (lagrangeProjector A lam hA l).coefficient (x, ξ)) := by
        ext v; simp [map_sum]
    _ = (lagrangeProjector A lam hA k).coefficient (x, ξ) := by
        rw [sum_coefficient_lagrangeProjector A lam hA x hξ, ContinuousLinearMap.comp_id]
end StrictlyHyperbolicDefs

section GramSymmetrizer
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Taylor's Gram symmetrizer** `R_{A, λ} = ∑ k, P_k† ∘ P_k` of degree `0` associated to a
strictly hyperbolic principal symbol `A` with characteristic root symbols `lam`. -/
noncomputable def gramSymmetrizer (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam) :
    HomogeneousSymbol X E V V 0 :=
  ∑ k : Fin m, ((lagrangeProjector A lam hA k).adjoint.comp
    (lagrangeProjector A lam hA k)).castDegree (add_zero 0)

/-- Definitional unfolding of `gramSymmetrizer`. -/
lemma gramSymmetrizer_def (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam) :
    gramSymmetrizer A lam hA = ∑ k : Fin m,
      ((lagrangeProjector A lam hA k).adjoint.comp (lagrangeProjector A lam hA k)).castDegree
        (add_zero 0) := by rfl

/-- Pointwise coefficient of `gramSymmetrizer A lam hA`: `∑ k, P_k(x, ξ)† ∘ P_k(x, ξ)`. -/
@[simp, grind =] theorem coefficient_gramSymmetrizer (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (x : X) (ξ : E) : (gramSymmetrizer A lam hA).coefficient (x, ξ) = ∑ k : Fin m,
      (ContinuousLinearMap.adjoint ((lagrangeProjector A lam hA k).coefficient (x, ξ))).comp
        ((lagrangeProjector A lam hA k).coefficient (x, ξ)) := by simp [gramSymmetrizer_def]

/-- Taylor's Gram symmetrizer `gramSymmetrizer A lam hA` is self-adjoint. -/
theorem isSelfAdjoint_gramSymmetrizer (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam) :
    (gramSymmetrizer A lam hA).IsSelfAdjoint := by
  rw [isSelfAdjoint_iff]; rintro ⟨x, ξ⟩; simp [map_sum, ContinuousLinearMap.adjoint_comp]

/-- The quadratic form `Re ⟪R_{A, λ}(x, ξ) v, v⟫` equals `∑ k, ‖P_k(x, ξ) v‖ ^ 2`. -/
theorem re_inner_gramSymmetrizer_eq_sum_norm_sq (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (x : X) (ξ : E) (v : V) : (⟪(gramSymmetrizer A lam hA).coefficient (x, ξ) v, v⟫_ℂ).re =
      ∑ k : Fin m, ‖(lagrangeProjector A lam hA k).coefficient (x, ξ) v‖ ^ 2 := by
  rw [coefficient_gramSymmetrizer, sum_apply, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- Universal coercivity `(1 / m) ‖v‖ ^ 2 ≤ Re ⟪R_{A, λ}(x, ξ) v, v⟫` (`ξ ≠ 0`). -/
theorem inv_mul_norm_sq_le_re_inner_gramSymmetrizer (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam)
    (x : X) {ξ : E} (hξ : ξ ≠ 0) (v : V) : (m : ℝ)⁻¹ * ‖v‖ ^ 2 ≤
      (⟪(gramSymmetrizer A lam hA).coefficient (x, ξ) v, v⟫_ℂ).re := by
  rw [re_inner_gramSymmetrizer_eq_sum_norm_sq, inv_mul_le_iff₀ (Nat.cast_pos.mpr hA.1)]
  let Pv (k : Fin m) : V := (lagrangeProjector A lam hA k).coefficient (x, ξ) v
  have hv : v = ∑ k : Fin m, Pv k := by
    simpa [Pv, sum_apply] using
      (DFunLike.congr_fun (sum_coefficient_lagrangeProjector A lam hA x hξ) v).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) (‖Pv ·‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg v) (hv ▸ norm_sum_le Finset.univ Pv) 2).trans hcs

/-- **Taylor's global symmetrizer theorem**: `gramSymmetrizer A lam hA` is a Friedrichs–Kreiss
hyperbolic symmetrizer for `Complex.I • A`. -/
theorem isHyperbolicSymmetrizer_gramSymmetrizer (A : HomogeneousSymbol X E V V 1) {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) (hA : A.IsStrictlyHyperbolicWith lam) :
    IsHyperbolicSymmetrizer (gramSymmetrizer A lam hA) (Complex.I • A) := by
  refine ⟨isSelfAdjoint_gramSymmetrizer A lam hA,
    fun _ _ ↦ ⟨(m : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hA.1),
      fun x _ _ hξ v ↦ inv_mul_norm_sq_le_re_inner_gramSymmetrizer A lam hA x hξ v⟩, ?_⟩
  rw [comp_smul, isSkewAdjoint_I_smul_iff, isSelfAdjoint_iff]; rintro ⟨x, ξ⟩
  let P : Fin m → V →L[ℂ] V := fun k ↦ (lagrangeProjector A lam hA k).coefficient (x, ξ)
  let T : V →L[ℂ] V := A.coefficient (x, ξ)
  have hcomp_sum : (∑ k : Fin m, (ContinuousLinearMap.adjoint (P k)).comp (P k)).comp T =
      ∑ k : Fin m, ((ContinuousLinearMap.adjoint (P k)).comp (P k)).comp T := by
    ext v; simp [sum_apply]
  rw [coefficient_comp, coefficient_gramSymmetrizer A lam hA x ξ, hcomp_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hPA : (P k).comp T = scalarValue (lam k) x ξ • P k :=
    lagrangeProjector_comp A lam hA k x ξ
  have hAP_adj : (ContinuousLinearMap.adjoint T).comp (ContinuousLinearMap.adjoint (P k)) =
      scalarValue (lam k) x ξ • ContinuousLinearMap.adjoint (P k) := by
    rw [← ContinuousLinearMap.adjoint_comp, hPA, map_smulₛₗ ContinuousLinearMap.adjoint,
      (hA.2.1 k).conj_scalarValue x ξ]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc, hAP_adj,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hPA,
    ContinuousLinearMap.comp_smul]

/-- Every strictly hyperbolic symbol `A` yields a symmetrizable symbol `Complex.I • A`. -/
theorem IsStrictlyHyperbolicWith.isSymmetrizableHyperbolic_I_smul
    {A : HomogeneousSymbol X E V V 1} {m : ℕ} {lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1}
    (hA : A.IsStrictlyHyperbolicWith lam) : (Complex.I • A).IsSymmetrizableHyperbolic :=
  ⟨gramSymmetrizer A lam hA, isHyperbolicSymmetrizer_gramSymmetrizer A lam hA⟩
end GramSymmetrizer

section StrictSeparation
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

variable (X E) in
/-- Non-tautology witness for `IsStrictlyHyperbolicWith`: over any nontrivial real inner product
space `E`, `(-Complex.I) • jordanNilpotentSymbol X E` is not strictly hyperbolic for any root
family `lam`. -/
theorem not_isStrictlyHyperbolicWith_neg_I_smul_jordanNilpotentSymbol [Nontrivial E] {m : ℕ}
    (lam : Fin m → HomogeneousSymbol X E ℂ ℂ 1) :
    ¬((-Complex.I) • jordanNilpotentSymbol X E).IsStrictlyHyperbolicWith lam := by
  intro h
  have hsym := h.isSymmetrizableHyperbolic_I_smul
  rw [smul_smul, show Complex.I * (-Complex.I) = 1 by simp, one_smul] at hsym
  exact not_isSymmetrizableHyperbolic_jordanNilpotentSymbol X E hsym

private noncomputable abbrev eVec (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single i 1

variable (X E) in
/-- The `2 × 2` upper-triangular degree-one symbol `A_asym(x, ξ)` on `EuclideanSpace ℂ (Fin 2)`
sending `(v₀, v₁) ↦ (‖ξ‖ v₀ + ‖ξ‖ v₁, -‖ξ‖ v₁)` for `ξ ≠ 0`. -/
noncomputable def upperTriangularHyperbolicSymbol :
    HomogeneousSymbol X E (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1 :=
  (InnerProductSpace.rankOne ℂ (eVec 0) (eVec 0) +
    InnerProductSpace.rankOne ℂ (eVec 0) (eVec 1) -
    InnerProductSpace.rankOne ℂ (eVec 1) (eVec 1)) •
    normRpow X E (EuclideanSpace ℂ (Fin 2)) 1

variable (X E) in
/-- Definitional unfolding of `upperTriangularHyperbolicSymbol`. -/
lemma upperTriangularHyperbolicSymbol_def : upperTriangularHyperbolicSymbol X E =
    (InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) -
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) •
      normRpow X E (EuclideanSpace ℂ (Fin 2)) 1 := by rfl

/-- Coordinatewise evaluation of `upperTriangularHyperbolicSymbol X E`. -/
@[simp, grind =] theorem coefficient_upperTriangularHyperbolicSymbol_apply (x : X) (ξ : E)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    ((upperTriangularHyperbolicSymbol X E).coefficient (x, ξ) v) i =
      if i = 0 then (‖ξ‖ : ℂ) * v 0 + (‖ξ‖ : ℂ) * v 1
      else -(‖ξ‖ : ℂ) * v 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · fin_cases i <;> simp
  · rw [upperTriangularHyperbolicSymbol_def]; fin_cases i <;>
      simp [hξ, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
        Complex.real_smul, mul_comm]

variable (X E) in
/-- Characteristic root family `(‖ξ‖, -‖ξ‖)` for `upperTriangularHyperbolicSymbol X E`. -/
noncomputable def upperTriangularRoots : Fin 2 → HomogeneousSymbol X E ℂ ℂ 1 :=
  ![normRpow X E ℂ 1, -normRpow X E ℂ 1]

variable (X E) in
/-- Definitional unfolding of `upperTriangularRoots`. -/
lemma upperTriangularRoots_def :
    upperTriangularRoots X E = ![normRpow X E ℂ 1, -normRpow X E ℂ 1] := by rfl

/-- Pointwise scalar values `±‖ξ‖` of `upperTriangularRoots X E`. -/
@[simp] theorem scalarValue_upperTriangularRoots (k : Fin 2) (x : X) (ξ : E) :
    scalarValue (upperTriangularRoots X E k) x ξ =
      if k = 0 then (‖ξ‖ : ℂ) else -(‖ξ‖ : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · fin_cases k <;> simp [upperTriangularRoots_def]
  · fin_cases k <;> simp [upperTriangularRoots_def, scalarValue_def, hξ, Complex.real_smul]

variable (X E) in
/-- `upperTriangularHyperbolicSymbol X E` is strictly hyperbolic with roots `±‖ξ‖`. -/
theorem isStrictlyHyperbolicWith_upperTriangularHyperbolicSymbol :
    (upperTriangularHyperbolicSymbol X E).IsStrictlyHyperbolicWith (upperTriangularRoots X E) := by
  refine ⟨by decide, fun k ↦ ?_, fun x ξ hξ i j hij ↦ ?_, fun x ξ _ ↦ ?_⟩
  · fin_cases k
    · exact isSelfAdjoint_normRpow X E ℂ 1
    · exact isSelfAdjoint_neg_normRpow X E ℂ
  · simp only [scalarValue_upperTriangularRoots] at hij; by_contra hne
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ; fin_cases i <;> fin_cases j
    · exact hne rfl
    · exact hn (by linarith [show ‖ξ‖ = -‖ξ‖ by simpa using congrArg Complex.re hij])
    · exact hn (by linarith [show -‖ξ‖ = ‖ξ‖ by simpa using congrArg Complex.re hij])
    · exact hne rfl
  · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, Fin.succ_zero_eq_one, scalarValue_upperTriangularRoots,
      scalarValue_upperTriangularRoots]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, ContinuousLinearMap.mul_def]
    let T := (upperTriangularHyperbolicSymbol X E).coefficient (x, ξ); let c : ℂ := ‖ξ‖
    ext v i; let w : EuclideanSpace ℂ (Fin 2) := (T - (-c) • .id ℂ _) v
    have hT0 (u : EuclideanSpace ℂ (Fin 2)) : (T u) 0 = c * u 0 + c * u 1 := by simp [T, c]
    have hT1 (u : EuclideanSpace ℂ (Fin 2)) : (T u) 1 = -c * u 1 := by simp [T, c]
    have hw0 : w 0 = 2 * c * v 0 + c * v 1 := by change (T v) 0 - (-c) * v 0 = _; rw [hT0 v]; ring
    have hw1 : w 1 = 0 := by change (T v) 1 - (-c) * v 1 = _; rw [hT1 v]; ring
    fin_cases i
    · change (T w) 0 - c * w 0 = 0; rw [hT0 w, hw0, hw1]; ring
    · change (T w) 1 - c * w 1 = 0; rw [hT1 w, hw1]; ring

variable (X E) in
/-- `Complex.I • upperTriangularHyperbolicSymbol X E` is symmetrizable hyperbolic. -/
theorem isSymmetrizableHyperbolic_I_smul_upperTriangularHyperbolicSymbol :
    (Complex.I • upperTriangularHyperbolicSymbol X E).IsSymmetrizableHyperbolic :=
  (isStrictlyHyperbolicWith_upperTriangularHyperbolicSymbol X E).isSymmetrizableHyperbolic_I_smul

variable (X E) in
/-- **Strict separation witness**: over any nontrivial real inner product space `E`,
`Complex.I • upperTriangularHyperbolicSymbol X E` is symmetrizable yet not skew-adjoint. -/
theorem not_isSkewAdjoint_I_smul_upperTriangularHyperbolicSymbol [Nontrivial E] :
    ¬(Complex.I • upperTriangularHyperbolicSymbol X E).IsSkewAdjoint := by
  rw [isSkewAdjoint_iff_re_inner_eq_zero]; intro h; obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
  let v : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 Complex.I
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = Complex.I := by simp [v]
  let w := (Complex.I • upperTriangularHyperbolicSymbol X E).coefficient ((0 : X), ξ₀) v
  have hw0 : w 0 = Complex.I * ((‖ξ₀‖ : ℂ) + (‖ξ₀‖ : ℂ) * Complex.I) := by
    change Complex.I * ((upperTriangularHyperbolicSymbol X E).coefficient (0, ξ₀) v 0) = _
    simp [hv0, hv1]
  have hw1 : w 1 = Complex.I * (-(‖ξ₀‖ : ℂ) * Complex.I) := by
    change Complex.I * ((upperTriangularHyperbolicSymbol X E).coefficient (0, ξ₀) v 1) = _
    simp [hv1]
  have hinner : ⟪w, v⟫_ℂ = -(‖ξ₀‖ : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, hv0, hv1, hw0, hw1, map_mul, map_add, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    linear_combination ((‖ξ₀‖ : ℂ) - Complex.I * (‖ξ₀‖ : ℂ)) * Complex.I_sq
  have hval := h 0 ξ₀ v; change (⟪w, v⟫_ℂ).re = 0 at hval
  rw [hinner, Complex.neg_re, Complex.ofReal_re, neg_eq_zero, norm_eq_zero] at hval
  exact hξ₀ hval
end StrictSeparation

end TauCeti.HomogeneousSymbol
