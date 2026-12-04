module

public import PaperLib.Geometry.Lie.ComplexSubalgebra
public import PaperLib.Geometry.MetricLieGroup.Milnor

/-!
# Hermitian and Kähler Metric Lie Algebras, Chern Connection, and Frame Calculus

Algebraic Hermitian and Kähler geometry on real metric Lie algebras, coordinate-free construction
of the algebraic Chern connection and its torsion on `ℂ ⊗[ℝ] L`, the four-way Kähler equivalence,
and the complexified `(1,0)`-frame calculus with structure constants `C` and `D`, first Bianchi
identities, and explicit Chern torsion formula.

## Main definitions

* `PaperLib.LieAlgebra.IsHermitianLieStructure`, `PaperLib.LieAlgebra.hermitianOmega`,
  `PaperLib.LieAlgebra.IsKahlerLieStructure`: Hermitian, fundamental 2-form, and Kähler predicates.
* `PaperLib.LieAlgebra.complexInnerBilin`, `PaperLib.LieAlgebra.complexMetricLeviCivita`,
  `PaperLib.LieAlgebra.projOneZero`, `PaperLib.LieAlgebra.projZeroOne`,
  `PaperLib.LieAlgebra.chernConn`, `PaperLib.LieAlgebra.chernTorsion`: complexified bilinear inner
  product, Levi-Civita connection, `(1,0)`/`(0,1)` projections, Chern connection, and torsion.
* `PaperLib.LieAlgebra.frameMetric`, `PaperLib.LieAlgebra.frameMetricInv`,
  `PaperLib.LieAlgebra.frameDual`, `PaperLib.LieAlgebra.frameDualConj`,
  `PaperLib.LieAlgebra.frameC`, `PaperLib.LieAlgebra.frameD`,
  `PaperLib.LieAlgebra.frameChernTorsion`, `PaperLib.LieAlgebra.frameCVec`,
  `PaperLib.LieAlgebra.frameDVec`: `(1,0)`-frame metric, dual coframe, structure constants, and
  frame Chern torsion.

## Main results

* `PaperLib.LieAlgebra.eq_complexMetricLeviCivita_of_torsionFree_of_metricCompatible`,
  `PaperLib.LieAlgebra.eq_chernConn_of_spec`: uniqueness of complexified Levi-Civita and Chern
  connections.
* `PaperLib.LieAlgebra.isKahlerLieStructure_tfae`,
  `PaperLib.LieAlgebra.isKahlerLieStructure_iff_chernTorsion_oneZero_eq_zero`,
  `PaperLib.LieAlgebra.isKahlerLieStructure_iff_frameChernTorsion_eq_zero`: equivalent
  characterizations of Kähler structures via `∇J = 0`, `∇^c = ∇^ℂ`, vanishing Chern torsion, and
  closed fundamental 2-form.
* `PaperLib.LieAlgebra.frame_bianchi_one`, `PaperLib.LieAlgebra.frame_bianchi_two`,
  `PaperLib.LieAlgebra.frame_bianchi_three`, `PaperLib.LieAlgebra.frameChernTorsion_eq`:
  first Bianchi identities and explicit Chern torsion formula in a `(1,0)`-frame.
-/

public section

open scoped RealInnerProductSpace TensorProduct Matrix

noncomputable section

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

/-! ### 1. Hermitian and Kähler Structures on Metric Lie Algebras -/

section HermitianStructure

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- A *Hermitian structure* on a real metric Lie algebra `L` is an integrable complex structure
`J : Module.End ℝ L` preserving the inner product: `⟪J x, J y⟫ = ⟪x, y⟫` for all `x, y : L`. -/
@[expose] def IsHermitianLieStructure (J : Module.End ℝ L) : Prop :=
  LinearMap.IsComplexLieStructure (lieBracket ℝ L) J ∧ ∀ x y : L, ⟪J x, J y⟫ = ⟪x, y⟫
/-- Definitional unfolding of `PaperLib.LieAlgebra.IsHermitianLieStructure`. -/
theorem isHermitianLieStructure_def (J : Module.End ℝ L) :
    IsHermitianLieStructure J =
      (LinearMap.IsComplexLieStructure (lieBracket ℝ L) J ∧
        ∀ x y : L, ⟪J x, J y⟫ = ⟪x, y⟫) := rfl
@[grind =] theorem isHermitianLieStructure_iff {J : Module.End ℝ L} :
    IsHermitianLieStructure J ↔
      LinearMap.IsComplexLieStructure (lieBracket ℝ L) J ∧
        ∀ x y : L, ⟪J x, J y⟫ = ⟪x, y⟫ := Iff.rfl

namespace IsHermitianLieStructure
variable {J : Module.End ℝ L}

/-- Every Hermitian structure is an integrable complex Lie structure. -/
theorem toComplex (hJ : IsHermitianLieStructure J) :
    LinearMap.IsComplexLieStructure (lieBracket ℝ L) J := (isHermitianLieStructure_iff.mp hJ).1
/-- A Hermitian structure satisfies `J ∘ₗ J = -LinearMap.id`. -/
theorem comp_self (hJ : IsHermitianLieStructure J) : J ∘ₗ J = -LinearMap.id :=
  hJ.toComplex.1
/-- Pointwise evaluation `J (J x) = -x` for a Hermitian structure `J`. -/
theorem apply_apply (hJ : IsHermitianLieStructure J) (x : L) : J (J x) = -x :=
  hJ.toComplex.apply_apply x
/-- Metric compatibility `⟪J x, J y⟫ = ⟪x, y⟫` of a Hermitian structure `J`. -/
theorem inner_apply_apply (hJ : IsHermitianLieStructure J) (x y : L) : ⟪J x, J y⟫ = ⟪x, y⟫ :=
  hJ.2 x y
/-- Skew-adjointness `⟪J x, y⟫ = -⟪x, J y⟫` of a Hermitian structure `J`. -/
theorem inner_apply_left (hJ : IsHermitianLieStructure J) (x y : L) : ⟪J x, y⟫ = -⟪x, J y⟫ := by
  rw [← hJ.inner_apply_apply (J x) y, hJ.apply_apply, inner_neg_left]
/-- Orthogonality `⟪J x, x⟫ = 0` for a Hermitian structure `J`. -/
theorem inner_apply_self (hJ : IsHermitianLieStructure J) (x : L) : ⟪J x, x⟫ = 0 := by
  have h := hJ.inner_apply_left x x; have hc : ⟪x, J x⟫ = ⟪J x, x⟫ := real_inner_comm (J x) x
  linarith
/-- Integrability identity `[x, y] - [J x, J y] + J [J x, y] + J [x, J y] = 0` for a Hermitian
structure `J`. -/
theorem integrability (hJ : IsHermitianLieStructure J) (x y : L) :
    ⁅x, y⁆ - ⁅J x, J y⁆ + J ⁅J x, y⁆ + J ⁅x, J y⁆ = 0 := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun hJ.toComplex.2 x) y
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ.comp_self] at h
  simp only [lieBracket_apply, LinearMap.zero_apply] at h
  have hneg := congrArg Neg.neg h; rw [neg_zero] at hneg; rw [← hneg]; abel
end IsHermitianLieStructure

/-- The fundamental Kähler 2-form `ω(x, y) = ⟪J x, y⟫` associated to an endomorphism `J` on a real
metric Lie algebra `L`. -/
def hermitianOmega (J : Module.End ℝ L) : L →ₗ[ℝ] L →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ ⟪J x, y⟫
      map_add' := fun y₁ y₂ ↦ inner_add_right _ _ _
      map_smul' := fun r y ↦ by simp [real_inner_smul_right] }
  map_add' x₁ x₂ := by ext y; simp [inner_add_left]
  map_smul' r x := by ext y; simp [real_inner_smul_left]
/-- Definitional unfolding of `PaperLib.LieAlgebra.hermitianOmega`. -/
theorem hermitianOmega_def (J : Module.End ℝ L) (x y : L) :
    hermitianOmega J x y = ⟪J x, y⟫ := by rfl
@[simp, grind =] theorem hermitianOmega_apply (J : Module.End ℝ L) (x y : L) :
    hermitianOmega J x y = ⟪J x, y⟫ := by rfl
/-- Skew-symmetry of the fundamental Kähler 2-form for a Hermitian structure `J`. -/
theorem IsHermitianLieStructure.hermitianOmega_skew {J : Module.End ℝ L}
    (hJ : IsHermitianLieStructure J) (x y : L) : hermitianOmega J x y = -hermitianOmega J y x := by
  rw [hermitianOmega_apply, hermitianOmega_apply, hJ.inner_apply_left, real_inner_comm]
/-- Vanishing on the diagonal of the fundamental Kähler 2-form for a Hermitian structure `J`. -/
theorem IsHermitianLieStructure.hermitianOmega_self {J : Module.End ℝ L}
    (hJ : IsHermitianLieStructure J) (x : L) : hermitianOmega J x x = 0 := hJ.inner_apply_self x

end HermitianStructure

section KahlerStructure

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- A *Kähler structure* on a finite-dimensional real metric Lie algebra `L` is a Hermitian
structure `J` parallel with respect to the algebraic Levi-Civita connection:
`∇_X (J Y) = J (∇_X Y)` for all `X, Y : L`. -/
@[expose] def IsKahlerLieStructure (J : Module.End ℝ L) : Prop :=
  IsHermitianLieStructure J ∧ ∀ X Y : L, metricLeviCivita X (J Y) = J (metricLeviCivita X Y)
/-- Definitional unfolding of `PaperLib.LieAlgebra.IsKahlerLieStructure`. -/
theorem isKahlerLieStructure_def (J : Module.End ℝ L) :
    IsKahlerLieStructure J =
      (IsHermitianLieStructure J ∧
        ∀ X Y : L, metricLeviCivita X (J Y) = J (metricLeviCivita X Y)) := rfl
@[grind =] theorem isKahlerLieStructure_iff {J : Module.End ℝ L} :
    IsKahlerLieStructure J ↔
      IsHermitianLieStructure J ∧
        ∀ X Y : L, metricLeviCivita X (J Y) = J (metricLeviCivita X Y) := Iff.rfl

/-- Every Hermitian structure on a finite-dimensional abelian metric Lie algebra is Kähler. -/
theorem isKahlerLieStructure_of_isLieAbelian [IsLieAbelian L] {J : Module.End ℝ L}
    (hJ : IsHermitianLieStructure J) : IsKahlerLieStructure J := by
  refine ⟨hJ, fun X Y ↦ ?_⟩
  have hzero (A B : L) : metricLeviCivita A B = 0 :=
    ext_inner_right ℝ fun Z ↦ by simp [inner_metricLeviCivita, trivial_lie_zero]
  rw [hzero, hzero, map_zero]

end KahlerStructure

/-! ### 2. Complex-Bilinear Inner Product and Complexified Levi-Civita Connection -/

section ComplexInnerBilin

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- The `ℂ`-bilinear extension of the real inner product on `L` to its complexification
`ℂ ⊗[ℝ] L`, sending `(a ⊗ₜ x, b ⊗ₜ y)` to `a * b * (⟪x, y⟫ : ℂ)`. -/
def complexInnerBilin : (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ :=
  LinearMap.BilinForm.baseChange ℂ
    ({ toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫
          map_add' := fun y₁ y₂ ↦ inner_add_right _ _ _
          map_smul' := fun r y ↦ by simp [real_inner_smul_right] }
       map_add' := fun x₁ x₂ ↦ by ext y; simp [inner_add_left]
       map_smul' := fun r x ↦ by ext y; simp [real_inner_smul_left] } : LinearMap.BilinForm ℝ L)
/-- Definitional unfolding of `PaperLib.LieAlgebra.complexInnerBilin` on pure tensors. -/
theorem complexInnerBilin_def (a b : ℂ) (x y : L) :
    complexInnerBilin (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = a * b * (⟪x, y⟫ : ℂ) := by
  change (⟪x, y⟫ : ℝ) • (a * b) = a * b * (⟪x, y⟫ : ℂ); rw [Complex.real_smul, mul_comm]
@[simp, grind =] theorem complexInnerBilin_tmul (a b : ℂ) (x y : L) :
    complexInnerBilin (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = a * b * (⟪x, y⟫ : ℂ) :=
  complexInnerBilin_def a b x y

/-- Symmetry of `complexInnerBilin`. -/
theorem complexInnerBilin_symm (u v : ℂ ⊗[ℝ] L) :
    complexInnerBilin u v = complexInnerBilin v u := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y => simp only [complexInnerBilin_tmul, real_inner_comm x y]; ring
    | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Compatibility of `complexInnerBilin` with complex conjugation `TauCeti.tmulConj L`. -/
theorem complexInnerBilin_tmulConj (u v : ℂ ⊗[ℝ] L) :
    complexInnerBilin (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) =
      starRingEnd ℂ (complexInnerBilin u v) := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      simp only [TauCeti.tmulConj_tmul, complexInnerBilin_tmul, map_mul, Complex.conj_ofReal]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Explicit real-coordinate formula for `complexInnerBilin u (TauCeti.tmulConj L u)`. -/
theorem complexInnerBilin_self_conj_eq (u : ℂ ⊗[ℝ] L) :
    complexInnerBilin u (TauCeti.tmulConj L u) =
      ((⟪TauCeti.realPart L u, TauCeti.realPart L u⟫ +
        ⟪TauCeti.imaginaryPart L u, TauCeti.imaginaryPart L u⟫ : ℝ) : ℂ) := by
  obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  simp only [map_add, TauCeti.tmulConj_tmul, map_one, Complex.conj_I, LinearMap.add_apply,
    complexInnerBilin_tmul, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.I_re, Complex.one_im, Complex.I_im, one_smul, zero_smul, add_zero, zero_add,
    one_mul, mul_one, mul_neg, neg_mul, Complex.I_mul_I, neg_neg, real_inner_comm y x,
    Complex.ofReal_add]
  ring

/-- Nonnegativity of the real part of `complexInnerBilin u (TauCeti.tmulConj L u)`. -/
theorem complexInnerBilin_self_conj_re_nonneg (u : ℂ ⊗[ℝ] L) :
    0 ≤ (complexInnerBilin u (TauCeti.tmulConj L u)).re := by
  rw [complexInnerBilin_self_conj_eq, Complex.ofReal_re]
  exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

/-- Vanishing of the imaginary part of `complexInnerBilin u (TauCeti.tmulConj L u)`. -/
theorem complexInnerBilin_self_conj_im (u : ℂ ⊗[ℝ] L) :
    (complexInnerBilin u (TauCeti.tmulConj L u)).im = 0 := by
  rw [complexInnerBilin_self_conj_eq, Complex.ofReal_im]

/-- Positive-definiteness of `complexInnerBilin u (TauCeti.tmulConj L u)`. -/
theorem complexInnerBilin_self_conj_eq_zero_iff (u : ℂ ⊗[ℝ] L) :
    complexInnerBilin u (TauCeti.tmulConj L u) = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [complexInnerBilin_self_conj_eq, Complex.ofReal_eq_zero] at h
  have hx0 : 0 ≤ ⟪TauCeti.realPart L u, TauCeti.realPart L u⟫ := real_inner_self_nonneg
  have hy0 : 0 ≤ ⟪TauCeti.imaginaryPart L u, TauCeti.imaginaryPart L u⟫ := real_inner_self_nonneg
  have hx : TauCeti.realPart L u = 0 := inner_self_eq_zero.mp (le_antisymm (by linarith) hx0)
  have hy : TauCeti.imaginaryPart L u = 0 := inner_self_eq_zero.mp (le_antisymm (by linarith) hy0)
  exact TauCeti.complexification_ext (by simpa using hx) (by simpa using hy)

/-- Right extensionality for `complexInnerBilin`. -/
theorem complexInnerBilin_ext_right {u v : ℂ ⊗[ℝ] L}
    (h : ∀ w : ℂ ⊗[ℝ] L, complexInnerBilin u w = complexInnerBilin v w) : u = v := by
  have hsub : complexInnerBilin (u - v) (TauCeti.tmulConj L (u - v)) = 0 := by
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  exact sub_eq_zero.mp ((complexInnerBilin_self_conj_eq_zero_iff (u - v)).mp hsub)

namespace IsHermitianLieStructure
variable {J : Module.End ℝ L}

/-- The complexified endomorphism `J.baseChange ℂ` preserves `complexInnerBilin`. -/
theorem complexInnerBilin_baseChange_J (hJ : IsHermitianLieStructure J) (u v : ℂ ⊗[ℝ] L) :
    complexInnerBilin (J.baseChange ℂ u) (J.baseChange ℂ v) = complexInnerBilin u v := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      simp only [LinearMap.baseChange_tmul, complexInnerBilin_tmul, hJ.inner_apply_apply]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Isotropy of the `(1,0)`-subalgebra under `complexInnerBilin`. -/
theorem complexInnerBilin_eq_zero_of_mem_oneZero (hJ : IsHermitianLieStructure J)
    {u v : ℂ ⊗[ℝ] L} (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex)
    (hv : v ∈ complexLieSubalgebraOfStructure hJ.toComplex) : complexInnerBilin u v = 0 := by
  have h := hJ.complexInnerBilin_baseChange_J u v
  rw [(mem_complexLieSubalgebraOfStructure_iff hJ.toComplex).mp hu,
    (mem_complexLieSubalgebraOfStructure_iff hJ.toComplex).mp hv] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I,
    neg_one_mul] at h
  have h2 : (2 : ℂ) * complexInnerBilin u v = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Isotropy of the `(0,1)`-subalgebra under `complexInnerBilin`. -/
theorem complexInnerBilin_eq_zero_of_mem_zeroOne (hJ : IsHermitianLieStructure J)
    {u v : ℂ ⊗[ℝ] L} (hu : u ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate)
    (hv : v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
    complexInnerBilin u v = 0 := by
  have hc := hJ.complexInnerBilin_eq_zero_of_mem_oneZero hu hv
  rw [complexInnerBilin_tmulConj] at hc
  exact (map_eq_zero (starRingEnd ℂ)).mp hc

/-- Pairing of canonical `(1,0)`-vectors `1 ⊗ x - I ⊗ J x` and the conjugate of
`1 ⊗ y - I ⊗ J y` under `complexInnerBilin`. -/
theorem complexInnerBilin_one_tmul_sub_I_tmul_conj (hJ : IsHermitianLieStructure J) (x y : L) :
    complexInnerBilin ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x)
        (TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] J y)) =
      2 * ((⟪x, y⟫ : ℂ) + Complex.I * (⟪x, J y⟫ : ℂ)) := by
  simp only [map_sub, TauCeti.tmulConj_tmul, map_one, Complex.conj_I, TensorProduct.neg_tmul,
    sub_neg_eq_add, map_add, LinearMap.sub_apply, complexInnerBilin_tmul, one_mul, mul_one,
    Complex.I_mul_I, neg_one_mul, hJ.inner_apply_apply, hJ.inner_apply_left x y,
    Complex.ofReal_neg]
  ring
end IsHermitianLieStructure

end ComplexInnerBilin

section ComplexLeviCivita

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

private lemma two_mul_complexInnerBilin_of_torsionFree_of_metricCompatible
    (U : (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L))
    (htor : ∀ u v : ℂ ⊗[ℝ] L, U u v - U v u = ⁅u, v⁆)
    (hmet : ∀ u v w : ℂ ⊗[ℝ] L,
      complexInnerBilin (U u v) w + complexInnerBilin v (U u w) = 0)
    (u v w : ℂ ⊗[ℝ] L) :
    2 * complexInnerBilin (U u v) w =
      complexInnerBilin ⁅u, v⁆ w - complexInnerBilin ⁅v, w⁆ u + complexInnerBilin ⁅w, u⁆ v := by
  have h1 := hmet u v w; have h2 := hmet v w u; have h3 := hmet w u v
  have t1 : complexInnerBilin (U u v) w - complexInnerBilin (U v u) w =
      complexInnerBilin ⁅u, v⁆ w := by rw [← LinearMap.sub_apply, ← map_sub, htor]
  have t2 : complexInnerBilin (U v w) u - complexInnerBilin (U w v) u =
      complexInnerBilin ⁅v, w⁆ u := by rw [← LinearMap.sub_apply, ← map_sub, htor]
  have t3 : complexInnerBilin (U w u) v - complexInnerBilin (U u w) v =
      complexInnerBilin ⁅w, u⁆ v := by rw [← LinearMap.sub_apply, ← map_sub, htor]
  rw [complexInnerBilin_symm v (U u w)] at h1; rw [complexInnerBilin_symm w (U v u)] at h2
  rw [complexInnerBilin_symm u (U w v)] at h3
  linear_combination h1 + h2 - h3 + t1 - t2 + t3

variable [FiniteDimensional ℝ L]

/-- The `ℂ`-bilinear extension of `metricLeviCivita` to the complexification `ℂ ⊗[ℝ] L`. -/
def complexMetricLeviCivita : (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) :=
  LinearMap.BilinMap.baseChange ℂ
    ({ toFun := fun X ↦
        { toFun := fun Y ↦ metricLeviCivita X Y
          map_add' := fun Y₁ Y₂ ↦ metricLeviCivita_add_right X Y₁ Y₂
          map_smul' := fun r Y ↦ metricLeviCivita_smul_right r X Y }
       map_add' := fun X₁ X₂ ↦ by ext Y; exact metricLeviCivita_add_left X₁ X₂ Y
       map_smul' := fun r X ↦ by ext Y; exact metricLeviCivita_smul_left r X Y } :
      LinearMap.BilinMap ℝ L L)
/-- Definitional unfolding of `PaperLib.LieAlgebra.complexMetricLeviCivita` on pure tensors. -/
theorem complexMetricLeviCivita_def (a b : ℂ) (x y : L) :
    complexMetricLeviCivita (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = (a * b) ⊗ₜ[ℝ] metricLeviCivita x y := by rfl
@[simp, grind =] theorem complexMetricLeviCivita_tmul (a b : ℂ) (x y : L) :
    complexMetricLeviCivita (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = (a * b) ⊗ₜ[ℝ] metricLeviCivita x y := by rfl

/-- Torsion-freeness of `complexMetricLeviCivita`. -/
theorem complexMetricLeviCivita_sub_swap (u v : ℂ ⊗[ℝ] L) :
    complexMetricLeviCivita u v - complexMetricLeviCivita v u = ⁅u, v⁆ := by
  let : LieRing (ℂ ⊗[ℝ] L) := inferInstance
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      rw [complexMetricLeviCivita_tmul, complexMetricLeviCivita_tmul, mul_comm b a,
        ← TensorProduct.tmul_sub, metricLeviCivita_sub_swap, ExtendScalars.bracket_tmul]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, lie_add]; rw [← h₁, ← h₂]; abel
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_lie]; rw [← h₁, ← h₂]; abel

/-- Metric compatibility of `complexMetricLeviCivita` with `complexInnerBilin`. -/
theorem complexInnerBilin_complexMetricLeviCivita_add (u v w : ℂ ⊗[ℝ] L) :
    complexInnerBilin (complexMetricLeviCivita u v) w +
      complexInnerBilin v (complexMetricLeviCivita u w) = 0 := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      induction w with
      | tmul c z =>
        simp only [complexMetricLeviCivita_tmul, complexInnerBilin_tmul]
        have h : ((⟪metricLeviCivita x y, z⟫ + ⟪y, metricLeviCivita x z⟫ : ℝ) : ℂ) = 0 := by
          rw [inner_metricLeviCivita_add, Complex.ofReal_zero]
        rw [Complex.ofReal_add] at h
        linear_combination (a * b * c) * h
      | add w₁ w₂ h₁ h₂ => simp only [map_add]; linear_combination h₁ + h₂
    | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; linear_combination h₁ + h₂
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; linear_combination h₁ + h₂

/-- Compatibility of `complexMetricLeviCivita` with complex conjugation `TauCeti.tmulConj L`. -/
theorem complexMetricLeviCivita_tmulConj (u v : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L (complexMetricLeviCivita u v) =
      complexMetricLeviCivita (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y => simp only [complexMetricLeviCivita_tmul, TauCeti.tmulConj_tmul, map_mul]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Uniqueness of `complexMetricLeviCivita` from torsion-freeness and metric compatibility. -/
theorem eq_complexMetricLeviCivita_of_torsionFree_of_metricCompatible
    (U : (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L))
    (htor : ∀ u v : ℂ ⊗[ℝ] L, U u v - U v u = ⁅u, v⁆)
    (hmet : ∀ u v w : ℂ ⊗[ℝ] L,
      complexInnerBilin (U u v) w + complexInnerBilin v (U u w) = 0) :
    U = complexMetricLeviCivita := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ complexInnerBilin_ext_right fun w ↦ ?_
  have hU := two_mul_complexInnerBilin_of_torsionFree_of_metricCompatible U htor hmet u v w
  have hLC := two_mul_complexInnerBilin_of_torsionFree_of_metricCompatible
    complexMetricLeviCivita complexMetricLeviCivita_sub_swap
    complexInnerBilin_complexMetricLeviCivita_add u v w
  exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) (hU.trans hLC.symm)

end ComplexLeviCivita

/-! ### 3. Coordinate-Free Algebraic Chern Connection, Torsion, and Kähler TFAE -/

section ChernConnection

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L] {J : Module.End ℝ L}

/-- Projection of `ℂ ⊗[ℝ] L` onto the `(1,0)`-subalgebra
`complexLieSubalgebraOfStructure hJ.toComplex`
along its conjugate `(0,1)`-subalgebra. -/
def projOneZero (hJ : IsHermitianLieStructure J) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] (complexLieSubalgebraOfStructure hJ.toComplex).toSubmodule :=
  Submodule.projectionOnto _ _ (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex)
/-- Projection of `ℂ ⊗[ℝ] L` onto the `(0,1)`-subalgebra
`(complexLieSubalgebraOfStructure hJ.toComplex).conjugate` along the `(1,0)`-subalgebra. -/
def projZeroOne (hJ : IsHermitianLieStructure J) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] (complexLieSubalgebraOfStructure hJ.toComplex).conjugate.toSubmodule :=
  Submodule.projectionOnto _ _
    (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex).symm
/-- Definitional unfolding of `PaperLib.LieAlgebra.projOneZero`. -/
theorem projOneZero_def (hJ : IsHermitianLieStructure J) :
    projOneZero hJ =
      Submodule.projectionOnto _ _
        (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex) := by
        rfl
/-- Definitional unfolding of `PaperLib.LieAlgebra.projZeroOne`. -/
theorem projZeroOne_def (hJ : IsHermitianLieStructure J) :
    projZeroOne hJ =
      Submodule.projectionOnto _ _
        (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex).symm := by rfl

/-- Decomposition of any vector in `ℂ ⊗[ℝ] L` into its `(1,0)`- and `(0,1)`-projections. -/
@[simp] theorem projOneZero_add_projZeroOne (hJ : IsHermitianLieStructure J) (u : ℂ ⊗[ℝ] L) :
    (projOneZero hJ u : ℂ ⊗[ℝ] L) + (projZeroOne hJ u : ℂ ⊗[ℝ] L) = u :=
  LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id
    (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex)) u
/-- `projOneZero` fixes elements of the `(1,0)`-subalgebra. -/
@[simp] theorem coe_projOneZero_of_mem_oneZero (hJ : IsHermitianLieStructure J) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex) : (projOneZero hJ u : ℂ ⊗[ℝ] L) = u :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left
    (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex) ⟨u, hu⟩)
/-- `projOneZero` annihilates elements of the `(0,1)`-subalgebra. -/
@[simp] theorem projOneZero_of_mem_zeroOne (hJ : IsHermitianLieStructure J) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) : projOneZero hJ u = 0 :=
  Submodule.projectionOnto_apply_right
    (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex) ⟨u, hu⟩
/-- `projZeroOne` fixes elements of the `(0,1)`-subalgebra. -/
@[simp] theorem coe_projZeroOne_of_mem_zeroOne (hJ : IsHermitianLieStructure J) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
    (projZeroOne hJ u : ℂ ⊗[ℝ] L) = u :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left
    (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex).symm ⟨u, hu⟩)
/-- `projZeroOne` annihilates elements of the `(1,0)`-subalgebra. -/
@[simp] theorem projZeroOne_of_mem_oneZero (hJ : IsHermitianLieStructure J) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex) : projZeroOne hJ u = 0 :=
  Submodule.projectionOnto_apply_right
    (isComplexSplitting_complexLieSubalgebraOfStructure hJ.toComplex).symm ⟨u, hu⟩

/-- Conjugation intertwines `projOneZero` and `projZeroOne`. -/
theorem tmulConj_projOneZero (hJ : IsHermitianLieStructure J) (u : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L (projOneZero hJ u : ℂ ⊗[ℝ] L) =
      (projZeroOne hJ (TauCeti.tmulConj L u) : ℂ ⊗[ℝ] L) := by
  have h1 : TauCeti.tmulConj L (projOneZero hJ u : ℂ ⊗[ℝ] L) ∈
      (complexLieSubalgebraOfStructure hJ.toComplex).conjugate := by
    rw [LieSubalgebra.mem_conjugate_iff, TauCeti.tmulConj_tmulConj]; exact (projOneZero hJ u).2
  have h2 : TauCeti.tmulConj L (projZeroOne hJ u : ℂ ⊗[ℝ] L) ∈
      complexLieSubalgebraOfStructure hJ.toComplex := (projZeroOne hJ u).2
  conv_rhs =>
    rw [← projOneZero_add_projZeroOne hJ u, map_add, map_add, Submodule.coe_add,
      coe_projZeroOne_of_mem_zeroOne hJ h1, projZeroOne_of_mem_oneZero hJ h2,
      ZeroMemClass.coe_zero, add_zero]

/-- Conjugation intertwines `projZeroOne` and `projOneZero`. -/
theorem tmulConj_projZeroOne (hJ : IsHermitianLieStructure J) (u : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L (projZeroOne hJ u : ℂ ⊗[ℝ] L) =
      (projOneZero hJ (TauCeti.tmulConj L u) : ℂ ⊗[ℝ] L) := by
  have h := congrArg (TauCeti.tmulConj L) (tmulConj_projOneZero hJ (TauCeti.tmulConj L u))
  simpa only [TauCeti.tmulConj_tmulConj] using h.symm

/-- Pairing any vector with a `(0,1)`-vector depends only on its `(1,0)`-projection. -/
theorem complexInnerBilin_projOneZero_left (hJ : IsHermitianLieStructure J) (u : ℂ ⊗[ℝ] L)
    {w : ℂ ⊗[ℝ] L} (hw : w ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
    complexInnerBilin (projOneZero hJ u : ℂ ⊗[ℝ] L) w = complexInnerBilin u w := by
  conv_rhs => rw [← projOneZero_add_projZeroOne hJ u]
  rw [map_add, LinearMap.add_apply,
    hJ.complexInnerBilin_eq_zero_of_mem_zeroOne (projZeroOne hJ u).2 hw, add_zero]

/-- Pairing any vector with a `(1,0)`-vector depends only on its `(0,1)`-projection. -/
theorem complexInnerBilin_projZeroOne_left (hJ : IsHermitianLieStructure J) (u : ℂ ⊗[ℝ] L)
    {w : ℂ ⊗[ℝ] L} (hw : w ∈ complexLieSubalgebraOfStructure hJ.toComplex) :
    complexInnerBilin (projZeroOne hJ u : ℂ ⊗[ℝ] L) w = complexInnerBilin u w := by
  conv_rhs => rw [← projOneZero_add_projZeroOne hJ u]
  rw [map_add, LinearMap.add_apply,
    hJ.complexInnerBilin_eq_zero_of_mem_oneZero (projOneZero hJ u).2 hw, zero_add]

section FiniteDimChern

variable [FiniteDimensional ℝ L]

/-- Canonical `ℂ`-linear isomorphism `ℂ ⊗[ℝ] L ≃ₗ[ℂ] Dual ℂ (ℂ ⊗[ℝ] L)` induced by
`complexInnerBilin`. -/
def complexInnerDualEquiv : (ℂ ⊗[ℝ] L) ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℝ] L) := by
  refine LinearEquiv.ofBijective (complexInnerBilin (L := L)) ?_
  have hinj : Function.Injective (complexInnerBilin (L := L)) := fun u v h ↦
    complexInnerBilin_ext_right fun w ↦ LinearMap.congr_fun h w
  have hdim : Module.finrank ℂ (ℂ ⊗[ℝ] L) = Module.finrank ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
    (Subspace.dual_finrank_eq (K := ℂ) (V := ℂ ⊗[ℝ] L)).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Dual functional defining the algebraic Chern connection on `ℂ ⊗[ℝ] L`. -/
def chernDualForm (hJ : IsHermitianLieStructure J) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℝ] L) where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦
            -complexInnerBilin (projOneZero hJ v : ℂ ⊗[ℝ] L)
                ⁅(projOneZero hJ u : ℂ ⊗[ℝ] L), (projZeroOne hJ w : ℂ ⊗[ℝ] L)⁆ +
              complexInnerBilin ⁅(projZeroOne hJ u : ℂ ⊗[ℝ] L), (projOneZero hJ v : ℂ ⊗[ℝ] L)⁆
                (projZeroOne hJ w : ℂ ⊗[ℝ] L) +
              complexInnerBilin ⁅(projOneZero hJ u : ℂ ⊗[ℝ] L), (projZeroOne hJ v : ℂ ⊗[ℝ] L)⁆
                (projOneZero hJ w : ℂ ⊗[ℝ] L) -
              complexInnerBilin (projZeroOne hJ v : ℂ ⊗[ℝ] L)
                ⁅(projZeroOne hJ u : ℂ ⊗[ℝ] L), (projOneZero hJ w : ℂ ⊗[ℝ] L)⁆
          map_add' := fun w₁ w₂ ↦ by
            let : LieRing (ℂ ⊗[ℝ] L) := inferInstance
            let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
            simp only [map_add, Submodule.coe_add, lie_add]; ring
          map_smul' := fun c w ↦ by
            let : LieRing (ℂ ⊗[ℝ] L) := inferInstance
            let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
            simp only [map_smul, SetLike.val_smul, lie_smul, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ by
        let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          Submodule.coe_add, lie_add]; ring
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by
        let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          SetLike.val_smul, lie_smul, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      Submodule.coe_add, add_lie]; ring
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      SetLike.val_smul, smul_lie, RingHom.id_apply, smul_eq_mul]; ring

/-- The algebraic Chern connection on the complexification `ℂ ⊗[ℝ] L` of a finite-dimensional
Hermitian metric Lie algebra `(L, J)`. -/
def chernConn (hJ : IsHermitianLieStructure J) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) :=
  (chernDualForm hJ).compr₂ (complexInnerDualEquiv (L := L)).symm.toLinearMap

private lemma complexInnerBilin_chernConn (hJ : IsHermitianLieStructure J) (u v w : ℂ ⊗[ℝ] L) :
    complexInnerBilin (chernConn hJ u v) w =
      -complexInnerBilin (projOneZero hJ v : ℂ ⊗[ℝ] L)
          ⁅(projOneZero hJ u : ℂ ⊗[ℝ] L), (projZeroOne hJ w : ℂ ⊗[ℝ] L)⁆ +
        complexInnerBilin ⁅(projZeroOne hJ u : ℂ ⊗[ℝ] L), (projOneZero hJ v : ℂ ⊗[ℝ] L)⁆
          (projZeroOne hJ w : ℂ ⊗[ℝ] L) +
        complexInnerBilin ⁅(projOneZero hJ u : ℂ ⊗[ℝ] L), (projZeroOne hJ v : ℂ ⊗[ℝ] L)⁆
          (projOneZero hJ w : ℂ ⊗[ℝ] L) -
        complexInnerBilin (projZeroOne hJ v : ℂ ⊗[ℝ] L)
          ⁅(projZeroOne hJ u : ℂ ⊗[ℝ] L), (projOneZero hJ w : ℂ ⊗[ℝ] L)⁆ :=
  LinearMap.congr_fun ((complexInnerDualEquiv (L := L)).apply_symm_apply (chernDualForm hJ u v)) w

omit [FiniteDimensional ℝ L] in
private lemma mem_oneZero_of_complexInnerBilin_eq_zero (hJ : IsHermitianLieStructure J)
    {x : ℂ ⊗[ℝ] L}
    (hx : ∀ w ∈ complexLieSubalgebraOfStructure hJ.toComplex, complexInnerBilin x w = 0) :
    x ∈ complexLieSubalgebraOfStructure hJ.toComplex := by
  have h20 : (projZeroOne hJ x : ℂ ⊗[ℝ] L) = 0 := by
    set z : ℂ ⊗[ℝ] L := (projZeroOne hJ x : ℂ ⊗[ℝ] L)
    have hz1 : TauCeti.tmulConj L z ∈ complexLieSubalgebraOfStructure hJ.toComplex :=
      (projZeroOne hJ x).2
    have h0 : complexInnerBilin ((projOneZero hJ x : ℂ ⊗[ℝ] L) + z) (TauCeti.tmulConj L z) = 0 := by
      simpa only [z, projOneZero_add_projZeroOne] using hx (TauCeti.tmulConj L z) hz1
    rw [map_add, LinearMap.add_apply,
      hJ.complexInnerBilin_eq_zero_of_mem_oneZero (projOneZero hJ x).2 hz1, zero_add] at h0
    exact (complexInnerBilin_self_conj_eq_zero_iff z).mp h0
  rw [← projOneZero_add_projZeroOne hJ x, h20, add_zero]
  exact (projOneZero hJ x).2

omit [FiniteDimensional ℝ L] in
private lemma mem_zeroOne_of_complexInnerBilin_eq_zero (hJ : IsHermitianLieStructure J)
    {x : ℂ ⊗[ℝ] L}
    (hx : ∀ w ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate,
      complexInnerBilin x w = 0) :
    x ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate := by
  have h10 : (projOneZero hJ x : ℂ ⊗[ℝ] L) = 0 := by
    set z : ℂ ⊗[ℝ] L := (projOneZero hJ x : ℂ ⊗[ℝ] L)
    have hz1 : TauCeti.tmulConj L z ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate := by
      rw [LieSubalgebra.mem_conjugate_iff, TauCeti.tmulConj_tmulConj]; exact (projOneZero hJ x).2
    have h0 : complexInnerBilin (z + (projZeroOne hJ x : ℂ ⊗[ℝ] L)) (TauCeti.tmulConj L z) = 0 := by
      simpa only [z, projOneZero_add_projZeroOne] using hx (TauCeti.tmulConj L z) hz1
    rw [map_add, LinearMap.add_apply,
      hJ.complexInnerBilin_eq_zero_of_mem_zeroOne (projZeroOne hJ x).2 hz1, add_zero] at h0
    exact (complexInnerBilin_self_conj_eq_zero_iff z).mp h0
  rw [← projOneZero_add_projZeroOne hJ x, h10, zero_add]
  exact (projZeroOne hJ x).2

/-- The Chern connection preserves the `(1,0)`-subalgebra. -/
theorem chernConn_mem_oneZero (hJ : IsHermitianLieStructure J) (u : ℂ ⊗[ℝ] L) {v : ℂ ⊗[ℝ] L}
    (hv : v ∈ complexLieSubalgebraOfStructure hJ.toComplex) :
    chernConn hJ u v ∈ complexLieSubalgebraOfStructure hJ.toComplex :=
  mem_oneZero_of_complexInnerBilin_eq_zero hJ fun w hw ↦ by
    let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
    simp [complexInnerBilin_chernConn, projZeroOne_of_mem_oneZero hJ hv,
      projZeroOne_of_mem_oneZero hJ hw]

/-- The Chern connection preserves the `(0,1)`-subalgebra. -/
theorem chernConn_mem_zeroOne (hJ : IsHermitianLieStructure J) (u : ℂ ⊗[ℝ] L) {v : ℂ ⊗[ℝ] L}
    (hv : v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
    chernConn hJ u v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate :=
  mem_zeroOne_of_complexInnerBilin_eq_zero hJ fun w hw ↦ by
    let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
    simp [complexInnerBilin_chernConn, projOneZero_of_mem_zeroOne hJ hv,
      projOneZero_of_mem_zeroOne hJ hw]

/-- Characterization of `chernConn hJ u v` on `(1,0)`-vectors via `complexInnerBilin`. -/
theorem chernConn_oneZero_oneZero_spec (hJ : IsHermitianLieStructure J) {u v w : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex)
    (hv : v ∈ complexLieSubalgebraOfStructure hJ.toComplex)
    (hw : w ∈ complexLieSubalgebraOfStructure hJ.toComplex) :
    complexInnerBilin (chernConn hJ u v) (TauCeti.tmulConj L w) =
      -complexInnerBilin v ⁅u, TauCeti.tmulConj L w⁆ := by
  have hw' : TauCeti.tmulConj L w ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate := by
    rw [LieSubalgebra.mem_conjugate_iff, TauCeti.tmulConj_tmulConj]; exact hw
  rw [complexInnerBilin_chernConn, projZeroOne_of_mem_oneZero hJ hu,
    projZeroOne_of_mem_oneZero hJ hv, projOneZero_of_mem_zeroOne hJ hw',
    coe_projOneZero_of_mem_oneZero hJ hu, coe_projOneZero_of_mem_oneZero hJ hv,
    coe_projZeroOne_of_mem_zeroOne hJ hw']
  simp

/-- Formula for `chernConn hJ u v` when `u` has type `(0,1)` and `v` has type `(1,0)`. -/
theorem chernConn_zeroOne_oneZero (hJ : IsHermitianLieStructure J) {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate)
    (hv : v ∈ complexLieSubalgebraOfStructure hJ.toComplex) :
    chernConn hJ u v = (projOneZero hJ ⁅u, v⁆ : ℂ ⊗[ℝ] L) := by
  refine complexInnerBilin_ext_right fun w ↦ ?_
  rw [complexInnerBilin_chernConn, projOneZero_of_mem_zeroOne hJ hu,
    projZeroOne_of_mem_oneZero hJ hv, coe_projZeroOne_of_mem_zeroOne hJ hu,
    coe_projOneZero_of_mem_oneZero hJ hv]
  simp only [ZeroMemClass.coe_zero, zero_lie, map_zero, LinearMap.zero_apply, neg_zero,
    zero_add, add_zero, sub_zero]
  rw [← complexInnerBilin_projOneZero_left hJ ⁅u, v⁆ (projZeroOne hJ w).2]
  conv_rhs => rw [← projOneZero_add_projZeroOne hJ w]
  rw [map_add,
    hJ.complexInnerBilin_eq_zero_of_mem_oneZero (projOneZero hJ ⁅u, v⁆).2 (projOneZero hJ w).2,
    zero_add]

/-- Formula for `chernConn hJ u v` when `u` has type `(1,0)` and `v` has type `(0,1)`. -/
theorem chernConn_oneZero_zeroOne (hJ : IsHermitianLieStructure J) {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex)
    (hv : v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
    chernConn hJ u v = (projZeroOne hJ ⁅u, v⁆ : ℂ ⊗[ℝ] L) := by
  refine complexInnerBilin_ext_right fun w ↦ ?_
  rw [complexInnerBilin_chernConn, projZeroOne_of_mem_oneZero hJ hu,
    projOneZero_of_mem_zeroOne hJ hv, coe_projOneZero_of_mem_oneZero hJ hu,
    coe_projZeroOne_of_mem_zeroOne hJ hv]
  simp only [ZeroMemClass.coe_zero, zero_lie, map_zero, LinearMap.zero_apply, neg_zero,
    zero_add, sub_zero]
  rw [← complexInnerBilin_projZeroOne_left hJ ⁅u, v⁆ (projOneZero hJ w).2]
  conv_rhs => rw [← projOneZero_add_projZeroOne hJ w]
  rw [map_add,
    hJ.complexInnerBilin_eq_zero_of_mem_zeroOne (projZeroOne hJ ⁅u, v⁆).2 (projZeroOne hJ w).2,
    add_zero]

/-- The Chern connection commutes with complex conjugation `TauCeti.tmulConj L`. -/
theorem chernConn_tmulConj (hJ : IsHermitianLieStructure J) (u v : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L (chernConn hJ u v) =
      chernConn hJ (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) := by
  refine complexInnerBilin_ext_right fun w ↦ ?_
  calc
    complexInnerBilin (TauCeti.tmulConj L (chernConn hJ u v)) w =
        starRingEnd ℂ (complexInnerBilin (chernConn hJ u v) (TauCeti.tmulConj L w)) := by
      rw [← complexInnerBilin_tmulConj, TauCeti.tmulConj_tmulConj]
    _ = complexInnerBilin (chernConn hJ (TauCeti.tmulConj L u) (TauCeti.tmulConj L v)) w := by
      rw [complexInnerBilin_chernConn, complexInnerBilin_chernConn]
      simp only [map_sub, map_add, map_neg, ← complexInnerBilin_tmulConj, tmulConj_lie,
        tmulConj_projOneZero, tmulConj_projZeroOne, TauCeti.tmulConj_tmulConj]
      ring

/-- Metric compatibility of the Chern connection with `complexInnerBilin`. -/
theorem complexInnerBilin_chernConn_add (hJ : IsHermitianLieStructure J) (u v w : ℂ ⊗[ℝ] L) :
    complexInnerBilin (chernConn hJ u v) w + complexInnerBilin v (chernConn hJ u w) = 0 := by
  rw [complexInnerBilin_symm v, complexInnerBilin_chernConn, complexInnerBilin_chernConn]
  rw [complexInnerBilin_symm ⁅(projOneZero hJ u : ℂ ⊗[ℝ] L), (projZeroOne hJ w : ℂ ⊗[ℝ] L)⁆
      (projOneZero hJ v : ℂ ⊗[ℝ] L),
    complexInnerBilin_symm ⁅(projZeroOne hJ u : ℂ ⊗[ℝ] L), (projOneZero hJ w : ℂ ⊗[ℝ] L)⁆
      (projZeroOne hJ v : ℂ ⊗[ℝ] L),
    complexInnerBilin_symm ⁅(projZeroOne hJ u : ℂ ⊗[ℝ] L), (projOneZero hJ v : ℂ ⊗[ℝ] L)⁆
      (projZeroOne hJ w : ℂ ⊗[ℝ] L),
    complexInnerBilin_symm ⁅(projOneZero hJ u : ℂ ⊗[ℝ] L), (projZeroOne hJ v : ℂ ⊗[ℝ] L)⁆
      (projOneZero hJ w : ℂ ⊗[ℝ] L)]
  ring

/-- The Chern connection commutes with the complexified complex structure `J.baseChange ℂ`. -/
theorem chernConn_baseChange_J (hJ : IsHermitianLieStructure J) (u v : ℂ ⊗[ℝ] L) :
    chernConn hJ u (J.baseChange ℂ v) = J.baseChange ℂ (chernConn hJ u v) := by
  have heig01 : ∀ x ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate,
      J.baseChange ℂ x = (-Complex.I) • x := fun x hx ↦ by
    have hx' : x ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
      rw [← conjugate_complexLieSubalgebraOfStructure hJ.toComplex]; exact hx
    exact Module.End.mem_eigenspace_iff.mp hx'
  rw [← projOneZero_add_projZeroOne hJ v, map_add, map_add, map_add, map_add]
  rw [(mem_complexLieSubalgebraOfStructure_iff hJ.toComplex).mp (projOneZero hJ v).2,
    heig01 _ (projZeroOne hJ v).2, map_smul, map_smul,
    (mem_complexLieSubalgebraOfStructure_iff hJ.toComplex).mp
      (chernConn_mem_oneZero hJ u (projOneZero hJ v).2),
    heig01 _ (chernConn_mem_zeroOne hJ u (projZeroOne hJ v).2)]

/-- Uniqueness of the algebraic Chern connection from metric compatibility, parallelism of `J`,
and vanishing of the `(1,1)`-torsion. -/
theorem eq_chernConn_of_spec (hJ : IsHermitianLieStructure J)
    (D : (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L))
    (hmet : ∀ u v w : ℂ ⊗[ℝ] L,
      complexInnerBilin (D u v) w + complexInnerBilin v (D u w) = 0)
    (hJpar : ∀ u v : ℂ ⊗[ℝ] L, D u (J.baseChange ℂ v) = J.baseChange ℂ (D u v))
    (htor11 : ∀ u ∈ complexLieSubalgebraOfStructure hJ.toComplex,
      ∀ v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate, D u v - D v u = ⁅u, v⁆) :
    D = chernConn hJ := by
  have hD10 (u : ℂ ⊗[ℝ] L) {v : ℂ ⊗[ℝ] L} (hv : v ∈ complexLieSubalgebraOfStructure hJ.toComplex) :
      D u v ∈ complexLieSubalgebraOfStructure hJ.toComplex := by
    rw [mem_complexLieSubalgebraOfStructure_iff] at hv ⊢; rw [← hJpar, hv, map_smul]
  have hD01 (u : ℂ ⊗[ℝ] L) {v : ℂ ⊗[ℝ] L}
      (hv : v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
      D u v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate := by
    change D u v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate.toSubmodule
    rw [conjugate_complexLieSubalgebraOfStructure, Module.End.mem_eigenspace_iff, ← hJpar]
    have hv' : v ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
      rw [← conjugate_complexLieSubalgebraOfStructure hJ.toComplex]; exact hv
    rw [Module.End.mem_eigenspace_iff.mp hv', map_smul]
  have hmix1 {u v : ℂ ⊗[ℝ] L} (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex)
      (hv : v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
      D u v = chernConn hJ u v := by
    rw [chernConn_oneZero_zeroOne hJ hu hv]
    have h := congrArg (fun x ↦ (projZeroOne hJ x : ℂ ⊗[ℝ] L)) (htor11 u hu v hv)
    simpa [coe_projZeroOne_of_mem_zeroOne hJ (hD01 u hv),
      projZeroOne_of_mem_oneZero hJ (hD10 v hu)] using h
  have hmix2 {u v : ℂ ⊗[ℝ] L} (hu : u ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate)
      (hv : v ∈ complexLieSubalgebraOfStructure hJ.toComplex) : D u v = chernConn hJ u v := by
    rw [chernConn_zeroOne_oneZero hJ hu hv]
    have h := congrArg (fun x ↦ (projOneZero hJ x : ℂ ⊗[ℝ] L)) (htor11 v hv u hu)
    rw [map_sub, Submodule.coe_sub, projOneZero_of_mem_zeroOne hJ (hD01 v hu),
      ZeroMemClass.coe_zero, zero_sub, coe_projOneZero_of_mem_oneZero hJ (hD10 u hv),
      ← lie_skew v u, map_neg, Submodule.coe_neg] at h
    exact neg_inj.mp h
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ complexInnerBilin_ext_right fun w ↦ ?_
  rw [← projOneZero_add_projZeroOne hJ u, ← projOneZero_add_projZeroOne hJ v,
    ← projOneZero_add_projZeroOne hJ w]
  simp only [map_add, LinearMap.add_apply]
  set u₁ := projOneZero hJ u; set u₂ := projZeroOne hJ u
  set v₁ := projOneZero hJ v; set v₂ := projZeroOne hJ v
  set w₁ := projOneZero hJ w; set w₂ := projZeroOne hJ w
  have h10 : complexInnerBilin (D u₁ v₁) w₂ = complexInnerBilin (chernConn hJ u₁ v₁) w₂ := by
    have h1 := hmet u₁ v₁ w₂; have h2 := complexInnerBilin_chernConn_add hJ u₁ v₁ w₂
    rw [hmix1 u₁.2 w₂.2] at h1; linear_combination h1 - h2
  have h01 : complexInnerBilin (D u₂ v₂) w₁ = complexInnerBilin (chernConn hJ u₂ v₂) w₁ := by
    have h1 := hmet u₂ v₂ w₁; have h2 := complexInnerBilin_chernConn_add hJ u₂ v₂ w₁
    rw [hmix2 u₂.2 w₁.2] at h1; linear_combination h1 - h2
  rw [hmix1 u₁.2 v₂.2, hmix2 u₂.2 v₁.2, h10, h01,
    hJ.complexInnerBilin_eq_zero_of_mem_oneZero (hD10 u₁ v₁.2) w₁.2,
    hJ.complexInnerBilin_eq_zero_of_mem_oneZero (chernConn_mem_oneZero hJ u₁ v₁.2) w₁.2,
    hJ.complexInnerBilin_eq_zero_of_mem_zeroOne (hD01 u₂ v₂.2) w₂.2,
    hJ.complexInnerBilin_eq_zero_of_mem_zeroOne (chernConn_mem_zeroOne hJ u₂ v₂.2) w₂.2]

/-- The algebraic Chern torsion `T(u, v) = ∇^c_u v - ∇^c_v u - [u, v]` on `ℂ ⊗[ℝ] L`. -/
def chernTorsion (hJ : IsHermitianLieStructure J) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) :=
  chernConn hJ - (chernConn hJ).flip - lieBracket ℂ (ℂ ⊗[ℝ] L)
/-- Definitional unfolding of `PaperLib.LieAlgebra.chernTorsion`. -/
theorem chernTorsion_def (hJ : IsHermitianLieStructure J) :
    chernTorsion hJ = chernConn hJ - (chernConn hJ).flip - lieBracket ℂ (ℂ ⊗[ℝ] L) := by
  rfl
@[simp, grind =] theorem chernTorsion_apply (hJ : IsHermitianLieStructure J) (u v : ℂ ⊗[ℝ] L) :
    chernTorsion hJ u v = chernConn hJ u v - chernConn hJ v u - ⁅u, v⁆ := by rfl
/-- Skew-symmetry of the Chern torsion. -/
theorem chernTorsion_skew (hJ : IsHermitianLieStructure J) (u v : ℂ ⊗[ℝ] L) :
    chernTorsion hJ v u = -chernTorsion hJ u v := by
  simp only [chernTorsion_apply, ← lie_skew u v]; abel
/-- Compatibility of the Chern torsion with complex conjugation `TauCeti.tmulConj L`. -/
theorem chernTorsion_tmulConj (hJ : IsHermitianLieStructure J) (u v : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L (chernTorsion hJ u v) =
      chernTorsion hJ (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) := by
  simp only [chernTorsion_apply, map_sub, chernConn_tmulConj, tmulConj_lie]
/-- Vanishing of the `(1,1)`-part of the Chern torsion. -/
theorem chernTorsion_oneZero_zeroOne (hJ : IsHermitianLieStructure J) {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex)
    (hv : v ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate) :
    chernTorsion hJ u v = 0 := by
  rw [chernTorsion_apply, chernConn_oneZero_zeroOne hJ hu hv, chernConn_zeroOne_oneZero hJ hv hu,
    ← lie_skew v u, map_neg, Submodule.coe_neg, sub_neg_eq_add, add_comm,
    projOneZero_add_projZeroOne, sub_self]
/-- The Chern torsion maps pairs of `(1,0)`-vectors into the `(1,0)`-subalgebra. -/
theorem chernTorsion_mem_oneZero (hJ : IsHermitianLieStructure J) {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex)
    (hv : v ∈ complexLieSubalgebraOfStructure hJ.toComplex) :
    chernTorsion hJ u v ∈ complexLieSubalgebraOfStructure hJ.toComplex :=
  (complexLieSubalgebraOfStructure hJ.toComplex).sub_mem
    ((complexLieSubalgebraOfStructure hJ.toComplex).sub_mem
      (chernConn_mem_oneZero hJ u hv) (chernConn_mem_oneZero hJ v hu))
    ((complexLieSubalgebraOfStructure hJ.toComplex).lie_mem hu hv)

/-- **Four-way Kähler equivalence on metric Lie algebras.** For a Hermitian structure `J` on a
finite-dimensional real metric Lie algebra `L`, the following are equivalent:
1. `J` is Kähler (`∇_X (J Y) = J (∇_X Y)`),
2. the Chern connection equals the complexified Levi-Civita connection,
3. the Chern torsion vanishes identically,
4. the fundamental Kähler 2-form is closed:
   `⟪J [X, Y], Z⟫ + ⟪J [Y, Z], X⟫ + ⟪J [Z, X], Y⟫ = 0` for all `X, Y, Z : L`. -/
theorem isKahlerLieStructure_tfae (hJ : IsHermitianLieStructure J) :
    List.TFAE [
      IsKahlerLieStructure J,
      chernConn hJ = complexMetricLeviCivita,
      chernTorsion hJ = 0,
      ∀ X Y Z : L, ⟪J ⁅X, Y⁆, Z⟫ + ⟪J ⁅Y, Z⁆, X⟫ + ⟪J ⁅Z, X⁆, Y⟫ = 0
    ] := by
  tfae_have 1 → 2 := fun hK ↦ by
    have hJpar : ∀ u v : ℂ ⊗[ℝ] L,
        complexMetricLeviCivita u (J.baseChange ℂ v) =
          J.baseChange ℂ (complexMetricLeviCivita u v) := fun u v ↦ by
      induction u with
      | tmul a x =>
        induction v with
        | tmul b y => simp only [LinearMap.baseChange_tmul, complexMetricLeviCivita_tmul, hK.2]
        | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    exact (eq_chernConn_of_spec hJ complexMetricLeviCivita
      complexInnerBilin_complexMetricLeviCivita_add hJpar
      (fun u _ v _ ↦ complexMetricLeviCivita_sub_swap u v)).symm
  tfae_have 2 → 3 := fun hEq ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
    simp only [chernTorsion_apply, hEq, complexMetricLeviCivita_sub_swap, sub_self,
      LinearMap.zero_apply]
  tfae_have 3 → 2 := fun hT ↦
    eq_complexMetricLeviCivita_of_torsionFree_of_metricCompatible (chernConn hJ)
      (fun u v ↦ sub_eq_zero.mp (by
        simpa [chernTorsion_apply] using LinearMap.congr_fun (LinearMap.congr_fun hT u) v))
      (complexInnerBilin_chernConn_add hJ)
  tfae_have 2 → 1 := fun hEq ↦ ⟨hJ, fun X Y ↦ by
    have h := chernConn_baseChange_J hJ ((1 : ℂ) ⊗ₜ[ℝ] X) ((1 : ℂ) ⊗ₜ[ℝ] Y)
    rw [hEq] at h
    simp only [LinearMap.baseChange_tmul, complexMetricLeviCivita_tmul, one_mul] at h
    have hre := congrArg (TauCeti.realPart L) h
    simpa only [TauCeti.realPart_tmul, Complex.one_re, one_smul] using hre⟩
  tfae_have 1 → 4 := fun hK X Y Z ↦ by
    have hbr (A B C : L) :
        ⟪J ⁅A, B⁆, C⟫ = ⟪metricLeviCivita A (J B), C⟫ - ⟪metricLeviCivita B (J A), C⟫ := by
      rw [← metricLeviCivita_sub_swap A B, map_sub, ← hK.2, ← hK.2, inner_sub_left]
    have hc (A B C : L) :
        ⟪metricLeviCivita A (J B), C⟫ - ⟪metricLeviCivita A (J C), B⟫ = 0 := by
      rw [hK.2 A C, hJ.inner_apply_left, real_inner_comm (J B) (metricLeviCivita A C),
        sub_neg_eq_add, inner_metricLeviCivita_add]
    rw [hbr X Y Z, hbr Y Z X, hbr Z X Y]
    linear_combination hc X Y Z + hc Y Z X + hc Z X Y
  tfae_have 4 → 1 := fun hω ↦ ⟨hJ, fun X Y ↦ ext_inner_right ℝ fun Z ↦ by
    have hA := hω X (J Y) (J Z)
    rw [hJ.inner_apply_apply, hJ.inner_apply_apply] at hA
    have hint : J ⁅J Y, J Z⁆ = J ⁅Y, Z⁆ - ⁅J Y, Z⁆ - ⁅Y, J Z⁆ := by
      have hi := congrArg J (hJ.integrability Y Z)
      simp only [map_add, map_sub, map_zero, hJ.apply_apply] at hi
      have hneg : -(J ⁅Y, Z⁆ - J ⁅J Y, J Z⁆ + -⁅J Y, Z⁆ + -⁅Y, J Z⁆) = 0 := by rw [hi, neg_zero]
      rw [← sub_eq_zero, ← hneg]; abel
    rw [hint, inner_sub_left, inner_sub_left] at hA
    have hB := hω X Y Z
    have hL := two_mul_inner_metricLeviCivita X (J Y) Z
    have hR := two_mul_inner_metricLeviCivita X Y (J Z)
    rw [hJ.inner_apply_left (metricLeviCivita X Y) Z]
    have hZX : ⟪⁅Z, X⁆, J Y⟫ = -⟪J ⁅Z, X⁆, Y⟫ := by rw [hJ.inner_apply_left, neg_neg]
    have hXY : ⟪⁅X, Y⁆, J Z⟫ = -⟪J ⁅X, Y⁆, Z⟫ := by rw [hJ.inner_apply_left, neg_neg]
    rw [hZX] at hL; rw [hXY] at hR; linarith⟩
  tfae_finish

/-- A Hermitian structure `J` is Kähler iff its Chern torsion vanishes on all pairs of
`(1,0)`-vectors. -/
theorem isKahlerLieStructure_iff_chernTorsion_oneZero_eq_zero (hJ : IsHermitianLieStructure J) :
    IsKahlerLieStructure J ↔
      ∀ u ∈ complexLieSubalgebraOfStructure hJ.toComplex,
        ∀ v ∈ complexLieSubalgebraOfStructure hJ.toComplex, chernTorsion hJ u v = 0 := by
  have htfae : IsKahlerLieStructure J ↔ chernTorsion hJ = 0 :=
    (isKahlerLieStructure_tfae hJ).out 1 3
  rw [htfae]
  refine ⟨fun h u _ v _ ↦ by simp [h], fun h ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  rw [← projOneZero_add_projZeroOne hJ u, ← projOneZero_add_projZeroOne hJ v]
  simp only [map_add, LinearMap.add_apply, LinearMap.zero_apply]
  have h11 := h _ (projOneZero hJ u).2 _ (projOneZero hJ v).2
  have h12 := chernTorsion_oneZero_zeroOne hJ (projOneZero hJ u).2 (projZeroOne hJ v).2
  have h21 : chernTorsion hJ (projZeroOne hJ u) (projOneZero hJ v) = 0 := by
    rw [chernTorsion_skew,
      chernTorsion_oneZero_zeroOne hJ (projOneZero hJ v).2 (projZeroOne hJ u).2, neg_zero]
  have h22 : chernTorsion hJ (projZeroOne hJ u) (projZeroOne hJ v) = 0 := by
    have hc : TauCeti.tmulConj L (chernTorsion hJ (projZeroOne hJ u) (projZeroOne hJ v)) = 0 := by
      rw [chernTorsion_tmulConj]; exact h _ (projZeroOne hJ u).2 _ (projZeroOne hJ v).2
    simpa only [TauCeti.tmulConj_tmulConj, map_zero] using congrArg (TauCeti.tmulConj L) hc
  rw [h11, h12, h21, h22, add_zero, add_zero]

end FiniteDimChern

end ChernConnection

/-! ### 4. Complexified Frame Calculus, Structure Constants, Bianchi Identities, and Torsion -/

section FrameBasic

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
  {ι : Type*} (e : Module.Basis ι ℂ (complexLieSubalgebraOfStructure hJ.toComplex))

/-- The Hermitian metric matrix `g_{i \bar{j}} = complexInnerBilin (e i) (conj (e j))` of a
`(1,0)`-frame `e`. -/
def frameMetric : Matrix ι ι ℂ :=
  fun i j ↦ complexInnerBilin (e i : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (e j))
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameMetric`. -/
theorem frameMetric_def (i j : ι) :
    frameMetric hJ e i j = complexInnerBilin (e i : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (e j)) := by rfl
@[simp, grind =] theorem frameMetric_apply (i j : ι) :
    frameMetric hJ e i j = complexInnerBilin (e i : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (e j)) := by rfl
/-- The frame metric matrix `(g_{i \bar{j}})` is Hermitian. -/
theorem frameMetric_isHermitian : (frameMetric hJ e).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, frameMetric_apply, frameMetric_apply, RCLike.star_def,
    ← complexInnerBilin_tmulConj, TauCeti.tmulConj_tmulConj, complexInnerBilin_symm]

/-- The dual `(1,0)`-coframe element `φ_i : ℂ ⊗[ℝ] L →ₗ[ℂ] ℂ` extending `e.coord i` by zero on
`(0,1)`. -/
def frameDual (i : ι) : (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ := (e.coord i).comp (projOneZero hJ)
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameDual`. -/
theorem frameDual_def (i : ι) : frameDual hJ e i = (e.coord i).comp (projOneZero hJ) := by rfl
theorem frameDual_apply (i : ι) (u : ℂ ⊗[ℝ] L) :
    frameDual hJ e i u = e.coord i (projOneZero hJ u) := by rfl
/-- Vanishing of `frameDual hJ e i` on conjugate `(0,1)`-frame vectors `conj (e j)`. -/
@[simp] theorem frameDual_conj_frame (i j : ι) :
    frameDual hJ e i (TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)) = 0 := by
  have hmem : TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L) ∈
      (complexLieSubalgebraOfStructure hJ.toComplex).conjugate := by
    rw [LieSubalgebra.mem_conjugate_iff, TauCeti.tmulConj_tmulConj]; exact (e j).2
  rw [frameDual_apply, projOneZero_of_mem_zeroOne hJ hmem, map_zero]

/-- The conjugate `(0,1)`-coframe element `bar φ_i (u) = conj (φ_i (conj u))`. -/
def frameDualConj (i : ι) (u : ℂ ⊗[ℝ] L) : ℂ :=
  starRingEnd ℂ (frameDual hJ e i (TauCeti.tmulConj L u))
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameDualConj`. -/
theorem frameDualConj_def (i : ι) (u : ℂ ⊗[ℝ] L) :
    frameDualConj hJ e i u = starRingEnd ℂ (frameDual hJ e i (TauCeti.tmulConj L u)) := by rfl
theorem frameDualConj_apply (i : ι) (u : ℂ ⊗[ℝ] L) :
    frameDualConj hJ e i u = starRingEnd ℂ (frameDual hJ e i (TauCeti.tmulConj L u)) := by rfl
@[simp] theorem frameDualConj_zero (i : ι) : frameDualConj hJ e i 0 = 0 := by
  simp [frameDualConj_apply, frameDual_apply]
@[simp] theorem frameDualConj_add (i : ι) (u v : ℂ ⊗[ℝ] L) :
    frameDualConj hJ e i (u + v) = frameDualConj hJ e i u + frameDualConj hJ e i v := by
  simp [frameDualConj_apply]
@[simp] theorem frameDualConj_neg (i : ι) (u : ℂ ⊗[ℝ] L) :
    frameDualConj hJ e i (-u) = -frameDualConj hJ e i u := by simp [frameDualConj_apply]
@[simp] theorem frameDualConj_sub (i : ι) (u v : ℂ ⊗[ℝ] L) :
    frameDualConj hJ e i (u - v) = frameDualConj hJ e i u - frameDualConj hJ e i v := by
  simp [frameDualConj_apply]
@[simp] theorem frameDualConj_smul (i : ι) (c : ℂ) (u : ℂ ⊗[ℝ] L) :
    frameDualConj hJ e i (c • u) = c * frameDualConj hJ e i u := by
  simp [frameDualConj_apply, map_smulₛₗ]
/-- Additivity of `frameDualConj` over finite sums. -/
theorem frameDualConj_sum {α : Type*} (s : Finset α) (f : α → ℂ ⊗[ℝ] L) (i : ι) :
    frameDualConj hJ e i (∑ a ∈ s, f a) = ∑ a ∈ s, frameDualConj hJ e i (f a) := by
  simp [frameDualConj_apply]
/-- Vanishing of `frameDualConj hJ e i` on `(1,0)`-vectors. -/
theorem frameDualConj_of_mem_oneZero (i : ι) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexLieSubalgebraOfStructure hJ.toComplex) : frameDualConj hJ e i u = 0 := by
  have hconj : TauCeti.tmulConj L u ∈ (complexLieSubalgebraOfStructure hJ.toComplex).conjugate := by
    rw [LieSubalgebra.mem_conjugate_iff, TauCeti.tmulConj_tmulConj]; exact hu
  rw [frameDualConj_apply, frameDual_apply, projOneZero_of_mem_zeroOne hJ hconj, map_zero, map_zero]
/-- Evaluation of `frameDualConj hJ e i` on a `(1,0)`-frame vector `e j`. -/
@[simp] theorem frameDualConj_frame (i j : ι) : frameDualConj hJ e i (e j : ℂ ⊗[ℝ] L) = 0 :=
  frameDualConj_of_mem_oneZero hJ e i (e j).2
/-- Structure constants `C_{ik}^j = φ_j([e_i, e_k])` of the `(1,0)`-frame `e`. -/
def frameC (i k j : ι) : ℂ := frameDual hJ e j ⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameC`. -/
theorem frameC_def (i k j : ι) :
    frameC hJ e i k j = frameDual hJ e j ⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆ := by rfl
theorem frameC_apply (i k j : ι) :
    frameC hJ e i k j = frameDual hJ e j ⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆ := by rfl
/-- Structure constants `D_{ik}^j = bar φ_i([\bar{e}_j, e_k])` of the `(1,0)`-frame `e`. -/
def frameD (i k j : ι) : ℂ := frameDualConj hJ e i ⁅TauCeti.tmulConj L (e j), (e k : ℂ ⊗[ℝ] L)⁆
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameD`. -/
theorem frameD_def (i k j : ι) :
    frameD hJ e i k j = frameDualConj hJ e i ⁅TauCeti.tmulConj L (e j), (e k : ℂ ⊗[ℝ] L)⁆ := by rfl
theorem frameD_apply (i k j : ι) :
    frameD hJ e i k j = frameDualConj hJ e i ⁅TauCeti.tmulConj L (e j), (e k : ℂ ⊗[ℝ] L)⁆ := by rfl
/-- Skew-symmetry `C_{ki}^j = -C_{ik}^j` of the `(1,0)`-frame structure constants `C`. -/
theorem frameC_skew (i k j : ι) : frameC hJ e k i j = -frameC hJ e i k j := by
  rw [frameC_apply, frameC_apply, ← lie_skew (e k : ℂ ⊗[ℝ] L) (e i : ℂ ⊗[ℝ] L), map_neg]
/-- Vanishing on the diagonal `C_{ii}^j = 0`. -/
@[simp] theorem frameC_self (i j : ι) : frameC hJ e i i j = 0 := by
  rw [frameC_apply, lie_self, map_zero]
/-- Components `T_{ik}^j = φ_j(T(e_i, e_k))` of the Chern torsion with respect to a `(1,0)`-frame
`e`. -/
def frameChernTorsion [FiniteDimensional ℝ L] (i k j : ι) : ℂ :=
  frameDual hJ e j (chernTorsion hJ (e i) (e k))
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameChernTorsion`. -/
theorem frameChernTorsion_def [FiniteDimensional ℝ L] (i k j : ι) :
    frameChernTorsion hJ e i k j = frameDual hJ e j (chernTorsion hJ (e i) (e k)) := by rfl
@[simp, grind =] theorem frameChernTorsion_apply [FiniteDimensional ℝ L] (i k j : ι) :
    frameChernTorsion hJ e i k j = frameDual hJ e j (chernTorsion hJ (e i) (e k)) := by rfl
/-- Skew-symmetry `T_{ki}^j = -T_{ik}^j` of the Chern torsion components. -/
theorem frameChernTorsion_skew [FiniteDimensional ℝ L] (i k j : ι) :
    frameChernTorsion hJ e k i j = -frameChernTorsion hJ e i k j := by
  rw [frameChernTorsion_apply, frameChernTorsion_apply, chernTorsion_skew, map_neg]

end FrameBasic

section FrameDecidable

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
  {ι : Type*} [DecidableEq ι] (e : Module.Basis ι ℂ (complexLieSubalgebraOfStructure hJ.toComplex))

/-- Evaluation of `frameDual hJ e i` on a `(1,0)`-frame vector `e j`. -/
@[simp] theorem frameDual_frame (i j : ι) :
    frameDual hJ e i (e j : ℂ ⊗[ℝ] L) = if i = j then 1 else 0 := by
  have hproj : projOneZero hJ (e j : ℂ ⊗[ℝ] L) = e j :=
    Subtype.ext (coe_projOneZero_of_mem_oneZero hJ (e j).2)
  rw [frameDual_apply, hproj, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij]

/-- Evaluation of `frameDualConj hJ e i` on a conjugate `(0,1)`-frame vector `conj (e j)`. -/
@[simp] theorem frameDualConj_conj_frame (i j : ι) :
    frameDualConj hJ e i (TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)) = if i = j then 1 else 0 := by
  rw [frameDualConj_apply, TauCeti.tmulConj_tmulConj, frameDual_frame]
  split_ifs <;> simp

end FrameDecidable

section FrameFintype

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
  {ι : Type*} [Fintype ι] (e : Module.Basis ι ℂ (complexLieSubalgebraOfStructure hJ.toComplex))

private lemma complexInnerBilin_linearCombination_conj (c : ι → ℂ) :
    complexInnerBilin (∑ i, c i • (e i : ℂ ⊗[ℝ] L))
        (TauCeti.tmulConj L (∑ j, c j • (e j : ℂ ⊗[ℝ] L))) =
      ∑ i, ∑ j, c i * starRingEnd ℂ (c j) * frameMetric hJ e i j := by
  have htc (j : ι) : TauCeti.tmulConj L (c j • (e j : ℂ ⊗[ℝ] L)) =
      starRingEnd ℂ (c j) • TauCeti.tmulConj L (e j) := map_smulₛₗ _ _ _
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [htc j, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, frameMetric_apply]
  ring

/-- Positive-semidefiniteness of the real part of the frame metric Hermitian form. -/
theorem frameMetric_posDef_re (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, c i * starRingEnd ℂ (c j) * frameMetric hJ e i j).re := by
  rw [← complexInnerBilin_linearCombination_conj]; exact complexInnerBilin_self_conj_re_nonneg _

/-- Positive-definiteness of the frame metric: `∑ i j, c i * conj (c j) * g_{i \bar{j}} = 0`
iff `c = 0`. -/
theorem frameMetric_posDef_eq_zero_iff (c : ι → ℂ) :
    (∑ i, ∑ j, c i * starRingEnd ℂ (c j) * frameMetric hJ e i j) = 0 ↔ c = 0 := by
  rw [← complexInnerBilin_linearCombination_conj, complexInnerBilin_self_conj_eq_zero_iff]
  have hsum : (∑ i, c i • (e i : ℂ ⊗[ℝ] L)) = ((∑ i, c i • e i :
      complexLieSubalgebraOfStructure hJ.toComplex) : ℂ ⊗[ℝ] L) := by simp
  rw [hsum, ZeroMemClass.coe_eq_zero]
  exact ⟨fun h ↦ funext (Fintype.linearIndependent_iff.mp e.linearIndependent c h),
    fun h ↦ by simp [h]⟩

/-- Positive-definiteness of the frame metric in conjugate convention:
`∑ i j, conj (c i) * c j * g_{i \bar{j}} = 0` iff `c = 0`. -/
theorem frameMetric_posDef_conj_eq_zero_iff (c : ι → ℂ) :
    (∑ i, ∑ j, starRingEnd ℂ (c i) * c j * frameMetric hJ e i j) = 0 ↔ c = 0 := by
  have h := frameMetric_posDef_eq_zero_iff hJ e (fun i ↦ starRingEnd ℂ (c i))
  simp only [starRingEnd_self_apply] at h
  rw [h]
  refine ⟨fun hc ↦ funext fun i ↦ (map_eq_zero (starRingEnd ℂ)).mp (congr_fun hc i), fun hc ↦ ?_⟩
  subst hc; ext i; simp

private lemma coe_eq_sum_coord (X : complexLieSubalgebraOfStructure hJ.toComplex) :
    (X : ℂ ⊗[ℝ] L) = ∑ i, e.coord i X • (e i : ℂ ⊗[ℝ] L) := by
  have h := congrArg (complexLieSubalgebraOfStructure hJ.toComplex).toSubmodule.subtype
    (e.sum_repr X).symm
  simpa only [map_sum, map_smul, Submodule.coe_subtype, Module.Basis.coord_apply] using h

/-- Expansion of any vector `u : ℂ ⊗[ℝ] L` in the `(1,0)`-frame `e` and its conjugate frame. -/
theorem eq_sum_frameDual_add_frameDualConj (u : ℂ ⊗[ℝ] L) :
    u = ∑ i, frameDual hJ e i u • (e i : ℂ ⊗[ℝ] L) +
      ∑ i, frameDualConj hJ e i u • TauCeti.tmulConj L (e i) := by
  have h1 : (projOneZero hJ u : ℂ ⊗[ℝ] L) = ∑ i, frameDual hJ e i u • (e i : ℂ ⊗[ℝ] L) :=
    coe_eq_sum_coord hJ e (projOneZero hJ u)
  have h2 : (projZeroOne hJ u : ℂ ⊗[ℝ] L) =
      ∑ i, frameDualConj hJ e i u • TauCeti.tmulConj L (e i) := by
    have hr := congrArg (TauCeti.tmulConj L) (coe_eq_sum_coord hJ e (projOneZero hJ
      (TauCeti.tmulConj L u)))
    rw [tmulConj_projOneZero, TauCeti.tmulConj_tmulConj] at hr
    simpa only [map_sum, map_smulₛₗ, frameDualConj_apply, frameDual_apply] using hr
  rw [← h1, ← h2, projOneZero_add_projZeroOne]

/-- Expansion of `[e_i, e_j]` in the `(1,0)`-frame `e`. -/
theorem bracket_frame_frame (i j : ι) :
    ⁅(e i : ℂ ⊗[ℝ] L), (e j : ℂ ⊗[ℝ] L)⁆ = ∑ k, frameC hJ e i j k • (e k : ℂ ⊗[ℝ] L) := by
  have hmem : ⁅(e i : ℂ ⊗[ℝ] L), (e j : ℂ ⊗[ℝ] L)⁆ ∈ complexLieSubalgebraOfStructure hJ.toComplex :=
    (complexLieSubalgebraOfStructure hJ.toComplex).lie_mem (e i).2 (e j).2
  conv_lhs => rw [eq_sum_frameDual_add_frameDualConj hJ e ⁅(e i : ℂ ⊗[ℝ] L), (e j : ℂ ⊗[ℝ] L)⁆]
  simp only [frameDualConj_of_mem_oneZero hJ e _ hmem, zero_smul, Finset.sum_const_zero, add_zero,
    frameC_apply]

/-- Expansion of `[e_i, \bar{e}_j]` in the `(1,0)`-frame `e` and its conjugate frame. -/
theorem bracket_frame_conj (i j : ι) :
    ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j)⁆ =
      ∑ k, (starRingEnd ℂ (frameD hJ e k j i) • (e k : ℂ ⊗[ℝ] L) -
        frameD hJ e k i j • TauCeti.tmulConj L (e k)) := by
  conv_lhs =>
    rw [eq_sum_frameDual_add_frameDualConj hJ e ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j)⁆]
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frameD_apply, frameDualConj_apply, starRingEnd_self_apply, tmulConj_lie,
      TauCeti.tmulConj_tmulConj]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frameD_apply, ← lie_skew (e i : ℂ ⊗[ℝ] L), frameDualConj_neg, neg_smul]

/-- First Bianchi identity (part 1) for the `(1,0)`-frame structure constants `C`. -/
theorem frame_bianchi_one (i j k l : ι) :
    ∑ t, (frameC hJ e i j t * frameC hJ e t k l + frameC hJ e j k t * frameC hJ e t i l +
      frameC hJ e k i t * frameC hJ e t j l) = 0 := by
  let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
  have hjac : ⁅⁅(e i : ℂ ⊗[ℝ] L), (e j : ℂ ⊗[ℝ] L)⁆, (e k : ℂ ⊗[ℝ] L)⁆ +
      ⁅⁅(e j : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆, (e i : ℂ ⊗[ℝ] L)⁆ +
      ⁅⁅(e k : ℂ ⊗[ℝ] L), (e i : ℂ ⊗[ℝ] L)⁆, (e j : ℂ ⊗[ℝ] L)⁆ = 0 := by
    have h := lie_jacobi (e k : ℂ ⊗[ℝ] L) (e i : ℂ ⊗[ℝ] L) (e j : ℂ ⊗[ℝ] L)
    rw [← lie_skew (e k : ℂ ⊗[ℝ] L) ⁅(e i : ℂ ⊗[ℝ] L), (e j : ℂ ⊗[ℝ] L)⁆,
      ← lie_skew (e i : ℂ ⊗[ℝ] L) ⁅(e j : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆,
      ← lie_skew (e j : ℂ ⊗[ℝ] L) ⁅(e k : ℂ ⊗[ℝ] L), (e i : ℂ ⊗[ℝ] L)⁆] at h
    have hneg := congrArg Neg.neg h; rw [neg_zero] at hneg; rw [← hneg]; abel
  have hterm (a b c : ι) :
      frameDual hJ e l ⁅⁅(e a : ℂ ⊗[ℝ] L), (e b : ℂ ⊗[ℝ] L)⁆, (e c : ℂ ⊗[ℝ] L)⁆ =
        ∑ t, frameC hJ e a b t * frameC hJ e t c l := by
    rw [bracket_frame_frame hJ e a b, sum_lie, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [smul_lie, map_smul, smul_eq_mul, ← frameC_apply hJ e t c l]
  have happ := congrArg (frameDual hJ e l) hjac
  rw [map_add, map_add, map_zero, hterm i j k, hterm j k i, hterm k i j, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib] at happ
  exact happ

/-- First Bianchi identity (part 2) coupling `C` and `D`. -/
theorem frame_bianchi_two (i j k l : ι) :
    ∑ t, (frameC hJ e i k t * frameD hJ e j t l + frameD hJ e j i t * frameD hJ e t k l -
      frameD hJ e j k t * frameD hJ e t i l) = 0 := by
  let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
  have hleib : ⁅TauCeti.tmulConj L (e l), ⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆⁆ -
      ⁅⁅TauCeti.tmulConj L (e l), (e i : ℂ ⊗[ℝ] L)⁆, (e k : ℂ ⊗[ℝ] L)⁆ -
      ⁅(e i : ℂ ⊗[ℝ] L), ⁅TauCeti.tmulConj L (e l), (e k : ℂ ⊗[ℝ] L)⁆⁆ = 0 := by
    rw [leibniz_lie]; abel
  have h1 : frameDualConj hJ e j
      ⁅TauCeti.tmulConj L (e l), ⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆⁆ =
      ∑ t, frameC hJ e i k t * frameD hJ e j t l := by
    rw [bracket_frame_frame hJ e i k, lie_sum, frameDualConj_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [lie_smul, frameDualConj_smul, frameD_apply]
  have hcross (a b : ι) :
      frameDualConj hJ e j ⁅⁅TauCeti.tmulConj L (e l), (e a : ℂ ⊗[ℝ] L)⁆, (e b : ℂ ⊗[ℝ] L)⁆ =
        ∑ t, frameD hJ e j b t * frameD hJ e t a l := by
    rw [← lie_skew (TauCeti.tmulConj L (e l)) (e a : ℂ ⊗[ℝ] L), bracket_frame_conj hJ e a l,
      neg_lie, sum_lie, frameDualConj_neg, frameDualConj_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sub_lie, smul_lie, smul_lie, frameDualConj_sub, frameDualConj_smul, frameDualConj_smul,
      frameDualConj_of_mem_oneZero hJ e j
        ((complexLieSubalgebraOfStructure hJ.toComplex).lie_mem (e t).2 (e b).2),
      mul_zero, zero_sub, neg_neg, ← frameD_apply hJ e j b t, mul_comm]
  have h3 : frameDualConj hJ e j
      ⁅(e i : ℂ ⊗[ℝ] L), ⁅TauCeti.tmulConj L (e l), (e k : ℂ ⊗[ℝ] L)⁆⁆ =
      -∑ t, frameD hJ e j i t * frameD hJ e t k l := by
    rw [← lie_skew (e i : ℂ ⊗[ℝ] L) ⁅TauCeti.tmulConj L (e l), (e k : ℂ ⊗[ℝ] L)⁆,
      frameDualConj_neg, hcross k i]
  have happ := congrArg (frameDualConj hJ e j) hleib
  rw [frameDualConj_sub, frameDualConj_sub, frameDualConj_zero, h1, hcross i k, h3, sub_neg_eq_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at happ
  exact (Finset.sum_congr rfl fun t _ ↦ by ring).trans happ

/-- First Bianchi identity (part 3) coupling `C`, `D`, and `conj D`. -/
theorem frame_bianchi_three (i j k l : ι) :
    ∑ t, (frameC hJ e i k t * starRingEnd ℂ (frameD hJ e j l t) -
      frameC hJ e t k j * starRingEnd ℂ (frameD hJ e t l i) +
      frameC hJ e t i j * starRingEnd ℂ (frameD hJ e t l k) -
      frameD hJ e t i l * starRingEnd ℂ (frameD hJ e j t k) +
      frameD hJ e t k l * starRingEnd ℂ (frameD hJ e j t i)) = 0 := by
  let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
  have hjac : ⁅⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆, TauCeti.tmulConj L (e l)⁆ -
      ⁅(e i : ℂ ⊗[ℝ] L), ⁅(e k : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l)⁆⁆ +
      ⁅(e k : ℂ ⊗[ℝ] L), ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l)⁆⁆ = 0 := by
    rw [leibniz_lie]; abel
  have hdual_fc (a b : ι) :
      frameDual hJ e j ⁅(e a : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e b)⁆ =
        starRingEnd ℂ (frameD hJ e j b a) := by
    rw [frameD_apply, frameDualConj_apply, starRingEnd_self_apply, tmulConj_lie,
      TauCeti.tmulConj_tmulConj]
  have h1 : frameDual hJ e j
      ⁅⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆, TauCeti.tmulConj L (e l)⁆ =
      ∑ t, frameC hJ e i k t * starRingEnd ℂ (frameD hJ e j l t) := by
    rw [bracket_frame_frame hJ e i k, sum_lie, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_lie, map_smul, smul_eq_mul, hdual_fc]
  have hnested (a b : ι) :
      frameDual hJ e j ⁅(e a : ℂ ⊗[ℝ] L), ⁅(e b : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l)⁆⁆ =
        ∑ t, (-frameC hJ e t a j * starRingEnd ℂ (frameD hJ e t l b) -
          frameD hJ e t b l * starRingEnd ℂ (frameD hJ e j t a)) := by
    rw [bracket_frame_conj hJ e b l, lie_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [lie_sub, lie_smul, lie_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← frameC_apply hJ e a t j, frameC_skew hJ e t a j, hdual_fc a t]
    ring
  have happ := congrArg (frameDual hJ e j) hjac
  rw [map_add, map_sub, map_zero, h1, hnested i k, hnested k i, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib] at happ
  exact (Finset.sum_congr rfl fun t _ ↦ by ring).trans happ

/-- Vector-indexed structure constant `C_{XZ}^Y = ∑ i k j, X_i Z_k conj(Y_j) C_{ik}^j` for
`(1,0)`-vectors `X, Z, Y`. -/
def frameCVec (X Z Y : complexLieSubalgebraOfStructure hJ.toComplex) : ℂ :=
  ∑ i, ∑ k, ∑ j, e.coord i X * e.coord k Z * starRingEnd ℂ (e.coord j Y) * frameC hJ e i k j
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameCVec`. -/
theorem frameCVec_def (X Z Y : complexLieSubalgebraOfStructure hJ.toComplex) :
    frameCVec hJ e X Z Y =
      ∑ i, ∑ k, ∑ j,
        e.coord i X * e.coord k Z * starRingEnd ℂ (e.coord j Y) * frameC hJ e i k j := by rfl
theorem frameCVec_apply (X Z Y : complexLieSubalgebraOfStructure hJ.toComplex) :
    frameCVec hJ e X Z Y =
      ∑ i, ∑ k, ∑ j,
        e.coord i X * e.coord k Z * starRingEnd ℂ (e.coord j Y) * frameC hJ e i k j := by rfl

/-- Vector-indexed structure constant `D_{XZ}^Y = ∑ i k j, X_i Z_k conj(Y_j) D_{ik}^j` for
`(1,0)`-vectors `X, Z, Y`. -/
def frameDVec (X Z Y : complexLieSubalgebraOfStructure hJ.toComplex) : ℂ :=
  ∑ i, ∑ k, ∑ j, e.coord i X * e.coord k Z * starRingEnd ℂ (e.coord j Y) * frameD hJ e i k j
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameDVec`. -/
theorem frameDVec_def (X Z Y : complexLieSubalgebraOfStructure hJ.toComplex) :
    frameDVec hJ e X Z Y =
      ∑ i, ∑ k, ∑ j,
        e.coord i X * e.coord k Z * starRingEnd ℂ (e.coord j Y) * frameD hJ e i k j := by rfl
theorem frameDVec_apply (X Z Y : complexLieSubalgebraOfStructure hJ.toComplex) :
    frameDVec hJ e X Z Y =
      ∑ i, ∑ k, ∑ j,
        e.coord i X * e.coord k Z * starRingEnd ℂ (e.coord j Y) * frameD hJ e i k j := by rfl

/-- Evaluation of `frameCVec` on frame basis vectors recovers `frameC`. -/
@[simp] theorem frameCVec_basis (i k j : ι) :
    frameCVec hJ e (e i) (e k) (e j) = frameC hJ e i k j := by
  classical
  simp [frameCVec_apply, Module.Basis.coord_apply, Finsupp.single_apply]
/-- Evaluation of `frameDVec` on frame basis vectors recovers `frameD`. -/
@[simp] theorem frameDVec_basis (i k j : ι) :
    frameDVec hJ e (e i) (e k) (e j) = frameD hJ e i k j := by
  classical
  simp [frameDVec_apply, Module.Basis.coord_apply, Finsupp.single_apply]

/-- Bracket expansion `[X, Y] = ∑ t, C_{XY}^{e_t} e_t` for `(1,0)`-vectors `X, Y`. -/
theorem bracket_oneZero_oneZero_eq_sum_frameCVec
    (X Y : complexLieSubalgebraOfStructure hJ.toComplex) :
    ⁅(X : ℂ ⊗[ℝ] L), (Y : ℂ ⊗[ℝ] L)⁆ = ∑ t, frameCVec hJ e X Y (e t) • (e t : ℂ ⊗[ℝ] L) := by
  classical
  let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
  have hcoeff (t : ι) :
      frameCVec hJ e X Y (e t) = ∑ i, ∑ k, e.coord i X * e.coord k Y * frameC hJ e i k t := by
    rw [frameCVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  have hbr : ⁅(X : ℂ ⊗[ℝ] L), (Y : ℂ ⊗[ℝ] L)⁆ =
      ∑ i, ∑ k, ∑ t, (e.coord i X * e.coord k Y * frameC hJ e i k t) • (e t : ℂ ⊗[ℝ] L) := by
    conv_lhs => rw [coe_eq_sum_coord hJ e X, coe_eq_sum_coord hJ e Y]
    rw [sum_lie]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_lie, lie_smul, smul_smul, bracket_frame_frame hJ e i k, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]
  rw [hbr]
  calc
    ∑ i, ∑ k, ∑ t, (e.coord i X * e.coord k Y * frameC hJ e i k t) • (e t : ℂ ⊗[ℝ] L) =
        ∑ i, ∑ t, ∑ k, (e.coord i X * e.coord k Y * frameC hJ e i k t) • (e t : ℂ ⊗[ℝ] L) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ k, (e.coord i X * e.coord k Y * frameC hJ e i k t) • (e t : ℂ ⊗[ℝ] L) :=
      Finset.sum_comm
    _ = ∑ t, frameCVec hJ e X Y (e t) • (e t : ℂ ⊗[ℝ] L) :=
      Finset.sum_congr rfl fun t _ ↦ by simp only [hcoeff t, Finset.sum_smul]

/-- Bracket expansion `[X, \bar{Y}] = ∑ t, (conj(D_{e_t, Y}^X) e_t - D_{e_t, X}^Y \bar{e}_t)` for
`(1,0)`-vectors `X, Y`. -/
theorem bracket_oneZero_conj_eq_sum_frameDVec
    (X Y : complexLieSubalgebraOfStructure hJ.toComplex) :
    ⁅(X : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (Y : ℂ ⊗[ℝ] L)⁆ =
      ∑ t, (starRingEnd ℂ (frameDVec hJ e (e t) Y X) • (e t : ℂ ⊗[ℝ] L) -
        frameDVec hJ e (e t) X Y • TauCeti.tmulConj L (e t)) := by
  classical
  let : LieRing (ℂ ⊗[ℝ] L) := inferInstance; let : LieAlgebra ℂ (ℂ ⊗[ℝ] L) := inferInstance
  have hD (t : ι) (A B : complexLieSubalgebraOfStructure hJ.toComplex) :
      frameDVec hJ e (e t) A B =
        ∑ a, ∑ b, e.coord a A * starRingEnd ℂ (e.coord b B) * frameD hJ e t a b := by
    rw [frameDVec_apply]
    have hsingle (l : ι) :
        ∑ a, ∑ b, e.coord l (e t) * e.coord a A * starRingEnd ℂ (e.coord b B) * frameD hJ e l a b =
          if t = l then ∑ a, ∑ b, e.coord a A * starRingEnd ℂ (e.coord b B) * frameD hJ e t a b
          else 0 := by
      split_ifs with htl
      · subst htl; simp [Module.Basis.coord_apply]
      · simp [Module.Basis.coord_apply, htl]
    simp_rw [hsingle]; simp
  have hD1 (t : ι) :
      starRingEnd ℂ (frameDVec hJ e (e t) Y X) =
        ∑ i, ∑ j, e.coord i X * starRingEnd ℂ (e.coord j Y) *
          starRingEnd ℂ (frameD hJ e t j i) := by
    rw [hD t Y X, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul, starRingEnd_self_apply]; ring
  have hY : TauCeti.tmulConj L (Y : ℂ ⊗[ℝ] L) =
      ∑ j, starRingEnd ℂ (e.coord j Y) • TauCeti.tmulConj L (e j) := by
    simpa only [map_sum, map_smulₛₗ] using congrArg (TauCeti.tmulConj L) (coe_eq_sum_coord hJ e Y)
  have hbr : ⁅(X : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (Y : ℂ ⊗[ℝ] L)⁆ =
      (∑ i, ∑ j, ∑ t,
        (e.coord i X * starRingEnd ℂ (e.coord j Y) * starRingEnd ℂ (frameD hJ e t j i)) •
          (e t : ℂ ⊗[ℝ] L)) -
      (∑ i, ∑ j, ∑ t,
        (e.coord i X * starRingEnd ℂ (e.coord j Y) * frameD hJ e t i j) •
          TauCeti.tmulConj L (e t)) := by
    simp only [← Finset.sum_sub_distrib]
    conv_lhs => rw [coe_eq_sum_coord hJ e X, hY]
    rw [sum_lie]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_lie, lie_smul, smul_smul, bracket_frame_conj hJ e i j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_sub, smul_smul, smul_smul]
  rw [hbr, Finset.sum_sub_distrib]
  have hswap (f : ι → ι → ι → ℂ ⊗[ℝ] L) :
      (∑ i, ∑ j, ∑ t, f i j t) = ∑ t, ∑ i, ∑ j, f i j t :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  congr 1
  · exact (hswap _).trans
      (Finset.sum_congr rfl fun t _ ↦ by simp only [hD1 t, Finset.sum_smul])
  · exact (hswap _).trans
      (Finset.sum_congr rfl fun t _ ↦ by simp only [hD t X Y, Finset.sum_smul])

end FrameFintype

section FrameKahlerIff

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
  {ι : Type*} (e : Module.Basis ι ℂ (complexLieSubalgebraOfStructure hJ.toComplex))

/-- A Hermitian structure `J` is Kähler iff all Chern torsion components `T_{ik}^j` vanish in a
`(1,0)`-frame `e`. -/
theorem isKahlerLieStructure_iff_frameChernTorsion_eq_zero :
    IsKahlerLieStructure J ↔ ∀ i k j : ι, frameChernTorsion hJ e i k j = 0 := by
  have hfin : Finite ι := Module.Finite.finite_basis e
  let instFintype : Fintype ι := Fintype.ofFinite ι
  rw [isKahlerLieStructure_iff_chernTorsion_oneZero_eq_zero hJ]
  refine ⟨fun h i k j ↦ by simp [frameChernTorsion_apply, h _ (e i).2 _ (e k).2],
    fun h u hu v hv ↦ ?_⟩
  have hbasis (i k : ι) : chernTorsion hJ (e i) (e k) = 0 := by
    have hmem := chernTorsion_mem_oneZero hJ (e i).2 (e k).2
    rw [eq_sum_frameDual_add_frameDualConj hJ e (chernTorsion hJ (e i) (e k))]
    simp only [frameDualConj_of_mem_oneZero hJ e _ hmem, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← frameChernTorsion_apply, h i k j, zero_smul]
  have hu' : u = ∑ i, e.coord i ⟨u, hu⟩ • (e i : ℂ ⊗[ℝ] L) := coe_eq_sum_coord hJ e ⟨u, hu⟩
  have hv' : v = ∑ k, e.coord k ⟨v, hv⟩ • (e k : ℂ ⊗[ℝ] L) := coe_eq_sum_coord hJ e ⟨v, hv⟩
  rw [hu', hv']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hbasis, smul_zero,
    Finset.sum_const_zero]

end FrameKahlerIff

section FrameInverse

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (e : Module.Basis ι ℂ (complexLieSubalgebraOfStructure hJ.toComplex))

/-- The frame metric matrix `(g_{i \bar{j}})` is invertible (has unit determinant). -/
theorem isUnit_det_frameMetric : IsUnit (frameMetric hJ e).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * frameMetric hJ e i j = 0 := by
    have hrow (i : ι) : ∑ j, frameMetric hJ e i j * c j = 0 := congr_fun hmul i
    calc
      ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * frameMetric hJ e i j =
          ∑ i, starRingEnd ℂ (c i) * ∑ j, frameMetric hJ e i j * c j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hrow i, mul_zero]
  exact hc0 ((frameMetric_posDef_conj_eq_zero_iff hJ e c).mp hq)

/-- The inverse frame metric matrix `(g^{\bar{i} j}) = (g_{i \bar{j}})⁻¹`. -/
def frameMetricInv : Matrix ι ι ℂ := (frameMetric hJ e)⁻¹
/-- Definitional unfolding of `PaperLib.LieAlgebra.frameMetricInv`. -/
theorem frameMetricInv_def : frameMetricInv hJ e = (frameMetric hJ e)⁻¹ := by rfl
/-- Right-inverse identity `g * g⁻¹ = 1` for the frame metric. -/
@[simp] theorem frameMetric_mul_inv : frameMetric hJ e * frameMetricInv hJ e = 1 :=
  Matrix.mul_nonsing_inv (frameMetric hJ e) (isUnit_det_frameMetric hJ e)
/-- Left-inverse identity `g⁻¹ * g = 1` for the frame metric. -/
@[simp] theorem frameMetricInv_mul : frameMetricInv hJ e * frameMetric hJ e = 1 :=
  Matrix.nonsing_inv_mul (frameMetric hJ e) (isUnit_det_frameMetric hJ e)

/-- The inverse frame metric matrix is Hermitian. -/
theorem frameMetricInv_isHermitian : (frameMetricInv hJ e).IsHermitian := by
  have h1 : (frameMetricInv hJ e)ᴴ * frameMetric hJ e = 1 := by
    calc
      (frameMetricInv hJ e)ᴴ * frameMetric hJ e = (frameMetricInv hJ e)ᴴ * (frameMetric hJ e)ᴴ := by
        rw [(frameMetric_isHermitian hJ e).eq]
      _ = (frameMetric hJ e * frameMetricInv hJ e)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = 1 := by rw [frameMetric_mul_inv, Matrix.conjTranspose_one]
  calc
    (frameMetricInv hJ e)ᴴ = (frameMetricInv hJ e)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (frameMetricInv hJ e)ᴴ * (frameMetric hJ e * frameMetricInv hJ e) := by
      rw [frameMetric_mul_inv]
    _ = ((frameMetricInv hJ e)ᴴ * frameMetric hJ e) * frameMetricInv hJ e :=
      (Matrix.mul_assoc _ _ _).symm
    _ = frameMetricInv hJ e := by rw [h1, Matrix.one_mul]

/-- Entrywise right-inverse contraction `∑ m, g_{i \bar{m}} g^{\bar{m} j} = δ_{ij}`. -/
theorem sum_frameMetric_mul_frameMetricInv (i j : ι) :
    ∑ m, frameMetric hJ e i m * frameMetricInv hJ e m j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (frameMetric_mul_inv hJ e) i) j

/-- Entrywise left-inverse contraction `∑ m, g^{\bar{i} m} g_{m \bar{j}} = δ_{ij}`. -/
theorem sum_frameMetricInv_mul_frameMetric (i j : ι) :
    ∑ m, frameMetricInv hJ e i m * frameMetric hJ e m j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (frameMetricInv_mul hJ e) i) j

private lemma frameDual_chernConn_frame [FiniteDimensional ℝ L] (i k j : ι) :
    frameDual hJ e j (chernConn hJ (e i) (e k)) =
      ∑ l, ∑ m, frameD hJ e l i m * frameMetricInv hJ e m j * frameMetric hJ e k l := by
  have hmem : chernConn hJ (e i) (e k) ∈ complexLieSubalgebraOfStructure hJ.toComplex :=
    chernConn_mem_oneZero hJ (e i) (e k).2
  have hexp : chernConn hJ (e i) (e k) =
      ∑ p, frameDual hJ e p (chernConn hJ (e i) (e k)) • (e p : ℂ ⊗[ℝ] L) := by
    conv_lhs => rw [eq_sum_frameDual_add_frameDualConj hJ e (chernConn hJ (e i) (e k))]
    simp only [frameDualConj_of_mem_oneZero hJ e _ hmem, zero_smul, Finset.sum_const_zero,
      add_zero]
  have hpair (m : ι) :
      ∑ p, frameDual hJ e p (chernConn hJ (e i) (e k)) * frameMetric hJ e p m =
        ∑ l, frameD hJ e l i m * frameMetric hJ e k l := by
    have hspec := chernConn_oneZero_oneZero_spec hJ (e i).2 (e k).2 (e m).2
    have hL : complexInnerBilin (chernConn hJ (e i) (e k)) (TauCeti.tmulConj L (e m)) =
        ∑ p, frameDual hJ e p (chernConn hJ (e i) (e k)) * frameMetric hJ e p m := by
      conv_lhs => rw [hexp]
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, frameMetric_apply]
    have hR : -complexInnerBilin (e k : ℂ ⊗[ℝ] L) ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e m)⁆ =
        ∑ l, frameD hJ e l i m * frameMetric hJ e k l := by
      rw [bracket_frame_conj hJ e i m, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hJ.complexInnerBilin_eq_zero_of_mem_oneZero (e k).2 (e l).2, mul_zero, zero_sub,
        neg_neg, frameMetric_apply]
    rw [← hL, ← hR, hspec]
  calc
    frameDual hJ e j (chernConn hJ (e i) (e k)) =
        ∑ p, frameDual hJ e p (chernConn hJ (e i) (e k)) * (if p = j then 1 else 0) := by simp
    _ = ∑ p, frameDual hJ e p (chernConn hJ (e i) (e k)) *
          ∑ m, frameMetric hJ e p m * frameMetricInv hJ e m j :=
      Finset.sum_congr rfl fun p _ ↦ by rw [sum_frameMetric_mul_frameMetricInv]
    _ = ∑ m, (∑ p, frameDual hJ e p (chernConn hJ (e i) (e k)) * frameMetric hJ e p m) *
          frameMetricInv hJ e m j := by
      simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ m, (∑ l, frameD hJ e l i m * frameMetric hJ e k l) * frameMetricInv hJ e m j :=
      Finset.sum_congr rfl fun m _ ↦ by rw [hpair m]
    _ = ∑ l, ∑ m, frameD hJ e l i m * frameMetricInv hJ e m j * frameMetric hJ e k l := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Explicit formula for the Chern torsion components `T_{ik}^j` in terms of the structure
constants `C`, `D` and the frame metric `g` and its inverse `g⁻¹`. -/
theorem frameChernTorsion_eq [FiniteDimensional ℝ L] (i k j : ι) :
    frameChernTorsion hJ e i k j =
      -frameC hJ e i k j -
        ∑ l, ∑ m, frameD hJ e l k m * frameMetricInv hJ e m j * frameMetric hJ e i l +
        ∑ l, ∑ m, frameD hJ e l i m * frameMetricInv hJ e m j * frameMetric hJ e k l := by
  rw [frameChernTorsion_apply, chernTorsion_apply, map_sub, map_sub,
    frameDual_chernConn_frame hJ e i k j, frameDual_chernConn_frame hJ e k i j, ← frameC_apply]
  ring

end FrameInverse

end PaperLib.LieAlgebra
