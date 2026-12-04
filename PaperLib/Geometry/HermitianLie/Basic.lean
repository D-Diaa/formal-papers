module

public import PaperLib.Geometry.Complex.NondegenerateTorsion
public import PaperLib.Geometry.Lie.ComplexSubalgebra
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Hermitian Structures, Unitary Frames, and Structure Constants on Metric Lie Algebras

Algebraic Hermitian geometry of real metric Lie algebras `(L, ⟪·, ·⟫_ℝ)` equipped with an
integrable orthogonal complex structure `J`:

1. **`LieAlgebra.HermitianStructure`**: extends `TauCeti.AlmostComplexStructure L` with
   integrability (`nijenhuis = 0`) and orthogonality (`⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ`), attaching the
   holomorphic and antiholomorphic complex Lie subalgebras `J.holSubalgebra` and
   `J.antiholSubalgebra` of `ℂ ⊗[ℝ] L` together with the complex splitting and half-dimension
   identity.
2. **`LieAlgebra.complexMetric` and `LieAlgebra.HermitianStructure.UnitaryFrame`**: the
   `ℂ`-bilinear extension of `⟪·, ·⟫_ℝ` to `ℂ ⊗[ℝ] L`, its symmetry, conjugation equivariance,
   isotropy on `(1, 0)`- and `(0, 1)`-subalgebras, positive-definiteness of
   `u ↦ complexMetric L u (tmulConj L u)`, unitary `(1, 0)`-frames `J.UnitaryFrame n`, expansion
   formulas, Gram–Schmidt existence in dimension `2 * n`, and the simply transitive action of
   `Matrix.unitaryGroup (Fin n) ℂ` on frames.
3. **Structure constants `structC`, `structD`, Jacobi/Bianchi identities, and unimodularity**:
   the `(1, 0)`- and mixed-type structure constants `C^j_{ik} = g(⁅e_i, e_k⁆, ē_j)` and
   `D^j_{ik} = g(⁅ē_j, e_k⁆, e_i)`, bracket expansions, unitary transformation laws, the three
   first-order Jacobi/Bianchi identities (`bianchi_CC`, `bianchi_CD`, `bianchi_CDbar`), the
   unimodularity criterion `IsUnimodular ℝ L ↔ ∀ i, ∑ r, (C^r_{ri} + D^r_{ri}) = 0`, and the
   abelian characterization.

## Main declarations

- `LieAlgebra.HermitianStructure`, `LieAlgebra.HermitianStructure.isComplexLieStructure`,
  `LieAlgebra.HermitianStructure.holSubalgebra`,
  `LieAlgebra.HermitianStructure.antiholSubalgebra`,
  `LieAlgebra.HermitianStructure.isComplexSplitting_holSubalgebra`,
  `LieAlgebra.HermitianStructure.two_mul_finrank_holSubalgebra`.
- `LieAlgebra.complexMetric`, `LieAlgebra.complexMetric_tmul`, `LieAlgebra.complexMetric_symm`,
  `LieAlgebra.complexMetric_tmulConj_tmulConj`,
  `LieAlgebra.complexMetric_eq_zero_of_mem_holSubalgebra`,
  `LieAlgebra.complexMetric_self_tmulConj_eq_zero_iff`.
- `LieAlgebra.HermitianStructure.UnitaryFrame`, `LieAlgebra.HermitianStructure.UnitaryFrame.bar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.eq_sum_hol`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.eq_sum_frame`,
  `LieAlgebra.HermitianStructure.exists_unitaryFrame`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.rotate`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.exists_unitary_rotate_eq`.
- `LieAlgebra.HermitianStructure.UnitaryFrame.structC`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.structD`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.lie_frame_frame`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.lie_frame_bar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.lie_bar_bar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.structC_rotate`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.structD_rotate`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.bianchi_CC`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.bianchi_CD`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.bianchi_CDbar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.isUnimodular_iff_sum_structC_add_structD`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.isLieAbelian_iff_structC_structD_eq_zero`.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

noncomputable section

namespace LieAlgebra

/-! ### 1. Hermitian Structures on Metric Lie Algebras -/

section HermitianStructure

variable (L : Type*) [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- An algebraic *Hermitian structure* on a real metric Lie algebra `L`: an almost complex
structure `J` that is integrable (`nijenhuis J = 0`) and orthogonal for `⟪·, ·⟫_ℝ`. -/
structure HermitianStructure extends TauCeti.AlmostComplexStructure L where
  /-- Vanishing of the Nijenhuis torsion of `J`. -/
  integrable : ∀ x y : L, nijenhuis toAlmostComplexStructure x y = 0
  /-- Orthogonality of `J` with respect to the real inner product `⟪·, ·⟫_ℝ`. -/
  orthogonal : ∀ x y : L, ⟪toAlmostComplexStructure x, toAlmostComplexStructure y⟫_ℝ = ⟪x, y⟫_ℝ

variable {L}

namespace HermitianStructure

/-- Coercion of a `HermitianStructure` to its underlying endomorphism `L → L`. -/
instance : CoeFun (HermitianStructure L) fun _ ↦ L → L :=
  ⟨fun J ↦ J.toAlmostComplexStructure⟩

/-- Two Hermitian structures agreeing pointwise are equal. -/
@[ext]
theorem ext {J K : HermitianStructure L} (h : ∀ x : L, J x = K x) : J = K := by
  cases J; cases K; congr 1; exact TauCeti.AlmostComplexStructure.ext h

/-- Applying `J` twice negates the argument: `J (J x) = -x`. -/
theorem apply_apply (J : HermitianStructure L) (x : L) : J (J x) = -x :=
  J.toAlmostComplexStructure.apply_apply x

/-- `J` preserves addition. -/
theorem apply_add (J : HermitianStructure L) (x y : L) : J (x + y) = J x + J y :=
  J.toAlmostComplexStructure.apply_add x y

/-- `J` preserves subtraction. -/
theorem apply_sub (J : HermitianStructure L) (x y : L) : J (x - y) = J x - J y :=
  J.toAlmostComplexStructure.apply_sub x y

/-- `J` preserves negation. -/
@[simp]
theorem apply_neg (J : HermitianStructure L) (x : L) : J (-x) = -J x :=
  J.toLinearMap.map_neg x

/-- `J` sends zero to zero. -/
theorem apply_zero (J : HermitianStructure L) : J 0 = 0 :=
  J.toAlmostComplexStructure.apply_zero

/-- `J` preserves real scalar multiplication. -/
theorem apply_smul (J : HermitianStructure L) (c : ℝ) (x : L) : J (c • x) = c • J x :=
  J.toAlmostComplexStructure.apply_smul c x

/-- Orthogonality written in function-application form: `⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ`. -/
@[simp, grind =]
theorem inner_apply_apply (J : HermitianStructure L) (x y : L) : ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ :=
  J.orthogonal x y

/-- Skew-adjointness of `J` on the left: `⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ`. -/
theorem inner_apply_left (J : HermitianStructure L) (x y : L) : ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ := by
  have h := J.orthogonal x (J y)
  rw [J.apply_apply, inner_neg_right] at h
  linarith

/-- Skew-adjointness of `J` on the right: `⟪x, J y⟫_ℝ = -⟪J x, y⟫_ℝ`. -/
theorem inner_apply_right (J : HermitianStructure L) (x y : L) : ⟪x, J y⟫_ℝ = -⟪J x, y⟫_ℝ := by
  rw [J.inner_apply_left, neg_neg]

/-- Every vector is orthogonal to its image under `J`: `⟪x, J x⟫_ℝ = 0`. -/
@[simp, grind =]
theorem inner_self_apply (J : HermitianStructure L) (x : L) : ⟪x, J x⟫_ℝ = 0 := by
  have h := J.inner_apply_left x x; rw [real_inner_comm] at h; linarith

/-- The underlying endomorphism `J.toLinearMap` is an integrable complex Lie structure on `L`. -/
theorem isComplexLieStructure (J : HermitianStructure L) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J.toLinearMap :=
  ⟨J.square_neg, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simpa [nijenhuis_def] using J.integrable x y⟩

/-- The holomorphic `(1, 0)`-Lie subalgebra `L^{1,0} ⊆ ℂ ⊗[ℝ] L` of a Hermitian structure `J`,
defined as the `i`-eigenspace of `J.toLinearMap.baseChange ℂ`. -/
def holSubalgebra (J : HermitianStructure L) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  complexLieSubalgebraOfStructure J.isComplexLieStructure

/-- Definitional unfolding of `LieAlgebra.HermitianStructure.holSubalgebra`. -/
theorem holSubalgebra_def (J : HermitianStructure L) :
    J.holSubalgebra = complexLieSubalgebraOfStructure J.isComplexLieStructure := rfl

/-- Membership in `J.holSubalgebra` is being an `i`-eigenvector of `J.toLinearMap.baseChange ℂ`. -/
@[simp, grind =]
theorem mem_holSubalgebra_iff (J : HermitianStructure L) {u : ℂ ⊗[ℝ] L} :
    u ∈ J.holSubalgebra ↔ J.toLinearMap.baseChange ℂ u = Complex.I • u :=
  mem_complexLieSubalgebraOfStructure_iff J.isComplexLieStructure

/-- The antiholomorphic `(0, 1)`-Lie subalgebra `L^{0,1} = \overline{L^{1,0}} ⊆ ℂ ⊗[ℝ] L`. -/
def antiholSubalgebra (J : HermitianStructure L) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  J.holSubalgebra.conjugate

/-- Definitional unfolding of `LieAlgebra.HermitianStructure.antiholSubalgebra`. -/
theorem antiholSubalgebra_def (J : HermitianStructure L) :
    J.antiholSubalgebra = J.holSubalgebra.conjugate := rfl

/-- Membership in `J.antiholSubalgebra` is having complex conjugate in `J.holSubalgebra`. -/
@[simp, grind =]
theorem mem_antiholSubalgebra_iff (J : HermitianStructure L) {u : ℂ ⊗[ℝ] L} :
    u ∈ J.antiholSubalgebra ↔ TauCeti.tmulConj L u ∈ J.holSubalgebra :=
  Iff.rfl

/-- Membership in `J.antiholSubalgebra` is being a `-i`-eigenvector of
`J.toLinearMap.baseChange ℂ`. -/
theorem mem_antiholSubalgebra_iff_eigen (J : HermitianStructure L) {u : ℂ ⊗[ℝ] L} :
    u ∈ J.antiholSubalgebra ↔ J.toLinearMap.baseChange ℂ u = (-Complex.I) • u := by
  have hsub : J.antiholSubalgebra.toSubmodule =
      Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I) :=
    conjugate_complexLieSubalgebraOfStructure J.isComplexLieStructure
  change u ∈ J.antiholSubalgebra.toSubmodule ↔ _
  rw [hsub, Module.End.mem_eigenspace_iff]

/-- The holomorphic subalgebra `J.holSubalgebra` is a complex splitting of `ℂ ⊗[ℝ] L`. -/
theorem isComplexSplitting_holSubalgebra (J : HermitianStructure L) :
    J.holSubalgebra.IsComplexSplitting :=
  isComplexSplitting_complexLieSubalgebraOfStructure J.isComplexLieStructure

/-- In finite dimensions, `2 * finrank ℂ J.holSubalgebra = finrank ℝ L`. -/
theorem two_mul_finrank_holSubalgebra [FiniteDimensional ℝ L] (J : HermitianStructure L) :
    2 * Module.finrank ℂ J.holSubalgebra = Module.finrank ℝ L :=
  J.isComplexSplitting_holSubalgebra.two_mul_finrank

end HermitianStructure

end HermitianStructure

/-! ### 2. Complexified Metric `complexMetric` -/

section ComplexMetric

variable (L : Type*) [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- The `ℂ`-bilinear extension `g_ℂ : (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ` of the real inner
product `⟪·, ·⟫_ℝ` on `L`. -/
def complexMetric : (ℂ ⊗[ℝ] L) →ₗ[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ :=
  LinearMap.BilinForm.baseChange ℂ (innerₗ L)

/-- Definitional unfolding of `LieAlgebra.complexMetric`. -/
theorem complexMetric_def :
    complexMetric L = LinearMap.BilinForm.baseChange ℂ (innerₗ L) := rfl

/-- Evaluation of `complexMetric L` on pure tensors:
`g_ℂ(a ⊗ x, b ⊗ y) = a * b * ⟪x, y⟫_ℝ`. -/
@[simp, grind =]
theorem complexMetric_tmul (a b : ℂ) (x y : L) :
    complexMetric L (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = a * b * (⟪x, y⟫_ℝ : ℂ) := by
  rw [complexMetric_def, LinearMap.BilinForm.baseChange_tmul, innerₗ_apply_apply,
    Complex.real_smul, mul_comm]

/-- Symmetry of the `ℂ`-bilinear metric: `g_ℂ(u, v) = g_ℂ(v, u)`. -/
theorem complexMetric_symm (u v : ℂ ⊗[ℝ] L) :
    complexMetric L u v = complexMetric L v u := by
  have hsymm : (innerₗ L).IsSymm := ⟨fun x y ↦ real_inner_comm y x⟩
  exact (LinearMap.BilinForm.IsSymm.baseChange ℂ hsymm).eq u v

/-- Complex conjugation equivariance of `complexMetric L`:
`g_ℂ(ū, v̄) = star (g_ℂ(u, v))`. -/
@[simp, grind =]
theorem complexMetric_tmulConj_tmulConj (u v : ℂ ⊗[ℝ] L) :
    complexMetric L (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) =
      star (complexMetric L u v) := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      simp only [TauCeti.tmulConj_tmul, complexMetric_tmul, Complex.star_def, map_mul,
        Complex.conj_ofReal]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, star_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, star_add, h₁, h₂]

/-- Coordinate formula for `complexMetric L u (tmulConj L u)` in terms of `realPart` and
`imaginaryPart`: `g_ℂ(u, ū) = ‖Re u‖² + ‖Im u‖²`. -/
theorem complexMetric_self_tmulConj_eq_norm_sq (u : ℂ ⊗[ℝ] L) :
    complexMetric L u (TauCeti.tmulConj L u) =
      ((‖TauCeti.realPart L u‖ ^ 2 + ‖TauCeti.imaginaryPart L u‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  simp only [map_add, LinearMap.add_apply, TauCeti.tmulConj_tmul, map_one, Complex.conj_I,
    complexMetric_tmul, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.I_re, Complex.one_im, Complex.I_im, one_smul, zero_smul, add_zero, zero_add,
    real_inner_self_eq_norm_sq, real_inner_comm y x]
  push_cast
  rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
  ring

/-- The Hermitian pairing `g_ℂ(u, ū)` has zero imaginary part. -/
@[simp]
theorem complexMetric_self_tmulConj_im (u : ℂ ⊗[ℝ] L) :
    (complexMetric L u (TauCeti.tmulConj L u)).im = 0 := by
  rw [complexMetric_self_tmulConj_eq_norm_sq, Complex.ofReal_im]

/-- The Hermitian pairing `g_ℂ(u, ū)` has nonnegative real part. -/
theorem complexMetric_self_tmulConj_re_nonneg (u : ℂ ⊗[ℝ] L) :
    0 ≤ (complexMetric L u (TauCeti.tmulConj L u)).re := by
  rw [complexMetric_self_tmulConj_eq_norm_sq, Complex.ofReal_re]; positivity

/-- Positive-definiteness of the Hermitian pairing: `g_ℂ(u, ū) = 0 ↔ u = 0`. -/
@[simp]
theorem complexMetric_self_tmulConj_eq_zero_iff (u : ℂ ⊗[ℝ] L) :
    complexMetric L u (TauCeti.tmulConj L u) = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [complexMetric_self_tmulConj_eq_norm_sq, Complex.ofReal_eq_zero] at h
  have hx : ‖TauCeti.realPart L u‖ = 0 := by
    nlinarith [sq_nonneg ‖TauCeti.realPart L u‖, sq_nonneg ‖TauCeti.imaginaryPart L u‖]
  have hy : ‖TauCeti.imaginaryPart L u‖ = 0 := by
    nlinarith [sq_nonneg ‖TauCeti.realPart L u‖, sq_nonneg ‖TauCeti.imaginaryPart L u‖]
  exact TauCeti.complexification_ext (by simpa [norm_eq_zero] using hx)
    (by simpa [norm_eq_zero] using hy)

/-- `J.toLinearMap.baseChange ℂ` is orthogonal for `complexMetric L`. -/
theorem complexMetric_baseChange_apply_apply (J : HermitianStructure L) (u v : ℂ ⊗[ℝ] L) :
    complexMetric L (J.toLinearMap.baseChange ℂ u) (J.toLinearMap.baseChange ℂ v) =
      complexMetric L u v := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y => simp only [LinearMap.baseChange_tmul, complexMetric_tmul, J.inner_apply_apply]
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Isotropy of the holomorphic subalgebra: `complexMetric L u v = 0` for
`u, v ∈ J.holSubalgebra`. -/
theorem complexMetric_eq_zero_of_mem_holSubalgebra {J : HermitianStructure L} {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ J.holSubalgebra) (hv : v ∈ J.holSubalgebra) :
    complexMetric L u v = 0 := by
  have h := complexMetric_baseChange_apply_apply L J u v
  rw [(J.mem_holSubalgebra_iff).mp hu, (J.mem_holSubalgebra_iff).mp hv,
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul] at h
  have h2 : (2 : ℂ) * complexMetric L u v = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Isotropy of the antiholomorphic subalgebra: `complexMetric L u v = 0` for
`u, v ∈ J.antiholSubalgebra`. -/
theorem complexMetric_eq_zero_of_mem_antiholSubalgebra {J : HermitianStructure L} {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ J.antiholSubalgebra) (hv : v ∈ J.antiholSubalgebra) :
    complexMetric L u v = 0 := by
  have h := complexMetric_eq_zero_of_mem_holSubalgebra L
    (J.mem_antiholSubalgebra_iff.mp hu) (J.mem_antiholSubalgebra_iff.mp hv)
  rw [complexMetric_tmulConj_tmulConj] at h
  exact star_eq_zero.mp h

end ComplexMetric

/-! ### 3. Unitary Frames and Unitary Group Action -/

section UnitaryFrame

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

namespace HermitianStructure

/-- A *unitary `(1, 0)`-frame* of length `n` for a Hermitian structure `J` on `L`: an ordered
`n`-tuple `e₀, …, e_{n-1}` of holomorphic vectors in `J.holSubalgebra` that span `J.holSubalgebra`
over `ℂ` and satisfy `g_ℂ(e_i, ē_j) = δ_{ij}`. -/
@[ext]
structure UnitaryFrame (J : HermitianStructure L) (n : ℕ) where
  /-- The `n` holomorphic frame vectors in `ℂ ⊗[ℝ] L`. -/
  vec : Fin n → ℂ ⊗[ℝ] L
  /-- Each frame vector lies in the holomorphic subalgebra `J.holSubalgebra`. -/
  mem_hol : ∀ i, vec i ∈ J.holSubalgebra
  /-- Unitary orthonormality `g_ℂ(e_i, ē_j) = δ_{ij}`. -/
  orthonormal : ∀ i j, complexMetric L (vec i) (TauCeti.tmulConj L (vec j)) =
    if i = j then 1 else 0
  /-- The frame vectors span `J.holSubalgebra` over `ℂ`. -/
  span_eq : Submodule.span ℂ (Set.range vec) = J.holSubalgebra.toSubmodule

namespace UnitaryFrame

variable {J : HermitianStructure L} {n : ℕ}

/-- Coercion of a `UnitaryFrame` to its indexed family of holomorphic frame vectors. -/
instance : CoeFun (J.UnitaryFrame n) fun _ ↦ Fin n → ℂ ⊗[ℝ] L :=
  ⟨fun e ↦ e.vec⟩

/-- The conjugate antiholomorphic frame vector `ē_i = tmulConj L (e_i)`. -/
def bar (e : J.UnitaryFrame n) (i : Fin n) : ℂ ⊗[ℝ] L :=
  TauCeti.tmulConj L (e i)

/-- Definitional unfolding of `UnitaryFrame.bar`. -/
theorem bar_def (e : J.UnitaryFrame n) (i : Fin n) :
    e.bar i = TauCeti.tmulConj L (e i) := rfl

/-- Conjugating `e.bar i` returns `e i`. -/
@[simp, grind =]
theorem tmulConj_bar (e : J.UnitaryFrame n) (i : Fin n) :
    TauCeti.tmulConj L (e.bar i) = e i :=
  TauCeti.tmulConj_tmulConj L (e i)

/-- Each conjugate frame vector `e.bar i` lies in `J.antiholSubalgebra`. -/
theorem bar_mem_antihol (e : J.UnitaryFrame n) (i : Fin n) :
    e.bar i ∈ J.antiholSubalgebra := by
  rw [J.mem_antiholSubalgebra_iff, e.tmulConj_bar]
  exact e.mem_hol i

/-- Unitary pairing `g_ℂ(e_i, ē_j) = δ_{ij}`. -/
@[simp, grind =]
theorem complexMetric_apply_bar (e : J.UnitaryFrame n) (i j : Fin n) :
    complexMetric L (e i) (e.bar j) = if i = j then 1 else 0 :=
  e.orthonormal i j

/-- Symmetric unitary pairing `g_ℂ(ē_i, e_j) = δ_{ij}`. -/
@[simp, grind =]
theorem complexMetric_bar_apply (e : J.UnitaryFrame n) (i j : Fin n) :
    complexMetric L (e.bar i) (e j) = if i = j then 1 else 0 := by
  rw [complexMetric_symm, e.complexMetric_apply_bar]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Holomorphic frame vectors are mutually isotropic: `g_ℂ(e_i, e_j) = 0`. -/
@[simp, grind =]
theorem complexMetric_apply_apply (e : J.UnitaryFrame n) (i j : Fin n) :
    complexMetric L (e i) (e j) = 0 :=
  complexMetric_eq_zero_of_mem_holSubalgebra L (e.mem_hol i) (e.mem_hol j)

/-- Antiholomorphic frame vectors are mutually isotropic: `g_ℂ(ē_i, ē_j) = 0`. -/
@[simp, grind =]
theorem complexMetric_bar_bar (e : J.UnitaryFrame n) (i j : Fin n) :
    complexMetric L (e.bar i) (e.bar j) = 0 :=
  complexMetric_eq_zero_of_mem_antiholSubalgebra L (e.bar_mem_antihol i) (e.bar_mem_antihol j)

/-- The holomorphic frame vectors `e_0, …, e_{n-1}` are `ℂ`-linearly independent. -/
theorem linearIndependent (e : J.UnitaryFrame n) : LinearIndependent ℂ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun u ↦ complexMetric L u (e.bar i)) hc
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    e.complexMetric_apply_bar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, map_zero, LinearMap.zero_apply] at h
  exact h

/-- A unitary frame of length `n` fixes the complex dimension of `J.holSubalgebra` to be `n`. -/
theorem finrank_holSubalgebra_eq (e : J.UnitaryFrame n) :
    Module.finrank ℂ J.holSubalgebra = n := by
  have h : Module.finrank ℂ J.holSubalgebra.toSubmodule = n := by
    rw [← e.span_eq, finrank_span_eq_card e.linearIndependent, Fintype.card_fin]
  exact h

/-- A finite-dimensional real metric Lie algebra with a unitary frame of length `n` has real
dimension `2 * n`. -/
theorem finrank_eq_two_mul [FiniteDimensional ℝ L] (e : J.UnitaryFrame n) :
    Module.finrank ℝ L = 2 * n := by
  rw [← J.two_mul_finrank_holSubalgebra, e.finrank_holSubalgebra_eq]

/-- Expansion of a holomorphic vector in a unitary frame:
`u = ∑ k, g_ℂ(u, ē_k) • e_k`. -/
theorem eq_sum_hol (e : J.UnitaryFrame n) {u : ℂ ⊗[ℝ] L} (hu : u ∈ J.holSubalgebra) :
    u = ∑ k : Fin n, complexMetric L u (e.bar k) • e k := by
  have hmem : u ∈ Submodule.span ℂ (Set.range e) := by
    rw [e.span_eq]; exact hu
  clear hu
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only [e.complexMetric_apply_bar, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  | zero =>
    simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, ← hx, ← hy]
  | smul c x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

/-- Expansion of an antiholomorphic vector in a unitary frame:
`u = ∑ k, g_ℂ(u, e_k) • ē_k`. -/
theorem eq_sum_antihol (e : J.UnitaryFrame n) {u : ℂ ⊗[ℝ] L} (hu : u ∈ J.antiholSubalgebra) :
    u = ∑ k : Fin n, complexMetric L u (e k) • e.bar k := by
  have h := e.eq_sum_hol hu
  have hconj := congrArg (TauCeti.tmulConj L) h
  rw [TauCeti.tmulConj_tmulConj, map_sum] at hconj
  conv_lhs => rw [hconj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smulₛₗ, ← e.bar_def k]
  congr 1
  have hm := complexMetric_tmulConj_tmulConj L (TauCeti.tmulConj L u) (e.bar k)
  rw [TauCeti.tmulConj_tmulConj, e.tmulConj_bar] at hm
  simpa [Complex.star_def] using hm.symm

/-- Full frame expansion of an arbitrary vector `u : ℂ ⊗[ℝ] L`:
`u = ∑ k, (g_ℂ(u, ē_k) • e_k + g_ℂ(u, e_k) • ē_k)`. -/
theorem eq_sum_frame (e : J.UnitaryFrame n) (u : ℂ ⊗[ℝ] L) :
    u = ∑ k : Fin n, (complexMetric L u (e.bar k) • e k + complexMetric L u (e k) • e.bar k) := by
  have hsup : u ∈ J.holSubalgebra.toSubmodule ⊔ J.antiholSubalgebra.toSubmodule := by
    rw [J.antiholSubalgebra_def, J.isComplexSplitting_holSubalgebra.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hsup
  rw [Finset.sum_add_distrib]
  have h1 : ∀ k, complexMetric L (u₁ + u₂) (e.bar k) = complexMetric L u₁ (e.bar k) := fun k ↦ by
    rw [map_add, LinearMap.add_apply,
      complexMetric_eq_zero_of_mem_antiholSubalgebra L hu₂ (e.bar_mem_antihol k), add_zero]
  have h2 : ∀ k, complexMetric L (u₁ + u₂) (e k) = complexMetric L u₂ (e k) := fun k ↦ by
    rw [map_add, LinearMap.add_apply,
      complexMetric_eq_zero_of_mem_holSubalgebra L hu₁ (e.mem_hol k), zero_add]
  simp only [h1, h2]
  rw [← e.eq_sum_hol hu₁, ← e.eq_sum_antihol hu₂]

/-- Extensionality for vectors in `ℂ ⊗[ℝ] L` via pairings with a unitary frame and its conjugate. -/
theorem ext_complexMetric (e : J.UnitaryFrame n) {u v : ℂ ⊗[ℝ] L}
    (h₁ : ∀ k, complexMetric L u (e.bar k) = complexMetric L v (e.bar k))
    (h₂ : ∀ k, complexMetric L u (e k) = complexMetric L v (e k)) : u = v := by
  rw [e.eq_sum_frame u, e.eq_sum_frame v]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [h₁ k, h₂ k]

/-- The `2n`-element `ℂ`-basis of `ℂ ⊗[ℝ] L` formed by `e_0, …, e_{n-1}` and `ē_0, …, ē_{n-1}`. -/
def toSumBasis (e : J.UnitaryFrame n) : Module.Basis (Fin n ⊕ Fin n) ℂ (ℂ ⊗[ℝ] L) :=
  Module.Basis.mk (v := Sum.elim e e.bar)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc s; rw [Fintype.sum_sum_type] at hc
      cases s with
      | inl i =>
        have h := congrArg (fun u ↦ complexMetric L u (e.bar i)) hc
        simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
          e.complexMetric_apply_bar, e.complexMetric_bar_bar, mul_zero, Finset.sum_const_zero,
          add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          map_zero, LinearMap.zero_apply] at h
        exact h
      | inr i =>
        have h := congrArg (fun u ↦ complexMetric L u (e i)) hc
        simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
          e.complexMetric_apply_apply, e.complexMetric_bar_apply, mul_zero, Finset.sum_const_zero,
          zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          map_zero, LinearMap.zero_apply] at h
        exact h)
    (by
      intro u _; rw [e.eq_sum_frame u]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)))

/-- Evaluation of `e.toSumBasis` on the holomorphic block `Sum.inl i`. -/
@[simp, grind =]
theorem toSumBasis_inl (e : J.UnitaryFrame n) (i : Fin n) :
    e.toSumBasis (Sum.inl i) = e i := by simp [toSumBasis]

/-- Evaluation of `e.toSumBasis` on the antiholomorphic block `Sum.inr i`. -/
@[simp, grind =]
theorem toSumBasis_inr (e : J.UnitaryFrame n) (i : Fin n) :
    e.toSumBasis (Sum.inr i) = e.bar i := by simp [toSumBasis]

/-- Coordinate of `u` along `e_i` in `e.toSumBasis`. -/
@[simp, grind =]
theorem toSumBasis_repr_inl (e : J.UnitaryFrame n) (u : ℂ ⊗[ℝ] L) (i : Fin n) :
    e.toSumBasis.repr u (Sum.inl i) = complexMetric L u (e.bar i) := by
  have h := congrArg (fun w ↦ complexMetric L w (e.bar i)) (e.toSumBasis.sum_repr u)
  rw [Fintype.sum_sum_type] at h
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, toSumBasis_inl, toSumBasis_inr,
    e.complexMetric_apply_bar, e.complexMetric_bar_bar, mul_zero, Finset.sum_const_zero,
    add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Coordinate of `u` along `ē_i` in `e.toSumBasis`. -/
@[simp, grind =]
theorem toSumBasis_repr_inr (e : J.UnitaryFrame n) (u : ℂ ⊗[ℝ] L) (i : Fin n) :
    e.toSumBasis.repr u (Sum.inr i) = complexMetric L u (e i) := by
  have h := congrArg (fun w ↦ complexMetric L w (e i)) (e.toSumBasis.sum_repr u)
  rw [Fintype.sum_sum_type] at h
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, toSumBasis_inl, toSumBasis_inr,
    e.complexMetric_apply_apply, e.complexMetric_bar_apply, mul_zero, Finset.sum_const_zero,
    zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-! #### Unitary Rotation of Frames -/

/-- Rotate a unitary frame `e` by a unitary matrix `U ∈ U(n)`:
`(e.rotate U) i = ∑ j, U i j • e j`. -/
def rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) : J.UnitaryFrame n where
  vec i := ∑ j : Fin n, U.1 i j • e j
  mem_hol i := J.holSubalgebra.sum_mem fun j _ ↦ J.holSubalgebra.smul_mem _ (e.mem_hol j)
  orthonormal i j := by
    have hmul : U.1 * star U.1 = 1 := (Matrix.mem_unitaryGroup_iff.mp U.2)
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hmul
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hentry
    rw [map_sum, map_sum, LinearMap.sum_apply]
    trans ∑ k : Fin n, U.1 i k * star (U.1 j k)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_smul, LinearMap.smul_apply, map_sum, map_smulₛₗ, ← e.bar_def,
        e.complexMetric_apply_bar, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Complex.star_def]
      exact mul_comm _ _
    · exact hentry
  span_eq := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact J.holSubalgebra.sum_mem fun j _ ↦ J.holSubalgebra.smul_mem _ (e.mem_hol j)
    · rw [← e.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hmul : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2)
      have heq : e j = ∑ i : Fin n, star (U.1 i j) • (∑ k : Fin n, U.1 i k • e k) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hcoeff : ∀ k : Fin n, ∑ i : Fin n, star (U.1 i j) * U.1 i k = if j = k then 1 else 0 :=
          fun k ↦ by
            have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M j k) hmul
            simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hentry
        simp only [← Finset.sum_smul, hcoeff, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Evaluation of a rotated unitary frame: `(e.rotate U) i = ∑ j, U i j • e j`. -/
@[simp, grind =]
theorem rotate_apply (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    e.rotate U i = ∑ j : Fin n, U.1 i j • e j := rfl

/-- Conjugate frame vector of a rotated unitary frame:
`(e.rotate U).bar i = ∑ j, star (U i j) • e.bar j`. -/
@[simp, grind =]
theorem rotate_bar (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (e.rotate U).bar i = ∑ j : Fin n, star (U.1 i j) • e.bar j := by
  simp only [bar_def, rotate_apply, map_sum, map_smulₛₗ, Complex.star_def]

/-- Rotating by the identity matrix fixes the frame. -/
@[simp]
theorem rotate_one (e : J.UnitaryFrame n) : e.rotate 1 = e := by
  ext i; simp [Matrix.one_apply]

/-- Rotation by `U * V` equals successive rotation: `(e.rotate V).rotate U = e.rotate (U * V)`. -/
@[simp]
theorem rotate_mul (e : J.UnitaryFrame n) (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    (e.rotate V).rotate U = e.rotate (U * V) := by
  ext i
  simp only [rotate_apply, Finset.smul_sum, smul_smul, Matrix.UnitaryGroup.mul_val,
    Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Transitivity of the unitary group action: any two unitary frames of length `n` are related by
a unitary matrix `U ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem exists_unitary_rotate_eq (e₁ e₂ : J.UnitaryFrame n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, e₁.rotate U = e₂ := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ complexMetric L (e₂ i) (e₁.bar j)
  have hM_unitary : M ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, M, Matrix.of_apply]
    have hpair := congrArg (fun w ↦ complexMetric L w (e₂.bar j)) (e₁.eq_sum_hol (e₂.mem_hol i))
    rw [e₂.complexMetric_apply_bar, map_sum, LinearMap.sum_apply] at hpair
    rw [hpair]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    have hconj := complexMetric_tmulConj_tmulConj L (e₂ j) (e₁.bar k)
    rw [e₁.tmulConj_bar, ← e₂.bar_def, complexMetric_symm] at hconj
    exact hconj.symm
  refine ⟨⟨M, hM_unitary⟩, ?_⟩
  ext i; simpa [rotate_apply, M] using (e₁.eq_sum_hol (e₂.mem_hol i)).symm

end UnitaryFrame

/-- **Existence of unitary frames**: every Hermitian structure `J` on a finite-dimensional real
metric Lie algebra `L` of dimension `2 * n` admits a unitary `(1, 0)`-frame of length `n`. -/
theorem exists_unitaryFrame [FiniteDimensional ℝ L] (J : HermitianStructure L) {n : ℕ}
    (hn : Module.finrank ℝ L = 2 * n) : Nonempty (J.UnitaryFrame n) := by
  let core : InnerProductSpace.Core ℂ J.holSubalgebra :=
    { inner u v := complexMetric L (TauCeti.tmulConj L u.1) v.1
      conj_inner_symm u v := by
        change star (complexMetric L (TauCeti.tmulConj L v.1) u.1) =
          complexMetric L (TauCeti.tmulConj L u.1) v.1
        rw [← complexMetric_tmulConj_tmulConj L, TauCeti.tmulConj_tmulConj, complexMetric_symm]
      re_inner_nonneg u := by
        change 0 ≤ (complexMetric L (TauCeti.tmulConj L u.1) u.1).re
        rw [complexMetric_symm]; exact complexMetric_self_tmulConj_re_nonneg L u.1
      add_left u v w := by
        change complexMetric L (TauCeti.tmulConj L (u.1 + v.1)) w.1 =
          complexMetric L (TauCeti.tmulConj L u.1) w.1 +
          complexMetric L (TauCeti.tmulConj L v.1) w.1
        simp only [map_add, LinearMap.add_apply]
      smul_left u v r := by
        change complexMetric L (TauCeti.tmulConj L (r • u.1)) v.1 =
          (starRingEnd ℂ) r * complexMetric L (TauCeti.tmulConj L u.1) v.1
        simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      definite u hu := by
        change complexMetric L (TauCeti.tmulConj L u.1) u.1 = 0 at hu
        rw [complexMetric_symm, complexMetric_self_tmulConj_eq_zero_iff] at hu
        exact Subtype.ext hu }
  let _ : NormedAddCommGroup J.holSubalgebra := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ J.holSubalgebra := InnerProductSpace.ofCore core.toCore
  have hfin : Module.finrank ℂ J.holSubalgebra = n := by
    have h2 := J.two_mul_finrank_holSubalgebra; omega
  let b := (stdOrthonormalBasis ℂ J.holSubalgebra).reindex (finCongr hfin)
  refine ⟨⟨fun i ↦ (b i).1, fun i ↦ (b i).2, fun i j ↦ ?_, ?_⟩⟩
  · have hon := b.inner_eq_ite (i := j) (j := i)
    change complexMetric L (TauCeti.tmulConj L (b j).1) (b i).1 = if j = i then 1 else 0 at hon
    rw [complexMetric_symm] at hon; by_cases hij : i = j <;> simp_all [eq_comm]
  · refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (b i).2) fun u hu ↦ ?_
    have hval := congrArg J.holSubalgebra.toSubmodule.subtype (b.toBasis.sum_repr ⟨u, hu⟩)
    rw [map_sum] at hval
    change (∑ i : Fin n, b.toBasis.repr ⟨u, hu⟩ i • (b i).1) = u at hval
    rw [← hval]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end HermitianStructure

end UnitaryFrame

/-! ### 4. Structure Constants `structC`, `structD`, Jacobi/Bianchi, and Unimodularity -/

section StructureConstants

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
variable {J : HermitianStructure L} {n : ℕ}

namespace HermitianStructure.UnitaryFrame

/-- The `(1, 0)`-type structure constants `C^j_{ik} = g_ℂ([e_i, e_k], ē_j)` of a unitary frame. -/
def structC (e : J.UnitaryFrame n) (j i k : Fin n) : ℂ :=
  complexMetric L ⁅e i, e k⁆ (e.bar j)

/-- Definitional unfolding of `UnitaryFrame.structC`. -/
theorem structC_def (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.structC j i k = complexMetric L ⁅e i, e k⁆ (e.bar j) := rfl

/-- The mixed-type structure constants `D^j_{ik} = g_ℂ([ē_j, e_k], e_i)` of a unitary frame. -/
def structD (e : J.UnitaryFrame n) (j i k : Fin n) : ℂ :=
  complexMetric L ⁅e.bar j, e k⁆ (e i)

/-- Definitional unfolding of `UnitaryFrame.structD`. -/
theorem structD_def (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.structD j i k = complexMetric L ⁅e.bar j, e k⁆ (e i) := rfl

/-- Skew-symmetry of `structC` in its lower indices: `C^j_{ik} = -C^j_{ki}`. -/
theorem structC_skew (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.structC j i k = -e.structC j k i := by
  rw [structC_def, structC_def, ← lie_skew (e i) (e k), map_neg, LinearMap.neg_apply]

/-- Diagonal vanishing of `structC`: `C^j_{ii} = 0`. -/
@[simp, grind =]
theorem structC_self (e : J.UnitaryFrame n) (j i : Fin n) :
    e.structC j i i = 0 := by
  rw [structC_def, lie_self, map_zero, LinearMap.zero_apply]

/-- Holomorphic bracket expansion: `[e_i, e_j] = ∑_k C^k_{ij} • e_k`. -/
theorem lie_frame_frame (e : J.UnitaryFrame n) (i j : Fin n) :
    ⁅e i, e j⁆ = ∑ k : Fin n, e.structC k i j • e k :=
  e.eq_sum_hol (J.holSubalgebra.lie_mem (e.mem_hol i) (e.mem_hol j))

/-- Antiholomorphic bracket expansion: `[ē_i, ē_j] = ∑_k \overline{C^k_{ij}} • ē_k`. -/
theorem lie_bar_bar (e : J.UnitaryFrame n) (i j : Fin n) :
    ⁅e.bar i, e.bar j⁆ = ∑ k : Fin n, star (e.structC k i j) • e.bar k := by
  have h := congrArg (TauCeti.tmulConj L) (e.lie_frame_frame i j)
  rw [tmulConj_lie, map_sum] at h
  rw [e.bar_def i, e.bar_def j, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smulₛₗ, ← e.bar_def k, Complex.star_def]

/-- Pairing identity `g_ℂ([e_i, ē_j], ē_k) = \overline{D^i_{kj}}`. -/
theorem complexMetric_lie_frame_bar_bar (e : J.UnitaryFrame n) (i j k : Fin n) :
    complexMetric L ⁅e i, e.bar j⁆ (e.bar k) = star (e.structD i k j) := by
  have h := complexMetric_tmulConj_tmulConj L ⁅e.bar i, e j⁆ (e k)
  rw [tmulConj_lie, e.tmulConj_bar, ← e.bar_def j, ← e.bar_def k] at h
  exact h

/-- Pairing identity `g_ℂ([e_i, ē_j], e_k) = -D^j_{ki}`. -/
theorem complexMetric_lie_frame_bar_frame (e : J.UnitaryFrame n) (i j k : Fin n) :
    complexMetric L ⁅e i, e.bar j⁆ (e k) = -e.structD j k i := by
  rw [structD_def, ← lie_skew (e.bar j) (e i), map_neg, LinearMap.neg_apply, neg_neg]

/-- Mixed bracket expansion:
`[e_i, ē_j] = ∑_k (\overline{D^i_{kj}} • e_k - D^j_{ki} • ē_k)`. -/
theorem lie_frame_bar (e : J.UnitaryFrame n) (i j : Fin n) :
    ⁅e i, e.bar j⁆ = ∑ k : Fin n, (star (e.structD i k j) • e k - e.structD j k i • e.bar k) := by
  rw [e.eq_sum_frame ⁅e i, e.bar j⁆]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [e.complexMetric_lie_frame_bar_bar, e.complexMetric_lie_frame_bar_frame, neg_smul,
    sub_eq_add_neg]

/-- Unitary transformation law for `structC` under `e.rotate U`:
`C'^j_{ik} = ∑_{a, b, c} U_{ia} U_{kc} \overline{U_{jb}} C^b_{ac}`. -/
theorem structC_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (j i k : Fin n) :
    (e.rotate U).structC j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        U.1 i a * U.1 k c * star (U.1 j b) * e.structC b a c := by
  simp only [structC_def, rotate_apply, rotate_bar, sum_lie, lie_sum, smul_lie, lie_smul,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  trans ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n,
      star (U.1 j b) * (U.1 k c * (U.1 i a * complexMetric L ⁅e a, e c⁆ (e.bar b)))
  · refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring

/-- Unitary transformation law for `structD` under `e.rotate U`:
`D'^j_{ik} = ∑_{a, b, c} \overline{U_{ja}} U_{kc} U_{ib} D^a_{bc}`. -/
theorem structD_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (j i k : Fin n) :
    (e.rotate U).structD j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U.1 j a) * U.1 k c * U.1 i b * e.structD a b c := by
  simp only [structD_def, rotate_apply, rotate_bar, sum_lie, lie_sum, smul_lie, lie_smul,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  trans ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n,
      U.1 i b * (U.1 k c * (star (U.1 j a) * complexMetric L ⁅e.bar a, e c⁆ (e b)))
  · refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring

/-! #### First Bianchi / Jacobi Identities -/

/-- `(3, 0)` Jacobi / first Bianchi identity for `structC`:
`∑_r (C^r_{ij} C^l_{rk} + C^r_{jk} C^l_{ri} + C^r_{ki} C^l_{rj}) = 0`. -/
theorem bianchi_CC (e : J.UnitaryFrame n) (i j k l : Fin n) :
    ∑ r : Fin n, (e.structC r i j * e.structC l r k +
      e.structC r j k * e.structC l r i +
      e.structC r k i * e.structC l r j) = 0 := by
  have hjac := congrArg (fun u ↦ complexMetric L u (e.bar l)) (lie_jacobi (e i) (e j) (e k))
  have hterm (a b c : Fin n) : complexMetric L ⁅e a, ⁅e b, e c⁆⁆ (e.bar l) =
      -∑ r : Fin n, e.structC r b c * e.structC l r a := by
    rw [e.lie_frame_frame b c, lie_sum, map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← lie_skew (e a) (e r),
      map_neg, LinearMap.neg_apply, ← structC_def, mul_neg]
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, hterm] at hjac
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; linear_combination -hjac

/-- `(2, 1)` Jacobi / first Bianchi identity in the antiholomorphic component:
`∑_r (C^r_{jk} D^i_{lr} + D^i_{rk} D^r_{lj} - D^i_{rj} D^r_{lk}) = 0`. -/
theorem bianchi_CD (e : J.UnitaryFrame n) (i j k l : Fin n) :
    ∑ r : Fin n, (e.structC r j k * e.structD i l r +
      e.structD i r k * e.structD r l j -
      e.structD i r j * e.structD r l k) = 0 := by
  have hjac := congrArg (fun u ↦ complexMetric L u (e l)) (lie_jacobi (e.bar i) (e j) (e k))
  have h1 : complexMetric L ⁅e.bar i, ⁅e j, e k⁆⁆ (e l) =
      ∑ r : Fin n, e.structC r j k * e.structD i l r := by
    rw [e.lie_frame_frame j k, lie_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← structD_def]
  have h2 (a b : Fin n) : complexMetric L ⁅e a, ⁅e b, e.bar i⁆⁆ (e l) =
      ∑ r : Fin n, e.structD i r b * e.structD r l a := by
    rw [e.lie_frame_bar b i, lie_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_sub, lie_smul, lie_smul, map_sub, LinearMap.sub_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      complexMetric_eq_zero_of_mem_holSubalgebra L
        (J.holSubalgebra.lie_mem (e.mem_hol a) (e.mem_hol r)) (e.mem_hol l),
      mul_zero, zero_sub, e.complexMetric_lie_frame_bar_frame, mul_neg, neg_neg]
  have h3 : complexMetric L ⁅e k, ⁅e.bar i, e j⁆⁆ (e l) =
      -complexMetric L ⁅e k, ⁅e j, e.bar i⁆⁆ (e l) := by
    rw [← lie_skew (e.bar i) (e j), lie_neg, map_neg, LinearMap.neg_apply]
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, h1, h3, h2] at hjac
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; linear_combination hjac

/-- `(2, 1)` Jacobi / first Bianchi identity in the holomorphic component:
`∑_r (C^r_{jk} \overline{D^r_{li}} - \overline{D^k_{ri}} C^l_{jr} + \overline{D^j_{ri}} C^l_{kr}
  + D^i_{rk} \overline{D^j_{lr}} - D^i_{rj} \overline{D^k_{lr}}) = 0`. -/
theorem bianchi_CDbar (e : J.UnitaryFrame n) (i j k l : Fin n) :
    ∑ r : Fin n, (e.structC r j k * star (e.structD r l i) -
      star (e.structD k r i) * e.structC l j r +
      star (e.structD j r i) * e.structC l k r +
      e.structD i r k * star (e.structD j l r) -
      e.structD i r j * star (e.structD k l r)) = 0 := by
  have hjac := congrArg (fun u ↦ complexMetric L u (e.bar l)) (lie_jacobi (e.bar i) (e j) (e k))
  have h1 : complexMetric L ⁅e.bar i, ⁅e j, e k⁆⁆ (e.bar l) =
      -∑ r : Fin n, e.structC r j k * star (e.structD r l i) := by
    rw [e.lie_frame_frame j k, lie_sum, map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← lie_skew (e.bar i) (e r),
      map_neg, LinearMap.neg_apply, e.complexMetric_lie_frame_bar_bar, mul_neg]
  have h2 (a b : Fin n) : complexMetric L ⁅e a, ⁅e b, e.bar i⁆⁆ (e.bar l) =
      ∑ r : Fin n, (star (e.structD b r i) * e.structC l a r -
        e.structD i r b * star (e.structD a l r)) := by
    rw [e.lie_frame_bar b i, lie_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_sub, lie_smul, lie_smul, map_sub, LinearMap.sub_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← structC_def, e.complexMetric_lie_frame_bar_bar]
  have h3 : complexMetric L ⁅e k, ⁅e.bar i, e j⁆⁆ (e.bar l) =
      -complexMetric L ⁅e k, ⁅e j, e.bar i⁆⁆ (e.bar l) := by
    rw [← lie_skew (e.bar i) (e j), lie_neg, map_neg, LinearMap.neg_apply]
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, h1, h3, h2] at hjac
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hjac ⊢; linear_combination -hjac

/-! #### Unimodularity and Abelian Characterizations -/

/-- The trace of `ad ℂ (ℂ ⊗[ℝ] L) (e i)` in a unitary frame equals
`-∑ r, (C^r_{ri} + D^r_{ri})`. -/
theorem trace_ad_frame (e : J.UnitaryFrame n) (i : Fin n) :
    LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (ad ℂ (ℂ ⊗[ℝ] L) (e i)) =
      -∑ r : Fin n, (e.structC r r i + e.structD r r i) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toSumBasis, Matrix.trace, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ad_apply, toSumBasis_inl, toSumBasis_inr,
    toSumBasis_repr_inl, toSumBasis_repr_inr, e.complexMetric_lie_frame_bar_frame, ← structC_def,
    e.structC_skew r i r]
  ring

/-- The trace of `ad ℂ (ℂ ⊗[ℝ] L) (e.bar i)` equals `-∑ r, star (C^r_{ri} + D^r_{ri})`. -/
theorem trace_ad_bar (e : J.UnitaryFrame n) (i : Fin n) :
    LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (ad ℂ (ℂ ⊗[ℝ] L) (e.bar i)) =
      -∑ r : Fin n, star (e.structC r r i + e.structD r r i) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toSumBasis, Matrix.trace, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ad_apply, toSumBasis_inl, toSumBasis_inr,
    toSumBasis_repr_inl, toSumBasis_repr_inr]
  have h1 : complexMetric L ⁅e.bar i, e r⁆ (e.bar r) = -star (e.structD r r i) := by
    rw [← lie_skew (e.bar i) (e r), map_neg, LinearMap.neg_apply, e.complexMetric_lie_frame_bar_bar]
  have h2 : complexMetric L ⁅e.bar i, e.bar r⁆ (e r) = -star (e.structC r r i) := by
    have hc := complexMetric_tmulConj_tmulConj L ⁅e i, e r⁆ (e.bar r)
    rw [tmulConj_lie, e.tmulConj_bar, ← e.bar_def i, ← e.bar_def r, ← structC_def,
      e.structC_skew r i r, star_neg] at hc
    exact hc
  rw [h1, h2, star_add]; ring

/-- **Unimodularity criterion in a unitary frame**: a finite-dimensional real metric Lie algebra
with Hermitian structure `J` and unitary frame `e` is unimodular if and only if
`∑ r, (C^r_{ri} + D^r_{ri}) = 0` for all `i : Fin n`. -/
theorem isUnimodular_iff_sum_structC_add_structD [FiniteDimensional ℝ L]
    (e : J.UnitaryFrame n) :
    IsUnimodular ℝ L ↔ ∀ i : Fin n, ∑ r : Fin n, (e.structC r r i + e.structD r r i) = 0 := by
  have had_baseChange : ∀ x : L,
      (ad ℝ L x).baseChange ℂ = ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x) := fun x ↦
    LinearMap.ext fun u ↦ by
      induction u with
      | tmul a y =>
        simp only [LinearMap.baseChange_tmul, ad_apply, LieAlgebra.ExtendScalars.bracket_tmul,
          one_mul]
      | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have htrace_base : ∀ x : L,
      LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x)) =
        (LinearMap.trace ℝ L (ad ℝ L x) : ℂ) := fun x ↦ by
    rw [← had_baseChange x, LinearMap.trace_baseChange]; rfl
  rw [isUnimodular_iff]
  constructor
  · intro hunim i
    have hall : ∀ u : ℂ ⊗[ℝ] L, LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (ad ℂ (ℂ ⊗[ℝ] L) u) = 0 := fun u ↦ by
      induction u with
      | tmul a x =>
        rw [show a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, map_smul, htrace_base x, hunim x, Complex.ofReal_zero, smul_zero]
      | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    have hi := hall (e i); rw [e.trace_ad_frame i, neg_eq_zero] at hi; exact hi
  · intro hsum x
    have htr : LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x)) = 0 := by
      rw [e.eq_sum_frame ((1 : ℂ) ⊗ₜ[ℝ] x), map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, e.trace_ad_frame i,
        e.trace_ad_bar i, hsum i, neg_zero, smul_zero, zero_add,
        show ∑ r : Fin n, star (e.structC r r i + e.structD r r i) = 0 by
          rw [← star_sum, hsum i, star_zero], neg_zero, smul_zero]
    rw [htrace_base x, Complex.ofReal_eq_zero] at htr; exact htr

/-- A Hermitian metric Lie algebra with unitary frame `e` is abelian if and only if all structure
constants `structC` and `structD` vanish. -/
theorem isLieAbelian_iff_structC_structD_eq_zero (e : J.UnitaryFrame n) :
    IsLieAbelian L ↔ (∀ j i k, e.structC j i k = 0) ∧ (∀ j i k, e.structD j i k = 0) := by
  constructor
  · intro hab
    have htriv : ∀ u v : ℂ ⊗[ℝ] L, ⁅u, v⁆ = 0 := fun u v ↦ by
      induction u with
      | tmul a x =>
        induction v with
        | tmul b y =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, hab.trivial x y, TensorProduct.tmul_zero]
        | add v₁ v₂ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]
      | add u₁ u₂ h₁ h₂ => rw [add_lie, h₁, h₂, add_zero]
    exact ⟨fun j i k ↦ by rw [structC_def, htriv, map_zero, LinearMap.zero_apply],
      fun j i k ↦ by rw [structD_def, htriv, map_zero, LinearMap.zero_apply]⟩
  · rintro ⟨hC, hD⟩
    have hff (i j : Fin n) : ⁅e i, e j⁆ = 0 := by rw [e.lie_frame_frame]; simp [hC]
    have hfb (i j : Fin n) : ⁅e i, e.bar j⁆ = 0 := by rw [e.lie_frame_bar]; simp [hD]
    have hbf (i j : Fin n) : ⁅e.bar i, e j⁆ = 0 := by rw [← lie_skew, hfb, neg_zero]
    have hbb (i j : Fin n) : ⁅e.bar i, e.bar j⁆ = 0 := by rw [e.lie_bar_bar]; simp [hC]
    have hall : ∀ u v : ℂ ⊗[ℝ] L, ⁅u, v⁆ = 0 := fun u v ↦ by
      rw [e.eq_sum_frame u, e.eq_sum_frame v, sum_lie]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [lie_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [add_lie, lie_add, smul_lie, lie_smul, hff, hfb, hbf, hbb, smul_zero, add_zero]
    refine ⟨fun x y ↦ ?_⟩
    have hxy := hall ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at hxy
    simpa only [TauCeti.realPart_tmul, Complex.one_re, one_smul, map_zero] using
      congrArg (TauCeti.realPart L) hxy

end HermitianStructure.UnitaryFrame

end StructureConstants

end LieAlgebra

