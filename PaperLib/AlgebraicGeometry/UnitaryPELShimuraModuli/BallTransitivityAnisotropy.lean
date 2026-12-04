module

public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.SignatureReflexField
public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.SimplePELDatum

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# Archimedean Splitting, Ball Transitivity, Deligne Axioms, and Division Anisotropy

Trace-form specialization, Kottwitz–Harris–Taylor unitary PEL structure class `IsKhtPelStructure`,
archimedean unitary splitting, hyperbolic ball transvections on `ComplexUnitBall m`, verification
of Deligne's `(SV1)`–`(SV3)` axioms, and division-algebra anisotropy, proved under standard Lean
axioms.

## Main declarations

* `UnitaryPELShimura.skewHermitianMulForm`, `UnitaryPELShimura.algTraceForm_nondegenerate_of_csa`,
  `UnitaryPELShimura.algTrace_star_eq_complexConj`,
  `UnitaryPELShimura.isPelSymplecticForm_skewHermitianMulForm`.
* `UnitaryPELShimura.pelTauSpace`, `UnitaryPELShimura.pelTauPlusSpace`,
  `UnitaryPELShimura.pelTauMinusSpace`, `UnitaryPELShimura.IsKhtPelStructure`.
* `UnitaryPELShimura.khtArchSigMatrix`, `UnitaryPELShimura.khtArchSimilitudeGroup`,
  `UnitaryPELShimura.khtArchSimilitudeEquiv`, `UnitaryPELShimura.khtArchUnitKerEquiv`,
  `UnitaryPELShimura.ballTransvection`, `UnitaryPELShimura.unitaryBallOrbitEquiv`.
* `UnitaryPELShimura.IsKhtPelStructure.deligneAxioms`,
  `UnitaryPELShimura.IsKhtPelStructure.division_anisotropy`.
-/

public section

open Complex NumberField NumberField.IsCMField PaperLib.SeveralComplexVariables
open scoped Matrix TensorProduct
namespace UnitaryPELShimura
universe u v w

/-! ### 1. Trace-Form Specialization, Isotypic Hodge Pieces, and `IsKhtPelStructure` -/
/-- Skew-Hermitian `B`-sesquilinear form `(x, y) ↦ x * ψ₀ * y^*` on `B` attached to a
skew-adjoint unit `ψ₀ : Bˣ` (`ψ₀^* = -ψ₀`). -/
@[expose] def skewHermitianMulForm (B : Type v) [Ring B] [StarRing B] (ψ₀ : Bˣ)
    (hψ₀ : star (ψ₀ : B) = -(ψ₀ : B)) : SkewHermitianBForm B B where
  toFun := {
    toFun := fun x ↦ {
      toFun := fun y ↦ x * (ψ₀ : B) * star y, map_zero' := by simp,
      map_add' := fun _ _ ↦ by rw [star_add, mul_add] },
    map_zero' := by ext y; simp, map_add' := fun _ _ ↦ by ext y; simp [add_mul] }
  map_smul_left' _ _ _ := by simp [smul_eq_mul, mul_assoc]
  map_smul_right' _ _ _ := by simp [smul_eq_mul, star_mul, mul_assoc]
  skew' _ _ := by
    dsimp; rw [star_mul, star_mul, star_star, hψ₀, neg_mul, mul_neg, neg_neg, mul_assoc]
  nondegenerate' _ hx := by
    have h1 := hx 1; dsimp at h1; rw [star_one, mul_one] at h1
    simpa [mul_assoc] using congrArg (· * (↑ψ₀⁻¹ : B)) h1

theorem skewHermitianMulForm_def (B : Type v) [Ring B] [StarRing B] (ψ₀ : Bˣ)
    (hψ₀ : star (ψ₀ : B) = -(ψ₀ : B)) (x y : B) :
    (skewHermitianMulForm B ψ₀ hψ₀).toFun x y = x * (ψ₀ : B) * star y := rfl

@[simp, grind =] theorem skewHermitianMulForm_apply (B : Type v) [Ring B] [StarRing B] (ψ₀ : Bˣ)
    (hψ₀ : star (ψ₀ : B) = -(ψ₀ : B)) (x y : B) :
    (skewHermitianMulForm B ψ₀ hψ₀).toFun x y = x * (ψ₀ : B) * star y := rfl

section CSATrace
variable (F : Type u) (B : Type v) [Field F] [NumberField F] [IsCMField F]
  [Ring B] [StarRing B] [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B]
  [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B]
include F in
omit [IsCMField F] [StarRing B] [Algebra.IsCentral F B] in
/-- For a finite-dimensional central simple `F`-algebra `B` over a number field `F`,
`algTraceForm ℚ B` is nondegenerate. -/
theorem algTraceForm_nondegenerate_of_csa : (algTraceForm ℚ B).Nondegenerate := by
  have : FiniteDimensional ℚ B := Module.Finite.trans F B
  have : IsArtinianRing B := IsArtinianRing.of_finite ℚ B
  exact (show algTraceForm ℚ B = _root_.Algebra.regularTraceForm ℚ B from by
    ext x y; rw [algTraceForm_apply, algTrace_apply, _root_.Algebra.regularTraceForm_apply]) ▸
      TauCeti.nondegenerate_regularTraceForm

omit [IsCMField F] [StarRing B] [Algebra ℚ B] [IsScalarTower ℚ F B] in
private lemma algTrace_mulRight_eq (z : B) :
    LinearMap.trace F B (LinearMap.mulRight F z) = algTrace F B z := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (F →+* ℂ)); let : Algebra F ℂ := τ.toAlgebra
  obtain ⟨Φ⟩ := exists_algEquiv_matrix_complex_of_isCMField (B := B) τ
  have : Module.Free F B := Module.Free.of_divisionRing F B
  let M : Matrix (Fin (TauCeti.Algebra.deg F B)) (Fin (TauCeti.Algebra.deg F B)) ℂ := Φ (1 ⊗ₜ[F] z)
  have hconj (f : B →ₗ[F] B) (g : Matrix _ _ ℂ →ₗ[ℂ] Matrix _ _ ℂ)
      (h : ∀ c b, Φ (f.baseChange ℂ (c ⊗ₜ[F] b)) = g (Φ (c ⊗ₜ[F] b))) :
      Φ.toLinearEquiv.conj (f.baseChange ℂ) = g := LinearMap.ext fun X ↦ by
    obtain ⟨t, rfl⟩ := Φ.surjective X
    change Φ (f.baseChange ℂ (Φ.symm (Φ t))) = g (Φ t); rw [Φ.symm_apply_apply]
    induction t using TensorProduct.inductionOn with
    | tmul c b => exact h c b | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  apply τ.injective; change algebraMap F ℂ _ = algebraMap F ℂ _
  rw [algTrace_apply, ← LinearMap.trace_baseChange, ← LinearMap.trace_baseChange,
    ← LinearMap.trace_conj' ((LinearMap.mulRight F z).baseChange ℂ) Φ.toLinearEquiv,
    ← LinearMap.trace_conj' ((_root_.Algebra.lmul F B z).baseChange ℂ) Φ.toLinearEquiv,
    hconj _ (LinearMap.mulRight ℂ M) (fun c b ↦ by
      change Φ (c ⊗ₜ[F] (b * z)) = Φ (c ⊗ₜ[F] b) * Φ (1 ⊗ₜ[F] z)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]),
    hconj _ (_root_.Algebra.lmul ℂ _ M) (fun c b ↦ by
      change Φ (c ⊗ₜ[F] (z * b)) = Φ (1 ⊗ₜ[F] z) * Φ (c ⊗ₜ[F] b)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]),
    Matrix.trace_mulRight]; exact (Matrix.trace_mulLeft M).symm

omit [Algebra ℚ B] [IsScalarTower ℚ F B] in
/-- A second-kind involution conjugates the `F`-algebra trace. -/
theorem algTrace_star_eq_complexConj [IsSecondKindInvolution F B] (z : B) :
    algTrace F B (star z) = IsCMField.complexConj F (algTrace F B z) := by
  classical
  have : Module.Free F B := Module.Free.of_divisionRing F B
  let b := Module.Free.chooseBasis F B; let ι := Module.Free.ChooseBasisIndex F B
  let ρ := IsCMField.complexConj F
  let b' : Module.Basis ι F B := Module.Basis.ofEquivFun
    { toFun := fun x i ↦ ρ (b.repr (star x) i),
      map_add' := fun _ _ ↦ funext fun i ↦ by simp [star_add, map_add],
      map_smul' := fun _ _ ↦ funext fun i ↦ by simp [star_smul_of_isSecondKind, map_mul, ρ],
      invFun := fun v ↦ star (b.equivFun.symm (fun i ↦ ρ (v i))),
      left_inv := fun x ↦ by
        change star (b.equivFun.symm (fun i ↦ ρ (ρ (b.repr (star x) i)))) = x
        rw [show (fun i ↦ ρ (ρ (b.repr (star x) i))) = b.equivFun (star x) from funext fun i ↦ by
          simp [ρ, Module.Basis.equivFun_apply], b.equivFun.symm_apply_apply, star_star],
      right_inv := fun v ↦ funext fun i ↦ by
        dsimp; rw [star_star, ← Module.Basis.equivFun_apply,
          b.equivFun.apply_symm_apply]; simp [ρ] }
  have hb' (i : ι) : b' i = star (b i) := by
    change star (b.equivFun.symm (fun j ↦ ρ ((Pi.single i (1 : F) : ι → F) j))) = star (b i)
    congr 1; apply b.equivFun.injective; rw [b.equivFun.apply_symm_apply]
    ext j; rw [Module.Basis.equivFun_apply, b.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases hij : j = i <;> simp [hij, Ne.symm, ρ]
  rw [algTrace_apply, ← algTrace_mulRight_eq F B z,
    LinearMap.trace_eq_matrix_trace F b', LinearMap.trace_eq_matrix_trace F b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Module.Basis.ofEquivFun_repr_apply, hb']
  change ρ (b.repr (star (star z * star (b i))) i) = ρ (b.repr (b i * z) i)
  rw [star_mul, star_star, star_star]

/-- Under a second-kind involution, `algTrace ℚ B (star z) = algTrace ℚ B z`. -/
theorem algTrace_star_eq_of_isSecondKind [IsSecondKindInvolution F B] (z : B) :
    algTrace ℚ B (star z) = algTrace ℚ B z := by
  have : Module.Free ℚ F := Module.Free.of_divisionRing ℚ F
  have : Module.Free F B := Module.Free.of_divisionRing F B
  have htr (x : B) : algTrace ℚ B x = _root_.Algebra.trace ℚ F (algTrace F B x) := by
    rw [algTrace_apply, ← show (_root_.Algebra.lmul F B x).restrictScalars ℚ =
      _root_.Algebra.lmul ℚ B x from rfl, LinearMap.trace_restrictScalars, algTrace_apply]
  rw [htr (star z), algTrace_star_eq_complexConj F B z, htr z]
  let ρ : F ≃ₗ[ℚ] F := (IsCMField.complexConj F).toLinearEquiv.restrictScalars ℚ
  have hconj : ρ.conj (_root_.Algebra.lmul ℚ F (algTrace F B z)) =
      _root_.Algebra.lmul ℚ F (IsCMField.complexConj F (algTrace F B z)) := LinearMap.ext fun y ↦
    by change IsCMField.complexConj F (algTrace F B z * (IsCMField.complexConj F).symm y) = _; simp
  rw [_root_.Algebra.trace_apply, _root_.Algebra.trace_apply, ← hconj, LinearMap.trace_conj']

/-- Trace alternating form of `skewHermitianMulForm B ψ₀ hψ₀` is `IsPelSymplecticForm B`. -/
theorem isPelSymplecticForm_skewHermitianMulForm [IsSecondKindInvolution F B]
    (ψ₀ : Bˣ) (hψ₀ : star (ψ₀ : B) = -(ψ₀ : B)) :
    IsPelSymplecticForm B (skewHermitianMulForm B ψ₀ hψ₀).traceAltForm :=
  (skewHermitianMulForm B ψ₀ hψ₀).isPelSymplecticForm_traceAltForm
    (algTraceForm_nondegenerate_of_csa F B) (algTrace_star_eq_of_isSecondKind F B)
end CSATrace

section PelTauSpaces
variable (F : Type u) (B : Type v) (V : Type w) [Field F] [Ring B] [Algebra F B]
  [AddCommGroup V] [Module B V] [Module ℚ V]

/-- For `τ : F →+* ℂ`, the `τ`-isotypic `ℂ`-subspace of `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)`. -/
@[expose] noncomputable def pelTauSpace (τ : F →+* ℂ) : Submodule ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) where
  carrier := {w | ∀ a : F, pelLeftMulComplex B V (algebraMap F B a) w = τ a • w}
  zero_mem' _ := by simp
  add_mem' h₁ h₂ a := by rw [map_add, smul_add, h₁ a, h₂ a]
  smul_mem' _ _ hw a := by rw [map_smul, hw a, smul_comm]

theorem pelTauSpace_def (τ : F →+* ℂ) : (pelTauSpace F B V τ : Set (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) =
    {w | ∀ a : F, pelLeftMulComplex B V (algebraMap F B a) w = τ a • w} := rfl

@[simp, grind =] theorem mem_pelTauSpace_iff {τ : F →+* ℂ} {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)} :
    w ∈ pelTauSpace F B V τ ↔ ∀ a : F, pelLeftMulComplex B V (algebraMap F B a) w = τ a • w :=
  Iff.rfl

/-- `(1, 0)` Hodge piece `V_{τ, +}` inside `pelTauSpace F B V τ`. -/
@[expose] noncomputable def pelTauPlusSpace (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (τ : F →+* ℂ) :
    Submodule ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :=
  pelTauSpace F B V τ ⊓ Module.End.eigenspace (pelComplexJ J) Complex.I

theorem pelTauPlusSpace_def (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (τ : F →+* ℂ) :
    pelTauPlusSpace F B V J τ =
      pelTauSpace F B V τ ⊓ Module.End.eigenspace (pelComplexJ J) Complex.I := rfl

@[simp, grind =] theorem mem_pelTauPlusSpace_iff {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} {τ : F →+* ℂ}
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)} : w ∈ pelTauPlusSpace F B V J τ ↔
      (∀ a : F, pelLeftMulComplex B V (algebraMap F B a) w = τ a • w) ∧
        pelComplexJ J w = Complex.I • w := by
  rw [pelTauPlusSpace_def, Submodule.mem_inf, mem_pelTauSpace_iff, Module.End.mem_eigenspace_iff]

/-- `(0, 1)` Hodge piece `V_{τ, -}` inside `pelTauSpace F B V τ`. -/
@[expose] noncomputable def pelTauMinusSpace (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (τ : F →+* ℂ) :
    Submodule ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :=
  pelTauSpace F B V τ ⊓ Module.End.eigenspace (pelComplexJ J) (-Complex.I)

theorem pelTauMinusSpace_def (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (τ : F →+* ℂ) :
    pelTauMinusSpace F B V J τ =
      pelTauSpace F B V τ ⊓ Module.End.eigenspace (pelComplexJ J) (-Complex.I) := rfl

@[simp, grind =] theorem mem_pelTauMinusSpace_iff {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} {τ : F →+* ℂ}
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)} : w ∈ pelTauMinusSpace F B V J τ ↔
      (∀ a : F, pelLeftMulComplex B V (algebraMap F B a) w = τ a • w) ∧
        pelComplexJ J w = (-Complex.I) • w := by
  rw [pelTauMinusSpace_def, Submodule.mem_inf, mem_pelTauSpace_iff, Module.End.mem_eigenspace_iff]
end PelTauSpaces

/-- Typeclass asserting a **Kottwitz–Harris–Taylor (KHT) unitary PEL Shimura structure**
`(D, ψ, J, Φ, τ₁, p, q, rankB)` over `(F, B, V)`. -/
class IsKhtPelStructure (F : Type u) (B : Type v) (V : Type w)
    [Field F] [NumberField F] [IsCMField F]
    [Ring B] [StarRing B] [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B]
    [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B]
    [AddCommGroup V] [Module B V] [Module ℚ V] [IsScalarTower ℚ B V]
    (D : CMFieldQuadDecomposition F)
    (ψ : LinearMap.BilinForm ℚ V)
    (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V))
    (Φ : Finset (F →+* ℂ)) (τ₁ : F →+* ℂ) (p q : (F →+* ℂ) → ℕ)
    (rankB : ℕ) : Prop where
  pelStruct : IsPelComplexStruct F B ψ J
  hΦ : IsCMType F Φ
  hΦ_lifted : ∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z
  khtSig : IsKhtSignature Φ τ₁ (TauCeti.Algebra.deg F B) p q
  rankB_pos : 1 ≤ rankB
  finrank_plus : ∀ τ ∈ Φ,
    Module.finrank ℂ (pelTauPlusSpace F B V J τ) = rankB * TauCeti.Algebra.deg F B * p τ
  finrank_minus : ∀ τ ∈ Φ,
    Module.finrank ℂ (pelTauMinusSpace F B V J τ) = rankB * TauCeti.Algebra.deg F B * q τ

section IsKhtPelAPI
variable {F : Type u} {B : Type v} {V : Type w}
  [Field F] [NumberField F] [IsCMField F]
  [Ring B] [StarRing B] [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B]
  [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B]
  [AddCommGroup V] [Module B V] [Module ℚ V] [IsScalarTower ℚ B V]

theorem isKhtPelStructure_def (D : CMFieldQuadDecomposition F) (ψ : LinearMap.BilinForm ℚ V)
    (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (Φ : Finset (F →+* ℂ)) (τ₁ : F →+* ℂ)
    (p q : (F →+* ℂ) → ℕ) (rankB : ℕ) :
    IsKhtPelStructure F B V D ψ J Φ τ₁ p q rankB ↔
      IsPelComplexStruct F B ψ J ∧
      IsCMType F Φ ∧
      (∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z) ∧
      IsKhtSignature Φ τ₁ (TauCeti.Algebra.deg F B) p q ∧
      1 ≤ rankB ∧
      (∀ τ ∈ Φ, Module.finrank ℂ (pelTauPlusSpace F B V J τ) =
        rankB * TauCeti.Algebra.deg F B * p τ) ∧
      (∀ τ ∈ Φ, Module.finrank ℂ (pelTauMinusSpace F B V J τ) =
        rankB * TauCeti.Algebra.deg F B * q τ) :=
  ⟨fun h ↦ ⟨h.pelStruct, h.hΦ, h.hΦ_lifted, h.khtSig, h.rankB_pos, h.finrank_plus,
      h.finrank_minus⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

@[simp, grind =] theorem isKhtPelStructure_iff {D : CMFieldQuadDecomposition F}
    {ψ : LinearMap.BilinForm ℚ V} {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)}
    {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {p q : (F →+* ℂ) → ℕ} {rankB : ℕ} :
    IsKhtPelStructure F B V D ψ J Φ τ₁ p q rankB ↔
      IsPelComplexStruct F B ψ J ∧
      IsCMType F Φ ∧
      (∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z) ∧
      IsKhtSignature Φ τ₁ (TauCeti.Algebra.deg F B) p q ∧
      1 ≤ rankB ∧
      (∀ τ ∈ Φ, Module.finrank ℂ (pelTauPlusSpace F B V J τ) =
        rankB * TauCeti.Algebra.deg F B * p τ) ∧
      (∀ τ ∈ Φ, Module.finrank ℂ (pelTauMinusSpace F B V J τ) =
        rankB * TauCeti.Algebra.deg F B * q τ) :=
  isKhtPelStructure_def D ψ J Φ τ₁ p q rankB

theorem IsKhtPelStructure.one_le_deg {D : CMFieldQuadDecomposition F}
    {ψ : LinearMap.BilinForm ℚ V} {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)}
    {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {p q : (F →+* ℂ) → ℕ} {rankB : ℕ}
    (h : IsKhtPelStructure F B V D ψ J Φ τ₁ p q rankB) :
    1 ≤ TauCeti.Algebra.deg F B :=
  h.khtSig.2.1

theorem IsKhtPelStructure.one_le_card {D : CMFieldQuadDecomposition F}
    {ψ : LinearMap.BilinForm ℚ V} {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)}
    {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {p q : (F →+* ℂ) → ℕ} {rankB : ℕ}
    (h : IsKhtPelStructure F B V D ψ J Φ τ₁ p q rankB) :
    1 ≤ Φ.card :=
  Finset.card_pos.mpr h.hΦ.nonempty
end IsKhtPelAPI

/-! ### 2. Archimedean Splitting, Ball Transitivity, `(SV1)`–`(SV3)`, and Anisotropy -/
section ArchSplit
variable {ι : Type*} [DecidableEq ι] (τ₁ : ι) (m : ℕ)

/-- KHT archimedean signature matrix family: `diag(+1, -I_m)` at `τ₁` and `-I_{1+m}` elsewhere. -/
@[expose] def khtArchSigMatrix : ι → Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ :=
  fun i ↦ if i = τ₁ then hermitianSigMatrix 1 m
    else (hermitianSigMatrix 0 (1 + m)).reindex
      (finCongr (Nat.zero_add (1 + m))) (finCongr (Nat.zero_add (1 + m)))

/-- Definitional unfolding of `khtArchSigMatrix`. -/
theorem khtArchSigMatrix_def : khtArchSigMatrix τ₁ m = fun i ↦ if i = τ₁ then hermitianSigMatrix 1 m
    else (hermitianSigMatrix 0 (1 + m)).reindex
      (finCongr (Nat.zero_add (1 + m))) (finCongr (Nat.zero_add (1 + m))) := rfl

/-- Evaluation of `khtArchSigMatrix` at the distinguished index `τ₁`. -/
@[simp, grind =] theorem khtArchSigMatrix_apply_self :
    khtArchSigMatrix τ₁ m τ₁ = hermitianSigMatrix 1 m := by simp [khtArchSigMatrix]

/-- Evaluation of `khtArchSigMatrix` at indices `i ≠ τ₁`. -/
@[simp, grind =] theorem khtArchSigMatrix_apply_of_ne {i : ι} (hi : i ≠ τ₁) :
    khtArchSigMatrix τ₁ m i = -(1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) := by
  rw [khtArchSigMatrix, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hermitianSigMatrix_apply,
    Matrix.neg_apply, Matrix.one_apply, Nat.not_lt_zero, ↓reduceIte, finCongr_symm]
  split_ifs with h1 h2 h3
  exacts [rfl, absurd (Fin.ext (by simpa [Fin.ext_iff] using h1)) h2,
    absurd (Fin.ext (by simpa [Fin.ext_iff] using h3)) h1, neg_zero.symm]

/-- Involution identity `J_i ^ 2 = 1` for `khtArchSigMatrix`. -/
@[simp] theorem khtArchSigMatrix_mul_self (i : ι) :
    khtArchSigMatrix τ₁ m i * khtArchSigMatrix τ₁ m i = 1 := by
  by_cases hi : i = τ₁; · subst hi; simp
  · rw [khtArchSigMatrix_apply_of_ne τ₁ m hi, neg_mul_neg, mul_one]

/-- Faithfulness of scalar similitude action on `khtArchSigMatrix`. -/
instance instHasFaithfulSMulFormKhtArchSigMatrix :
    ∀ i : ι, UnitarySimilitude.HasFaithfulSMulForm (khtArchSigMatrix τ₁ m i) := fun i ↦
  let : Nonempty (Fin (1 + m)) := ⟨⟨0, by omega⟩⟩; UnitarySimilitude.HasFaithfulSMulForm.of_isUnit
    ⟨⟨_, _, khtArchSigMatrix_mul_self τ₁ m i, khtArchSigMatrix_mul_self τ₁ m i⟩, rfl⟩

/-- Archimedean KHT similitude group `G(∏_i U(J_i))` for `J = khtArchSigMatrix τ₁ m`. -/
@[expose] def khtArchSimilitudeGroup :
    Subgroup (∀ i : ι, UnitarySimilitude.GU (khtArchSigMatrix τ₁ m i)) :=
  prodSimilitudeUnitary (khtArchSigMatrix τ₁ m)

/-- Definitional unfolding of `khtArchSimilitudeGroup`. -/
theorem khtArchSimilitudeGroup_def :
    khtArchSimilitudeGroup τ₁ m = prodSimilitudeUnitary (khtArchSigMatrix τ₁ m) := rfl

/-- Membership characterization for `khtArchSimilitudeGroup`. -/
@[simp, grind =] theorem mem_khtArchSimilitudeGroup_iff
    (g : ∀ i : ι, UnitarySimilitude.GU (khtArchSigMatrix τ₁ m i)) :
    g ∈ khtArchSimilitudeGroup τ₁ m ↔ ∃ c : ℝˣ, ∀ i : ι,
      (UnitarySimilitude.similitude (khtArchSigMatrix τ₁ m i) (g i) : ℂ) = (c : ℝ) := Iff.rfl

/-- Equivalence between the archimedean KHT similitude group and matrix similitude group. -/
noncomputable def khtArchSimilitudeEquiv [Fintype ι] [Nonempty ι] :
    khtArchSimilitudeGroup τ₁ m ≃* archMatrixSimilitudeGroup (khtArchSigMatrix τ₁ m) :=
  pelMatrixSimilitudeEquiv (khtArchSigMatrix τ₁ m) (khtArchSigMatrix_mul_self τ₁ m)

/-- Forward matrix evaluation of `khtArchSimilitudeEquiv`. -/
@[simp, grind =] theorem khtArchSimilitudeEquiv_apply [Fintype ι] [Nonempty ι]
    (g : khtArchSimilitudeGroup τ₁ m) (X : ∀ _ : ι, Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ)
    (i : ι) :
    (khtArchSimilitudeEquiv τ₁ m g).1.1.1 X i =
      X i * ((g.1 i).1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ)ᴴ :=
  pelMatrixSimilitudeEquiv_apply (khtArchSigMatrix τ₁ m) (khtArchSigMatrix_mul_self τ₁ m) g X i

/-- Multiplier coordinate of `khtArchSimilitudeEquiv`. -/
@[simp, grind =] theorem khtArchSimilitudeEquiv_apply_snd [Fintype ι] [Nonempty ι]
    (g : khtArchSimilitudeGroup τ₁ m) :
    (khtArchSimilitudeEquiv τ₁ m g).1.1.2 =
      prodSimilitudeMultiplier (khtArchSigMatrix τ₁ m) g :=
  pelMatrixSimilitudeEquiv_apply_snd (khtArchSigMatrix τ₁ m) (khtArchSigMatrix_mul_self τ₁ m) g

/-- Inverse coordinate formula for `khtArchSimilitudeEquiv`. -/
@[simp, grind =] theorem khtArchSimilitudeEquiv_symm_apply [Fintype ι] [Nonempty ι]
    (g : archMatrixSimilitudeGroup (khtArchSigMatrix τ₁ m)) (i : ι) :
    ((((khtArchSimilitudeEquiv τ₁ m).symm g).1 i).1 :
      Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) = ((g.1.1.1 1) i)ᴴ :=
  pelMatrixSimilitudeEquiv_symm_apply (khtArchSigMatrix τ₁ m) (khtArchSigMatrix_mul_self τ₁ m) g i

/-- Unitary kernel of `prodSimilitudeMultiplier (khtArchSigMatrix τ₁ m)`. -/
@[expose] noncomputable def khtArchUnitKerEquiv [Nonempty ι] :
    (prodSimilitudeMultiplier (khtArchSigMatrix τ₁ m)).ker ≃*
      (∀ i : ι, UnitarySimilitude.U (khtArchSigMatrix τ₁ m i)) where
  toFun g i := ⟨(g.1.1 i).1, UnitarySimilitude.mem_U_iff_mem_GU_and_similitude_eq_one.mpr
    ⟨(g.1.1 i).2, Units.ext <| by
      have h := prodSimilitudeMultiplier_spec (khtArchSigMatrix τ₁ m) g.1 i
      rw [MonoidHom.mem_ker.mp g.2] at h; simpa using h⟩⟩
  invFun u :=
    let hu (i : ι) := UnitarySimilitude.mem_U_iff_mem_GU_and_similitude_eq_one.mp (u i).2
    let g : prodSimilitudeUnitary (khtArchSigMatrix τ₁ m) := ⟨fun i ↦ ⟨(u i).1, (hu i).1⟩,
      ⟨1, fun i ↦ by simpa using congrArg Units.val (hu i).2⟩⟩
    ⟨g, by
      inhabit ι; rw [MonoidHom.mem_ker]; apply Units.ext; apply Complex.ofReal_injective
      have hs := prodSimilitudeMultiplier_spec (khtArchSigMatrix τ₁ m) g default
      have hv := congrArg Units.val (hu default).2
      simp only [Units.val_one, Complex.ofReal_one] at hv ⊢; exact hs.symm.trans hv⟩
  left_inv _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl; map_mul' _ _ := funext fun _ ↦ Subtype.ext rfl

/-- Forward coordinate evaluation of `khtArchUnitKerEquiv`. -/
@[simp, grind =] theorem khtArchUnitKerEquiv_apply [Nonempty ι]
    (g : (prodSimilitudeMultiplier (khtArchSigMatrix τ₁ m)).ker) (i : ι) :
    ((khtArchUnitKerEquiv τ₁ m g i : UnitarySimilitude.U (khtArchSigMatrix τ₁ m i)) :
      GL (Fin (1 + m)) ℂ) = (g.1.1 i).1 := rfl

/-- Inverse coordinate evaluation of `khtArchUnitKerEquiv`. -/
@[simp, grind =] theorem khtArchUnitKerEquiv_symm_apply [Nonempty ι]
    (u : ∀ i : ι, UnitarySimilitude.U (khtArchSigMatrix τ₁ m i)) (i : ι) :
    (((khtArchUnitKerEquiv τ₁ m).symm u).1.1 i).1 = (u i).1 := rfl

/-- When `i ≠ τ₁`, `U (khtArchSigMatrix τ₁ m i)` equals `unitarySubgroup (GL (Fin (1 + m)) ℂ)`. -/
theorem U_khtArchSigMatrix_of_ne_eq_unitarySubgroup {i : ι} (hi : i ≠ τ₁) :
    UnitarySimilitude.U (khtArchSigMatrix τ₁ m i) = unitarySubgroup (GL (Fin (1 + m)) ℂ) := by
  rw [khtArchSigMatrix_apply_of_ne τ₁ m hi, UnitarySimilitude.U_neg,
    UnitarySimilitude.U_one_eq_unitarySubgroup]

/-- Compactness of `U (khtArchSigMatrix τ₁ m i)` at definite places `i ≠ τ₁`. -/
theorem compactSpace_U_khtArchSigMatrix_of_ne {i : ι} (hi : i ≠ τ₁) :
    CompactSpace (UnitarySimilitude.U (khtArchSigMatrix τ₁ m i)) :=
  isCompact_iff_compactSpace.mp (U_khtArchSigMatrix_of_ne_eq_unitarySubgroup τ₁ m hi ▸
    Matrix.GeneralLinearGroup.isCompact_unitarySubgroup)
end ArchSplit

private lemma hermitianSigMatrix_zero_eq_neg_one (m : ℕ) :
    hermitianSigMatrix 0 (1 + m) = -(1 : Matrix (Fin (0 + (1 + m))) (Fin (0 + (1 + m))) ℂ) := by
  ext i j; simp only [hermitianSigMatrix_apply, Matrix.neg_apply, Matrix.one_apply, Nat.not_lt_zero,
    ↓reduceIte]; split_ifs <;> simp

private lemma scalar_smul_hermitianSigMatrix_zero_mem_center_GU (m : ℕ) (c : ℂˣ)
    (hc : (c : ℂ) * starRingEnd ℂ (c : ℂ) = 1) :
    ∃ z : UnitarySimilitude.GU (hermitianSigMatrix 0 (1 + m)),
      (z.1 : Matrix (Fin (0 + (1 + m))) (Fin (0 + (1 + m))) ℂ) =
        (c : ℂ) • hermitianSigMatrix 0 (1 + m) ∧
        z ∈ Subgroup.center (UnitarySimilitude.GU (hermitianSigMatrix 0 (1 + m))) := by
  have hsq := hermitianSigMatrix_zero_eq_neg_one m
  let gGL : GL (Fin (0 + (1 + m))) ℂ := Units.map (Matrix.scalar _).toMonoidHom (-c)
  have hgval : (gGL : Matrix _ _ ℂ) = (c : ℂ) • hermitianSigMatrix 0 (1 + m) := by
    change Matrix.scalar _ (-(c : ℂ)) = _
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, hsq, smul_neg, neg_smul]
  refine ⟨⟨gGL, (UnitarySimilitude.mem_GU_iff).mpr ⟨1, by simp, ?_⟩⟩, hgval,
    Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext <| Units.ext <| by
      let H : Matrix (Fin (0 + (1 + m))) (Fin (0 + (1 + m))) ℂ := h.1
      change H * (gGL : Matrix _ _ ℂ) = (gGL : Matrix _ _ ℂ) * H; rw [hgval, hsq]; simp⟩
  rw [hgval, Matrix.conjTranspose_smul, (hermitianSigMatrix_isHermitian 0 (1 + m)).eq,
    Complex.star_def, hsq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]; simp

/-- Centrality of `hermitianSigMatrix 0 (1 + m)` in its similitude group `GU`. -/
theorem hermitianSigMatrix_zero_mem_center_GU (m : ℕ) :
    ∃ z : UnitarySimilitude.GU (hermitianSigMatrix 0 (1 + m)),
      (z.1 : Matrix (Fin (0 + (1 + m))) (Fin (0 + (1 + m))) ℂ) = hermitianSigMatrix 0 (1 + m) ∧
        z ∈ Subgroup.center (UnitarySimilitude.GU (hermitianSigMatrix 0 (1 + m))) := by
  simpa using scalar_smul_hermitianSigMatrix_zero_mem_center_GU m 1 (by simp)

/-- Centrality of `Complex.I • hermitianSigMatrix 0 (1 + m)` in its similitude group `GU`. -/
theorem I_smul_hermitianSigMatrix_zero_mem_center_GU (m : ℕ) :
    ∃ z : UnitarySimilitude.GU (hermitianSigMatrix 0 (1 + m)),
      (z.1 : Matrix (Fin (0 + (1 + m))) (Fin (0 + (1 + m))) ℂ) =
        Complex.I • hermitianSigMatrix 0 (1 + m) ∧
        z ∈ Subgroup.center (UnitarySimilitude.GU (hermitianSigMatrix 0 (1 + m))) :=
  scalar_smul_hermitianSigMatrix_zero_mem_center_GU m ⟨Complex.I, -Complex.I, by simp, by simp⟩
    (by simp)

section BallTransitivity
local instance instNeZeroKhtOneAdd (m : ℕ) : NeZero (1 + m) := ⟨by omega⟩

/-- Hyperbolic Lorentz factor `(1 - ‖z‖^2)^{-1/2}` on the complex unit ball `ComplexUnitBall m`. -/
@[expose] noncomputable def ballGamma (m : ℕ) (z : ComplexUnitBall m) : ℝ :=
  (Real.sqrt (1 - ‖(z : EuclideanSpace ℂ (Fin m))‖ ^ 2))⁻¹

/-- Definitional unfolding of `ballGamma`. -/
theorem ballGamma_def (m : ℕ) (z : ComplexUnitBall m) :
    ballGamma m z = (Real.sqrt (1 - ‖(z : EuclideanSpace ℂ (Fin m))‖ ^ 2))⁻¹ := rfl

/-- Hyperbolic transvection scalar coefficient `γ(z)^2 / (γ(z) + 1)` on `ComplexUnitBall m`. -/
@[expose] noncomputable def ballC (m : ℕ) (z : ComplexUnitBall m) : ℝ :=
  ballGamma m z ^ 2 / (ballGamma m z + 1)

/-- Definitional unfolding of `ballC`. -/
theorem ballC_def (m : ℕ) (z : ComplexUnitBall m) :
    ballC m z = ballGamma m z ^ 2 / (ballGamma m z + 1) := rfl

/-- Negation `-z` on the complex unit ball `ComplexUnitBall m`. -/
@[expose] def ballNeg (m : ℕ) (z : ComplexUnitBall m) : ComplexUnitBall m :=
  ⟨-(z : EuclideanSpace ℂ (Fin m)), by simpa using ComplexUnitBall.norm_lt_one z⟩

/-- Definitional unfolding of `ballNeg`. -/
theorem ballNeg_def (m : ℕ) (z : ComplexUnitBall m) :
    (ballNeg m z : EuclideanSpace ℂ (Fin m)) = -(z : EuclideanSpace ℂ (Fin m)) := rfl

private lemma ballNormSq_lt_one (m : ℕ) (z : ComplexUnitBall m) :
    ‖(z : EuclideanSpace ℂ (Fin m))‖ ^ 2 < 1 := by
  nlinarith [ComplexUnitBall.norm_lt_one z, norm_nonneg (z : EuclideanSpace ℂ (Fin m))]

private lemma ballGamma_pos (m : ℕ) (z : ComplexUnitBall m) : 0 < ballGamma m z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (ballNormSq_lt_one m z)))

/-- Hyperbolic transvection matrix in `U(1, m)` sending `0` to `z ∈ ComplexUnitBall m`. -/
@[expose] noncomputable def ballTransvectionMatrix (m : ℕ) (z : ComplexUnitBall m) :
    Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ :=
  let γ : ℂ := ballGamma m z; let c : ℂ := ballC m z
  let zv : Fin m → ℂ := fun j ↦ (z : EuclideanSpace ℂ (Fin m)) j
  (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ γ) (Matrix.of fun _ j ↦ γ * star (zv j))
    (Matrix.of fun i _ ↦ γ * zv i) (1 + c • Matrix.of fun i j ↦ zv i * star (zv j))).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `ballTransvectionMatrix`. -/
theorem ballTransvectionMatrix_def (m : ℕ) (z : ComplexUnitBall m) : ballTransvectionMatrix m z =
    let γ : ℂ := ballGamma m z; let c : ℂ := ballC m z
    let zv : Fin m → ℂ := fun j ↦ (z : EuclideanSpace ℂ (Fin m)) j
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ γ) (Matrix.of fun _ j ↦ γ * star (zv j))
      (Matrix.of fun i _ ↦ γ * zv i) (1 + c • Matrix.of fun i j ↦ zv i * star (zv j))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Hermiticity of `ballTransvectionMatrix m z`. -/
theorem ballTransvectionMatrix_conjTranspose (m : ℕ) (z : ComplexUnitBall m) :
    (ballTransvectionMatrix m z)ᴴ = ballTransvectionMatrix m z := by
  ext i j
  obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
  rcases si with a | a <;> rcases sj with b | b <;> try (simp [ballTransvectionMatrix]; done)
  simp only [ballTransvectionMatrix, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  by_cases hab : a = b <;> [subst hab; simp] <;> [simp; simp [hab, Ne.symm hab]] <;> ring

private lemma hermitianSigMatrix_one_fromBlocks (m : ℕ) :
    hermitianSigMatrix 1 m = (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        (-1 : Matrix (Fin m) (Fin m) ℂ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
  rcases si with a | a <;> rcases sj with b | b <;>
    [simp [hermitianSigMatrix_apply, Matrix.one_apply, Fin.ext_iff];
     (simp [hermitianSigMatrix_apply, Fin.ext_iff]; omega);
     simp [hermitianSigMatrix_apply, Fin.ext_iff];
     by_cases hab : a = b <;> simp [hermitianSigMatrix_apply, hab]]

/-- Unitary preservation `T(z) * J_{1,m} * T(z)ᴴ = J_{1,m}` for `ballTransvectionMatrix`. -/
theorem ballTransvectionMatrix_mul_sig (m : ℕ) (z : ComplexUnitBall m) :
    ballTransvectionMatrix m z * hermitianSigMatrix 1 m * (ballTransvectionMatrix m z)ᴴ =
      hermitianSigMatrix 1 m := by
  let r := ‖(z : EuclideanSpace ℂ (Fin m))‖ ^ 2
  have hs : 0 < 1 - r := sub_pos.mpr (ballNormSq_lt_one m z)
  have hgsq : ballGamma m z ^ 2 * (1 - r) = 1 := by
    rw [ballGamma, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  have hgp : ballGamma m z + 1 ≠ 0 := by linarith [ballGamma_pos m z]
  have h1cs_r : 1 + ballC m z * r = ballGamma m z := by
    rw [ballC, div_mul_eq_mul_div, show ballGamma m z ^ 2 * r = ballGamma m z ^ 2 - 1 by linarith,
      show ballGamma m z ^ 2 - 1 = (ballGamma m z - 1) * (ballGamma m z + 1) by ring,
      mul_div_cancel_right₀ _ hgp]; ring
  have h2c_r : 2 * ballC m z + ballC m z ^ 2 * r = ballGamma m z ^ 2 := by
    rw [show 2 * ballC m z + ballC m z ^ 2 * r = ballC m z * (1 + (1 + ballC m z * r)) by ring,
      h1cs_r, ballC, add_comm 1, div_mul_cancel₀ _ hgp]
  rw [ballTransvectionMatrix_conjTranspose, ballTransvectionMatrix,
    hermitianSigMatrix_one_fromBlocks, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1; let γ : ℂ := ballGamma m z; let c : ℂ := ballC m z; let s : ℂ := r
  let zv : Fin m → ℂ := fun j ↦ (z : EuclideanSpace ℂ (Fin m)) j
  let u : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ γ
  let v : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun _ j ↦ γ * star (zv j)
  let w : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun i _ ↦ γ * zv i
  let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ zv i * star (zv j)
  let D : Matrix (Fin m) (Fin m) ℂ := 1 + c • P
  have hzs : (∑ j : Fin m, star (zv j) * zv j) = s := by
    dsimp only [s, r, zv]; rw [EuclideanSpace.norm_sq_eq _, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [RCLike.star_def, mul_comm, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using
        Complex.mul_conj' ((z : EuclideanSpace ℂ (Fin m)) j)
  have hsum (a b : ℂ) : (∑ k, a * star (zv k) * (zv k * b)) = s * (a * b) := by
    rw [← hzs, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP2 : P * P = s • P := by ext; simpa [P, Matrix.mul_apply] using hsum _ _
  have hvP : v * P = s • v := by ext; simpa [v, P, Matrix.mul_apply] using hsum _ _
  have hPw : P * w = s • w := by ext i; simpa [P, w, Matrix.mul_apply, mul_comm] using hsum (zv i) γ
  have h1cs : (1 : ℂ) + c * s = γ := by simpa [c, γ, s] using congrArg Complex.ofRealHom h1cs_r
  have h11 : u * u - v * w = 1 := by
    ext a b
    have hgsC : γ ^ 2 * (1 - s) = 1 := by simpa [γ, s] using congrArg Complex.ofRealHom hgsq
    simp only [Matrix.sub_apply, Matrix.one_apply, Subsingleton.elim a 0, Subsingleton.elim b 0,
      ↓reduceIte, show (u * u) 0 0 = γ ^ 2 by simp [u, Matrix.mul_apply, sq],
      show (v * w) 0 0 = γ ^ 2 * s by simpa [v, w, Matrix.mul_apply, mul_comm, sq] using hsum γ γ]
    linear_combination hgsC
  have h12 : u * v - v * D = 0 := by
    rw [show u * v = γ • v by ext; simp [u, v, Matrix.mul_apply], show v * D = (1 + c * s) • v by
      simp only [D, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hvP]; ext; simp; ring,
      h1cs, sub_self]
  have h21 : w * u - D * w = 0 := by
    rw [show w * u = γ • w by ext; simp [w, u, Matrix.mul_apply, mul_comm],
      show D * w = (1 + c * s) • w by
        simp only [D, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hPw]; ext; simp; ring,
      h1cs, sub_self]
  have h22 : w * v - D * D = -1 := by
    have h2c : (2 : ℂ) * c + c ^ 2 * s = γ ^ 2 := by
      simpa [c, γ, s] using congrArg Complex.ofRealHom h2c_r
    rw [show w * v = (γ ^ 2) • P from by ext; simp [Matrix.mul_apply, w, v, P]; ring,
      show D * D = 1 + (2 * c + c ^ 2 * s) • P from by
        simp only [D, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hP2]; ext; simp; ring, h2c]; ext; simp
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg]
  simp only [Matrix.neg_mul, ← sub_eq_add_neg]
  change Matrix.fromBlocks (u * u - v * w) (u * v - v * D) (w * u - D * w)
    (w * v - D * D) = Matrix.fromBlocks 1 0 0 (-1); rw [h11, h12, h21, h22]

private lemma ballTransvectionMatrix_mul_neg (m : ℕ) (z : ComplexUnitBall m) :
    ballTransvectionMatrix m z * ballTransvectionMatrix m (ballNeg m z) = 1 := by
  have hγ : ballGamma m (ballNeg m z) = ballGamma m z := by simp [ballGamma, ballNeg]
  have hneg : ballTransvectionMatrix m (ballNeg m z) =
      hermitianSigMatrix 1 m * ballTransvectionMatrix m z * hermitianSigMatrix 1 m := by
    rw [ballTransvectionMatrix, ballTransvectionMatrix, hermitianSigMatrix_one_fromBlocks,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]; congr 1; ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [ballNeg, ← hγ, ballC, star_neg, mul_neg, neg_mul]
  rw [hneg]
  calc _ = (ballTransvectionMatrix m z * hermitianSigMatrix 1 m *
        (ballTransvectionMatrix m z)ᴴ) * hermitianSigMatrix 1 m := by
          rw [ballTransvectionMatrix_conjTranspose]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [ballTransvectionMatrix_mul_sig, hermitianSigMatrix_mul_self]

/-- Hyperbolic transvection in `UnitarySimilitude.U (hermitianSigMatrix 1 m)` sending
`baseUnitBallPt m` to `z`. -/
noncomputable def ballTransvection (m : ℕ) (z : ComplexUnitBall m) :
    UnitarySimilitude.U (hermitianSigMatrix 1 m) :=
  ⟨⟨ballTransvectionMatrix m z, ballTransvectionMatrix m (ballNeg m z),
    ballTransvectionMatrix_mul_neg m z, mul_eq_one_comm.mp (ballTransvectionMatrix_mul_neg m z)⟩,
    (UnitarySimilitude.mem_U_iff).mpr (ballTransvectionMatrix_mul_sig m z)⟩

/-- Matrix coercion formula for `ballTransvection`. -/
@[simp, grind =] theorem coe_ballTransvection (m : ℕ) (z : ComplexUnitBall m) :
    ((ballTransvection m z : UnitarySimilitude.U (hermitianSigMatrix 1 m)).1 :
      Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) = ballTransvectionMatrix m z := by rw [ballTransvection]

/-- Action of `ballTransvection m z` sends the origin `baseUnitBallPt m` to `z`. -/
theorem ballTransvection_smul_baseUnitBallPt (m : ℕ) (z : ComplexUnitBall m) :
    ballTransvection m z • baseUnitBallPt m = z := by
  apply ComplexUnitBall.ext; ext j; rw [coe_unitaryActBall_apply, coe_ballTransvection]
  have hcol (i : Fin (1 + m)) : (ballTransvectionMatrix m z *ᵥ ballToHomog m (baseUnitBallPt m)) i =
      ballTransvectionMatrix m z i (finSumFinEquiv (.inl 0)) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      Fin.sum_univ_one]; simp [coe_baseUnitBallPt]
  rw [hcol, hcol, show ballTransvectionMatrix m z (finSumFinEquiv (.inr j))
      (finSumFinEquiv (.inl 0)) = (ballGamma m z : ℂ) * (z : EuclideanSpace ℂ (Fin m)) j by
    simp [ballTransvectionMatrix], show ballTransvectionMatrix m z (finSumFinEquiv (.inl 0))
      (finSumFinEquiv (.inl 0)) = (ballGamma m z : ℂ) by simp [ballTransvectionMatrix],
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ballGamma_pos m z).ne')]

/-- Pretransitivity of `U(1, m)` acting on `ComplexUnitBall m`. -/
noncomputable instance instIsPretransitiveUnitaryBall (m : ℕ) :
    MulAction.IsPretransitive (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (ComplexUnitBall m)
    where
  exists_smul_eq x y := ⟨ballTransvection m y * (ballTransvection m x)⁻¹, by rw [mul_smul,
    ← eq_inv_smul_iff.mpr (ballTransvection_smul_baseUnitBallPt m x),
    ballTransvection_smul_baseUnitBallPt m y]⟩

/-- Pretransitivity of `GU^+(1, m)` acting on `ComplexUnitBall m`. -/
noncomputable instance instIsPretransitivePosSimilitudeBall (m : ℕ) :
    MulAction.IsPretransitive (posSimilitudeUnitary (hermitianSigMatrix 1 m)) (ComplexUnitBall m)
    where
  exists_smul_eq x y := ⟨uToPosSimilitudeUnitary (hermitianSigMatrix 1 m)
    (ballTransvection m y * (ballTransvection m x)⁻¹), by
      change (ballTransvection m y * (ballTransvection m x)⁻¹) • x = y; rw [mul_smul,
        ← eq_inv_smul_iff.mpr (ballTransvection_smul_baseUnitBallPt m x),
        ballTransvection_smul_baseUnitBallPt m y]⟩

/-- Canonical quotient equivalence `U(1, m) / K_∞ ≃ ComplexUnitBall m` (`X ≃ 𝔹^{n-1}`). -/
noncomputable def unitaryBallOrbitEquiv (m : ℕ) : (UnitarySimilitude.U (hermitianSigMatrix 1 m) ⧸
    MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (baseUnitBallPt m)) ≃
    ComplexUnitBall m where
  toFun := Quotient.lift (· • baseUnitBallPt m) fun _ _ hrel ↦ by
    have hmem := QuotientGroup.leftRel_apply.mp hrel
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hmem; exact hmem.symm
  invFun z := QuotientGroup.mk (ballTransvection m z)
  left_inv q := by induction q using QuotientGroup.induction_on with | _ g =>
    change QuotientGroup.mk (ballTransvection m (g • baseUnitBallPt m)) = QuotientGroup.mk g
    rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff,
      ballTransvection_smul_baseUnitBallPt]
  right_inv := ballTransvection_smul_baseUnitBallPt m

/-- Forward evaluation of `unitaryBallOrbitEquiv` on coset representatives. -/
@[simp, grind =] theorem unitaryBallOrbitEquiv_mk (m : ℕ)
    (g : UnitarySimilitude.U (hermitianSigMatrix 1 m)) :
    unitaryBallOrbitEquiv m (QuotientGroup.mk g) = g • baseUnitBallPt m := by
  rw [unitaryBallOrbitEquiv]; rfl

/-- Inverse evaluation of `unitaryBallOrbitEquiv` sends `z` to the coset of
`ballTransvection m z`. -/
@[simp, grind =] theorem unitaryBallOrbitEquiv_symm_apply (m : ℕ) (z : ComplexUnitBall m) :
    (unitaryBallOrbitEquiv m).symm z = QuotientGroup.mk (ballTransvection m z) := by
  rw [unitaryBallOrbitEquiv]; rfl

/-- Compactness of every point stabilizer in `U(1, m)` acting on `ComplexUnitBall m`. -/
theorem compactSpace_stabilizer_U_one (m : ℕ) (z : ComplexUnitBall m) :
    CompactSpace (MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) z) := by
  let g := ballTransvection m z; have hg := ballTransvection_smul_baseUnitBallPt m z
  let e : MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (baseUnitBallPt m) →
      MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) z := fun h ↦
    ⟨g * h.1 * g⁻¹, by rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
      ← eq_inv_smul_iff.mpr hg, MulAction.mem_stabilizer_iff.mp h.2, hg]⟩
  have he_surj : Function.Surjective e := fun y ↦ ⟨⟨g⁻¹ * y.1 * g, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg, MulAction.mem_stabilizer_iff.mp y.2,
      eq_inv_smul_iff.mpr hg]⟩, Subtype.ext (by simp [e, mul_assoc])⟩
  have := compactSpace_stabilizer_U_one_baseUnitBallPt m
  exact ⟨Set.range_eq_univ.mpr he_surj ▸ isCompact_range (continuous_induced_rng.mpr
    ((continuous_const.mul continuous_induced_dom).mul continuous_const))⟩

/-- Non-centrality of `Complex.I • hermitianSigMatrix 1 m` in `U(1, m)` whenever `m ≥ 1`. -/
theorem not_central_hermitianSigMatrix_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ z : ComplexUnitBall m, ((ballTransvection m z).1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *
      (Complex.I • hermitianSigMatrix 1 m) ≠ (Complex.I • hermitianSigMatrix 1 m) *
        ((ballTransvection m z).1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) := by
  let j0 : Fin m := ⟨0, hm⟩; let zv := EuclideanSpace.single j0 (1 / 2 : ℂ)
  let z : ComplexUnitBall m := ⟨zv, by dsimp only [zv]; rw [EuclideanSpace.single,
    PiLp.norm_single, norm_div, norm_one, Complex.norm_ofNat]; norm_num⟩
  refine ⟨z, fun hcomm ↦ ?_⟩
  let i0 : Fin (1 + m) := finSumFinEquiv (.inl 0); let ir : Fin (1 + m) := finSumFinEquiv (.inr j0)
  let M : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ := (ballTransvection m z).1
  have hM0r : M i0 ir = (ballGamma m z : ℂ) * (1 / 2 : ℂ) := by
    simp only [M, coe_ballTransvection, ballTransvectionMatrix, Matrix.submatrix_apply, i0, ir,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, z, zv,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, RCLike.star_def, map_div₀, map_one,
      map_ofNat]
  have hL : (M * hermitianSigMatrix 1 m) i0 ir = -M i0 ir := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ir (by simp +contextual [hermitianSigMatrix_apply])
      (by simp)]; simp [hermitianSigMatrix_apply, show ¬ ir.val < 1 by simp [ir, j0]]
  have hR : (hermitianSigMatrix 1 m * M) i0 ir = M i0 ir := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0
      (fun _ _ hk ↦ by simp [hermitianSigMatrix_apply, hk.symm]) (by simp)]
    simp [hermitianSigMatrix_apply, show i0.val < 1 by simp [i0]]
  have hent := congrArg (fun A : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ ↦ A i0 ir) hcomm
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, hL, hR, hM0r] at hent
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
    (ballGamma_pos m z).ne')) (by norm_num : (2 : ℂ) ≠ 0) (CharZero.eq_neg_self_iff.mp
    (by linear_combination -hent : (Complex.I * ballGamma m z) / 2 =
      -((Complex.I * ballGamma m z) / 2)))
end BallTransitivity

namespace IsKhtPelStructure
variable {F : Type u} {B : Type v} {V : Type w}
  [Field F] [NumberField F] [IsCMField F]
  [Ring B] [StarRing B] [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B]
  [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B]
  [AddCommGroup V] [Module B V] [Module ℚ V] [IsScalarTower ℚ B V]

/-- Bundled verification of Deligne's Shimura axioms `(SV1)`–`(SV3)` for any
`IsKhtPelStructure`. -/
theorem deligneAxioms {D : CMFieldQuadDecomposition F} {ψ : LinearMap.BilinForm ℚ V}
    {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ}
    {p q : (F →+* ℂ) → ℕ} {rankB : ℕ}
    (h : IsKhtPelStructure F B V D ψ J Φ τ₁ p q rankB) :
    let : IsPelComplexStruct F B ψ J := h.pelStruct
    Hodge.Polarization.IsDeligneLieSubalgebra
      (pelPolarization F B ψ J) (pelBLinearLieSubalgebra F B ψ J) ∧
    (∀ r : ℝˣ, deligneHom F B ψ J (Units.map Complex.ofRealHom.toMonoidHom r) ∈
      Subgroup.center (pelSimilitudeGroup B ψ ℝ)) ∧
    (∀ (z : ℂˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)),
      Hodge.HodgeStructureOn.weightCochar (pelLatticeHodgeStructure F B ψ J) z w =
        (z : ℂ)⁻¹ • w) ∧
    (∀ X ∈ (pelPolarization F B ψ J).infinitesimalIsometries,
      (∀ v : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V),
        (pelPolarization F B ψ J).hodgeForm v
          (-(Hodge.Polarization.cartanConj (pelPolarization F B ψ J) X (X v))) =
          (pelPolarization F B ψ J).hodgeForm (X v) (X v) ∧
        0 ≤ ((pelPolarization F B ψ J).hodgeForm v
          (-(Hodge.Polarization.cartanConj (pelPolarization F B ψ J) X (X v)))).re) ∧
      ((-(Hodge.Polarization.cartanConj (pelPolarization F B ψ J) X)) ∘ₗ X = 0 ↔
        X = 0)) := by
  let : IsPelComplexStruct F B ψ J := h.pelStruct
  exact ⟨pel_bLinear_isDeligneLieSubalgebra F B ψ J, deligneHom_ofReal_mem_center F B ψ J,
    pelLatticeHodgeStructure_weightCochar_apply F B ψ J,
    fun _ hX ↦ pel_cartan_positivity F B ψ J hX⟩

/-- **Anisotropy in the division-algebra case**: when `B` is a division ring and
`Module.finrank B V = 1`, every unipotent point in `G(ℚ)` is trivial and `V` has no nonzero
proper (isotropic) `B`-submodules. -/
theorem division_anisotropy {D : CMFieldQuadDecomposition F} {ψ : LinearMap.BilinForm ℚ V}
    {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ}
    {p q : (F →+* ℂ) → ℕ} {rankB : ℕ}
    (h : IsKhtPelStructure F B V D ψ J Φ τ₁ p q rankB)
    (hdiv : ∀ b : B, b ≠ 0 → IsUnit b) (hdim : Module.finrank B V = 1) :
    (∀ u : pelSimilitudeGroup B ψ ℚ,
      IsNilpotent ((pelEquiv B ψ ℚ u).toLinearMap - LinearMap.id) → u = 1) ∧
    (∀ W : Submodule B V, W = ⊥ ∨ W = ⊤) ∧
    (∀ W : Submodule B V, (∀ x ∈ W, ∀ y ∈ W, ψ x y = 0) → W = ⊥) := by
  classical
  have : Module.Finite B V := let : Module.Finite ℚ V := h.pelStruct.finite_rat
    Module.Finite.of_restrictScalars_finite ℚ B V
  obtain ⟨x₀, hx₀⟩ := @exists_ne V h.pelStruct.nontrivial 0
  let invFn : B → B := fun b ↦ if hb : b = 0 then 0 else ((hdiv b hb).unit⁻¹).1
  let : Inv B := ⟨invFn⟩; let : Div B := ⟨fun a b ↦ a * invFn b⟩
  let : ZPow B := ⟨zpowRec⟩; let : NNRatCast B := ⟨NNRat.castRec⟩
  let : RatCast B := ⟨Rat.castRec⟩
  let : Nontrivial B := ⟨⟨1, 0, fun h1 ↦ hx₀ (by simpa using congrArg (· • x₀) h1)⟩⟩
  let : DivisionRing B :=
    { mul_inv_cancel := fun b hb ↦ by
        change b * invFn b = 1; dsimp [invFn]
        split_ifs with hb0; exacts [absurd hb0 hb, (hdiv b hb0).unit.mul_inv]
      inv_zero := by change invFn 0 = 0; simp [invFn]
      nnqsmul := fun q a ↦ (q : B) * a, qsmul := fun q a ↦ (q : B) * a }
  have hsub (W : Submodule B V) : W = ⊥ ∨ W = ⊤ := (Nat.lt_or_eq_of_le
    (hdim ▸ W.finrank_le)).elim (fun _ ↦ Or.inl (Submodule.finrank_eq_zero.mp (by omega)))
    (fun hW ↦ Or.inr (Submodule.eq_top_of_finrank_eq (hW.trans hdim.symm)))
  have hntV : Nontrivial V := h.pelStruct.nontrivial
  have hnondeg (x₀ : V) (hx₀ : x₀ ≠ 0) : ∃ y₀ : V, ψ x₀ y₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact hx₀ (h.pelStruct.symp.nondegenerate.1 x₀ hc)
  have huni (u : pelSimilitudeGroup B ψ ℚ)
      (hu : IsNilpotent ((pelEquiv B ψ ℚ u).toLinearMap - LinearMap.id)) : u = 1 := by
    obtain ⟨k, hk⟩ := hu; let lid := TensorProduct.lid ℚ V
    let φQ := lid.toLinearMap ∘ₗ (pelEquiv B ψ ℚ u).toLinearMap ∘ₗ lid.symm.toLinearMap
    have hsmul (b : B) (v : V) : φQ (b • v) = b • φQ v := by
      have hcomm : pelEquiv B ψ ℚ u ((leftMulRatEnd (V := V) b).baseChange ℚ (1 ⊗ₜ[ℚ] v)) =
          (leftMulRatEnd (V := V) b).baseChange ℚ (pelEquiv B ψ ℚ u (1 ⊗ₜ[ℚ] v)) := by
        simpa [LinearMap.comp_apply, pelEquiv_apply] using LinearMap.congr_fun (u.2 b) (1 ⊗ₜ[ℚ] v)
      have hlid_b (t : ℚ ⊗[ℚ] V) :
          lid ((leftMulRatEnd (V := V) b).baseChange ℚ t) = b • lid t := by
        conv_lhs => rw [← lid.symm_apply_apply t, TensorProduct.lid_symm_apply]
        rw [LinearMap.baseChange_tmul, leftMulRatEnd_apply, TensorProduct.lid_tmul, one_smul]
      change lid (pelEquiv B ψ ℚ u (1 ⊗ₜ[ℚ] (b • v))) =
        b • lid (pelEquiv B ψ ℚ u (1 ⊗ₜ[ℚ] v)); rw [← hlid_b]; congr 1
    let φB : Module.End B V := { toFun := φQ, map_add' := φQ.map_add, map_smul' := hsmul }
    let ψB := φB - LinearMap.id; let ψQ := (pelEquiv B ψ ℚ u).toLinearMap - LinearMap.id
    have hpow (n : ℕ) (v : V) : (ψB ^ n) v = lid ((ψQ ^ n) (lid.symm v)) := by
      induction n with | zero => simp [lid] | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
        change φQ (lid ((ψQ ^ n) (lid.symm v))) - lid ((ψQ ^ n) (lid.symm v)) =
          lid (pelEquiv B ψ ℚ u ((ψQ ^ n) (lid.symm v)) - (ψQ ^ n) (lid.symm v))
        rw [map_sub]; simp [φQ]
    have hψB0 : ψB = 0 := no_nonzero_nilpotent_end_of_division hdim
      ⟨k, LinearMap.ext fun v ↦ by rw [hpow k v, hk]; simp⟩
    have heqv1 : pelEquiv B ψ ℚ u = 1 := LinearEquiv.ext fun t ↦ lid.injective <| by
      simpa [ψB, φB, φQ, sub_eq_zero] using LinearMap.congr_fun hψB0 (lid t)
    obtain ⟨x₁, hx₁⟩ := exists_ne (0 : V); obtain ⟨y₁, hy₁⟩ := hnondeg x₁ hx₁
    have hsim := pel_altForm_similitude B ψ u (1 ⊗ₜ[ℚ] x₁) (1 ⊗ₜ[ℚ] y₁)
    rw [heqv1] at hsim; simp only [FunLike.coe_one_eq_id, id_eq,
      LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_one, eq_ratCast,
      Rat.cast_id] at hsim
    exact Subtype.ext (Subtype.ext (Prod.ext heqv1 (Units.ext ((mul_eq_right₀ hy₁).mp hsim.symm))))
  refine ⟨huni, hsub, fun W hW ↦ (hsub W).elim id fun htop ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : V); obtain ⟨y₁, hy₁⟩ := hnondeg x₁ hx₁
  exact absurd (hW x₁ (htop.symm ▸ trivial) y₁ (htop.symm ▸ trivial)) hy₁
end IsKhtPelStructure

end UnitaryPELShimura
