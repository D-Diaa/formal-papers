module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.Graded.Subalgebra
public import TauCeti.Algebra.PositiveDegrees.Grading
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Basic

/-!
# Logarithmic Monoid-Algebra Derivations, Tropical Vertex Lie Algebras, and Directed Wall Spaces
Homogeneous logarithmic derivations on commutative monoid algebras `AddMonoidAlgebra R Γ`, their
Kontsevich--Soibelman commutator calculus, external logarithmic derivation and tropical vertex Lie
algebras, faithful derivation representations over cancellative monoids, and canonical homogeneous
directed wall spaces over commutative `ℚ`-algebras.

## Main declarations
- `TauCeti.logDerivationFunctional`, `TauCeti.pullbackNormalFunctional`, `TauCeti.logDerivation`,
  `TauCeti.directedLogDerivation`, `TauCeti.lie_logDerivation`, `TauCeti.lie_directedLogDerivation`
- `TauCeti.LogDerivationLie`, `TauCeti.LogDerivationLie.ofHomogeneous`,
  `TauCeti.logDerivationLieGrade`, `TauCeti.LogDerivationLie.toDerivationLieHom`
- `TauCeti.divFreeLogLie`, `TauCeti.tropicalVertexSubalgebra`, `TauCeti.TropicalVertexLie`,
  `TauCeti.tropicalVertexGrade`, `TauCeti.TropicalVertexLie.toDerivationLieHom`
- `TauCeti.tropicalWallSubmodule`, `TauCeti.tropicalDirectedWallSpaces`,
  `TauCeti.lie_rankTwoFstWallGen_rankTwoSndWallGen`
-/

@[expose] public section

noncomputable section

open scoped DirectSum

namespace TauCeti

/-! ### 1. Contracted Derivation Functionals and Pullback Normals -/
section Functionals
variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
/-- Contracted derivation functional `{φ₁, φ₂}_{n₁, n₂} = φ₁(n₂) φ₂ - φ₂(n₁) φ₁` governing the
commutator of two homogeneous logarithmic derivations. -/
def logDerivationFunctional (φ₁ φ₂ : Γ →+ R) (n₁ n₂ : Γ) : Γ →+ R := φ₁ n₂ • φ₂ - φ₂ n₁ • φ₁

/-- Definitional expansion of `logDerivationFunctional`. -/
theorem logDerivationFunctional_def (φ₁ φ₂ : Γ →+ R) (n₁ n₂ : Γ) :
    logDerivationFunctional φ₁ φ₂ n₁ n₂ = φ₁ n₂ • φ₂ - φ₂ n₁ • φ₁ := rfl

/-- Pointwise evaluation of `logDerivationFunctional φ₁ φ₂ n₁ n₂` at `g`. -/
@[simp, grind =] theorem logDerivationFunctional_apply (φ₁ φ₂ : Γ →+ R) (n₁ n₂ g : Γ) :
    logDerivationFunctional φ₁ φ₂ n₁ n₂ g = φ₁ n₂ * φ₂ g - φ₂ n₁ * φ₁ g := rfl

/-- Skew-symmetry of `logDerivationFunctional` under simultaneous swap of inputs. -/
theorem logDerivationFunctional_swap (φ₁ φ₂ : Γ →+ R) (n₁ n₂ : Γ) :
    logDerivationFunctional φ₂ φ₁ n₂ n₁ = -logDerivationFunctional φ₁ φ₂ n₁ n₂ := by
  ext g; simp only [logDerivationFunctional_apply, AddMonoidHom.neg_apply]; ring

/-- Self-contraction `logDerivationFunctional φ φ n n` vanishes. -/
@[simp, grind =] theorem logDerivationFunctional_self (φ : Γ →+ R) (n : Γ) :
    logDerivationFunctional φ φ n n = 0 := by ext g; simp

/-- Left-zero absorption of `logDerivationFunctional`. -/
@[simp, grind =] theorem logDerivationFunctional_zero_left (φ : Γ →+ R) (n₁ n₂ : Γ) :
    logDerivationFunctional 0 φ n₁ n₂ = 0 := by ext g; simp

/-- Right-zero absorption of `logDerivationFunctional`. -/
@[simp, grind =] theorem logDerivationFunctional_zero_right (φ : Γ →+ R) (n₁ n₂ : Γ) :
    logDerivationFunctional φ 0 n₁ n₂ = 0 := by ext g; simp

/-- `logDerivationFunctional` vanishes when each functional annihilates the other's degree. -/
theorem logDerivationFunctional_eq_zero_of_apply_eq_zero {φ₁ φ₂ : Γ →+ R} {n₁ n₂ : Γ}
    (h₁ : φ₁ n₂ = 0) (h₂ : φ₂ n₁ = 0) :
    logDerivationFunctional φ₁ φ₂ n₁ n₂ = 0 := by ext g; simp [h₁, h₂]

/-- Divergence-free tangency closure: if `φ₁ n₁ = 0` and `φ₂ n₂ = 0`, then
`logDerivationFunctional φ₁ φ₂ n₁ n₂ (n₁ + n₂) = 0`. -/
theorem logDerivationFunctional_apply_add_eq_zero {φ₁ φ₂ : Γ →+ R} {n₁ n₂ : Γ}
    (h₁ : φ₁ n₁ = 0) (h₂ : φ₂ n₂ = 0) :
    logDerivationFunctional φ₁ φ₂ n₁ n₂ (n₁ + n₂) = 0 := by
  simp only [logDerivationFunctional_apply, map_add, h₁, h₂]; ring

variable (R) in
/-- Scalar-cast pullback `g ↦ (m (ρ g) : R)` of `m : Λ →+ ℤ` along `ρ : Γ →+ Λ`. -/
def pullbackNormalFunctional (ρ : Γ →+ Λ) (m : Λ →+ ℤ) : Γ →+ R :=
  (Int.castAddHom R).comp (m.comp ρ)

/-- Definitional expansion of `pullbackNormalFunctional`. -/
theorem pullbackNormalFunctional_def (ρ : Γ →+ Λ) (m : Λ →+ ℤ) :
    pullbackNormalFunctional R ρ m = (Int.castAddHom R).comp (m.comp ρ) := rfl

/-- Pointwise evaluation of `pullbackNormalFunctional R ρ m` at `g`. -/
@[simp, grind =] theorem pullbackNormalFunctional_apply (ρ : Γ →+ Λ) (m : Λ →+ ℤ) (g : Γ) :
    pullbackNormalFunctional R ρ m g = (m (ρ g) : R) := rfl

/-- Pullback of the zero normal functional is `0`. -/
@[simp, grind =] theorem pullbackNormalFunctional_zero (ρ : Γ →+ Λ) :
    pullbackNormalFunctional R ρ 0 = 0 := by ext g; simp

/-- Additivity of `pullbackNormalFunctional` in the integral normal. -/
@[simp, grind =] theorem pullbackNormalFunctional_add (ρ : Γ →+ Λ) (m₁ m₂ : Λ →+ ℤ) :
    pullbackNormalFunctional R ρ (m₁ + m₂) =
      pullbackNormalFunctional R ρ m₁ + pullbackNormalFunctional R ρ m₂ := by ext g; simp

/-- Negation compatibility of `pullbackNormalFunctional` in the integral normal. -/
@[simp, grind =] theorem pullbackNormalFunctional_neg (ρ : Γ →+ Λ) (m : Λ →+ ℤ) :
    pullbackNormalFunctional R ρ (-m) = -pullbackNormalFunctional R ρ m := by ext g; simp

/-- Subtraction compatibility of `pullbackNormalFunctional` in the integral normal. -/
@[simp, grind =] theorem pullbackNormalFunctional_sub (ρ : Γ →+ Λ) (m₁ m₂ : Λ →+ ℤ) :
    pullbackNormalFunctional R ρ (m₁ - m₂) =
      pullbackNormalFunctional R ρ m₁ - pullbackNormalFunctional R ρ m₂ := by ext g; simp

/-- Integer-scaling compatibility of `pullbackNormalFunctional`. -/
@[simp, grind =] theorem pullbackNormalFunctional_zsmul (ρ : Γ →+ Λ) (c : ℤ) (m : Λ →+ ℤ) :
    pullbackNormalFunctional R ρ (c • m) = c • pullbackNormalFunctional R ρ m := by
  ext g; simp [zsmul_eq_mul]

/-- Pulling back integral normals intertwines `logDerivationFunctional` with `wallBracketNormal`. -/
@[simp, grind =] theorem logDerivationFunctional_pullbackNormalFunctional (ρ : Γ →+ Λ)
    (n₁ n₂ : Γ) (m₁ m₂ : Λ →+ ℤ) :
    logDerivationFunctional (pullbackNormalFunctional R ρ m₁)
        (pullbackNormalFunctional R ρ m₂) n₁ n₂ =
      pullbackNormalFunctional R ρ (wallBracketNormal ρ n₁ n₂ m₁ m₂) := by
  ext g
  simp only [logDerivationFunctional_apply, pullbackNormalFunctional_apply,
    wallBracketNormal_apply, Int.cast_sub, Int.cast_mul]

end Functionals
/-! ### 2. Homogeneous Logarithmic Derivations on Monoid Algebras -/
section LogDerivations
variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
private theorem derivation_ext_single
    {D₁ D₂ : Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ)}
    (h : ∀ g r, D₁ (AddMonoidAlgebra.single g r) = D₂ (AddMonoidAlgebra.single g r)) : D₁ = D₂ :=
  Derivation.coe_injective <|
    congrArg (DFunLike.coe : (AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ) → _) <|
      AddMonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext (h g)

/-- For fixed degree `n : Γ`, the `R`-linear map assigning to `φ : Γ →+ R` the homogeneous
logarithmic derivation `∂_{n, φ}` sending `r z^g` to `(r * φ g) z^{g + n}`. -/
def logDerivation (n : Γ) :
    (Γ →+ R) →ₗ[R] Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ) where
  toFun φ := Derivation.mk'
    ((Finsupp.lsum R fun g : Γ ↦
      φ g • AddMonoidAlgebra.lsingle (R := R) (g + n)).comp
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap)
    (fun f₁ f₂ ↦ by
      let L : AddMonoidAlgebra R Γ →ₗ[R] AddMonoidAlgebra R Γ :=
        (Finsupp.lsum R fun g : Γ ↦
          φ g • AddMonoidAlgebra.lsingle (R := R) (g + n)).comp
            (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
      change L (f₁ * f₂) = f₁ • L f₂ + f₂ • L f₁
      have hsingle (g : Γ) (r : R) :
          L (AddMonoidAlgebra.single g r) = AddMonoidAlgebra.single (g + n) (r * φ g) := by
        simp [L, AddMonoidAlgebra.smul_single, mul_comm]
      induction f₁ using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => rw [add_mul, map_add, map_add, ha₁, ha₂, add_smul, smul_add]; abel
      | single g₁ r₁ =>
        induction f₂ using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, hb₁, hb₂, smul_add, add_smul]; abel
        | single g₂ r₂ =>
          rw [AddMonoidAlgebra.single_mul_single, hsingle, hsingle, hsingle, map_add]
          simp only [smul_eq_mul, AddMonoidAlgebra.single_mul_single]
          have h₁ : g₁ + (g₂ + n) = g₁ + g₂ + n := by abel
          have h₂ : g₂ + (g₁ + n) = g₁ + g₂ + n := by abel
          rw [h₁, h₂, ← AddMonoidAlgebra.single_add]; congr 1; ring)
  map_add' φ₁ φ₂ := by
    refine derivation_ext_single fun g r ↦ ?_
    simp [AddMonoidAlgebra.smul_single, add_mul, AddMonoidAlgebra.single_add]
  map_smul' c φ := by
    refine derivation_ext_single fun g r ↦ ?_
    simp [AddMonoidAlgebra.smul_single, mul_left_comm, mul_comm]

/-- Action of `logDerivation n φ` on a single monomial `AddMonoidAlgebra.single g r`. -/
@[simp, grind =] theorem logDerivation_single (n : Γ) (φ : Γ →+ R) (g : Γ) (r : R) :
    logDerivation n φ (AddMonoidAlgebra.single g r) =
      AddMonoidAlgebra.single (g + n) (r * φ g) := by
  simp [logDerivation, AddMonoidAlgebra.smul_single, mul_comm]

/-- Sum expansion of `logDerivation n φ f` over the support of `f`. -/
theorem logDerivation_def (n : Γ) (φ : Γ →+ R) (f : AddMonoidAlgebra R Γ) : logDerivation n φ f =
    f.coeff.sum fun g r ↦ AddMonoidAlgebra.single (g + n) (r * φ g) := by
  conv_lhs => rw [← f.sum_coeff_single, map_finsuppSum]
  exact Finsupp.sum_congr fun g _ ↦ logDerivation_single n φ g (f.coeff g)

/-- Leibniz rule for a homogeneous logarithmic derivation on `AddMonoidAlgebra R Γ`. -/
theorem logDerivation_mul (n : Γ) (φ : Γ →+ R) (f₁ f₂ : AddMonoidAlgebra R Γ) :
    logDerivation n φ (f₁ * f₂) =
      f₁ * logDerivation n φ f₂ + f₂ * logDerivation n φ f₁ := by
  simpa only [smul_eq_mul] using (logDerivation n φ).leibniz f₁ f₂

/-- Every homogeneous logarithmic derivation shifts `AddMonoidAlgebra.grade R g` into
`AddMonoidAlgebra.grade R (g + n)`. -/
theorem logDerivation_mem_grade (n : Γ) (φ : Γ →+ R) {g : Γ} {x : AddMonoidAlgebra R Γ}
    (hx : x ∈ AddMonoidAlgebra.grade R g) :
    logDerivation n φ x ∈ AddMonoidAlgebra.grade R (g + n) := by
  rw [AddMonoidAlgebra.mem_grade_iff'] at hx ⊢
  rcases hx with ⟨r, rfl⟩; exact ⟨r * φ g, (logDerivation_single n φ g r).symm⟩

/-- Kontsevich--Soibelman commutator identity for homogeneous logarithmic derivations. -/
@[simp, grind =] theorem lie_logDerivation (n₁ n₂ : Γ) (φ₁ φ₂ : Γ →+ R) :
    ⁅logDerivation n₁ φ₁, logDerivation n₂ φ₂⁆ =
      logDerivation (n₁ + n₂) (logDerivationFunctional φ₁ φ₂ n₁ n₂) :=
  derivation_ext_single fun g r ↦ by
    rw [Derivation.commutator_apply, logDerivation_single, logDerivation_single,
      logDerivation_single, logDerivation_single, logDerivation_single,
      logDerivationFunctional_apply, map_add, map_add,
      show g + n₂ + n₁ = g + (n₁ + n₂) by abel, show g + n₁ + n₂ = g + (n₁ + n₂) by abel,
      sub_eq_add_neg, ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_add]
    congr 1; ring

variable (R) in
/-- Directed logarithmic derivation `δ^ρ_{n, m} = ∂_{n, φ_{ρ, m}}` associated to `ρ : Γ →+ Λ`,
degree `n : Γ`, and integral normal `m : Λ →+ ℤ`. -/
def directedLogDerivation (ρ : Γ →+ Λ) (n : Γ) (m : Λ →+ ℤ) :
    Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ) :=
  logDerivation n (pullbackNormalFunctional R ρ m)

/-- Definitional expansion of `directedLogDerivation`. -/
theorem directedLogDerivation_def (ρ : Γ →+ Λ) (n : Γ) (m : Λ →+ ℤ) :
    directedLogDerivation R ρ n m = logDerivation n (pullbackNormalFunctional R ρ m) := rfl

/-- Action of `directedLogDerivation R ρ n m` on a monomial `AddMonoidAlgebra.single g r`. -/
@[simp, grind =] theorem directedLogDerivation_single (ρ : Γ →+ Λ) (n : Γ) (m : Λ →+ ℤ)
    (g : Γ) (r : R) :
    directedLogDerivation R ρ n m (AddMonoidAlgebra.single g r) =
      AddMonoidAlgebra.single (g + n) (r * (m (ρ g) : R)) := by
  rw [directedLogDerivation_def, logDerivation_single, pullbackNormalFunctional_apply]

/-- Zero integral normal yields the zero `directedLogDerivation`. -/
@[simp, grind =] theorem directedLogDerivation_zero (ρ : Γ →+ Λ) (n : Γ) :
    directedLogDerivation R ρ n 0 = 0 := by
  rw [directedLogDerivation_def, pullbackNormalFunctional_zero, map_zero]

/-- Additivity of `directedLogDerivation R ρ n` in the integral normal `m`. -/
theorem directedLogDerivation_add (ρ : Γ →+ Λ) (n : Γ) (m₁ m₂ : Λ →+ ℤ) :
    directedLogDerivation R ρ n (m₁ + m₂) =
      directedLogDerivation R ρ n m₁ + directedLogDerivation R ρ n m₂ := by
  rw [directedLogDerivation_def, pullbackNormalFunctional_add, map_add,
    directedLogDerivation_def, directedLogDerivation_def]

/-- `ℤ`-linearity of `directedLogDerivation R ρ n` in the integral normal `m`. -/
theorem directedLogDerivation_zsmul (ρ : Γ →+ Λ) (n : Γ) (c : ℤ) (m : Λ →+ ℤ) :
    directedLogDerivation R ρ n (c • m) = c • directedLogDerivation R ρ n m := by
  rw [directedLogDerivation_def, pullbackNormalFunctional_zsmul, map_zsmul,
    directedLogDerivation_def]

/-- Commutator formula for directed logarithmic derivations in terms of `wallBracketNormal`. -/
@[simp, grind =] theorem lie_directedLogDerivation (ρ : Γ →+ Λ) (n₁ n₂ : Γ) (m₁ m₂ : Λ →+ ℤ) :
    ⁅directedLogDerivation R ρ n₁ m₁, directedLogDerivation R ρ n₂ m₂⁆ =
      directedLogDerivation R ρ (n₁ + n₂) (wallBracketNormal ρ n₁ n₂ m₁ m₂) := by
  rw [directedLogDerivation_def, directedLogDerivation_def, lie_logDerivation,
    logDerivationFunctional_pullbackNormalFunctional, directedLogDerivation_def]

/-- Under the divergence-free tangency hypothesis `φ n = 0`, the `k`-th iterate of `∂_{n, φ}` sends
`r z^g` to `(r * φ g ^ k) z^{g + k • n}`. -/
theorem iterate_logDerivation_single {n : Γ} {φ : Γ →+ R} (hφ : φ n = 0) (k : ℕ) (g : Γ) (r : R) :
    (⇑(logDerivation n φ))^[k] (AddMonoidAlgebra.single g r) =
      AddMonoidAlgebra.single (g + k • n) (r * φ g ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, logDerivation_single]
    have hshift : φ (g + k • n) = φ g := by rw [map_add, map_nsmul, hφ, nsmul_zero, add_zero]
    rw [hshift, add_assoc, ← succ_nsmul, mul_assoc, ← pow_succ]

/-- Monic monomial specialization `(∂_{n, φ})^k(z^g) = φ(g)^k z^{g + k • n}` when `φ n = 0`. -/
theorem iterate_logDerivation_single_one {n : Γ} {φ : Γ →+ R} (hφ : φ n = 0) (k : ℕ) (g : Γ) :
    (⇑(logDerivation n φ))^[k] (AddMonoidAlgebra.single g (1 : R)) =
      AddMonoidAlgebra.single (g + k • n) (φ g ^ k) := by
  simpa using iterate_logDerivation_single hφ k g (1 : R)

/-- Unconditional faithfulness of `φ ↦ ∂_{n, φ}` at fixed degree `n`. -/
@[simp, grind =] theorem logDerivation_eq_zero_iff {n : Γ} {φ : Γ →+ R} :
    logDerivation n φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  ext g
  simpa using congrArg (fun f : AddMonoidAlgebra R Γ ↦ f.coeff (g + n))
    (Derivation.congr_fun h (AddMonoidAlgebra.single g (1 : R)))

/-- Injectivity of `φ ↦ logDerivation n φ` at any fixed degree `n : Γ`. -/
theorem logDerivation_injective (n : Γ) :
    Function.Injective (logDerivation (R := R) (Γ := Γ) n) := fun φ₁ φ₂ h ↦ by
  rwa [← sub_eq_zero, ← map_sub, logDerivation_eq_zero_iff, sub_eq_zero] at h

/-- Over a cancellative monoid `Γ`, a nonzero functional determines both the degree and the
functional of a homogeneous logarithmic derivation. -/
theorem logDerivation_eq_iff [IsCancelAdd Γ] {n₁ n₂ : Γ} {φ₁ φ₂ : Γ →+ R} (hφ₁ : φ₁ ≠ 0) :
    logDerivation n₁ φ₁ = logDerivation n₂ φ₂ ↔ n₁ = n₂ ∧ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hφ⟩ ↦ hn ▸ hφ ▸ rfl⟩
  obtain ⟨g₀, hg₀⟩ := DFunLike.ne_iff.mp hφ₁
  have heval := Derivation.congr_fun h (AddMonoidAlgebra.single g₀ (1 : R))
  simp only [logDerivation_single, one_mul] at heval
  rcases AddMonoidAlgebra.single_inj.mp heval with ⟨hdeg, _⟩ | ⟨hzero, _⟩
  · obtain rfl : n₁ = n₂ := add_left_cancel hdeg
    exact ⟨rfl, logDerivation_injective n₁ h⟩
  · exact absurd hzero hg₀

end LogDerivations
/-! ### 3. External Logarithmic Derivation Lie Algebra and Representation -/
/-- External direct sum `⨁_{n ∈ Γ} Hom_Add(Γ, R)` of homogeneous logarithmic derivation summands,
realized via finitely supported families `Γ →₀ (Γ →+ R)` with the Kontsevich--Soibelman bracket. -/
structure LogDerivationLie (R Γ : Type*) [CommRing R] [AddCommMonoid Γ] where
  /-- The underlying finitely supported family of additive functionals indexed by degree. -/
  toFinsupp : Γ →₀ (Γ →+ R)

namespace LogDerivationLie
section Structure
variable {R Γ : Type*} [CommRing R] [AddCommMonoid Γ]
/-- Extensionality on `LogDerivationLie R Γ` by homogeneous degree components. -/
@[ext] theorem ext {x y : LogDerivationLie R Γ} (h : ∀ n, x.toFinsupp n = y.toFinsupp n) :
    x = y := by
  cases x; cases y; congr; exact Finsupp.ext h

/-- Zero element of `LogDerivationLie R Γ`. -/
instance instZero : Zero (LogDerivationLie R Γ) := ⟨⟨0⟩⟩

/-- Pointwise addition on `LogDerivationLie R Γ`. -/
instance instAdd : Add (LogDerivationLie R Γ) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

/-- Pointwise negation on `LogDerivationLie R Γ`. -/
instance instNeg : Neg (LogDerivationLie R Γ) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

/-- Pointwise subtraction on `LogDerivationLie R Γ`. -/
instance instSub : Sub (LogDerivationLie R Γ) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

/-- Pointwise scalar action on `LogDerivationLie R Γ`. -/
instance instSMul {S : Type*} [Semiring S] [Module S R] :
    SMul S (LogDerivationLie R Γ) := ⟨fun s x ↦ ⟨s • x.toFinsupp⟩⟩

/-- Underlying `Finsupp` of `0` in `LogDerivationLie R Γ` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero : (0 : LogDerivationLie R Γ).toFinsupp = 0 := rfl

/-- Underlying `Finsupp` of `x + y` in `LogDerivationLie R Γ` is `x.toFinsupp + y.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_add (x y : LogDerivationLie R Γ) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- Underlying `Finsupp` of `-x` in `LogDerivationLie R Γ` is `-x.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_neg (x : LogDerivationLie R Γ) :
    (-x).toFinsupp = -x.toFinsupp := rfl

/-- Underlying `Finsupp` of `x - y` in `LogDerivationLie R Γ` is `x.toFinsupp - y.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_sub (x y : LogDerivationLie R Γ) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

/-- Underlying `Finsupp` of `s • x` in `LogDerivationLie R Γ` is `s • x.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_smul {S : Type*} [Semiring S] [Module S R]
    (s : S) (x : LogDerivationLie R Γ) : (s • x).toFinsupp = s • x.toFinsupp := rfl

/-- Pointwise `ℕ`-scalar action on `LogDerivationLie R Γ`. -/
instance instNSMul : SMul ℕ (LogDerivationLie R Γ) := ⟨fun k x ↦ ⟨k • x.toFinsupp⟩⟩

/-- Pointwise `ℤ`-scalar action on `LogDerivationLie R Γ`. -/
instance instZSMul : SMul ℤ (LogDerivationLie R Γ) := ⟨fun k x ↦ ⟨k • x.toFinsupp⟩⟩

/-- Additive commutative group structure on `LogDerivationLie R Γ`. -/
instance instAddCommGroup : AddCommGroup (LogDerivationLie R Γ) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ h ↦ ext <| DFunLike.congr_fun h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Scalar module structure on `LogDerivationLie R Γ`. -/
instance instModule {S : Type*} [Semiring S] [Module S R] : Module S (LogDerivationLie R Γ) :=
  Function.Injective.module S ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ext <| DFunLike.congr_fun h) fun _ _ ↦ rfl

/-- Compatible scalar tower on `LogDerivationLie R Γ`. -/
instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [Semiring S₁] [Semiring S₂]
    [Module S₁ R] [Module S₂ R] [IsScalarTower S₁ S₂ R] :
    IsScalarTower S₁ S₂ (LogDerivationLie R Γ) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [smul_assoc]

/-- Canonical `R`-linear equivalence between `LogDerivationLie R Γ` and `Γ →₀ (Γ →+ R)`. -/
def equivFinsupp : LogDerivationLie R Γ ≃ₗ[R] (Γ →₀ (Γ →+ R)) :=
  { toFun := toFinsupp, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Forward evaluation of `LogDerivationLie.equivFinsupp` returns `x.toFinsupp`. -/
@[simp, grind =] theorem equivFinsupp_apply (x : LogDerivationLie R Γ) :
    equivFinsupp x = x.toFinsupp := rfl

/-- Underlying `Finsupp` of `equivFinsupp.symm f` is `f`. -/
@[simp, grind =] theorem equivFinsupp_symm_apply (f : Γ →₀ (Γ →+ R)) :
    (equivFinsupp.symm f).toFinsupp = f := rfl

/-- Homogeneous inclusion `ι_n : (Γ →+ R) →ₗ[R] LogDerivationLie R Γ` in degree `n`. -/
def ofHomogeneous (n : Γ) : (Γ →+ R) →ₗ[R] LogDerivationLie R Γ :=
  equivFinsupp.symm.toLinearMap.comp (Finsupp.lsingle n)

/-- Definitional expansion of `LogDerivationLie.ofHomogeneous`. -/
theorem ofHomogeneous_def (n : Γ) (φ : Γ →+ R) : ofHomogeneous n φ = ⟨Finsupp.single n φ⟩ := rfl

/-- Underlying `Finsupp` of `ofHomogeneous n φ` is `Finsupp.single n φ`. -/
@[simp, grind =] theorem toFinsupp_ofHomogeneous (n : Γ) (φ : Γ →+ R) :
    (ofHomogeneous n φ).toFinsupp = Finsupp.single n φ := rfl

/-- `LogDerivationLie.ofHomogeneous n φ = 0` if and only if `φ = 0`. -/
@[simp, grind =] theorem ofHomogeneous_eq_zero_iff {n : Γ} {φ : Γ →+ R} :
    ofHomogeneous n φ = 0 ↔ φ = 0 :=
  ⟨fun h ↦ by simpa using congrArg (fun x : LogDerivationLie R Γ ↦ x.toFinsupp n) h,
    fun h ↦ h ▸ map_zero _⟩

/-- Linear induction principle on `LogDerivationLie R Γ` generated by `ofHomogeneous n φ`. -/
@[elab_as_elim] theorem induction_on {motive : LogDerivationLie R Γ → Prop}
    (x : LogDerivationLie R Γ) (zero : motive 0)
    (homogeneous : ∀ (n : Γ) (φ : Γ →+ R), motive (ofHomogeneous n φ))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨fx⟩ := x; change motive (equivFinsupp.symm fx)
  induction fx using Finsupp.induction_linear with
  | zero => simpa using zero
  | single n φ => exact homogeneous n φ
  | add f₁ f₂ hf₁ hf₂ => rw [map_add]; exact add _ _ hf₁ hf₂

/-- Finite-sum decomposition `∑_n ofHomogeneous n (x.toFinsupp n) = x`. -/
theorem sum_toFinsupp_ofHomogeneous (x : LogDerivationLie R Γ) :
    (x.toFinsupp.sum fun n φ ↦ ofHomogeneous n φ) = x :=
  equivFinsupp.injective <| (map_finsuppSum equivFinsupp x.toFinsupp _).trans x.toFinsupp.sum_single

/-- Bilinear Kontsevich--Soibelman Lie bracket on `LogDerivationLie R Γ`. -/
def bracketBilin : LogDerivationLie R Γ →ₗ[R] LogDerivationLie R Γ →ₗ[R] LogDerivationLie R Γ :=
  (Finsupp.lsum R fun n₁ : Γ ↦
    ((Finsupp.lsum R fun n₂ : Γ ↦
      ({ toFun := fun φ₁ ↦
          { toFun := fun φ₂ ↦ ofHomogeneous (n₁ + n₂) (logDerivationFunctional φ₁ φ₂ n₁ n₂)
            map_add' := fun ψ₁ ψ₂ ↦ by
              rw [← map_add]; congr 1; ext g
              simp only [logDerivationFunctional_apply, AddMonoidHom.add_apply]; ring
            map_smul' := fun r ψ ↦ by
              rw [RingHom.id_apply, ← map_smul]; congr 1; ext g
              simp only [logDerivationFunctional_apply, AddMonoidHom.smul_apply, smul_eq_mul]
              ring }
         map_add' := fun φ₁ φ₂ ↦ by
           ext ψ : 1
           simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
           congr 1; ext g; simp only [logDerivationFunctional_apply, AddMonoidHom.add_apply]; ring
         map_smul' := fun r φ ↦ by
           ext ψ : 1
           simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
             ← map_smul]
           congr 1; ext g
           simp only [logDerivationFunctional_apply, AddMonoidHom.smul_apply, smul_eq_mul]; ring } :
        (Γ →+ R) →ₗ[R] (Γ →+ R) →ₗ[R] LogDerivationLie R Γ).flip).comp
      equivFinsupp.toLinearMap).flip).comp equivFinsupp.toLinearMap

/-- Kontsevich--Soibelman Lie bracket on `LogDerivationLie R Γ`. -/
instance instBracket : Bracket (LogDerivationLie R Γ) (LogDerivationLie R Γ) :=
  ⟨fun x y ↦ bracketBilin x y⟩

/-- Definitional expansion of the Lie bracket on `LogDerivationLie R Γ`. -/
theorem lie_def (x y : LogDerivationLie R Γ) : ⁅x, y⁆ = bracketBilin x y := rfl

/-- Defining homogeneous Lie bracket `[ι_{n₁}(φ₁), ι_{n₂}(φ₂)] = ι_{n₁ + n₂}({φ₁, φ₂}_{n₁, n₂})`. -/
@[simp, grind =] theorem lie_ofHomogeneous (n₁ n₂ : Γ) (φ₁ φ₂ : Γ →+ R) :
    ⁅ofHomogeneous n₁ φ₁, ofHomogeneous n₂ φ₂⁆ =
      ofHomogeneous (n₁ + n₂) (logDerivationFunctional φ₁ φ₂ n₁ n₂) := by
  simp [lie_def, bracketBilin, ofHomogeneous_def]

private theorem bracketBilin_skew (x y : LogDerivationLie R Γ) :
    bracketBilin x y + bracketBilin y x = 0 := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, hx₁, hx₂, add_zero]
  | homogeneous n₁ φ₁ =>
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, hy₁, hy₂, add_zero]
    | homogeneous n₂ φ₂ =>
      simp only [← lie_def, lie_ofHomogeneous, add_comm n₂ n₁, ← map_add,
        logDerivationFunctional_swap φ₁ φ₂ n₁ n₂, add_neg_cancel, map_zero]

/-- `LogDerivationLie R Γ` is a Lie ring under the Kontsevich--Soibelman bracket. -/
instance instLieRing : LieRing (LogDerivationLie R Γ) where
  add_lie x y z := by simp only [lie_def, map_add, LinearMap.add_apply]
  lie_add x y z := by simp only [lie_def, map_add]
  lie_self x := by
    induction x using induction_on with
    | zero => simp [lie_def]
    | homogeneous n φ => simp
    | add x y hx hy =>
      simp only [lie_def, map_add, LinearMap.add_apply] at hx hy ⊢
      calc bracketBilin x x + bracketBilin y x + (bracketBilin x y + bracketBilin y y)
          = bracketBilin x x + bracketBilin y y + (bracketBilin x y + bracketBilin y x) := by abel
        _ = 0 := by rw [hx, hy, bracketBilin_skew, add_zero, add_zero]
  leibniz_lie x y z := by
    have hlin : (bracketBilin x).comp (bracketBilin y) =
        bracketBilin (bracketBilin x y) + (bracketBilin y).comp (bracketBilin x) := by
      induction x using induction_on with
      | zero => ext w; simp
      | add x₁ x₂ hx₁ hx₂ =>
        ext w; have h1 := LinearMap.congr_fun hx₁ w; have h2 := LinearMap.congr_fun hx₂ w
        simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply] at h1 h2 ⊢
        rw [h1, h2, add_add_add_comm]
      | homogeneous n₁ φ₁ =>
        induction y using induction_on with
        | zero => ext w; simp
        | add y₁ y₂ hy₁ hy₂ =>
          ext w; have h1 := LinearMap.congr_fun hy₁ w; have h2 := LinearMap.congr_fun hy₂ w
          simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at h1 h2 ⊢
          rw [h1, h2, add_add_add_comm]
        | homogeneous n₂ φ₂ =>
          refine LinearMap.ext fun w ↦ ?_
          induction w using induction_on with
          | zero => simp
          | add w₁ w₂ hw₁ hw₂ =>
            simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at hw₁ hw₂ ⊢
            rw [hw₁, hw₂, add_add_add_comm]
          | homogeneous n₃ φ₃ =>
            simp only [LinearMap.comp_apply, LinearMap.add_apply, ← lie_def, lie_ofHomogeneous]
            rw [show n₁ + (n₂ + n₃) = n₁ + n₂ + n₃ by abel,
              show n₂ + (n₁ + n₃) = n₁ + n₂ + n₃ by abel, ← map_add]
            congr 1; ext g
            simp only [logDerivationFunctional_apply, map_add, AddMonoidHom.add_apply]; ring
    simpa only [lie_def, LinearMap.comp_apply, LinearMap.add_apply] using
      LinearMap.congr_fun hlin z

/-- `LogDerivationLie R Γ` is a Lie `S`-algebra for any commutative base ring `S` with
`[Algebra S R]` (in particular `S = R` and, when `[Algebra ℚ R]`, `S = ℚ`). -/
instance instLieAlgebra {S : Type*} [CommRing S] [Algebra S R] :
    LieAlgebra S (LogDerivationLie R Γ) where
  lie_smul c x y := by
    rw [← algebraMap_smul R c y, ← algebraMap_smul R c ⁅x, y⁆]; simp only [lie_def, map_smul]

end Structure
section Representation
variable {R Γ : Type*} [CommRing R] [AddCommMonoid Γ]
/-- Canonical Lie `R`-algebra homomorphism `Ψ_{R, Γ} : LogDerivationLie R Γ →ₗ⁅R⁆ Der_R(R[Γ])`
summing `ι_n(φ) ↦ ∂_{n, φ}`. -/
def toDerivationLieHom :
    LogDerivationLie R Γ →ₗ⁅R⁆ Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ) :=
  { (Finsupp.lsum R fun n : Γ ↦ logDerivation (R := R) (Γ := Γ) n).comp
      equivFinsupp.toLinearMap with
    map_lie' := fun {x y} ↦ by
      let Φ := (Finsupp.lsum R fun n : Γ ↦ logDerivation (R := R) (Γ := Γ) n).comp
        equivFinsupp.toLinearMap
      have hΦ (n : Γ) (φ : Γ →+ R) : Φ (ofHomogeneous n φ) = logDerivation n φ := by
        simp [Φ, ofHomogeneous]
      let adD := LieAlgebra.ad R (Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ))
      change Φ ⁅x, y⁆ = adD (Φ x) (Φ y)
      induction x using induction_on with
      | zero => simp
      | homogeneous n₁ φ₁ =>
        induction y using induction_on with
        | zero => simp
        | homogeneous n₂ φ₂ =>
          rw [lie_ofHomogeneous, hΦ, hΦ, hΦ, LieAlgebra.ad_apply, lie_logDerivation]
        | add y₁ y₂ hy₁ hy₂ => rw [lie_add, map_add, map_add, map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_lie, map_add, map_add, map_add, LinearMap.add_apply, hx₁, hx₂] }

/-- `LogDerivationLie.toDerivationLieHom` maps `ofHomogeneous n φ` to `logDerivation n φ`. -/
@[simp, grind =] theorem toDerivationLieHom_ofHomogeneous (n : Γ) (φ : Γ →+ R) :
    toDerivationLieHom (ofHomogeneous n φ) = logDerivation n φ := by
  change ((Finsupp.lsum R fun m : Γ ↦ logDerivation (R := R) (Γ := Γ) m).comp
    equivFinsupp.toLinearMap) (ofHomogeneous n φ) = logDerivation n φ
  simp [ofHomogeneous]

/-- Sum expansion of `LogDerivationLie.toDerivationLieHom x` over the support of `x.toFinsupp`. -/
theorem toDerivationLieHom_def (x : LogDerivationLie R Γ) :
    toDerivationLieHom x = x.toFinsupp.sum fun n φ ↦ logDerivation n φ := by
  conv_lhs => rw [← sum_toFinsupp_ofHomogeneous x]
  classical
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun n _ ↦ toDerivationLieHom_ofHomogeneous n (x.toFinsupp n)

/-- Homogeneous action of `toDerivationLieHom (ofHomogeneous n φ)` on `AddMonoidAlgebra.grade R`. -/
theorem toDerivationLieHom_mem_grade (n : Γ) (φ : Γ →+ R) {m : Γ} {b : AddMonoidAlgebra R Γ}
    (hb : b ∈ AddMonoidAlgebra.grade R m) :
    toDerivationLieHom (ofHomogeneous n φ) b ∈ AddMonoidAlgebra.grade R (m + n) := by
  rw [toDerivationLieHom_ofHomogeneous]; exact logDerivation_mem_grade n φ hb

/-- Whenever `Γ` is cancellative, the derivation representation `Ψ_{R, Γ}` is injective. -/
theorem toDerivationLieHom_injective [IsCancelAdd Γ] :
    Function.Injective (toDerivationLieHom (R := R) (Γ := Γ)) := by
  rw [injective_iff_map_eq_zero]; intro x hx; ext n g
  have heval := congrArg (fun f : AddMonoidAlgebra R Γ ↦ f.coeff (g + n))
    (Derivation.congr_fun hx (AddMonoidAlgebra.single g (1 : R)))
  rw [toDerivationLieHom_def, FunLike.coe_zero, Pi.zero_apply, AddMonoidAlgebra.coeff_zero] at heval
  classical
  have hlin (s : Finset Γ) :
      (∑ m ∈ s, logDerivation m (x.toFinsupp m)) (AddMonoidAlgebra.single g (1 : R)) =
        ∑ m ∈ s, AddMonoidAlgebra.single (g + m) (x.toFinsupp m g) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih, logDerivation_single, one_mul]
  rw [Finsupp.sum, hlin, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at heval
  by_cases hn : n ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single n (fun m _ hmn ↦ by
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne' fun h ↦ hmn (add_left_cancel h))
      (fun hnot ↦ absurd hn hnot)] at heval
    simpa using heval
  · simp [Finsupp.notMem_support_iff.mp hn]

end Representation
end LogDerivationLie
/-! ### 4. Internal `Γ`-Grading, Divergence-Free Subalgebra, and Tropical Vertex Lie Algebra -/
section TropicalLie
variable (R Γ : Type*) [CommRing R] [AddCommMonoid Γ]
/-- Degree-`n` homogeneous `R`-submodule of `LogDerivationLie R Γ`, spanned by `ofHomogeneous n`. -/
def logDerivationLieGrade (n : Γ) : Submodule R (LogDerivationLie R Γ) :=
  LinearMap.range (LogDerivationLie.ofHomogeneous (R := R) (Γ := Γ) n)

/-- Definitional expansion of `logDerivationLieGrade`. -/
theorem logDerivationLieGrade_def (n : Γ) : logDerivationLieGrade R Γ n =
      LinearMap.range (LogDerivationLie.ofHomogeneous (R := R) (Γ := Γ) n) := rfl
variable {R Γ}
/-- Membership in `logDerivationLieGrade R Γ n` characterizes homogeneous degree-`n` elements. -/
@[simp, grind =] theorem mem_logDerivationLieGrade_iff {n : Γ} {x : LogDerivationLie R Γ} :
    x ∈ logDerivationLieGrade R Γ n ↔ ∃ φ : Γ →+ R, LogDerivationLie.ofHomogeneous n φ = x :=
  Iff.rfl

/-- Homogeneous generator `ofHomogeneous n φ` belongs to `logDerivationLieGrade R Γ n`. -/
theorem ofHomogeneous_mem_logDerivationLieGrade (n : Γ) (φ : Γ →+ R) :
    LogDerivationLie.ofHomogeneous n φ ∈ logDerivationLieGrade R Γ n := ⟨φ, rfl⟩

/-- Canonical linear decomposition map from `LogDerivationLie R Γ` to the direct sum of its
homogeneous pieces. -/
def logDerivationDecomposeLinear [DecidableEq Γ] :
    LogDerivationLie R Γ →ₗ[R] ⨁ n : Γ, logDerivationLieGrade R Γ n :=
  (Finsupp.lsum R fun n : Γ ↦
    (DirectSum.lof R Γ (fun m ↦ logDerivationLieGrade R Γ m) n).comp
      ((LogDerivationLie.ofHomogeneous n).codRestrict (logDerivationLieGrade R Γ n)
        (ofHomogeneous_mem_logDerivationLieGrade n))).comp
    LogDerivationLie.equivFinsupp.toLinearMap

/-- Action of `logDerivationDecomposeLinear` on a homogeneous generator `ofHomogeneous n φ`. -/
theorem logDerivationDecomposeLinear_ofHomogeneous [DecidableEq Γ] (n : Γ) (φ : Γ →+ R) :
    logDerivationDecomposeLinear (LogDerivationLie.ofHomogeneous n φ) =
      DirectSum.of (fun m ↦ logDerivationLieGrade R Γ m) n
        ⟨LogDerivationLie.ofHomogeneous n φ, ofHomogeneous_mem_logDerivationLieGrade n φ⟩ := by
  simp [logDerivationDecomposeLinear, DirectSum.lof_eq_of]; rfl

/-- Constructive internal `Γ`-decomposition of `LogDerivationLie R Γ`. -/
instance instDecompositionLogDerivationLieGrade [DecidableEq Γ] :
    DirectSum.Decomposition (logDerivationLieGrade R Γ) :=
  DirectSum.Decomposition.ofLinearMap (logDerivationLieGrade R Γ) logDerivationDecomposeLinear
    (LinearMap.ext fun x ↦ by
      induction x using LogDerivationLie.induction_on with
      | zero => simp
      | homogeneous n φ => simp [logDerivationDecomposeLinear_ofHomogeneous]
      | add x y hx hy => simp [map_add, hx, hy])
    (DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rcases mem_logDerivationLieGrade_iff.mp hx with ⟨φ, rfl⟩
      simp [logDerivationDecomposeLinear_ofHomogeneous, DirectSum.lof_eq_of])

/-- Homogeneous bracket compatibility on `LogDerivationLie R Γ`. -/
instance instGradedBracketLogDerivationLieGrade :
    SetLike.GradedBracket (logDerivationLieGrade R Γ) (logDerivationLieGrade R Γ) where
  bracket_mem := by
    rintro n₁ n₂ _ _ ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩
    exact ⟨logDerivationFunctional φ₁ φ₂ n₁ n₂,
      (LogDerivationLie.lie_ofHomogeneous n₁ n₂ φ₁ φ₂).symm⟩

/-- `LogDerivationLie R Γ` is an internally `Γ`-graded Lie `R`-algebra. -/
instance instGradedLieAlgebraLogDerivationLieGrade [DecidableEq Γ] :
    GradedLieAlgebra (logDerivationLieGrade R Γ) where

/-- Degree-`n` direct-sum component of `x` in `logDerivationLieGrade R Γ`. -/
@[simp, grind =] theorem coe_decompose_logDerivationLieGrade [DecidableEq Γ]
    (x : LogDerivationLie R Γ) (n : Γ) :
    (DirectSum.decompose (logDerivationLieGrade R Γ) x n : LogDerivationLie R Γ) =
      LogDerivationLie.ofHomogeneous n (x.toFinsupp n) := by
  induction x using LogDerivationLie.induction_on with
  | zero => simp
  | homogeneous m φ =>
    rw [DirectSum.decompose_of_mem (logDerivationLieGrade R Γ)
      (ofHomogeneous_mem_logDerivationLieGrade m φ)]
    by_cases h : m = n
    · subst h; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), Finsupp.single_eq_of_ne' h]
  | add x y hx hy => simp [hx, hy]

private theorem lie_mem_of_homogeneous_support {Q : Submodule R (LogDerivationLie R Γ)}
    {x y : LogDerivationLie R Γ}
    (hpair : ∀ n₁ ∈ x.toFinsupp.support, ∀ n₂ ∈ y.toFinsupp.support,
      ⁅LogDerivationLie.ofHomogeneous n₁ (x.toFinsupp n₁),
        LogDerivationLie.ofHomogeneous n₂ (y.toFinsupp n₂)⁆ ∈ Q) : ⁅x, y⁆ ∈ Q := by
  rw [← LogDerivationLie.sum_toFinsupp_ofHomogeneous x,
    ← LogDerivationLie.sum_toFinsupp_ofHomogeneous y]
  classical
  rw [Finsupp.sum, Finsupp.sum, ← LieAlgebra.ad_apply R, map_sum]
  refine sum_mem fun n₂ hn₂ ↦ ?_
  rw [LieAlgebra.ad_apply, ← lie_skew _ (LogDerivationLie.ofHomogeneous n₂ (y.toFinsupp n₂)),
    neg_mem_iff,
    ← LieAlgebra.ad_apply R, map_sum]
  exact sum_mem fun n₁ hn₁ ↦ by
    rw [LieAlgebra.ad_apply, ← lie_skew, neg_mem_iff]
    exact hpair n₁ hn₁ n₂ hn₂

variable (R Γ) in
/-- Divergence-free tropical Lie subalgebra `𝔭^div_R(Γ) ⊆ LogDerivationLie R Γ` of elements whose
degree-`n` component annihilates `n` for every `n : Γ`. -/
def divFreeLogLie : LieSubalgebra R (LogDerivationLie R Γ) :=
  let Q : Submodule R (LogDerivationLie R Γ) :=
    { carrier := {z | ∀ n : Γ, z.toFinsupp n n = 0}
      add_mem' := fun {a b} ha hb n ↦ by simp [ha n, hb n]
      zero_mem' := fun n ↦ by simp
      smul_mem' := fun c {a} ha n ↦ by simp [ha n] }
  { Q with
    lie_mem' := fun {x y} hx hy ↦ by
      refine lie_mem_of_homogeneous_support (Q := Q) fun n₁ _ n₂ _ m ↦ ?_
      rw [LogDerivationLie.lie_ofHomogeneous, LogDerivationLie.toFinsupp_ofHomogeneous]
      by_cases hm : m = n₁ + n₂
      · subst hm; simpa using logDerivationFunctional_apply_add_eq_zero (hx n₁) (hy n₂)
      · simp [Finsupp.single_eq_of_ne' (Ne.symm hm)] }

/-- Membership in `divFreeLogLie R Γ` holds iff `x.toFinsupp n n = 0` for every `n : Γ`. -/
@[simp, grind =] theorem mem_divFreeLogLie_iff {x : LogDerivationLie R Γ} :
    x ∈ divFreeLogLie R Γ ↔ ∀ n : Γ, x.toFinsupp n n = 0 := Iff.rfl

/-- Homogeneous element `ofHomogeneous n φ` is divergence-free iff `φ n = 0`. -/
@[grind =] theorem ofHomogeneous_mem_divFreeLogLie_iff {n : Γ} {φ : Γ →+ R} :
    LogDerivationLie.ofHomogeneous n φ ∈ divFreeLogLie R Γ ↔ φ n = 0 := by
  refine ⟨fun h ↦ by simpa using h n, fun h m ↦ ?_⟩
  by_cases hm : m = n
  · subst hm; simpa using h
  · simp [Finsupp.single_eq_of_ne' (Ne.symm hm)]

/-- `divFreeLogLie R Γ` is homogeneous for the internal grading `logDerivationLieGrade R Γ`. -/
theorem divFreeLogLie_isHomogeneous [DecidableEq Γ] :
    DirectSum.SetLike.IsHomogeneous (logDerivationLieGrade R Γ) (divFreeLogLie R Γ) := by
  intro n x hx
  rw [coe_decompose_logDerivationLieGrade, ofHomogeneous_mem_divFreeLogLie_iff]; exact hx n

variable (R Γ) in
/-- Homogeneous `P⁺`-supported tropical vertex Lie subalgebra `𝔭^div_R(Γ; P) ⊆ LogDerivationLie R Γ`
of divergence-free elements whose nonzero homogeneous components lie in `P \ {0}`. -/
def tropicalVertexSubalgebra (P : AddSubmonoid Γ) : LieSubalgebra R (LogDerivationLie R Γ) :=
  let Q : Submodule R (LogDerivationLie R Γ) :=
    { carrier := {z | ∀ n : Γ, z.toFinsupp n ≠ 0 → n ∈ P ∧ n ≠ 0}
      add_mem' := fun {a b} ha hb n hn ↦ by
        by_cases han : a.toFinsupp n = 0
        · exact hb n (by simpa [han] using hn)
        · exact ha n han
      zero_mem' := fun _ hn ↦ absurd rfl hn
      smul_mem' := fun c {a} ha n hn ↦ ha n fun han ↦ hn (by simp [han]) }
  { (divFreeLogLie R Γ).toSubmodule ⊓ Q with
    lie_mem' := fun {x y} hx hy ↦ by
      refine ⟨(divFreeLogLie R Γ).lie_mem hx.1 hy.1,
        lie_mem_of_homogeneous_support (Q := Q) fun n₁ hn₁ n₂ hn₂ m hm ↦ ?_⟩
      have hp₁ := hx.2 n₁ (Finsupp.mem_support_iff.mp hn₁)
      have hp₂ := hy.2 n₂ (Finsupp.mem_support_iff.mp hn₂)
      rw [LogDerivationLie.lie_ofHomogeneous, LogDerivationLie.toFinsupp_ofHomogeneous] at hm
      obtain rfl : m = n₁ + n₂ := by
        by_contra hne; exact hm (Finsupp.single_eq_of_ne' (Ne.symm hne))
      refine ⟨P.add_mem hp₁.1 hp₂.1, fun hsum0 ↦ hm ?_⟩
      simp only [Finsupp.single_eq_same]
      have h12 : x.toFinsupp n₁ n₂ = 0 := by
        simpa [map_add, hx.1 n₁] using congrArg (x.toFinsupp n₁) hsum0
      have h21 : y.toFinsupp n₂ n₁ = 0 := by
        simpa [map_add, hy.1 n₂] using congrArg (y.toFinsupp n₂) hsum0
      exact logDerivationFunctional_eq_zero_of_apply_eq_zero h12 h21 }

/-- Membership characterization for `tropicalVertexSubalgebra R Γ P`. -/
@[simp, grind =] theorem mem_tropicalVertexSubalgebra_iff {P : AddSubmonoid Γ}
    {x : LogDerivationLie R Γ} :
    x ∈ tropicalVertexSubalgebra R Γ P ↔
      (∀ n : Γ, x.toFinsupp n n = 0) ∧ ∀ n : Γ, x.toFinsupp n ≠ 0 → n ∈ P ∧ n ≠ 0 := Iff.rfl

/-- Membership of `ofHomogeneous n φ` in `tropicalVertexSubalgebra R Γ P`. -/
@[grind =] theorem ofHomogeneous_mem_tropicalVertexSubalgebra_iff {P : AddSubmonoid Γ} {n : Γ}
    {φ : Γ →+ R} : LogDerivationLie.ofHomogeneous n φ ∈ tropicalVertexSubalgebra R Γ P ↔
      φ = 0 ∨ n ∈ P ∧ n ≠ 0 ∧ φ n = 0 := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hφ ↦ ⟨(h.2 n (by simpa using hφ)).1,
    (h.2 n (by simpa using hφ)).2, by simpa using h.1 n⟩, ?_⟩
  rintro (rfl | ⟨hnP, hn0, hφn⟩)
  · rw [map_zero]; exact (tropicalVertexSubalgebra R Γ P).zero_mem
  · refine ⟨(ofHomogeneous_mem_divFreeLogLie_iff.mpr hφn), fun m hm ↦ ?_⟩
    obtain rfl : m = n := by
      by_contra hne; exact hm (by simp [Finsupp.single_eq_of_ne' (Ne.symm hne)])
    exact ⟨hnP, hn0⟩

/-- `tropicalVertexSubalgebra R Γ P` is homogeneous for `logDerivationLieGrade R Γ`. -/
theorem tropicalVertexSubalgebra_isHomogeneous (P : AddSubmonoid Γ) [DecidableEq Γ] :
    DirectSum.SetLike.IsHomogeneous (logDerivationLieGrade R Γ)
      (tropicalVertexSubalgebra R Γ P) := by
  intro n x hx
  rw [coe_decompose_logDerivationLieGrade, ofHomogeneous_mem_tropicalVertexSubalgebra_iff]
  by_cases hxn : x.toFinsupp n = 0
  · exact Or.inl hxn
  · exact Or.inr ⟨(hx.2 n hxn).1, (hx.2 n hxn).2, hx.1 n⟩

variable (R Γ) in
/-- The `P⁺`-supported tropical vertex Lie algebra `𝔭^div_R(Γ; P)` as a Lie algebra carrier. -/
abbrev TropicalVertexLie (P : AddSubmonoid Γ) : Type _ := ↥(tropicalVertexSubalgebra R Γ P)

/-- Compatible `ℚ`-Lie algebra structure on `TropicalVertexLie R Γ P` over a `ℚ`-algebra `R`. -/
instance instLieAlgebraRatTropicalVertexLie [Algebra ℚ R] (P : AddSubmonoid Γ) :
    LieAlgebra ℚ (TropicalVertexLie R Γ P) where
  lie_smul q x y := Subtype.ext <| lie_smul q (x : LogDerivationLie R Γ) (y : LogDerivationLie R Γ)

namespace TropicalVertexLie

/-- Homogeneous generator in `TropicalVertexLie R Γ P` for `n ∈ P`, `n ≠ 0`, and `φ n = 0`. -/
def ofHomogeneous {P : AddSubmonoid Γ} (n : Γ) (hnP : n ∈ P) (hn0 : n ≠ 0)
    (φ : Γ →+ R) (hφ : φ n = 0) : TropicalVertexLie R Γ P :=
  ⟨LogDerivationLie.ofHomogeneous n φ,
    ofHomogeneous_mem_tropicalVertexSubalgebra_iff.mpr (Or.inr ⟨hnP, hn0, hφ⟩)⟩

/-- Coercion of `TropicalVertexLie.ofHomogeneous` to `LogDerivationLie R Γ`. -/
@[simp, grind =] theorem coe_ofHomogeneous {P : AddSubmonoid Γ} (n : Γ) (hnP : n ∈ P)
    (hn0 : n ≠ 0) (φ : Γ →+ R) (hφ : φ n = 0) :
    (ofHomogeneous n hnP hn0 φ hφ : LogDerivationLie R Γ) =
      LogDerivationLie.ofHomogeneous n φ := rfl

/-- `TropicalVertexLie.ofHomogeneous` vanishes if and only if `φ = 0`. -/
@[simp, grind =] theorem ofHomogeneous_eq_zero_iff {P : AddSubmonoid Γ} {n : Γ} {hnP : n ∈ P}
    {hn0 : n ≠ 0} {φ : Γ →+ R} {hφ : φ n = 0} :
    ofHomogeneous n hnP hn0 φ hφ = 0 ↔ φ = 0 := by
  rw [← Subtype.coe_inj, coe_ofHomogeneous, ZeroMemClass.coe_zero,
    LogDerivationLie.ofHomogeneous_eq_zero_iff]

/-- Restriction of the derivation representation `Ψ_{R, Γ}` to `TropicalVertexLie R Γ P`. -/
def toDerivationLieHom (P : AddSubmonoid Γ) : TropicalVertexLie R Γ P →ₗ⁅R⁆
      Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ) :=
  LogDerivationLie.toDerivationLieHom.comp (tropicalVertexSubalgebra R Γ P).incl

/-- Evaluation of `TropicalVertexLie.toDerivationLieHom` delegates to `LogDerivationLie`. -/
@[simp, grind =] theorem toDerivationLieHom_apply (P : AddSubmonoid Γ)
    (x : TropicalVertexLie R Γ P) :
    toDerivationLieHom P x = LogDerivationLie.toDerivationLieHom (x : LogDerivationLie R Γ) := rfl

/-- `TropicalVertexLie.toDerivationLieHom` sends `ofHomogeneous n` to `logDerivation n φ`. -/
@[grind =] theorem toDerivationLieHom_ofHomogeneous {P : AddSubmonoid Γ} (n : Γ) (hnP : n ∈ P)
    (hn0 : n ≠ 0) (φ : Γ →+ R) (hφ : φ n = 0) :
    toDerivationLieHom P (ofHomogeneous n hnP hn0 φ hφ) = logDerivation n φ := by simp

/-- Over a cancellative monoid `Γ`, `TropicalVertexLie.toDerivationLieHom P` is injective. -/
theorem toDerivationLieHom_injective (P : AddSubmonoid Γ) [IsCancelAdd Γ] :
    Function.Injective (toDerivationLieHom (R := R) (Γ := Γ) P) :=
  LogDerivationLie.toDerivationLieHom_injective.comp Subtype.val_injective

end TropicalVertexLie

variable (R Γ) in
/-- Degree-`n` homogeneous `R`-submodule of `TropicalVertexLie R Γ P`. -/
def tropicalVertexGrade (P : AddSubmonoid Γ) (n : Γ) : Submodule R (TropicalVertexLie R Γ P) :=
  (logDerivationLieGrade R Γ n).comap (tropicalVertexSubalgebra R Γ P).incl.toLinearMap

/-- Definitional expansion of `tropicalVertexGrade`. -/
theorem tropicalVertexGrade_def (P : AddSubmonoid Γ) (n : Γ) : tropicalVertexGrade R Γ P n =
      (logDerivationLieGrade R Γ n).comap (tropicalVertexSubalgebra R Γ P).incl.toLinearMap := rfl

/-- Membership in `tropicalVertexGrade R Γ P n` is inherited from `logDerivationLieGrade`. -/
@[simp, grind =] theorem mem_tropicalVertexGrade_iff {P : AddSubmonoid Γ} {n : Γ}
    {x : TropicalVertexLie R Γ P} :
    x ∈ tropicalVertexGrade R Γ P n ↔
      (x : LogDerivationLie R Γ) ∈ logDerivationLieGrade R Γ n := Iff.rfl

/-- Homogeneous generator `TropicalVertexLie.ofHomogeneous n ...` lies in grade `n`. -/
theorem ofHomogeneous_mem_tropicalVertexGrade {P : AddSubmonoid Γ} (n : Γ) (hnP : n ∈ P)
    (hn0 : n ≠ 0) (φ : Γ →+ R) (hφ : φ n = 0) :
    TropicalVertexLie.ofHomogeneous n hnP hn0 φ hφ ∈ tropicalVertexGrade R Γ P n :=
  ofHomogeneous_mem_logDerivationLieGrade n φ

/-- Homogeneous pieces of `TropicalVertexLie R Γ P` vanish outside `P \ {0}`. -/
theorem tropicalVertexGrade_eq_bot_of_not_mem_or_eq_zero {P : AddSubmonoid Γ} (n : Γ)
    (h : n ∉ P ∨ n = 0) : tropicalVertexGrade R Γ P n = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨x, hxP⟩ hxn
  rw [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
  rcases mem_logDerivationLieGrade_iff.mp hxn with ⟨φ, rfl⟩
  rcases ofHomogeneous_mem_tropicalVertexSubalgebra_iff.mp hxP with rfl | ⟨hnP, hn0, _⟩
  · simp
  · exact h.elim (fun hnnot ↦ absurd hnP hnnot) (fun hnzero ↦ absurd hnzero hn0)

/-- Internal `Γ`-graded Lie `R`-algebra structure on `TropicalVertexLie R Γ P`. -/
instance instGradedLieAlgebraTropicalVertexGrade (P : AddSubmonoid Γ) [DecidableEq Γ] :
    GradedLieAlgebra (tropicalVertexGrade R Γ P) :=
  (tropicalVertexSubalgebra R Γ P).gradedLieAlgebra (logDerivationLieGrade R Γ)
    (tropicalVertexSubalgebra_isHomogeneous P)

/-- Whenever `d : PositiveDegrees Γ` is a positive degree structure,
`TropicalVertexLie R Γ d.monoid` is positively graded over `d`. -/
instance instIsPositiveGradingTropicalVertexGrade (d : PositiveDegrees Γ) :
    IsPositiveGrading d (tropicalVertexGrade R Γ d.monoid) where
  eq_bot n hn := tropicalVertexGrade_eq_bot_of_not_mem_or_eq_zero n hn

end TropicalLie
/-! ### 5. Canonical Tropical Directed Wall Spaces -/
section DirectedWallSpaces
variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (R) in
/-- Canonical tropical wall `R`-submodule `𝒲_{ρ, R, P}(n, m) ⊆ TropicalVertexLie R Γ P`: spanned by
`ι_n(φ_{ρ, m})` when `n ∈ P`, `n ≠ 0`, `m ≠ 0`, and `m (ρ n) = 0`, and `⊥` otherwise. -/
def tropicalWallSubmodule (ρ : Γ →+ Λ) (P : AddSubmonoid Γ) (n : Γ) (m : Λ →+ ℤ) :
    Submodule R (TropicalVertexLie R Γ P) :=
  Submodule.span R {x : TropicalVertexLie R Γ P | n ∈ P ∧ n ≠ 0 ∧ m ≠ 0 ∧ m (ρ n) = 0 ∧
    (x : LogDerivationLie R Γ) = LogDerivationLie.ofHomogeneous n (pullbackNormalFunctional R ρ m)}

/-- Definitional expansion of `tropicalWallSubmodule`. -/
theorem tropicalWallSubmodule_def (ρ : Γ →+ Λ) (P : AddSubmonoid Γ) (n : Γ) (m : Λ →+ ℤ) :
    tropicalWallSubmodule R ρ P n m =
      Submodule.span R {x : TropicalVertexLie R Γ P | n ∈ P ∧ n ≠ 0 ∧ m ≠ 0 ∧ m (ρ n) = 0 ∧
        (x : LogDerivationLie R Γ) =
          LogDerivationLie.ofHomogeneous n (pullbackNormalFunctional R ρ m)} := rfl

/-- When `n ∈ P`, `n ≠ 0`, `m ≠ 0`, and `m (ρ n) = 0`, `tropicalWallSubmodule` is a single span. -/
theorem tropicalWallSubmodule_eq_span_of_tangent {ρ : Γ →+ Λ} {P : AddSubmonoid Γ}
    {n : Γ} {m : Λ →+ ℤ} (hnP : n ∈ P) (hn0 : n ≠ 0) (hm0 : m ≠ 0) (htan : m (ρ n) = 0) :
    tropicalWallSubmodule R ρ P n m =
      R ∙ TropicalVertexLie.ofHomogeneous n hnP hn0 (pullbackNormalFunctional R ρ m)
        (by simp [htan]) := by
  rw [tropicalWallSubmodule_def]; congr 1
  exact Set.ext fun x ↦ ⟨fun h ↦ Subtype.ext h.2.2.2.2, fun h ↦ ⟨hnP, hn0, hm0, htan, h ▸ rfl⟩⟩

/-- Canonical tangent homogeneous generator belongs to `tropicalWallSubmodule R ρ P n m`. -/
theorem ofHomogeneous_mem_tropicalWallSubmodule {ρ : Γ →+ Λ} {P : AddSubmonoid Γ}
    {n : Γ} {m : Λ →+ ℤ} (hnP : n ∈ P) (hn0 : n ≠ 0) (hm0 : m ≠ 0) (htan : m (ρ n) = 0) :
    TropicalVertexLie.ofHomogeneous n hnP hn0 (pullbackNormalFunctional R ρ m) (by simp [htan]) ∈
      tropicalWallSubmodule R ρ P n m :=
  Submodule.subset_span ⟨hnP, hn0, hm0, htan, rfl⟩

/-- Outside the active tangent regime, `tropicalWallSubmodule R ρ P n m` vanishes. -/
theorem tropicalWallSubmodule_eq_bot_of_not {ρ : Γ →+ Λ} {P : AddSubmonoid Γ} {n : Γ} {m : Λ →+ ℤ}
    (h : ¬(n ∈ P ∧ n ≠ 0 ∧ m ≠ 0 ∧ m (ρ n) = 0)) : tropicalWallSubmodule R ρ P n m = ⊥ := by
  rw [tropicalWallSubmodule_def, Submodule.span_eq_bot]
  rintro x ⟨h1, h2, h3, h4, -⟩; exact (h ⟨h1, h2, h3, h4⟩).elim

/-- `tropicalWallSubmodule` vanishes when `n ∉ P`. -/
@[simp, grind =] theorem tropicalWallSubmodule_eq_bot_of_not_mem {ρ : Γ →+ Λ} {P : AddSubmonoid Γ}
    {n : Γ} {m : Λ →+ ℤ} (hnP : n ∉ P) : tropicalWallSubmodule R ρ P n m = ⊥ :=
  tropicalWallSubmodule_eq_bot_of_not fun h ↦ hnP h.1

/-- `tropicalWallSubmodule` vanishes in degree `0`. -/
@[simp, grind =] theorem tropicalWallSubmodule_zero_deg (ρ : Γ →+ Λ) (P : AddSubmonoid Γ)
    (m : Λ →+ ℤ) : tropicalWallSubmodule R ρ P 0 m = ⊥ :=
  tropicalWallSubmodule_eq_bot_of_not fun h ↦ h.2.1 rfl

/-- `tropicalWallSubmodule` vanishes for the zero integral normal. -/
@[simp, grind =] theorem tropicalWallSubmodule_zero_normal (ρ : Γ →+ Λ) (P : AddSubmonoid Γ)
    (n : Γ) : tropicalWallSubmodule R ρ P n 0 = ⊥ :=
  tropicalWallSubmodule_eq_bot_of_not fun h ↦ h.2.2.1 rfl

/-- `tropicalWallSubmodule` vanishes when `m (ρ n) ≠ 0`. -/
@[simp, grind =] theorem tropicalWallSubmodule_eq_bot_of_nontangent {ρ : Γ →+ Λ}
    {P : AddSubmonoid Γ} {n : Γ} {m : Λ →+ ℤ} (hm : m (ρ n) ≠ 0) :
    tropicalWallSubmodule R ρ P n m = ⊥ :=
  tropicalWallSubmodule_eq_bot_of_not fun h ↦ hm h.2.2.2

/-- Explicit characterization of elements of `tropicalWallSubmodule R ρ P n m`. -/
theorem mem_tropicalWallSubmodule_iff {ρ : Γ →+ Λ} {P : AddSubmonoid Γ} {n : Γ} {m : Λ →+ ℤ}
    {x : TropicalVertexLie R Γ P} :
    x ∈ tropicalWallSubmodule R ρ P n m ↔
      x = 0 ∨ (n ∈ P ∧ n ≠ 0 ∧ m ≠ 0 ∧ m (ρ n) = 0 ∧
        ∃ c : R, (x : LogDerivationLie R Γ) =
          c • LogDerivationLie.ofHomogeneous n (pullbackNormalFunctional R ρ m)) := by
  by_cases h : n ∈ P ∧ n ≠ 0 ∧ m ≠ 0 ∧ m (ρ n) = 0
  · rw [tropicalWallSubmodule_eq_span_of_tangent h.1 h.2.1 h.2.2.1 h.2.2.2,
      Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, c, by rw [← hc]; rfl⟩, ?_⟩
    rintro (rfl | ⟨-, -, -, -, c, hc⟩); · exact ⟨0, zero_smul _ _⟩
    exact ⟨c, Subtype.ext hc.symm⟩
  · rw [tropicalWallSubmodule_eq_bot_of_not h, Submodule.mem_bot]
    exact ⟨Or.inl, fun hx ↦ hx.elim id fun ⟨h1, h2, h3, h4, _⟩ ↦ (h ⟨h1, h2, h3, h4⟩).elim⟩

/-- Every wall submodule `tropicalWallSubmodule R ρ P n m` lies in `tropicalVertexGrade R Γ P n`. -/
theorem tropicalWallSubmodule_le_grade (ρ : Γ →+ Λ) (P : AddSubmonoid Γ) (n : Γ) (m : Λ →+ ℤ) :
    tropicalWallSubmodule R ρ P n m ≤ tropicalVertexGrade R Γ P n := by
  rw [tropicalWallSubmodule_def, Submodule.span_le]
  rintro x ⟨-, -, -, -, hx⟩; rw [SetLike.mem_coe, mem_tropicalVertexGrade_iff, hx]
  exact ofHomogeneous_mem_logDerivationLieGrade n _

private theorem isUnit_intCast_of_algebra_rat [Algebra ℚ R] {c : ℤ} (hc : c ≠ 0) :
    IsUnit (c : R) := by
  have hq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ R (c : ℚ)⁻¹, ?_⟩
  rw [← map_intCast (algebraMap ℚ R) c, ← map_mul, mul_inv_cancel₀ hq, map_one]

variable (R) in
/-- Over any commutative `ℚ`-algebra `R`, `tropicalWallSubmodule R ρ P` equips
`TropicalVertexLie R Γ P` with a homogeneous `DirectedWallSpaces` structure along `ρ`. -/
def tropicalDirectedWallSpaces [Algebra ℚ R] (ρ : Γ →+ Λ) (P : AddSubmonoid Γ) :
    DirectedWallSpaces ρ (tropicalVertexGrade R Γ P) where
  wall := tropicalWallSubmodule R ρ P
  wall_le_piece := tropicalWallSubmodule_le_grade ρ P
  zero_normal := tropicalWallSubmodule_zero_normal ρ P
  nontangent _ _ hm := tropicalWallSubmodule_eq_bot_of_nontangent hm
  rescale n m c hc := by
    have hcm0 : c • m = 0 ↔ m = 0 :=
      ⟨fun h ↦ by
        ext v; have hv : c * m v = 0 := by simpa [zsmul_eq_mul] using DFunLike.congr_fun h v
        exact (Int.mul_eq_zero.mp hv).resolve_left hc, by rintro rfl; simp⟩
    have htan : (c • m) (ρ n) = 0 ↔ m (ρ n) = 0 := by simp [hc]
    by_cases h : n ∈ P ∧ n ≠ 0 ∧ m ≠ 0 ∧ m (ρ n) = 0
    · have hcm_tan : (c • m) (ρ n) = 0 := htan.mpr h.2.2.2
      have hc' : n ∈ P ∧ n ≠ 0 ∧ c • m ≠ 0 ∧ (c • m) (ρ n) = 0 :=
        ⟨h.1, h.2.1, mt hcm0.mp h.2.2.1, hcm_tan⟩
      rw [tropicalWallSubmodule_eq_span_of_tangent hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2,
        tropicalWallSubmodule_eq_span_of_tangent h.1 h.2.1 h.2.2.1 h.2.2.2]
      have hgen :
          TropicalVertexLie.ofHomogeneous n hc'.1 hc'.2.1 (pullbackNormalFunctional R ρ (c • m))
            (by rw [pullbackNormalFunctional_apply, hcm_tan, Int.cast_zero]) =
          (c : R) • TropicalVertexLie.ofHomogeneous n h.1 h.2.1
            (pullbackNormalFunctional R ρ m) (by simp [h.2.2.2]) :=
        Subtype.ext <| by
          rw [TropicalVertexLie.coe_ofHomogeneous, Submodule.coe_smul,
            TropicalVertexLie.coe_ofHomogeneous, pullbackNormalFunctional_zsmul, map_zsmul,
            ← Int.cast_smul_eq_zsmul R c]
      rw [hgen]; exact Submodule.span_singleton_smul_eq (isUnit_intCast_of_algebra_rat hc) _
    · rw [tropicalWallSubmodule_eq_bot_of_not fun ⟨h1, h2, h3, h4⟩ ↦
          h ⟨h1, h2, mt hcm0.mpr h3, htan.mp h4⟩, tropicalWallSubmodule_eq_bot_of_not h]
  bracket_mem {n₁ n₂ m₁ m₂ x y} hx hy := by
    rcases mem_tropicalWallSubmodule_iff.mp hx with rfl | ⟨hn₁P, hn₁0, hm₁0, htan₁, c₁, hxcoe⟩
    · simp
    rcases mem_tropicalWallSubmodule_iff.mp hy with rfl | ⟨hn₂P, hn₂0, hm₂0, htan₂, c₂, hycoe⟩
    · simp
    set ν := wallBracketNormal ρ n₁ n₂ m₁ m₂
    have hbr_coe : ((⁅x, y⁆ : TropicalVertexLie R Γ P) : LogDerivationLie R Γ) =
        (c₁ * c₂) • LogDerivationLie.ofHomogeneous (n₁ + n₂)
          (pullbackNormalFunctional R ρ ν) := by
      change ⁅(x : LogDerivationLie R Γ), (y : LogDerivationLie R Γ)⁆ = _
      rw [hxcoe, hycoe, smul_lie, lie_smul, LogDerivationLie.lie_ofHomogeneous,
        logDerivationFunctional_pullbackNormalFunctional, smul_smul]
    by_cases hν0 : ν = 0
    · have hzero : ⁅x, y⁆ = 0 := Subtype.ext <| by
        rw [hbr_coe, hν0, pullbackNormalFunctional_zero, map_zero, smul_zero, ZeroMemClass.coe_zero]
      rw [hzero]; exact Submodule.zero_mem _
    by_cases hdeg0 : n₁ + n₂ = 0
    · exfalso; apply hν0
      have hm₁n₂ : m₁ (ρ n₂) = 0 := by
        simpa [map_add, htan₁] using congrArg (fun g ↦ m₁ (ρ g)) hdeg0
      have hm₂n₁ : m₂ (ρ n₁) = 0 := by
        simpa [map_add, htan₂] using congrArg (fun g ↦ m₂ (ρ g)) hdeg0
      ext v; simp [ν, hm₁n₂, hm₂n₁]
    have hνtan : ν (ρ (n₁ + n₂)) = 0 := by
      rw [map_add, wallBracketNormal_apply, map_add, map_add, htan₁, htan₂]; ring
    exact mem_tropicalWallSubmodule_iff.mpr
      (Or.inr ⟨P.add_mem hn₁P hn₂P, hdeg0, hν0, hνtan, c₁ * c₂, hbr_coe⟩)

/-- Wall submodule field of `tropicalDirectedWallSpaces` is `tropicalWallSubmodule`. -/
@[simp, grind =] theorem tropicalDirectedWallSpaces_wall [Algebra ℚ R] (ρ : Γ →+ Λ)
    (P : AddSubmonoid Γ) (n : Γ) (m : Λ →+ ℤ) :
    (tropicalDirectedWallSpaces R ρ P).wall n m = tropicalWallSubmodule R ρ P n m := rfl

/-- In `tropicalDirectedWallSpaces R ρ P`, any two wall elements sharing rationally proportional
integral normals commute. -/
theorem tropicalDirectedWallSpaces_lie_eq_zero_of_proportional [Algebra ℚ R]
    {ρ : Γ →+ Λ} {P : AddSubmonoid Γ} {n₁ n₂ : Γ} {m₁ m₂ : Λ →+ ℤ}
    {x y : TropicalVertexLie R Γ P}
    (hx : x ∈ (tropicalDirectedWallSpaces R ρ P).wall n₁ m₁)
    (hy : y ∈ (tropicalDirectedWallSpaces R ρ P).wall n₂ m₂)
    {c d : ℤ} (hc : c ≠ 0) (hd : d ≠ 0) (hprop : c • m₁ = d • m₂) : ⁅x, y⁆ = 0 :=
  (tropicalDirectedWallSpaces R ρ P).lie_eq_zero_of_proportional hx hy hc hd hprop

end DirectedWallSpaces
/-! ### 6. Concrete Rank-Two Noncommuting and Commuting Witnesses -/
section RankTwoWitnesses
/-- The nonnegative quadrant `ℕ² ⊆ ℤ × ℤ` as an additive submonoid. -/
def nonnegQuadrant : AddSubmonoid (ℤ × ℤ) := (AddSubmonoid.nonneg ℤ).prod (AddSubmonoid.nonneg ℤ)

/-- Membership in `nonnegQuadrant` means both integer coordinates are nonnegative. -/
@[simp, grind =] theorem mem_nonnegQuadrant_iff {p : ℤ × ℤ} :
    p ∈ nonnegQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- Integral normal `m₁(a, b) = b` annihilating `e₁ = (1, 0)`. -/
def rankTwoFstNormal : (ℤ × ℤ) →+ ℤ := AddMonoidHom.snd ℤ ℤ

/-- Integral normal `m₂(a, b) = -a` annihilating `e₂ = (0, 1)`. -/
def rankTwoSndNormal : (ℤ × ℤ) →+ ℤ := -(AddMonoidHom.fst ℤ ℤ)

/-- Evaluation of `rankTwoFstNormal` at `p` returns `p.2`. -/
@[simp, grind =] theorem rankTwoFstNormal_apply (p : ℤ × ℤ) : rankTwoFstNormal p = p.2 := rfl

/-- Evaluation of `rankTwoSndNormal` at `p` returns `-p.1`. -/
@[simp, grind =] theorem rankTwoSndNormal_apply (p : ℤ × ℤ) : rankTwoSndNormal p = -p.1 := rfl

/-- Canonical wall generator `ι_{(1, 0)}(φ_{id, m₁})` in degree `(1, 0)` over `ℚ`. -/
def rankTwoFstWallGen : TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant :=
  TropicalVertexLie.ofHomogeneous ((1 : ℤ), (0 : ℤ)) (by simp) (by decide)
    (pullbackNormalFunctional ℚ (AddMonoidHom.id (ℤ × ℤ)) rankTwoFstNormal) (by simp)

/-- Canonical wall generator `ι_{(0, 1)}(φ_{id, m₂})` in degree `(0, 1)` over `ℚ`. -/
def rankTwoSndWallGen : TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant :=
  TropicalVertexLie.ofHomogeneous ((0 : ℤ), (1 : ℤ)) (by simp) (by decide)
    (pullbackNormalFunctional ℚ (AddMonoidHom.id (ℤ × ℤ)) rankTwoSndNormal) (by simp)

/-- Canonical outgoing diagonal wall generator `ι_{(1, 1)}(φ_{id, m₁ + m₂})` in degree `(1, 1)`. -/
def rankTwoDiagWallGen : TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant :=
  TropicalVertexLie.ofHomogeneous ((1 : ℤ), (1 : ℤ)) (by simp) (by decide)
    (pullbackNormalFunctional ℚ (AddMonoidHom.id (ℤ × ℤ))
      (rankTwoFstNormal + rankTwoSndNormal)) (by simp)

/-- `rankTwoFstWallGen` belongs to the `(1, 0)` wall space with normal `rankTwoFstNormal`. -/
theorem rankTwoFstWallGen_mem_wall : rankTwoFstWallGen ∈
    (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant).wall
      (1, 0) rankTwoFstNormal :=
  ofHomogeneous_mem_tropicalWallSubmodule (by simp) (by decide)
    (fun h ↦ by simpa using DFunLike.congr_fun h (0, 1)) (by simp)

/-- `rankTwoSndWallGen` belongs to the `(0, 1)` wall space with normal `rankTwoSndNormal`. -/
theorem rankTwoSndWallGen_mem_wall : rankTwoSndWallGen ∈
    (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant).wall
      (0, 1) rankTwoSndNormal :=
  ofHomogeneous_mem_tropicalWallSubmodule (by simp) (by decide)
    (fun h ↦ by simpa using DFunLike.congr_fun h (1, 0)) (by simp)

/-- In `TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant`, the bracket of the coordinate wall generators
in degrees `(1, 0)` and `(0, 1)` equals the diagonal generator in degree `(1, 1)` with normal
`m₁ + m₂`. -/
theorem lie_rankTwoFstWallGen_rankTwoSndWallGen :
    ⁅rankTwoFstWallGen, rankTwoSndWallGen⁆ = rankTwoDiagWallGen := by
  apply Subtype.ext
  change ⁅(rankTwoFstWallGen : LogDerivationLie ℚ (ℤ × ℤ)),
      (rankTwoSndWallGen : LogDerivationLie ℚ (ℤ × ℤ))⁆ =
    (rankTwoDiagWallGen : LogDerivationLie ℚ (ℤ × ℤ))
  simp only [rankTwoFstWallGen, rankTwoSndWallGen, rankTwoDiagWallGen,
    TropicalVertexLie.coe_ofHomogeneous, LogDerivationLie.lie_ofHomogeneous,
    logDerivationFunctional_pullbackNormalFunctional]
  have hdeg : ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) := by ext <;> simp
  have hnorm : wallBracketNormal (AddMonoidHom.id (ℤ × ℤ)) (1, 0) (0, 1)
      rankTwoFstNormal rankTwoSndNormal = rankTwoFstNormal + rankTwoSndNormal := by
    ext ⟨a, b⟩; simp [wallBracketNormal_apply]; omega
  rw [hdeg, hnorm]

/-- Noncommutativity witness in rank two: `⁅rankTwoFstWallGen, rankTwoSndWallGen⁆ ≠ 0`. -/
theorem lie_rankTwoFstWallGen_rankTwoSndWallGen_ne_zero :
    ⁅rankTwoFstWallGen, rankTwoSndWallGen⁆ ≠ 0 := by
  rw [lie_rankTwoFstWallGen_rankTwoSndWallGen]; intro h
  simpa using DFunLike.congr_fun (TropicalVertexLie.ofHomogeneous_eq_zero_iff.mp h) (1, 0)

/-- Concrete proportional-normal commutativity witness in rank two: `rankTwoFstWallGen` in degree
`(1, 0)` commutes with the degree-`(2, 0)` wall generator carrying negated normal `-m₁`. -/
theorem lie_rankTwoFstWallGen_double_neg_eq_zero : ⁅rankTwoFstWallGen,
      TropicalVertexLie.ofHomogeneous (P := nonnegQuadrant) ((2 : ℤ), (0 : ℤ)) (by simp) (by decide)
        (pullbackNormalFunctional ℚ (AddMonoidHom.id (ℤ × ℤ)) (-rankTwoFstNormal)) (by simp)⁆ =
    0 :=
  tropicalDirectedWallSpaces_lie_eq_zero_of_proportional rankTwoFstWallGen_mem_wall
    (ofHomogeneous_mem_tropicalWallSubmodule (by simp) (by decide)
      (fun h ↦ by simpa using DFunLike.congr_fun h (0, 1)) (by simp))
    (c := 1) (d := -1) (by decide) (by decide) (by simp)

/-- Negative witness for `divFreeLogLie`: on `ℤ` over any `[Nontrivial R]`, `ofHomogeneous 1 id`
is not divergence-free. -/
theorem exists_not_mem_divFreeLogLie (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x : LogDerivationLie R ℤ, x ∉ divFreeLogLie R ℤ := by
  refine ⟨LogDerivationLie.ofHomogeneous (1 : ℤ) (Int.castAddHom R), ?_⟩
  rw [ofHomogeneous_mem_divFreeLogLie_iff]; simp

/-- Positive nontrivial witness for `divFreeLogLie`: on `ℤ × ℤ` over any `[Nontrivial R]`,
`ofHomogeneous (1, 0) snd` is a nonzero element of `divFreeLogLie R (ℤ × ℤ)`. -/
theorem exists_ne_zero_mem_divFreeLogLie (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x : LogDerivationLie R (ℤ × ℤ), x ≠ 0 ∧ x ∈ divFreeLogLie R (ℤ × ℤ) := by
  let φ : (ℤ × ℤ) →+ R := (Int.castAddHom R).comp (AddMonoidHom.snd ℤ ℤ)
  refine ⟨LogDerivationLie.ofHomogeneous (1, 0) φ, ?_, ?_⟩
  · rw [ne_eq, LogDerivationLie.ofHomogeneous_eq_zero_iff]
    intro h0; have h01 := DFunLike.congr_fun h0 (0, 1); simp [φ] at h01
  · rw [ofHomogeneous_mem_divFreeLogLie_iff]; simp [φ]

end RankTwoWitnesses

end TauCeti
