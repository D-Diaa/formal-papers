module

public import PaperLib.Algebra.NonAssociative.BiHomTrialgebra.Operators
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Derivations, Centralizers, and Centroids of BiHom-Associative Trialgebras

General theory of `αβ`-derivations, centralizers, central `αβ`-derivations, linear centroids,
and quadratic centroids of BiHom-associative trialgebras over arbitrary commutative rings, together
with their finite-dimensional homogeneous linear system characterizations and isomorphism
invariance.

## Main definitions

- `PaperLib.BiHomTrialgebra.IsAlphaBetaDerivation`,
  `PaperLib.BiHomTrialgebra.derivationSubmodule`: `αβ`-derivations and the derivation submodule
  `Der_{αβ}(T) ⊆ Module.End R A`.
- `PaperLib.BiHomTrialgebra.centralizer`,
  `PaperLib.BiHomTrialgebra.IsCentralAlphaBetaDerivation`: centralizers `Z_T(H)` and central
  `αβ`-derivations `C(T)`.
- `PaperLib.BiHomTrialgebra.IsLinearCentroid`,
  `PaperLib.BiHomTrialgebra.linearCentroidSubmodule`, `PaperLib.BiHomTrialgebra.IsQuadCentroid`:
  linear centroids `Γ(T)` and quadratic centroids `Cent_{(α,β)}(T)`.
- `PaperLib.BiHomTrialgebraStruct.DerEqIdx`,
  `PaperLib.BiHomTrialgebraStruct.derivationSystemMatrix`,
  `PaperLib.BiHomTrialgebraStruct.derivationEquivKer`,
  `PaperLib.BiHomTrialgebraStruct.LinCentEqIdx`,
  `PaperLib.BiHomTrialgebraStruct.linearCentroidSystemMatrix`,
  `PaperLib.BiHomTrialgebraStruct.linearCentroidEquivKer`: finite-dimensional homogeneous linear
  systems and kernel equivalences for `Der_{αβ}(T)` and `Γ(T)`.
- `PaperLib.BiHomTrialgebraEquiv.derivationSubmoduleEquiv`,
  `PaperLib.BiHomTrialgebraEquiv.linearCentroidSubmoduleEquiv`: conjugation equivalences on
  derivation and linear centroid submodules.

## Main results

- `PaperLib.BiHomTrialgebra.lie_linearCentroid_apply_op`: unconditional product-annihilation law
  `[φ₁, φ₂](x • y) = 0` for linear centroids.
- `PaperLib.BiHomTrialgebra.IsLinearCentroid.comp_derivation`,
  `PaperLib.BiHomTrialgebra.IsLinearCentroid.lie_derivation_mem`,
  `PaperLib.BiHomTrialgebra.IsLinearCentroid.comp_mem`,
  `PaperLib.BiHomTrialgebra.IsLinearCentroid.lie_mem`,
  `PaperLib.BiHomTrialgebra.comp_mem_linearCentroid_iff_comp_derivation_mem`,
  `PaperLib.BiHomTrialgebra.comp_mem_derivation_iff_lie_derivation_and_linearCentroid`: closure and
  commutator equivalences under idempotence `(α ∘ β)² = α ∘ β`.
- `PaperLib.BiHomTrialgebra.isCentralAlphaBetaDerivation_iff_mem_derivation_and_linearCentroid`,
  `PaperLib.BiHomTrialgebra.comp_mem_linearCentroid_iff_comp_isCentral`,
  `PaperLib.BiHomTrialgebra.comp_mem_derivation_iff_lie_isCentral`: characterization of central
  `αβ`-derivations under `α ∘ β = id`.
- `PaperLib.BiHomTrialgebraStruct.toLin'_mem_derivationSubmodule_iff`,
  `PaperLib.BiHomTrialgebraStruct.toLin'_mem_linearCentroidSubmodule_iff`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_derivation_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_linearCentroid_eq`: coordinate linear-system
  characterizations and isomorphism invariance of `Module.finrank`.

## References

- J.-L. Loday and M. Ronco, *Trialgebras and families of polytopes*, Contemp. Math. 346 (2004),
  369–398, DOI `10.1090/conm/346/06296`.
- G. Graziani, A. Makhlouf, C. Menini, and F. Panaite, *BiHom-Associative Algebras, BiHom-Lie
  Algebras and BiHom-Bialgebras*, SIGMA 11 (2015), 086, DOI `10.3842/sigma.2015.086`.
- A. Kitouni, S. Silvestrov, and A. Makhlouf, *On n-ary Generalization of BiHom-Lie Algebras and
  BiHom-Associative Algebras*, Springer Proc. Math. Stat. (2020), 99–126,
  DOI `10.1007/978-3-030-41850-2_5`.
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer-Verlag, Berlin, 2012,
  DOI `10.1007/978-3-642-30362-3`.
- S. Lang, *Algebra*, Springer, New York, 2002, DOI `10.1007/978-1-4613-0041-0`.
-/

public section

open scoped Matrix

universe u v w

namespace PaperLib

namespace BiHomTrialgebra

/-! ### 1. `αβ`-Derivations, Centralizers, and Centroids -/

section Defs

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- An `R`-linear endomorphism `d : A →ₗ[R] A` is an *`αβ`-derivation* of a BiHom-associative
trialgebra `T` if it commutes with `α` and `β` and satisfies
`d(x • y) = d(x) • α(β(y)) + α(β(x)) • d(y)` for `• ∈ {⊣, ⊢, ⊥}`. -/
def IsAlphaBetaDerivation (T : BiHomTrialgebra R A) (d : A →ₗ[R] A) : Prop :=
  (∀ x : A, T.alpha (d x) = d (T.alpha x)) ∧
  (∀ x : A, T.beta (d x) = d (T.beta x)) ∧
  (∀ x y : A, d (T.dashv x y) = T.dashv (d x) (T.alpha (T.beta y)) +
    T.dashv (T.alpha (T.beta x)) (d y)) ∧
  (∀ x y : A, d (T.vdash x y) = T.vdash (d x) (T.alpha (T.beta y)) +
    T.vdash (T.alpha (T.beta x)) (d y)) ∧
  (∀ x y : A, d (T.bot x y) = T.bot (d x) (T.alpha (T.beta y)) +
    T.bot (T.alpha (T.beta x)) (d y))

@[grind =]
theorem isAlphaBetaDerivation_iff (T : BiHomTrialgebra R A) (d : A →ₗ[R] A) :
    T.IsAlphaBetaDerivation d ↔
      (∀ x : A, T.alpha (d x) = d (T.alpha x)) ∧
      (∀ x : A, T.beta (d x) = d (T.beta x)) ∧
      (∀ x y : A, d (T.dashv x y) = T.dashv (d x) (T.alpha (T.beta y)) +
        T.dashv (T.alpha (T.beta x)) (d y)) ∧
      (∀ x y : A, d (T.vdash x y) = T.vdash (d x) (T.alpha (T.beta y)) +
        T.vdash (T.alpha (T.beta x)) (d y)) ∧
      (∀ x y : A, d (T.bot x y) = T.bot (d x) (T.alpha (T.beta y)) +
        T.bot (T.alpha (T.beta x)) (d y)) :=
  Iff.rfl

variable (R) in
/-- The `R`-submodule `Der_{αβ}(T) ⊆ Module.End R A` of all `αβ`-derivations of `T`. -/
def derivationSubmodule (T : BiHomTrialgebra R A) : Submodule R (Module.End R A) where
  carrier := {d | T.IsAlphaBetaDerivation d}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp⟩
  add_mem' {d₁ d₂} h₁ h₂ := by
    rcases h₁ with ⟨h1a, h1b, h1d, h1v, h1p⟩
    rcases h₂ with ⟨h2a, h2b, h2d, h2v, h2p⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp [h1a x, h2a x]
    · simp [h1b x, h2b x]
    · simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, h1d x y, h2d x y]; abel
    · simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, h1v x y, h2v x y]; abel
    · simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, h1p x y, h2p x y]; abel
  smul_mem' r d h := by
    rcases h with ⟨ha, hb, hd, hv, hp⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp [ha x]
    · simp [hb x]
    · simp [hd x y, smul_add]
    · simp [hv x y, smul_add]
    · simp [hp x y, smul_add]

@[simp, grind =]
theorem mem_derivationSubmodule_iff (T : BiHomTrialgebra R A) (d : Module.End R A) :
    d ∈ T.derivationSubmodule R ↔ T.IsAlphaBetaDerivation d :=
  Iff.rfl

/-- The *centralizer* `Z_T(H)` of a subset `H : Set A` in `T`, consisting of `x ∈ H` such that
`α(β(x)) • y = 0 = y • α(β(x))` for all `y ∈ H` and `• ∈ {⊣, ⊢, ⊥}`. -/
def centralizer (T : BiHomTrialgebra R A) (H : Set A) : Set A :=
  {x ∈ H | ∀ y ∈ H,
    T.dashv (T.alpha (T.beta x)) y = 0 ∧ T.dashv y (T.alpha (T.beta x)) = 0 ∧
    T.vdash (T.alpha (T.beta x)) y = 0 ∧ T.vdash y (T.alpha (T.beta x)) = 0 ∧
    T.bot (T.alpha (T.beta x)) y = 0 ∧ T.bot y (T.alpha (T.beta x)) = 0}

@[grind =]
theorem mem_centralizer_iff (T : BiHomTrialgebra R A) (H : Set A) (x : A) :
    x ∈ T.centralizer H ↔
      x ∈ H ∧ ∀ y ∈ H,
        T.dashv (T.alpha (T.beta x)) y = 0 ∧ T.dashv y (T.alpha (T.beta x)) = 0 ∧
        T.vdash (T.alpha (T.beta x)) y = 0 ∧ T.vdash y (T.alpha (T.beta x)) = 0 ∧
        T.bot (T.alpha (T.beta x)) y = 0 ∧ T.bot y (T.alpha (T.beta x)) = 0 :=
  Iff.rfl

/-- An endomorphism `ψ : A →ₗ[R] A` is a *central `αβ`-derivation* (`ψ ∈ C(T)`) if
`ψ(A) ⊆ Z_T(A)` and `ψ(x • y) = 0` for all `x, y : A` and `• ∈ {⊣, ⊢, ⊥}`. -/
def IsCentralAlphaBetaDerivation (T : BiHomTrialgebra R A) (ψ : A →ₗ[R] A) : Prop :=
  (∀ x : A, ψ x ∈ T.centralizer Set.univ) ∧
  (∀ x y : A, ψ (T.dashv x y) = 0 ∧ ψ (T.vdash x y) = 0 ∧ ψ (T.bot x y) = 0)

@[grind =]
theorem isCentralAlphaBetaDerivation_iff (T : BiHomTrialgebra R A) (ψ : A →ₗ[R] A) :
    T.IsCentralAlphaBetaDerivation ψ ↔
      (∀ x y : A,
        T.dashv (T.alpha (T.beta (ψ x))) y = 0 ∧ T.dashv y (T.alpha (T.beta (ψ x))) = 0 ∧
        T.vdash (T.alpha (T.beta (ψ x))) y = 0 ∧ T.vdash y (T.alpha (T.beta (ψ x))) = 0 ∧
        T.bot (T.alpha (T.beta (ψ x))) y = 0 ∧ T.bot y (T.alpha (T.beta (ψ x))) = 0) ∧
      (∀ x y : A, ψ (T.dashv x y) = 0 ∧ ψ (T.vdash x y) = 0 ∧ ψ (T.bot x y) = 0) := by
  simp [IsCentralAlphaBetaDerivation, mem_centralizer_iff]

/-- An `R`-linear map `φ : A →ₗ[R] A` lies in the *linear centroid* `Γ(T)` if it commutes with
`α` and `β` and satisfies `φ(x • y) = φ(x) • α(β(y)) = α(β(x)) • φ(y)` for `• ∈ {⊣, ⊢, ⊥}`. -/
def IsLinearCentroid (T : BiHomTrialgebra R A) (φ : A →ₗ[R] A) : Prop :=
  (∀ x : A, T.alpha (φ x) = φ (T.alpha x)) ∧
  (∀ x : A, T.beta (φ x) = φ (T.beta x)) ∧
  (∀ x y : A, φ (T.dashv x y) = T.dashv (φ x) (T.alpha (T.beta y)) ∧
    φ (T.dashv x y) = T.dashv (T.alpha (T.beta x)) (φ y)) ∧
  (∀ x y : A, φ (T.vdash x y) = T.vdash (φ x) (T.alpha (T.beta y)) ∧
    φ (T.vdash x y) = T.vdash (T.alpha (T.beta x)) (φ y)) ∧
  (∀ x y : A, φ (T.bot x y) = T.bot (φ x) (T.alpha (T.beta y)) ∧
    φ (T.bot x y) = T.bot (T.alpha (T.beta x)) (φ y))

@[grind =]
theorem isLinearCentroid_iff (T : BiHomTrialgebra R A) (φ : A →ₗ[R] A) :
    T.IsLinearCentroid φ ↔
      (∀ x : A, T.alpha (φ x) = φ (T.alpha x)) ∧
      (∀ x : A, T.beta (φ x) = φ (T.beta x)) ∧
      (∀ x y : A, φ (T.dashv x y) = T.dashv (φ x) (T.alpha (T.beta y)) ∧
        φ (T.dashv x y) = T.dashv (T.alpha (T.beta x)) (φ y)) ∧
      (∀ x y : A, φ (T.vdash x y) = T.vdash (φ x) (T.alpha (T.beta y)) ∧
        φ (T.vdash x y) = T.vdash (T.alpha (T.beta x)) (φ y)) ∧
      (∀ x y : A, φ (T.bot x y) = T.bot (φ x) (T.alpha (T.beta y)) ∧
        φ (T.bot x y) = T.bot (T.alpha (T.beta x)) (φ y)) :=
  Iff.rfl

variable (R) in
/-- The `R`-submodule `Γ(T) ⊆ Module.End R A` of all linear centroid maps of `T`. -/
def linearCentroidSubmodule (T : BiHomTrialgebra R A) : Submodule R (Module.End R A) where
  carrier := {φ | T.IsLinearCentroid φ}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    rcases h₁ with ⟨h1a, h1b, h1d, h1v, h1p⟩
    rcases h₂ with ⟨h2a, h2b, h2d, h2v, h2p⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp [h1a x, h2a x]
    · simp [h1b x, h2b x]
    · exact ⟨by simp [(h1d x y).1, (h2d x y).1], by simp [(h1d x y).2, (h2d x y).2]⟩
    · exact ⟨by simp [(h1v x y).1, (h2v x y).1], by simp [(h1v x y).2, (h2v x y).2]⟩
    · exact ⟨by simp [(h1p x y).1, (h2p x y).1], by simp [(h1p x y).2, (h2p x y).2]⟩
  smul_mem' r φ h := by
    rcases h with ⟨ha, hb, hd, hv, hp⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp [ha x]
    · simp [hb x]
    · exact ⟨by simp [(hd x y).1], by simp [(hd x y).2]⟩
    · exact ⟨by simp [(hv x y).1], by simp [(hv x y).2]⟩
    · exact ⟨by simp [(hp x y).1], by simp [(hp x y).2]⟩

@[simp, grind =]
theorem mem_linearCentroidSubmodule_iff (T : BiHomTrialgebra R A) (φ : Module.End R A) :
    φ ∈ T.linearCentroidSubmodule R ↔ T.IsLinearCentroid φ :=
  Iff.rfl

/-- An `R`-linear map `ψ : A →ₗ[R] A` lies in the *quadratic centroid* `Cent_{(α,β)}(T)` if it
commutes with `α` and `β` and satisfies `ψ(x) • α(β(y)) = ψ(x) • ψ(y) = α(β(x)) • ψ(y)` for
`• ∈ {⊣, ⊢, ⊥}`. -/
def IsQuadCentroid (T : BiHomTrialgebra R A) (ψ : A →ₗ[R] A) : Prop :=
  (∀ x : A, T.alpha (ψ x) = ψ (T.alpha x)) ∧
  (∀ x : A, T.beta (ψ x) = ψ (T.beta x)) ∧
  (∀ x y : A, T.dashv (ψ x) (T.alpha (T.beta y)) = T.dashv (ψ x) (ψ y) ∧
    T.dashv (ψ x) (ψ y) = T.dashv (T.alpha (T.beta x)) (ψ y)) ∧
  (∀ x y : A, T.vdash (ψ x) (T.alpha (T.beta y)) = T.vdash (ψ x) (ψ y) ∧
    T.vdash (ψ x) (ψ y) = T.vdash (T.alpha (T.beta x)) (ψ y)) ∧
  (∀ x y : A, T.bot (ψ x) (T.alpha (T.beta y)) = T.bot (ψ x) (ψ y) ∧
    T.bot (ψ x) (ψ y) = T.bot (T.alpha (T.beta x)) (ψ y))

@[grind =]
theorem isQuadCentroid_iff (T : BiHomTrialgebra R A) (ψ : A →ₗ[R] A) :
    T.IsQuadCentroid ψ ↔
      (∀ x : A, T.alpha (ψ x) = ψ (T.alpha x)) ∧
      (∀ x : A, T.beta (ψ x) = ψ (T.beta x)) ∧
      (∀ x y : A, T.dashv (ψ x) (T.alpha (T.beta y)) = T.dashv (ψ x) (ψ y) ∧
        T.dashv (ψ x) (ψ y) = T.dashv (T.alpha (T.beta x)) (ψ y)) ∧
      (∀ x y : A, T.vdash (ψ x) (T.alpha (T.beta y)) = T.vdash (ψ x) (ψ y) ∧
        T.vdash (ψ x) (ψ y) = T.vdash (T.alpha (T.beta x)) (ψ y)) ∧
      (∀ x y : A, T.bot (ψ x) (T.alpha (T.beta y)) = T.bot (ψ x) (ψ y) ∧
        T.bot (ψ x) (ψ y) = T.bot (T.alpha (T.beta x)) (ψ y)) :=
  Iff.rfl

end Defs

/-! ### 2. Structural Identities for Derivations, Centroids, and Central Derivations -/

section Identities

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

private lemma comm_alpha_beta_comp {T : BiHomTrialgebra R A} {f : A →ₗ[R] A}
    (hα : ∀ x : A, T.alpha (f x) = f (T.alpha x))
    (hβ : ∀ x : A, T.beta (f x) = f (T.beta x)) (x : A) :
    T.alpha (T.beta (f x)) = f (T.alpha (T.beta x)) := by
  rw [hβ, hα]

private lemma comm_op_apply {op : A →ₗ[R] A →ₗ[R] A} {τ φ₁ φ₂ : A →ₗ[R] A}
    (hτ1 : ∀ z, τ (φ₁ z) = φ₁ (τ z)) (hτ2 : ∀ z, τ (φ₂ z) = φ₂ (τ z))
    (h1 : ∀ a b, φ₁ (op a b) = op (φ₁ a) (τ b) ∧ φ₁ (op a b) = op (τ a) (φ₁ b))
    (h2 : ∀ a b, φ₂ (op a b) = op (φ₂ a) (τ b) ∧ φ₂ (op a b) = op (τ a) (φ₂ b))
    (x y : A) :
    (φ₁.comp φ₂ - φ₂.comp φ₁) (op x y) = 0 := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
  rw [(h2 x y).1, (h1 _ _).2, ← hτ1, (h1 x y).2, (h2 _ _).1, ← hτ2]

/-- Unconditionally, the commutator `[φ₁, φ₂] = φ₁ ∘ φ₂ - φ₂ ∘ φ₁` of any two linear centroid
maps annihilates all products `T.dashv x y`, `T.vdash x y`, and `T.bot x y`. -/
theorem lie_linearCentroid_apply_op {T : BiHomTrialgebra R A} {φ₁ φ₂ : A →ₗ[R] A}
    (h₁ : T.IsLinearCentroid φ₁) (h₂ : T.IsLinearCentroid φ₂) (x y : A) :
    (φ₁.comp φ₂ - φ₂.comp φ₁) (T.dashv x y) = 0 ∧
    (φ₁.comp φ₂ - φ₂.comp φ₁) (T.vdash x y) = 0 ∧
    (φ₁.comp φ₂ - φ₂.comp φ₁) (T.bot x y) = 0 := by
  rcases h₁ with ⟨h1a, h1b, h1d, h1v, h1p⟩
  rcases h₂ with ⟨h2a, h2b, h2d, h2v, h2p⟩
  exact ⟨comm_op_apply (op := T.dashv) (τ := T.alpha.comp T.beta)
      (comm_alpha_beta_comp h1a h1b) (comm_alpha_beta_comp h2a h2b) h1d h2d x y,
    comm_op_apply (op := T.vdash) (τ := T.alpha.comp T.beta)
      (comm_alpha_beta_comp h1a h1b) (comm_alpha_beta_comp h2a h2b) h1v h2v x y,
    comm_op_apply (op := T.bot) (τ := T.alpha.comp T.beta)
      (comm_alpha_beta_comp h1a h1b) (comm_alpha_beta_comp h2a h2b) h1p h2p x y⟩

private lemma comp_derivation_op {op : A →ₗ[R] A →ₗ[R] A} {τ d φ : A →ₗ[R] A}
    (hidem : ∀ z, τ (τ z) = τ z)
    (hd : ∀ a b, d (op a b) = op (d a) (τ b) + op (τ a) (d b))
    (hφ : ∀ a b, φ (op a b) = op (φ a) (τ b) ∧ φ (op a b) = op (τ a) (φ b))
    (x y : A) :
    (φ.comp d) (op x y) = op ((φ.comp d) x) (τ y) + op (τ x) ((φ.comp d) y) := by
  simp only [LinearMap.comp_apply, hd x y, map_add]
  rw [(hφ _ _).1, hidem y, (hφ _ _).2, hidem x]

/-- Under idempotence `(α ∘ β)² = α ∘ β`, `Γ(T) ∘ Der_{αβ}(T) ⊆ Der_{αβ}(T)`. -/
theorem IsLinearCentroid.comp_derivation {T : BiHomTrialgebra R A}
    (hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z))
    {φ d : A →ₗ[R] A} (hφ : T.IsLinearCentroid φ) (hd : T.IsAlphaBetaDerivation d) :
    T.IsAlphaBetaDerivation (φ.comp d) := by
  rcases hφ with ⟨hφa, hφb, hφd, hφv, hφp⟩
  rcases hd with ⟨hda, hdb, hdd, hdv, hdp⟩
  refine ⟨fun x ↦ by simp [hφa, hda], fun x ↦ by simp [hφb, hdb],
    comp_derivation_op (op := T.dashv) (τ := T.alpha.comp T.beta) hidem hdd hφd,
    comp_derivation_op (op := T.vdash) (τ := T.alpha.comp T.beta) hidem hdv hφv,
    comp_derivation_op (op := T.bot) (τ := T.alpha.comp T.beta) hidem hdp hφp⟩

private lemma lie_derivation_centroid_op {op : A →ₗ[R] A →ₗ[R] A} {τ d φ : A →ₗ[R] A}
    (hidem : ∀ z, τ (τ z) = τ z) (hτd : ∀ z, τ (d z) = d (τ z)) (hτφ : ∀ z, τ (φ z) = φ (τ z))
    (hd : ∀ a b, d (op a b) = op (d a) (τ b) + op (τ a) (d b))
    (hφ : ∀ a b, φ (op a b) = op (φ a) (τ b) ∧ φ (op a b) = op (τ a) (φ b))
    (x y : A) :
    (d.comp φ - φ.comp d) (op x y) = op ((d.comp φ - φ.comp d) x) (τ y) ∧
    (d.comp φ - φ.comp d) (op x y) = op (τ x) ((d.comp φ - φ.comp d) y) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  constructor
  · rw [(hφ x y).1, hd (φ x) (τ y), hidem y, hd x y, map_add,
      (hφ (d x) (τ y)).1, hidem y, (hφ (τ x) (d y)).1, ← hτφ x, hτd y]
    abel
  · rw [(hφ x y).2, hd (τ x) (φ y), hidem x, hd x y, map_add,
      (hφ (d x) (τ y)).2, (hφ (τ x) (d y)).2, hidem x, ← hτφ y, hτd x]
    abel

/-- Under idempotence `(α ∘ β)² = α ∘ β`, `[Der_{αβ}(T), Γ(T)] ⊆ Γ(T)`. -/
theorem IsLinearCentroid.lie_derivation_mem {T : BiHomTrialgebra R A}
    (hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z))
    {d φ : A →ₗ[R] A} (hd : T.IsAlphaBetaDerivation d) (hφ : T.IsLinearCentroid φ) :
    T.IsLinearCentroid (d.comp φ - φ.comp d) := by
  rcases hd with ⟨hda, hdb, hdd, hdv, hdp⟩
  rcases hφ with ⟨hφa, hφb, hφd, hφv, hφp⟩
  refine ⟨fun x ↦ by simp [hda, hφa], fun x ↦ by simp [hdb, hφb],
    lie_derivation_centroid_op (op := T.dashv) (τ := T.alpha.comp T.beta)
      hidem (comm_alpha_beta_comp hda hdb) (comm_alpha_beta_comp hφa hφb) hdd hφd,
    lie_derivation_centroid_op (op := T.vdash) (τ := T.alpha.comp T.beta)
      hidem (comm_alpha_beta_comp hda hdb) (comm_alpha_beta_comp hφa hφb) hdv hφv,
    lie_derivation_centroid_op (op := T.bot) (τ := T.alpha.comp T.beta)
      hidem (comm_alpha_beta_comp hda hdb) (comm_alpha_beta_comp hφa hφb) hdp hφp⟩

private lemma comp_centroid_op {op : A →ₗ[R] A →ₗ[R] A} {τ φ₁ φ₂ : A →ₗ[R] A}
    (hidem : ∀ z, τ (τ z) = τ z)
    (h1 : ∀ a b, φ₁ (op a b) = op (φ₁ a) (τ b) ∧ φ₁ (op a b) = op (τ a) (φ₁ b))
    (h2 : ∀ a b, φ₂ (op a b) = op (φ₂ a) (τ b) ∧ φ₂ (op a b) = op (τ a) (φ₂ b))
    (x y : A) :
    (φ₁.comp φ₂) (op x y) = op ((φ₁.comp φ₂) x) (τ y) ∧
    (φ₁.comp φ₂) (op x y) = op (τ x) ((φ₁.comp φ₂) y) := by
  simp only [LinearMap.comp_apply]
  exact ⟨by rw [(h2 x y).1, (h1 _ _).1, hidem y], by rw [(h2 x y).2, (h1 _ _).2, hidem x]⟩

/-- Under idempotence `(α ∘ β)² = α ∘ β`, `Γ(T)` is closed under composition. -/
theorem IsLinearCentroid.comp_mem {T : BiHomTrialgebra R A}
    (hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z))
    {φ₁ φ₂ : A →ₗ[R] A} (h₁ : T.IsLinearCentroid φ₁) (h₂ : T.IsLinearCentroid φ₂) :
    T.IsLinearCentroid (φ₁.comp φ₂) := by
  rcases h₁ with ⟨h1a, h1b, h1d, h1v, h1p⟩
  rcases h₂ with ⟨h2a, h2b, h2d, h2v, h2p⟩
  exact ⟨fun x ↦ by simp [h1a, h2a], fun x ↦ by simp [h1b, h2b],
    comp_centroid_op (op := T.dashv) (τ := T.alpha.comp T.beta) hidem h1d h2d,
    comp_centroid_op (op := T.vdash) (τ := T.alpha.comp T.beta) hidem h1v h2v,
    comp_centroid_op (op := T.bot) (τ := T.alpha.comp T.beta) hidem h1p h2p⟩

/-- Under idempotence `(α ∘ β)² = α ∘ β`, `[Γ(T), Γ(T)] ⊆ Γ(T)`. -/
theorem IsLinearCentroid.lie_mem {T : BiHomTrialgebra R A}
    (hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z))
    {φ₁ φ₂ : A →ₗ[R] A} (h₁ : T.IsLinearCentroid φ₁) (h₂ : T.IsLinearCentroid φ₂) :
    T.IsLinearCentroid (φ₁.comp φ₂ - φ₂.comp φ₁) :=
  (T.linearCentroidSubmodule R).sub_mem (h₁.comp_mem hidem h₂) (h₂.comp_mem hidem h₁)

/-- When `α ∘ β = id`, an `α, β`-commuting linear map is a central `αβ`-derivation if and only if
it lies in `Der_{αβ}(T) ∩ Γ(T)`. -/
theorem isCentralAlphaBetaDerivation_iff_mem_derivation_and_linearCentroid
    {T : BiHomTrialgebra R A} (hid : ∀ z : A, T.alpha (T.beta z) = z)
    {ψ : A →ₗ[R] A} (hα : ∀ x : A, T.alpha (ψ x) = ψ (T.alpha x))
    (hβ : ∀ x : A, T.beta (ψ x) = ψ (T.beta x)) :
    T.IsCentralAlphaBetaDerivation ψ ↔
      T.IsAlphaBetaDerivation ψ ∧ T.IsLinearCentroid ψ := by
  simp only [isCentralAlphaBetaDerivation_iff, isAlphaBetaDerivation_iff, isLinearCentroid_iff,
    hid]
  constructor
  · rintro ⟨hZ, hP⟩
    refine ⟨⟨hα, hβ, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩,
      ⟨hα, hβ, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
    · rw [(hP x y).1, (hZ x y).1, (hZ y x).2.1, add_zero]
    · rw [(hP x y).2.1, (hZ x y).2.2.1, (hZ y x).2.2.2.1, add_zero]
    · rw [(hP x y).2.2, (hZ x y).2.2.2.2.1, (hZ y x).2.2.2.2.2, add_zero]
    · rw [(hP x y).1, (hZ x y).1, (hZ y x).2.1]; exact ⟨rfl, rfl⟩
    · rw [(hP x y).2.1, (hZ x y).2.2.1, (hZ y x).2.2.2.1]; exact ⟨rfl, rfl⟩
    · rw [(hP x y).2.2, (hZ x y).2.2.2.2.1, (hZ y x).2.2.2.2.2]; exact ⟨rfl, rfl⟩
  · rintro ⟨⟨_, _, hdd, hdv, hdp⟩, ⟨_, _, hcd, hcv, hcp⟩⟩
    have hzero {op : A →ₗ[R] A →ₗ[R] A}
        (hder : ∀ u v, ψ (op u v) = op (ψ u) v + op u (ψ v))
        (hcent : ∀ u v, ψ (op u v) = op (ψ u) v ∧ ψ (op u v) = op u (ψ v))
        (u v : A) : op (ψ u) v = 0 ∧ op u (ψ v) = 0 := by
      have h1 : op (ψ u) v + op u (ψ v) = op (ψ u) v := (hder u v).symm.trans (hcent u v).1
      have h2 : op (ψ u) v + op u (ψ v) = op u (ψ v) := (hder u v).symm.trans (hcent u v).2
      exact ⟨add_right_cancel (h2.trans (zero_add _).symm),
        add_left_cancel (h1.trans (add_zero _).symm)⟩
    refine ⟨fun x y ↦ ⟨(hzero hdd hcd x y).1, (hzero hdd hcd y x).2,
        (hzero hdv hcv x y).1, (hzero hdv hcv y x).2,
        (hzero hdp hcp x y).1, (hzero hdp hcp y x).2⟩,
      fun x y ↦ ⟨(hcd x y).2.trans (hzero hdd hcd x y).2,
        (hcv x y).2.trans (hzero hdv hcv x y).2,
        (hcp x y).2.trans (hzero hdp hcp x y).2⟩⟩

/-- Under `(α ∘ β)² = α ∘ β`, `d ∘ φ ∈ Γ(T)` if and only if `φ ∘ d ∈ Der_{αβ}(T) ∩ Γ(T)`. -/
theorem comp_mem_linearCentroid_iff_comp_derivation_mem
    {T : BiHomTrialgebra R A}
    (hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z))
    {d φ : A →ₗ[R] A} (hd : T.IsAlphaBetaDerivation d) (hφ : T.IsLinearCentroid φ) :
    T.IsLinearCentroid (d.comp φ) ↔
      T.IsAlphaBetaDerivation (φ.comp d) ∧ T.IsLinearCentroid (φ.comp d) := by
  have hpd : T.IsAlphaBetaDerivation (φ.comp d) := hφ.comp_derivation hidem hd
  have hlie : T.IsLinearCentroid (d.comp φ - φ.comp d) := hφ.lie_derivation_mem hidem hd
  constructor
  · intro hdf
    refine ⟨hpd, ?_⟩
    have heq : φ.comp d = d.comp φ - (d.comp φ - φ.comp d) := by simp
    rw [heq]
    exact (T.linearCentroidSubmodule R).sub_mem hdf hlie
  · rintro ⟨_, hfp⟩
    have heq : d.comp φ = (d.comp φ - φ.comp d) + φ.comp d := by simp
    rw [heq]
    exact (T.linearCentroidSubmodule R).add_mem hlie hfp

/-- Under `(α ∘ β)² = α ∘ β`, `d ∘ φ ∈ Der_{αβ}(T)` if and only if
`[d, φ] ∈ Der_{αβ}(T) ∩ Γ(T)`. -/
theorem comp_mem_derivation_iff_lie_derivation_and_linearCentroid
    {T : BiHomTrialgebra R A}
    (hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z))
    {d φ : A →ₗ[R] A} (hd : T.IsAlphaBetaDerivation d) (hφ : T.IsLinearCentroid φ) :
    T.IsAlphaBetaDerivation (d.comp φ) ↔
      T.IsAlphaBetaDerivation (d.comp φ - φ.comp d) ∧
      T.IsLinearCentroid (d.comp φ - φ.comp d) := by
  have hpd : T.IsAlphaBetaDerivation (φ.comp d) := hφ.comp_derivation hidem hd
  have hlie : T.IsLinearCentroid (d.comp φ - φ.comp d) := hφ.lie_derivation_mem hidem hd
  constructor
  · intro hdf
    exact ⟨(T.derivationSubmodule R).sub_mem hdf hpd, hlie⟩
  · rintro ⟨hld, _⟩
    have heq : d.comp φ = (d.comp φ - φ.comp d) + φ.comp d := by simp
    rw [heq]
    exact (T.derivationSubmodule R).add_mem hld hpd

/-- Under `α ∘ β = id`, `d ∘ φ ∈ Γ(T)` if and only if `φ ∘ d ∈ C(T)`. -/
theorem comp_mem_linearCentroid_iff_comp_isCentral
    {T : BiHomTrialgebra R A} (hid : ∀ z : A, T.alpha (T.beta z) = z)
    {d φ : A →ₗ[R] A} (hd : T.IsAlphaBetaDerivation d) (hφ : T.IsLinearCentroid φ) :
    T.IsLinearCentroid (d.comp φ) ↔ T.IsCentralAlphaBetaDerivation (φ.comp d) := by
  have hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z) :=
    fun z ↦ by simp [hid]
  rw [comp_mem_linearCentroid_iff_comp_derivation_mem hidem hd hφ,
    isCentralAlphaBetaDerivation_iff_mem_derivation_and_linearCentroid hid
      (fun x ↦ by simp [hφ.1, hd.1]) (fun x ↦ by simp [hφ.2.1, hd.2.1])]

/-- Under `α ∘ β = id`, `d ∘ φ ∈ Der_{αβ}(T)` if and only if `[d, φ] ∈ C(T)`. -/
theorem comp_mem_derivation_iff_lie_isCentral
    {T : BiHomTrialgebra R A} (hid : ∀ z : A, T.alpha (T.beta z) = z)
    {d φ : A →ₗ[R] A} (hd : T.IsAlphaBetaDerivation d) (hφ : T.IsLinearCentroid φ) :
    T.IsAlphaBetaDerivation (d.comp φ) ↔ T.IsCentralAlphaBetaDerivation (d.comp φ - φ.comp d) := by
  have hidem : ∀ z : A, T.alpha (T.beta (T.alpha (T.beta z))) = T.alpha (T.beta z) :=
    fun z ↦ by simp [hid]
  rw [comp_mem_derivation_iff_lie_derivation_and_linearCentroid hidem hd hφ,
    isCentralAlphaBetaDerivation_iff_mem_derivation_and_linearCentroid hid
      (fun x ↦ by simp [hd.1, hφ.1]) (fun x ↦ by simp [hd.2.1, hφ.2.1])]

end Identities

end BiHomTrialgebra

/-! ### 3. Coordinate Linear Systems and Isomorphism Invariance -/

namespace BiHomTrialgebraStruct

section CoordinateSystems

variable {R : Type u} [CommRing R] {n : ℕ}

private def mulAB (S : BiHomTrialgebraStruct R n) : Matrix (Fin n) (Fin n) R :=
  S.alphaMat * S.betaMat

/-- Equation index for the `αβ`-derivation linear system (`Fin 2 × Fin n × Fin n` for commutation
with `α, β`, and `Fin 3 × Fin n × Fin n × Fin n` for Leibniz on `⊣, ⊢, ⊥`). -/
abbrev DerEqIdx (n : ℕ) : Type :=
  (Fin 2 × Fin n × Fin n) ⊕ (Fin 3 × Fin n × Fin n × Fin n)

/-- Coefficient matrix of the homogeneous linear system cutting out `αβ`-derivations of
`S.toBiHomTrialgebra hS` on flattened matrix entries `(r, c) ↦ D_{r,c}`
(`d(e_c) = ∑ r, D_{r,c} e_r`). -/
def derivationSystemMatrix (S : BiHomTrialgebraStruct R n) :
    Matrix (DerEqIdx n) (Fin n × Fin n) R :=
  Matrix.of fun eqIdx rc ↦
    let r := rc.1
    let c := rc.2
    let ab := S.alphaMat * S.betaMat
    match eqIdx with
    | Sum.inl (t, k, j) =>
      let M := if t = 0 then S.alphaMat else S.betaMat
      (if j = c then M k r else 0) - (if k = r then M c j else 0)
    | Sum.inr (opIdx, i, j, k) =>
      let C := if opIdx = 0 then S.dashvConst else if opIdx = 1 then S.vdashConst else S.botConst
      (if k = r then C i j c else 0) -
      (if i = c then ∑ q : Fin n, ab q j * C r q k else 0) -
      (if j = c then ∑ q : Fin n, ab q i * C q r k else 0)

@[simp, grind =]
theorem derivationSystemMatrix_inl (S : BiHomTrialgebraStruct R n) (t : Fin 2)
    (k j r c : Fin n) :
    S.derivationSystemMatrix (Sum.inl (t, k, j)) (r, c) =
      (if j = c then (if t = 0 then S.alphaMat else S.betaMat) k r else 0) -
      (if k = r then (if t = 0 then S.alphaMat else S.betaMat) c j else 0) :=
  (rfl)

@[simp, grind =]
theorem derivationSystemMatrix_inr (S : BiHomTrialgebraStruct R n) (opIdx : Fin 3)
    (i j k r c : Fin n) :
    S.derivationSystemMatrix (Sum.inr (opIdx, i, j, k)) (r, c) =
      (if k = r then
          (if opIdx = 0 then S.dashvConst else if opIdx = 1 then S.vdashConst else S.botConst) i j c
        else 0) -
      (if i = c then ∑ q : Fin n, (S.alphaMat * S.betaMat) q j *
          (if opIdx = 0 then S.dashvConst else if opIdx = 1 then S.vdashConst else S.botConst) r q k
        else 0) -
      (if j = c then ∑ q : Fin n, (S.alphaMat * S.betaMat) q i *
          (if opIdx = 0 then S.dashvConst else if opIdx = 1 then S.vdashConst else S.botConst) q r k
        else 0) :=
  (rfl)

private lemma mulVec_comm_iff (M : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin n) (Fin n) R) :
    (∀ x : Fin n → R, M.mulVec (D.mulVec x) = D.mulVec (M.mulVec x)) ↔
      ∀ k j : Fin n,
        ∑ r : Fin n, (M k r * D r j - D k r * M r j) = 0 := by
  constructor
  · intro h k j
    have hk := congrFun (h (Pi.single j 1)) k
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    have hk' : ∑ r : Fin n, M k r * D r j = ∑ r : Fin n, D k r * M r j := by
      simpa only [dotProduct, Matrix.mulVec] using hk
    rw [Finset.sum_sub_distrib, hk', sub_self]
  · intro h x
    ext k
    have hpi (u : Fin n → R) : u = ∑ j : Fin n, u j • Pi.single (M := fun _ ↦ R) j 1 := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hpi x]
    conv_rhs => rw [hpi x]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hj := h k j
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hj
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hj

private lemma mulVec_derivation_op_iff (C : Fin n → Fin n → Fin n → R)
    (ab : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin n) (Fin n) R) :
    (∀ x y : Fin n → R,
      D.mulVec (bilinOfConst C x y) =
        bilinOfConst C (D.mulVec x) (ab.mulVec y) +
          bilinOfConst C (ab.mulVec x) (D.mulVec y)) ↔
      ∀ i j k : Fin n,
        (∑ c : Fin n, D k c * C i j c) -
          (∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k) -
          (∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k) = 0 := by
  constructor
  · intro h i j k
    have hk := congrFun (h (Pi.single i 1) (Pi.single j 1)) k
    simp only [Pi.add_apply] at hk
    have hL : D.mulVec (bilinOfConst C (Pi.single i 1) (Pi.single j 1)) k =
        ∑ c : Fin n, D k c * C i j c := by
      simp [Matrix.mulVec, dotProduct, bilinOfConst_apply, Pi.single_apply]
    have hR1 : bilinOfConst C (D.mulVec (Pi.single i 1)) (ab.mulVec (Pi.single j 1)) k =
        ∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k := by
      simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hR2 : bilinOfConst C (ab.mulVec (Pi.single i 1)) (D.mulVec (Pi.single j 1)) k =
        ∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k := by
      simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hL, hR1, hR2] at hk
    rw [hk]; ring
  · intro h x y
    have hpi (u : Fin n → R) : u = ∑ i : Fin n, u i • Pi.single (M := fun _ ↦ R) i 1 := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hpi x, hpi y]
    conv_rhs => rw [hpi x, hpi y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec_sum,
      Matrix.mulVec_smul]
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    have hmul (a b c : R) : a * b + a * c = a * (b + c) := (mul_add a b c).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul (y j), ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul (x i)]
    congr 1
    have h0 := h i j k
    rw [sub_eq_zero, sub_eq_iff_eq_add] at h0
    have hL : D.mulVec (bilinOfConst C (Pi.single i 1) (Pi.single j 1)) k =
        ∑ c : Fin n, D k c * C i j c := by
      simp [Matrix.mulVec, dotProduct, bilinOfConst_apply, Pi.single_apply]
    have hR1 : bilinOfConst C (D.mulVec (Pi.single i 1)) (ab.mulVec (Pi.single j 1)) k =
        ∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k := by
      simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hR2 : bilinOfConst C (ab.mulVec (Pi.single i 1)) (D.mulVec (Pi.single j 1)) k =
        ∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k := by
      simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hL, hR1, hR2, h0, add_comm]

private lemma sum_comm_row (M D : Matrix (Fin n) (Fin n) R) (k j : Fin n) :
    (∑ r : Fin n, ∑ c : Fin n,
      ((if j = c then M k r else 0) - (if k = r then M c j else 0)) * D r c) =
      ∑ r : Fin n, (M k r * D r j - D k r * M r j) := by
  have h1 : (∑ r : Fin n, ∑ c : Fin n, (if j = c then M k r else 0) * D r c) =
      ∑ r : Fin n, M k r * D r j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ r : Fin n, ∑ c : Fin n, (if k = r then M c j else 0) * D r c) =
      ∑ c : Fin n, D k c * M c j := by
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  simp only [sub_mul, Finset.sum_sub_distrib, h1, h2]

private lemma sum_ite_row_eq (f : Fin n → R) (D : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    (∑ r : Fin n, ∑ c : Fin n, (if k = r then f c else 0) * D r c) = ∑ c : Fin n, D k c * f c := by
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

private lemma sum_ite_col_eq (f : Fin n → R) (D : Matrix (Fin n) (Fin n) R) (idx : Fin n) :
    (∑ r : Fin n, ∑ c : Fin n, (if idx = c then f r else 0) * D r c) =
      ∑ r : Fin n, D r idx * f r := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma sum_der_op_row (C : Fin n → Fin n → Fin n → R) (ab D : Matrix (Fin n) (Fin n) R)
    (i j k : Fin n) :
    (∑ r : Fin n, ∑ c : Fin n,
      ((if k = r then C i j c else 0) -
        (if i = c then ∑ q : Fin n, ab q j * C r q k else 0) -
        (if j = c then ∑ q : Fin n, ab q i * C q r k else 0)) * D r c) =
      (∑ c : Fin n, D k c * C i j c) -
        (∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k) -
        (∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k) := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_row_eq, sum_ite_col_eq]

/-- A matrix `D` defines an `αβ`-derivation of `S.toBiHomTrialgebra hS` if and only if its
flattened vector `(r, c) ↦ D r c` lies in `LinearMap.ker S.derivationSystemMatrix.mulVecLin`. -/
theorem toLin'_mem_derivationSubmodule_iff (S : BiHomTrialgebraStruct R n)
    (hS : S.IsBiHomTrialgebra) (D : Matrix (Fin n) (Fin n) R) :
    Matrix.toLin' D ∈ (S.toBiHomTrialgebra hS).derivationSubmodule R ↔
      (fun rc : Fin n × Fin n ↦ D rc.1 rc.2) ∈
        LinearMap.ker S.derivationSystemMatrix.mulVecLin := by
  rw [BiHomTrialgebra.mem_derivationSubmodule_iff, BiHomTrialgebra.isAlphaBetaDerivation_iff,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have h1 := mulVec_comm_iff S.alphaMat D
  have h2 := mulVec_comm_iff S.betaMat D
  have hd := mulVec_derivation_op_iff S.dashvConst (S.alphaMat * S.betaMat) D
  have hv := mulVec_derivation_op_iff S.vdashConst (S.alphaMat * S.betaMat) D
  have hb := mulVec_derivation_op_iff S.botConst (S.alphaMat * S.betaMat) D
  simp only [BiHomTrialgebraStruct.toBiHomTrialgebra_alpha,
    BiHomTrialgebraStruct.toBiHomTrialgebra_beta,
    BiHomTrialgebraStruct.toBiHomTrialgebra_dashv,
    BiHomTrialgebraStruct.toBiHomTrialgebra_vdash,
    BiHomTrialgebraStruct.toBiHomTrialgebra_bot,
    Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec] at h1 h2 hd hv hb ⊢
  constructor
  · rintro ⟨ha, hbt, hda, hva, hba⟩
    ext eqIdx
    rcases eqIdx with ⟨t, k, j⟩ | ⟨opIdx, i, j, k⟩
    · fin_cases t
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inl,
          sum_comm_row] using h1.mp ha k j
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inl,
          sum_comm_row] using h2.mp hbt k j
    · fin_cases opIdx
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inr,
          sum_der_op_row] using hd.mp hda i j k
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inr,
          sum_der_op_row] using hv.mp hva i j k
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inr,
          sum_der_op_row] using hb.mp hba i j k
  · intro hker
    have hsys (eqIdx : DerEqIdx n) :
        (S.derivationSystemMatrix.mulVec fun rc : Fin n × Fin n ↦ D rc.1 rc.2) eqIdx = 0 :=
      congrFun hker eqIdx
    refine ⟨h1.mpr fun k j ↦ ?_, h2.mpr fun k j ↦ ?_, hd.mpr fun i j k ↦ ?_,
      hv.mpr fun i j k ↦ ?_, hb.mpr fun i j k ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inl,
        sum_comm_row] using hsys (Sum.inl (0, k, j))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inl,
        sum_comm_row] using hsys (Sum.inl (1, k, j))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inr,
        sum_der_op_row] using hsys (Sum.inr (0, i, j, k))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inr,
        sum_der_op_row] using hsys (Sum.inr (1, i, j, k))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationSystemMatrix_inr,
        sum_der_op_row] using hsys (Sum.inr (2, i, j, k))

/-- Canonical `R`-linear equivalence identifying the derivation submodule of
`S.toBiHomTrialgebra hS` with the kernel of `S.derivationSystemMatrix`. -/
def derivationEquivKer (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    ↥((S.toBiHomTrialgebra hS).derivationSubmodule R) ≃ₗ[R]
      LinearMap.ker S.derivationSystemMatrix.mulVecLin := by
  let eMat : Module.End R (Fin n → R) ≃ₗ[R] (Fin n × Fin n → R) :=
    LinearMap.toMatrix'.trans
      { toFun := fun M rc ↦ M rc.1 rc.2
        invFun := fun v ↦ Matrix.of fun r c ↦ v (r, c)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hmem (d : Module.End R (Fin n → R)) :
      d ∈ (S.toBiHomTrialgebra hS).derivationSubmodule R ↔
        eMat d ∈ LinearMap.ker S.derivationSystemMatrix.mulVecLin := by
    let D : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' d
    have hd : Matrix.toLin' D = d := by simp [D]
    have heD : eMat d = fun rc : Fin n × Fin n ↦ D rc.1 rc.2 := rfl
    rw [heD, ← toLin'_mem_derivationSubmodule_iff S hS D, hd]
  exact
    { toFun := fun d ↦ ⟨eMat d.1, (hmem d.1).mp d.2⟩
      invFun := fun v ↦ ⟨eMat.symm v.1, (hmem (eMat.symm v.1)).mpr (by simp [v.2])⟩
      left_inv := fun d ↦ Subtype.ext (eMat.symm_apply_apply d.1)
      right_inv := fun v ↦ Subtype.ext (eMat.apply_symm_apply v.1)
      map_add' := fun _ _ ↦ Subtype.ext (eMat.map_add _ _)
      map_smul' := fun r d ↦ Subtype.ext (eMat.map_smul r d.1) }

/-- Equation index for the linear centroid system (`Fin 2 × Fin n × Fin n` for commutation with
`α, β`, and `Fin 6 × Fin n × Fin n × Fin n` for the two centroid identities on `⊣, ⊢, ⊥`). -/
abbrev LinCentEqIdx (n : ℕ) : Type :=
  (Fin 2 × Fin n × Fin n) ⊕ (Fin 6 × Fin n × Fin n × Fin n)

/-- Coefficient matrix of the homogeneous linear system cutting out `Γ(S.toBiHomTrialgebra hS)`. -/
def linearCentroidSystemMatrix (S : BiHomTrialgebraStruct R n) :
    Matrix (LinCentEqIdx n) (Fin n × Fin n) R :=
  Matrix.of fun eqIdx rc ↦
    let r := rc.1
    let c := rc.2
    let ab := S.alphaMat * S.betaMat
    match eqIdx with
    | Sum.inl (t, k, j) =>
      let M := if t = 0 then S.alphaMat else S.betaMat
      (if j = c then M k r else 0) - (if k = r then M c j else 0)
    | Sum.inr (tag, i, j, k) =>
      let C :=
        if tag.val < 2 then S.dashvConst else if tag.val < 4 then S.vdashConst else S.botConst
      if tag.val % 2 = 0 then
        (if k = r then C i j c else 0) - (if i = c then ∑ q : Fin n, ab q j * C r q k else 0)
      else
        (if k = r then C i j c else 0) - (if j = c then ∑ q : Fin n, ab q i * C q r k else 0)

@[simp, grind =]
theorem linearCentroidSystemMatrix_inl (S : BiHomTrialgebraStruct R n) (t : Fin 2)
    (k j r c : Fin n) :
    S.linearCentroidSystemMatrix (Sum.inl (t, k, j)) (r, c) =
      (if j = c then (if t = 0 then S.alphaMat else S.betaMat) k r else 0) -
      (if k = r then (if t = 0 then S.alphaMat else S.betaMat) c j else 0) :=
  (rfl)

@[simp, grind =]
theorem linearCentroidSystemMatrix_inr (S : BiHomTrialgebraStruct R n) (tag : Fin 6)
    (i j k r c : Fin n) :
    S.linearCentroidSystemMatrix (Sum.inr (tag, i, j, k)) (r, c) =
      (if tag.val % 2 = 0 then
        (if k = r then
          (if tag.val < 2 then S.dashvConst else if tag.val < 4 then S.vdashConst else S.botConst)
            i j c else 0) -
        (if i = c then ∑ q : Fin n, (S.alphaMat * S.betaMat) q j *
          (if tag.val < 2 then S.dashvConst else if tag.val < 4 then S.vdashConst else S.botConst)
            r q k else 0)
      else
        (if k = r then
          (if tag.val < 2 then S.dashvConst else if tag.val < 4 then S.vdashConst else S.botConst)
            i j c else 0) -
        (if j = c then ∑ q : Fin n, (S.alphaMat * S.betaMat) q i *
          (if tag.val < 2 then S.dashvConst else if tag.val < 4 then S.vdashConst else S.botConst)
            q r k else 0)) :=
  (rfl)

private lemma mulVec_centroid_op_iff (C : Fin n → Fin n → Fin n → R)
    (ab : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin n) (Fin n) R) :
    (∀ x y : Fin n → R,
      D.mulVec (bilinOfConst C x y) = bilinOfConst C (D.mulVec x) (ab.mulVec y) ∧
      D.mulVec (bilinOfConst C x y) = bilinOfConst C (ab.mulVec x) (D.mulVec y)) ↔
      (∀ i j k : Fin n,
        (∑ c : Fin n, D k c * C i j c) -
          (∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k) = 0) ∧
      (∀ i j k : Fin n,
        (∑ c : Fin n, D k c * C i j c) -
          (∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k) = 0) := by
  have hpi (u : Fin n → R) : u = ∑ i : Fin n, u i • Pi.single (M := fun _ ↦ R) i 1 := by
    ext m; simp [Pi.single_apply]
  constructor
  · intro h
    constructor <;> intro i j k
    · have hk := congrFun (h (Pi.single i 1) (Pi.single j 1)).1 k
      have hL : D.mulVec (bilinOfConst C (Pi.single i 1) (Pi.single j 1)) k =
          ∑ c : Fin n, D k c * C i j c := by
        simp [Matrix.mulVec, dotProduct, bilinOfConst_apply, Pi.single_apply]
      have hR1 : bilinOfConst C (D.mulVec (Pi.single i 1)) (ab.mulVec (Pi.single j 1)) k =
          ∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k := by
        simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hL, hR1] at hk
      rw [hk, sub_self]
    · have hk := congrFun (h (Pi.single i 1) (Pi.single j 1)).2 k
      have hL : D.mulVec (bilinOfConst C (Pi.single i 1) (Pi.single j 1)) k =
          ∑ c : Fin n, D k c * C i j c := by
        simp [Matrix.mulVec, dotProduct, bilinOfConst_apply, Pi.single_apply]
      have hR2 : bilinOfConst C (ab.mulVec (Pi.single i 1)) (D.mulVec (Pi.single j 1)) k =
          ∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k := by
        simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hL, hR2] at hk
      rw [hk, sub_self]
  · rintro ⟨h1, h2⟩ x y
    constructor
    · conv_lhs => rw [hpi x, hpi y]
      conv_rhs => rw [hpi x, hpi y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec_sum,
        Matrix.mulVec_smul]
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hR1 : bilinOfConst C (D.mulVec (Pi.single i 1)) (ab.mulVec (Pi.single j 1)) k =
          ∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k := by
        simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      have hL : D.mulVec (bilinOfConst C (Pi.single i 1) (Pi.single j 1)) k =
          ∑ c : Fin n, D k c * C i j c := by
        simp [Matrix.mulVec, dotProduct, bilinOfConst_apply, Pi.single_apply]
      rw [hL, hR1, sub_eq_zero.mp (h1 i j k)]
    · conv_lhs => rw [hpi x, hpi y]
      conv_rhs => rw [hpi x, hpi y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec_sum,
        Matrix.mulVec_smul]
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hR2 : bilinOfConst C (ab.mulVec (Pi.single i 1)) (D.mulVec (Pi.single j 1)) k =
          ∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k := by
        simp only [bilinOfConst_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      have hL : D.mulVec (bilinOfConst C (Pi.single i 1) (Pi.single j 1)) k =
          ∑ c : Fin n, D k c * C i j c := by
        simp [Matrix.mulVec, dotProduct, bilinOfConst_apply, Pi.single_apply]
      rw [hL, hR2, sub_eq_zero.mp (h2 i j k)]

private lemma sum_cent_op_row_left (C : Fin n → Fin n → Fin n → R) (ab D : Matrix (Fin n) (Fin n) R)
    (i j k : Fin n) :
    (∑ r : Fin n, ∑ c : Fin n,
      ((if k = r then C i j c else 0) -
        (if i = c then ∑ q : Fin n, ab q j * C r q k else 0)) * D r c) =
      (∑ c : Fin n, D k c * C i j c) -
        (∑ r : Fin n, D r i * ∑ q : Fin n, ab q j * C r q k) := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_row_eq, sum_ite_col_eq]

private lemma sum_cent_op_row_right (C : Fin n → Fin n → Fin n → R)
    (ab D : Matrix (Fin n) (Fin n) R) (i j k : Fin n) :
    (∑ r : Fin n, ∑ c : Fin n,
      ((if k = r then C i j c else 0) -
        (if j = c then ∑ q : Fin n, ab q i * C q r k else 0)) * D r c) =
      (∑ c : Fin n, D k c * C i j c) -
        (∑ r : Fin n, D r j * ∑ q : Fin n, ab q i * C q r k) := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_row_eq, sum_ite_col_eq]

/-- A matrix `D` lies in the linear centroid of `S.toBiHomTrialgebra hS` if and only if its
flattened vector `(r, c) ↦ D r c` lies in `LinearMap.ker S.linearCentroidSystemMatrix.mulVecLin`. -/
theorem toLin'_mem_linearCentroidSubmodule_iff (S : BiHomTrialgebraStruct R n)
    (hS : S.IsBiHomTrialgebra) (D : Matrix (Fin n) (Fin n) R) :
    Matrix.toLin' D ∈ (S.toBiHomTrialgebra hS).linearCentroidSubmodule R ↔
      (fun rc : Fin n × Fin n ↦ D rc.1 rc.2) ∈
        LinearMap.ker S.linearCentroidSystemMatrix.mulVecLin := by
  rw [BiHomTrialgebra.mem_linearCentroidSubmodule_iff, BiHomTrialgebra.isLinearCentroid_iff,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have h1 := mulVec_comm_iff S.alphaMat D
  have h2 := mulVec_comm_iff S.betaMat D
  have hd := mulVec_centroid_op_iff S.dashvConst (S.alphaMat * S.betaMat) D
  have hv := mulVec_centroid_op_iff S.vdashConst (S.alphaMat * S.betaMat) D
  have hb := mulVec_centroid_op_iff S.botConst (S.alphaMat * S.betaMat) D
  simp only [BiHomTrialgebraStruct.toBiHomTrialgebra_alpha,
    BiHomTrialgebraStruct.toBiHomTrialgebra_beta,
    BiHomTrialgebraStruct.toBiHomTrialgebra_dashv,
    BiHomTrialgebraStruct.toBiHomTrialgebra_vdash,
    BiHomTrialgebraStruct.toBiHomTrialgebra_bot,
    Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec] at h1 h2 hd hv hb ⊢
  constructor
  · rintro ⟨ha, hbt, hda, hva, hba⟩
    ext eqIdx
    rcases eqIdx with ⟨t, k, j⟩ | ⟨tag, i, j, k⟩
    · fin_cases t
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inl, sum_comm_row] using h1.mp ha k j
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inl, sum_comm_row] using h2.mp hbt k j
    · fin_cases tag
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inr, sum_cent_op_row_left] using (hd.mp hda).1 i j k
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inr, sum_cent_op_row_right] using (hd.mp hda).2 i j k
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inr, sum_cent_op_row_left] using (hv.mp hva).1 i j k
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inr, sum_cent_op_row_right] using (hv.mp hva).2 i j k
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inr, sum_cent_op_row_left] using (hb.mp hba).1 i j k
      · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          linearCentroidSystemMatrix_inr, sum_cent_op_row_right] using (hb.mp hba).2 i j k
  · intro hker
    have hsys (eqIdx : LinCentEqIdx n) :
        (S.linearCentroidSystemMatrix.mulVec fun rc : Fin n × Fin n ↦ D rc.1 rc.2) eqIdx = 0 :=
      congrFun hker eqIdx
    refine ⟨h1.mpr fun k j ↦ ?_, h2.mpr fun k j ↦ ?_,
      hd.mpr ⟨fun i j k ↦ ?_, fun i j k ↦ ?_⟩,
      hv.mpr ⟨fun i j k ↦ ?_, fun i j k ↦ ?_⟩,
      hb.mpr ⟨fun i j k ↦ ?_, fun i j k ↦ ?_⟩⟩
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inl, sum_comm_row] using hsys (Sum.inl (0, k, j))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inl, sum_comm_row] using hsys (Sum.inl (1, k, j))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inr, sum_cent_op_row_left] using hsys (Sum.inr (0, i, j, k))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inr, sum_cent_op_row_right] using hsys (Sum.inr (1, i, j, k))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inr, sum_cent_op_row_left] using hsys (Sum.inr (2, i, j, k))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inr, sum_cent_op_row_right] using hsys (Sum.inr (3, i, j, k))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inr, sum_cent_op_row_left] using hsys (Sum.inr (4, i, j, k))
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        linearCentroidSystemMatrix_inr, sum_cent_op_row_right] using hsys (Sum.inr (5, i, j, k))

/-- Canonical `R`-linear equivalence identifying the linear centroid submodule of
`S.toBiHomTrialgebra hS` with the kernel of `S.linearCentroidSystemMatrix`. -/
def linearCentroidEquivKer (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    ↥((S.toBiHomTrialgebra hS).linearCentroidSubmodule R) ≃ₗ[R]
      LinearMap.ker S.linearCentroidSystemMatrix.mulVecLin := by
  let eMat : Module.End R (Fin n → R) ≃ₗ[R] (Fin n × Fin n → R) :=
    LinearMap.toMatrix'.trans
      { toFun := fun M rc ↦ M rc.1 rc.2
        invFun := fun v ↦ Matrix.of fun r c ↦ v (r, c)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hmem (φ : Module.End R (Fin n → R)) :
      φ ∈ (S.toBiHomTrialgebra hS).linearCentroidSubmodule R ↔
        eMat φ ∈ LinearMap.ker S.linearCentroidSystemMatrix.mulVecLin := by
    let D : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' φ
    have hd : Matrix.toLin' D = φ := by simp [D]
    have heD : eMat φ = fun rc : Fin n × Fin n ↦ D rc.1 rc.2 := rfl
    rw [heD, ← toLin'_mem_linearCentroidSubmodule_iff S hS D, hd]
  exact
    { toFun := fun φ ↦ ⟨eMat φ.1, (hmem φ.1).mp φ.2⟩
      invFun := fun v ↦ ⟨eMat.symm v.1, (hmem (eMat.symm v.1)).mpr (by simp [v.2])⟩
      left_inv := fun φ ↦ Subtype.ext (eMat.symm_apply_apply φ.1)
      right_inv := fun v ↦ Subtype.ext (eMat.apply_symm_apply v.1)
      map_add' := fun _ _ ↦ Subtype.ext (eMat.map_add _ _)
      map_smul' := fun r φ ↦ Subtype.ext (eMat.map_smul r φ.1) }

end CoordinateSystems

end BiHomTrialgebraStruct

/-! ### 4. Isomorphism Invariance of Derivation and Linear Centroid Submodules -/

namespace BiHomTrialgebraEquiv

section SubmoduleEquiv

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]
variable {T₁ : BiHomTrialgebra R A} {T₂ : BiHomTrialgebra R B}

private lemma conj_derivation {e : BiHomTrialgebraEquiv T₁ T₂} {d : Module.End R A}
    (hd : T₁.IsAlphaBetaDerivation d) :
    T₂.IsAlphaBetaDerivation (e.toLinearEquiv.conj d) := by
  rcases hd with ⟨ha, hb, hda, hva, hba⟩
  have hcoe (u : A) : e.toLinearEquiv u = e u := e.coe_toLinearEquiv u
  have hsymm (v : B) : e.toLinearEquiv.symm v = e.symm v := e.coe_toLinearEquiv_symm v
  have hse (u : A) : e.symm (e u) = u := e.symm_apply_apply u
  have hes (v : B) : e (e.symm v) = v := e.apply_symm_apply v
  have hsymm_alpha (v : B) : T₁.alpha (e.symm v) = e.symm (T₂.alpha v) := by
    rw [← hse (T₁.alpha (e.symm v)), e.map_alpha (e.symm v), hes]
  have hsymm_beta (v : B) : T₁.beta (e.symm v) = e.symm (T₂.beta v) := by
    rw [← hse (T₁.beta (e.symm v)), e.map_beta (e.symm v), hes]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    rw [← e.map_alpha, ha, hsymm_alpha]
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    rw [← e.map_beta, hb, hsymm_beta]
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    have h := congrArg e (hda (e.symm x) (e.symm y))
    simpa [← e.map_dashv, e.map_alpha, e.map_beta, hse] using h
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    have h := congrArg e (hva (e.symm x) (e.symm y))
    simpa [← e.map_vdash, e.map_alpha, e.map_beta, hse] using h
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    have h := congrArg e (hba (e.symm x) (e.symm y))
    simpa [← e.map_bot, e.map_alpha, e.map_beta, hse] using h

private lemma conj_linearCentroid {e : BiHomTrialgebraEquiv T₁ T₂} {φ : Module.End R A}
    (hφ : T₁.IsLinearCentroid φ) :
    T₂.IsLinearCentroid (e.toLinearEquiv.conj φ) := by
  rcases hφ with ⟨ha, hb, hda, hva, hba⟩
  have hcoe (u : A) : e.toLinearEquiv u = e u := e.coe_toLinearEquiv u
  have hsymm (v : B) : e.toLinearEquiv.symm v = e.symm v := e.coe_toLinearEquiv_symm v
  have hse (u : A) : e.symm (e u) = u := e.symm_apply_apply u
  have hes (v : B) : e (e.symm v) = v := e.apply_symm_apply v
  have hsymm_alpha (v : B) : T₁.alpha (e.symm v) = e.symm (T₂.alpha v) := by
    rw [← hse (T₁.alpha (e.symm v)), e.map_alpha (e.symm v), hes]
  have hsymm_beta (v : B) : T₁.beta (e.symm v) = e.symm (T₂.beta v) := by
    rw [← hse (T₁.beta (e.symm v)), e.map_beta (e.symm v), hes]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    rw [← e.map_alpha, ha, hsymm_alpha]
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    rw [← e.map_beta, hb, hsymm_beta]
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    have h1 := congrArg e (hda (e.symm x) (e.symm y)).1
    have h2 := congrArg e (hda (e.symm x) (e.symm y)).2
    exact ⟨by simpa [← e.map_dashv, e.map_alpha, e.map_beta, hse] using h1,
      by simpa [← e.map_dashv, e.map_alpha, e.map_beta, hse] using h2⟩
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    have h1 := congrArg e (hva (e.symm x) (e.symm y)).1
    have h2 := congrArg e (hva (e.symm x) (e.symm y)).2
    exact ⟨by simpa [← e.map_vdash, e.map_alpha, e.map_beta, hse] using h1,
      by simpa [← e.map_vdash, e.map_alpha, e.map_beta, hse] using h2⟩
  · simp only [LinearEquiv.conj_apply_apply, hcoe, hsymm]
    have h1 := congrArg e (hba (e.symm x) (e.symm y)).1
    have h2 := congrArg e (hba (e.symm x) (e.symm y)).2
    exact ⟨by simpa [← e.map_bot, e.map_alpha, e.map_beta, hse] using h1,
      by simpa [← e.map_bot, e.map_alpha, e.map_beta, hse] using h2⟩

private lemma symm_symm_apply (e : BiHomTrialgebraEquiv T₁ T₂) (x : A) :
    e.symm.symm x = e x :=
  EquivLike.injective e.symm ((e.symm.apply_symm_apply x).trans (e.symm_apply_apply x).symm)

/-- Conjugation by an isomorphism `e : T₁ ≃ₜ T₂` induces an `R`-linear equivalence between the
`αβ`-derivation submodules of `T₁` and `T₂`. -/
def derivationSubmoduleEquiv (e : BiHomTrialgebraEquiv T₁ T₂) :
    ↥(T₁.derivationSubmodule R) ≃ₗ[R] ↥(T₂.derivationSubmodule R) where
  toFun d := ⟨e.toLinearEquiv.conj d.1, conj_derivation d.2⟩
  invFun d := ⟨e.symm.toLinearEquiv.conj d.1, conj_derivation (e := e.symm) d.2⟩
  left_inv d := Subtype.ext (LinearMap.ext fun x ↦ by
    simp only [LinearEquiv.conj_apply_apply, coe_toLinearEquiv, coe_toLinearEquiv_symm,
      symm_symm_apply, symm_apply_apply])
  right_inv d := Subtype.ext (LinearMap.ext fun y ↦ by
    simp only [LinearEquiv.conj_apply_apply, coe_toLinearEquiv, coe_toLinearEquiv_symm,
      symm_symm_apply, apply_symm_apply])
  map_add' _ _ := Subtype.ext (map_add e.toLinearEquiv.conj _ _)
  map_smul' _ _ := Subtype.ext (map_smul e.toLinearEquiv.conj _ _)

/-- Conjugation by an isomorphism `e : T₁ ≃ₜ T₂` induces an `R`-linear equivalence between the
linear centroid submodules of `T₁` and `T₂`. -/
def linearCentroidSubmoduleEquiv (e : BiHomTrialgebraEquiv T₁ T₂) :
    ↥(T₁.linearCentroidSubmodule R) ≃ₗ[R] ↥(T₂.linearCentroidSubmodule R) where
  toFun φ := ⟨e.toLinearEquiv.conj φ.1, conj_linearCentroid φ.2⟩
  invFun φ := ⟨e.symm.toLinearEquiv.conj φ.1, conj_linearCentroid (e := e.symm) φ.2⟩
  left_inv φ := Subtype.ext (LinearMap.ext fun x ↦ by
    simp only [LinearEquiv.conj_apply_apply, coe_toLinearEquiv, coe_toLinearEquiv_symm,
      symm_symm_apply, symm_apply_apply])
  right_inv φ := Subtype.ext (LinearMap.ext fun y ↦ by
    simp only [LinearEquiv.conj_apply_apply, coe_toLinearEquiv, coe_toLinearEquiv_symm,
      symm_symm_apply, apply_symm_apply])
  map_add' _ _ := Subtype.ext (map_add e.toLinearEquiv.conj _ _)
  map_smul' _ _ := Subtype.ext (map_smul e.toLinearEquiv.conj _ _)

end SubmoduleEquiv

section FinrankInvariance

variable {K : Type u} [Field K]
variable {A : Type v} [AddCommGroup A] [Module K A]
variable {B : Type w} [AddCommGroup B] [Module K B]
variable {T₁ : BiHomTrialgebra K A} {T₂ : BiHomTrialgebra K B}

/-- Dimension of the `αβ`-derivation submodule is an isomorphism invariant. -/
theorem finrank_derivation_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K ↥(T₁.derivationSubmodule K) =
      Module.finrank K ↥(T₂.derivationSubmodule K) :=
  (e.derivationSubmoduleEquiv).finrank_eq

/-- Dimension of the linear centroid submodule is an isomorphism invariant. -/
theorem finrank_linearCentroid_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K ↥(T₁.linearCentroidSubmodule K) =
      Module.finrank K ↥(T₂.linearCentroidSubmodule K) :=
  (e.linearCentroidSubmoduleEquiv).finrank_eq

end FinrankInvariance

end BiHomTrialgebraEquiv

end PaperLib
