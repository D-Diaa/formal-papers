module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Branching Multiplicity-One Bounds and Bessel Stage Reduction

Concrete linear-algebraic and representation-theoretic formalization of continuous and admissible
unitary branching multiplicity-one bounds, Gelfand-Kazhdan anti-involution criteria, inductive
and inductive odd-codimension Bessel stage reduction:

1. Subgroup-invariant and character-twisted Bessel branching submodules and contragredient duality.
2. Gelfand-Kazhdan bi-invariant convolution commutativity, diagonal conjugation equivalence, and
   universal dimension-at-most-one bounds over arbitrary groups.
3. Odd-codimension Fourier-Jacobi / Bessel stage-reduction injections and inductive bounds.
4. Closed symmetric-group realizations and sharpness counterexamples.
-/

open scoped BigOperators

@[expose] public section

namespace RepresentationTheory.RealReductive.UnitaryBranchingBound

/-! ### 1. Subgroup-Invariant and Twisted Bilinear Branching Submodules -/

section BranchingForms

variable {K G H V₁ V₀ : Type*} [CommRing K] [Group G] [Group H]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]

/-- A bilinear form `B : V₁ →ₗ[K] V₀ →ₗ[K] K` is `H`-invariant along `ι : H →* G` for `ρ₁` and
`ρ₀` if simultaneous action by `(ι h, h)` preserves `B`. -/
def IsBranchingForm (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀)
    (B : V₁ →ₗ[K] V₀ →ₗ[K] K) : Prop :=
  ∀ (h : H) (v₁ : V₁) (v₀ : V₀), B (ρ₁ (ι h) v₁) (ρ₀ h v₀) = B v₁ v₀

/-- The zero bilinear form is an invariant branching form. -/
@[scoped simp]
theorem isBranchingForm_zero (ι : H →* G) (ρ₁ : G →* Module.End K V₁)
    (ρ₀ : H →* Module.End K V₀) : IsBranchingForm ι ρ₁ ρ₀ 0 := fun _ _ _ => by simp

/-- Invariant branching forms are closed under addition. -/
theorem isBranchingForm_add {ι : H →* G} {ρ₁ : G →* Module.End K V₁}
    {ρ₀ : H →* Module.End K V₀} {B₁ B₂ : V₁ →ₗ[K] V₀ →ₗ[K] K}
    (hB₁ : IsBranchingForm ι ρ₁ ρ₀ B₁) (hB₂ : IsBranchingForm ι ρ₁ ρ₀ B₂) :
    IsBranchingForm ι ρ₁ ρ₀ (B₁ + B₂) := fun h v₁ v₀ => by simp [hB₁ h v₁ v₀, hB₂ h v₁ v₀]

/-- Invariant branching forms are closed under scalar multiplication. -/
theorem isBranchingForm_smul {ι : H →* G} {ρ₁ : G →* Module.End K V₁}
    {ρ₀ : H →* Module.End K V₀} (c : K) {B : V₁ →ₗ[K] V₀ →ₗ[K] K}
    (hB : IsBranchingForm ι ρ₁ ρ₀ B) :
    IsBranchingForm ι ρ₁ ρ₀ (c • B) := fun h v₁ v₀ => by simp [hB h v₁ v₀]

/-- Moving the `H`-action from the first argument to the second inverts the group element. -/
theorem isBranchingForm_shift_fst {ι : H →* G} {ρ₁ : G →* Module.End K V₁}
    {ρ₀ : H →* Module.End K V₀} {B : V₁ →ₗ[K] V₀ →ₗ[K] K}
    (hB : IsBranchingForm ι ρ₁ ρ₀ B) (h : H) (v₁ : V₁) (v₀ : V₀) :
    B (ρ₁ (ι h) v₁) v₀ = B v₁ (ρ₀ h⁻¹ v₀) := by
  have step := hB h v₁ (ρ₀ h⁻¹ v₀)
  have inv_act : ρ₀ h (ρ₀ h⁻¹ v₀) = v₀ := by
    change (ρ₀ h * ρ₀ h⁻¹) v₀ = v₀
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rwa [inv_act] at step

/-- Moving the `H`-action from the second argument to the first inverts the group element. -/
theorem isBranchingForm_shift_snd {ι : H →* G} {ρ₁ : G →* Module.End K V₁}
    {ρ₀ : H →* Module.End K V₀} {B : V₁ →ₗ[K] V₀ →ₗ[K] K}
    (hB : IsBranchingForm ι ρ₁ ρ₀ B) (h : H) (v₁ : V₁) (v₀ : V₀) :
    B v₁ (ρ₀ h v₀) = B (ρ₁ (ι h⁻¹) v₁) v₀ := by
  simpa using (isBranchingForm_shift_fst hB h⁻¹ v₁ v₀).symm

/-- The `K`-submodule of `H`-invariant bilinear branching forms in `V₁ →ₗ[K] V₀ →ₗ[K] K`. -/
def branchingSubmodule (ι : H →* G) (ρ₁ : G →* Module.End K V₁)
    (ρ₀ : H →* Module.End K V₀) : Submodule K (V₁ →ₗ[K] V₀ →ₗ[K] K) :=
  ⟨⟨⟨{B | IsBranchingForm ι ρ₁ ρ₀ B}, fun hB₁ hB₂ => isBranchingForm_add hB₁ hB₂⟩,
    isBranchingForm_zero ι ρ₁ ρ₀⟩, fun c _ hB => isBranchingForm_smul c hB⟩

/-- Membership in `branchingSubmodule` is equivalent to `IsBranchingForm`. -/
@[scoped simp]
theorem mem_branchingSubmodule {ι : H →* G} {ρ₁ : G →* Module.End K V₁}
    {ρ₀ : H →* Module.End K V₀} {B : V₁ →ₗ[K] V₀ →ₗ[K] K} :
    B ∈ branchingSubmodule ι ρ₁ ρ₀ ↔ IsBranchingForm ι ρ₁ ρ₀ B := Iff.rfl

/-- A bilinear form `B` is `(H, ψ)`-equivariant along `ι : H →* G` for `ψ : H →* Kˣ` if
simultaneous action by `(ι h, h)` scales `B` by `ψ h`. -/
def IsTwistedForm (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀)
    (ψ : H →* Kˣ) (B : V₁ →ₗ[K] V₀ →ₗ[K] K) : Prop :=
  ∀ (h : H) (v₁ : V₁) (v₀ : V₀), B (ρ₁ (ι h) v₁) (ρ₀ h v₀) = (ψ h : K) • B v₁ v₀

/-- Trivial character twisting coincides with untwisted subgroup invariance. -/
@[scoped simp]
theorem isTwistedForm_one_iff {ι : H →* G} {ρ₁ : G →* Module.End K V₁}
    {ρ₀ : H →* Module.End K V₀} {B : V₁ →ₗ[K] V₀ →ₗ[K] K} :
    IsTwistedForm ι ρ₁ ρ₀ 1 B ↔ IsBranchingForm ι ρ₁ ρ₀ B := by
  simp [IsTwistedForm, IsBranchingForm]

/-- The `K`-submodule of `(H, ψ)`-equivariant Bessel branching forms in `V₁ →ₗ[K] V₀ →ₗ[K] K`. -/
def twistedSubmodule (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀)
    (ψ : H →* Kˣ) : Submodule K (V₁ →ₗ[K] V₀ →ₗ[K] K) :=
  ⟨⟨⟨{B | IsTwistedForm ι ρ₁ ρ₀ ψ B}, fun {B₁ B₂} hB₁ hB₂ h v₁ v₀ => by
      simp only [LinearMap.add_apply, hB₁ h v₁ v₀, hB₂ h v₁ v₀, smul_eq_mul]
      ring⟩, fun _ _ _ => by simp⟩, fun c {B} hB h v₁ v₀ => by
    simp only [LinearMap.smul_apply, hB h v₁ v₀, smul_eq_mul]
    ring⟩

/-- Membership in `twistedSubmodule` is equivalent to `IsTwistedForm`. -/
@[scoped simp]
theorem mem_twistedSubmodule {ι : H →* G} {ρ₁ : G →* Module.End K V₁}
    {ρ₀ : H →* Module.End K V₀} {ψ : H →* Kˣ} {B : V₁ →ₗ[K] V₀ →ₗ[K] K} :
    B ∈ twistedSubmodule ι ρ₁ ρ₀ ψ ↔ IsTwistedForm ι ρ₁ ρ₀ ψ B := Iff.rfl

/-- Specializing `twistedSubmodule` to the trivial character recovers `branchingSubmodule`. -/
theorem twistedSubmodule_one (ι : H →* G) (ρ₁ : G →* Module.End K V₁)
    (ρ₀ : H →* Module.End K V₀) :
    twistedSubmodule ι ρ₁ ρ₀ 1 = branchingSubmodule ι ρ₁ ρ₀ :=
  Submodule.ext fun _ => isTwistedForm_one_iff

end BranchingForms

/-- A linear map `T : W₁ →ₗ[K] W₂` intertwines `H`-representations `σ₁` and `σ₂`. -/
def IsIntertwiner {K H W₁ W₂ : Type*} [CommRing K] [Group H]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (σ₁ : H →* Module.End K W₁) (σ₂ : H →* Module.End K W₂) (T : W₁ →ₗ[K] W₂) : Prop :=
  ∀ (h : H) (w : W₁), T (σ₁ h w) = σ₂ h (T w)

/-- Composition preserves `H`-intertwining linear maps. -/
theorem isIntertwiner_comp {K H W₁ W₂ W₃ : Type*} [CommRing K] [Group H]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃]
    {σ₁ : H →* Module.End K W₁} {σ₂ : H →* Module.End K W₂} {σ₃ : H →* Module.End K W₃}
    {S : W₂ →ₗ[K] W₃} {T : W₁ →ₗ[K] W₂}
    (hS : IsIntertwiner σ₂ σ₃ S) (hT : IsIntertwiner σ₁ σ₂ T) :
    IsIntertwiner σ₁ σ₃ (S ∘ₗ T) := fun h w => by simp [hT h w, hS h (T w)]

/-- The `K`-submodule of `H`-intertwining linear maps `W₁ →ₗ[K] W₂`. -/
def intertwinerSubmodule {K H W₁ W₂ : Type*} [CommRing K] [Group H]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (σ₁ : H →* Module.End K W₁) (σ₂ : H →* Module.End K W₂) : Submodule K (W₁ →ₗ[K] W₂) :=
  ⟨⟨⟨{T | IsIntertwiner σ₁ σ₂ T}, fun hT₁ hT₂ h w => by simp [hT₁ h w, hT₂ h w]⟩,
    fun _ _ => by simp⟩, fun _ _ hT h w => by simp [hT h w]⟩

/-- Membership in `intertwinerSubmodule` is equivalent to `IsIntertwiner`. -/
@[scoped simp]
theorem mem_intertwinerSubmodule {K H W₁ W₂ : Type*} [CommRing K] [Group H]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    {σ₁ : H →* Module.End K W₁} {σ₂ : H →* Module.End K W₂} {T : W₁ →ₗ[K] W₂} :
    T ∈ intertwinerSubmodule σ₁ σ₂ ↔ IsIntertwiner σ₁ σ₂ T := Iff.rfl

/-- Contragredient representation of `H` on `Module.Dual K V₀`, precomposing with `ρ₀ h⁻¹`. -/
def contragredientRep {K H V₀ : Type*} [CommRing K] [Group H] [AddCommGroup V₀] [Module K V₀]
    (ρ₀ : H →* Module.End K V₀) : H →* Module.End K (Module.Dual K V₀) where
  toFun h := Module.Dual.transpose (ρ₀ h⁻¹)
  map_one' := LinearMap.ext fun _ => LinearMap.ext fun _ => by
    rw [inv_one, map_one]
    rfl
  map_mul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => by
    rw [mul_inv_rev, map_mul]
    rfl

/-- Pointwise evaluation of `contragredientRep` on `Module.Dual K V₀`. -/
@[scoped simp]
theorem contragredientRep_apply {K H V₀ : Type*} [CommRing K] [Group H]
    [AddCommGroup V₀] [Module K V₀] (ρ₀ : H →* Module.End K V₀)
    (h : H) (φ : Module.Dual K V₀) (v₀ : V₀) :
    contragredientRep ρ₀ h φ v₀ = φ (ρ₀ h⁻¹ v₀) := rfl

/-- A bilinear form is `H`-invariant iff it intertwines `ρ₁.comp ι` with `contragredientRep ρ₀`. -/
theorem isBranchingForm_iff_intertwiner {K G H V₁ V₀ : Type*} [CommRing K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀)
    (B : V₁ →ₗ[K] V₀ →ₗ[K] K) :
    IsBranchingForm ι ρ₁ ρ₀ B ↔ IsIntertwiner (ρ₁.comp ι) (contragredientRep ρ₀) B := by
  refine ⟨fun hB h v₁ => LinearMap.ext fun v₀ => isBranchingForm_shift_fst hB h v₁ v₀, ?_⟩
  intro hInt h v₁ v₀
  have step := LinearMap.congr_fun (hInt h v₁) (ρ₀ h v₀)
  simp only [MonoidHom.comp_apply, contragredientRep_apply] at step
  have inv_act : ρ₀ h⁻¹ (ρ₀ h v₀) = v₀ := by
    change (ρ₀ h⁻¹ * ρ₀ h) v₀ = v₀
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rwa [inv_act] at step

/-- Canonical linear equivalence between `branchingSubmodule` and contragredient intertwiners. -/
def branchingDualEquiv {K G H V₁ V₀ : Type*} [CommRing K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀) :
    branchingSubmodule ι ρ₁ ρ₀ ≃ₗ[K]
      intertwinerSubmodule (ρ₁.comp ι) (contragredientRep ρ₀) :=
  ⟨⟨⟨fun B => ⟨B.1, (isBranchingForm_iff_intertwiner ι ρ₁ ρ₀ B.1).mp B.2⟩, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩, fun T => ⟨T.1, (isBranchingForm_iff_intertwiner ι ρ₁ ρ₀ T.1).mpr T.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Finite-dimensionality and `K`-dimension of `branchingSubmodule` transfer to contragredient
`H`-intertwiners. -/
theorem finrank_branching_eq_intertwiner {K G H V₁ V₀ : Type*} [Field K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀)
    [Module.Finite K (branchingSubmodule ι ρ₁ ρ₀)] :
    Function.Bijective (branchingDualEquiv ι ρ₁ ρ₀) ∧
      Module.Finite K (intertwinerSubmodule (ρ₁.comp ι) (contragredientRep ρ₀)) ∧
      Module.finrank K (branchingSubmodule ι ρ₁ ρ₀) =
        Module.finrank K (intertwinerSubmodule (ρ₁.comp ι) (contragredientRep ρ₀)) :=
  ⟨(branchingDualEquiv ι ρ₁ ρ₀).bijective,
    Module.Finite.equiv (branchingDualEquiv ι ρ₁ ρ₀), (branchingDualEquiv ι ρ₁ ρ₀).finrank_eq⟩

/-! ### 2. Gelfand-Kazhdan Anti-Involution Criterion and Universal Multiplicity-One Bounds -/

/-- The `K`-submodule of `H`-fixed vectors of `π : G →* Module.End K W` along `ι : H →* G`. -/
def fixedSubmodule {K G H W : Type*} [CommRing K] [Group G] [Group H]
    [AddCommMonoid W] [Module K W] (ι : H →* G) (π : G →* Module.End K W) : Submodule K W :=
  ⟨⟨⟨{w | ∀ h : H, π (ι h) w = w}, fun hw₁ hw₂ h => by simp [hw₁ h, hw₂ h]⟩,
    fun _ => by simp⟩, fun _ _ hw h => by simp [hw h]⟩

/-- Membership in `fixedSubmodule` means pointwise invariance under `π (ι h)`. -/
@[scoped simp]
theorem mem_fixedSubmodule {K G H W : Type*} [CommRing K] [Group G] [Group H]
    [AddCommMonoid W] [Module K W] {ι : H →* G} {π : G →* Module.End K W} {w : W} :
    w ∈ fixedSubmodule ι π ↔ ∀ h : H, π (ι h) w = w := Iff.rfl

/-- Coinvariant / Fourier-Jacobi pullback of a bilinear form along linear maps `(q₁, q₀)`. -/
def besselPullback {K V₁ V₀ V₁' V₀' : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁'] [Module K V₁'] [AddCommGroup V₀'] [Module K V₀']
    (q₁ : V₁ →ₗ[K] V₁') (q₀ : V₀ →ₗ[K] V₀')
    (B' : V₁' →ₗ[K] V₀' →ₗ[K] K) : V₁ →ₗ[K] V₀ →ₗ[K] K :=
  (B'.compl₂ q₀).comp q₁

/-- Pointwise evaluation of `besselPullback`. -/
@[scoped simp]
theorem besselPullback_apply {K V₁ V₀ V₁' V₀' : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁'] [Module K V₁'] [AddCommGroup V₀'] [Module K V₀']
    (q₁ : V₁ →ₗ[K] V₁') (q₀ : V₀ →ₗ[K] V₀')
    (B' : V₁' →ₗ[K] V₀' →ₗ[K] K) (v₁ : V₁) (v₀ : V₀) :
    besselPullback q₁ q₀ B' v₁ v₀ = B' (q₁ v₁) (q₀ v₀) := rfl

/-- External contragredient action of `G × H` on bilinear forms twisted by `ψ : H →* Kˣ`. -/
def twistedHomRep {K G H V₁ V₀ : Type*} [CommRing K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀) (ψ : H →* Kˣ) :
    (G × H) →* Module.End K (V₁ →ₗ[K] V₀ →ₗ[K] K) where
  toFun p :=
    { toFun := fun B => (ψ p.2 : K) • besselPullback (ρ₁ p.1⁻¹) (ρ₀ p.2⁻¹) B
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by
        simp only [LinearMap.smul_apply, LinearMap.add_apply, besselPullback_apply, smul_eq_mul]
        ring
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by
        simp only [LinearMap.smul_apply, besselPullback_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  map_one' := LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by
    simp only [Prod.fst_mul, Prod.snd_mul, mul_inv_rev, map_mul, Units.val_mul,
      mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      besselPullback_apply, smul_eq_mul]
    ring

/-- The diagonal embedding `h ↦ (ι h, h)` of `H` into `G × H`. -/
def diagHom {G H : Type*} [Group G] [Group H] (ι : H →* G) : H →* G × H :=
  ι.prod (MonoidHom.id H)

/-- Fixed vectors of `twistedHomRep` under `diagHom ι` coincide with `twistedSubmodule`. -/
theorem fixedSubmodule_twistedHomRep {K G H V₁ V₀ : Type*} [CommRing K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀) (ψ : H →* Kˣ) :
    fixedSubmodule (diagHom ι) (twistedHomRep ρ₁ ρ₀ ψ) = twistedSubmodule ι ρ₁ ρ₀ ψ := by
  ext B
  simp only [mem_fixedSubmodule, mem_twistedSubmodule, IsTwistedForm, diagHom]
  constructor
  · intro hFix h v₁ v₀
    have step := LinearMap.congr_fun (LinearMap.congr_fun (hFix h⁻¹) v₁) v₀
    simp only [twistedHomRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.prod_apply,
      MonoidHom.id_apply, inv_inv, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      besselPullback_apply, smul_eq_mul] at step
    rw [← map_inv, inv_inv] at step
    calc
      B (ρ₁ (ι h) v₁) (ρ₀ h v₀)
          = ((ψ h : K) * (ψ h⁻¹ : K)) * B (ρ₁ (ι h) v₁) (ρ₀ h v₀) := by
            rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]
      _ = (ψ h : K) * ((ψ h⁻¹ : K) * B (ρ₁ (ι h) v₁) (ρ₀ h v₀)) := by ring
      _ = (ψ h : K) • B v₁ v₀ := by rw [step, smul_eq_mul]
  · intro hTw h
    ext w₁ w₀
    simp only [twistedHomRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.prod_apply,
      MonoidHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      besselPullback_apply, smul_eq_mul]
    rw [← map_inv ι, hTw h⁻¹ w₁ w₀, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
      ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]

/-- A map `τ : G → G` on a group is an anti-involution if it is involutive and reverses products. -/
def IsAntiInvolution {G : Type*} [Group G] (τ : G → G) : Prop :=
  (∀ g : G, τ (τ g) = g) ∧ ∀ g₁ g₂ : G, τ (g₁ * g₂) = τ g₂ * τ g₁

/-- Group inversion `g ↦ g⁻¹` is an anti-involution on every group. -/
theorem isAntiInvolution_inv (G : Type*) [Group G] :
    IsAntiInvolution (fun g : G => g⁻¹) := ⟨inv_inv, mul_inv_rev⟩

/-- Every anti-involution fixes the identity element of `G`. -/
theorem isAntiInvolution_map_one {G : Type*} [Group G] {τ : G → G} (hτ : IsAntiInvolution τ) :
    τ 1 = 1 := by
  have hsq : τ 1 * τ 1 = τ 1 := by rw [← hτ.2 1 1, one_mul]
  exact mul_left_cancel (hsq.trans (mul_one (τ 1)).symm)

/-- Every anti-involution commutes with group inversion. -/
theorem isAntiInvolution_map_inv {G : Type*} [Group G] {τ : G → G} (hτ : IsAntiInvolution τ)
    (g : G) : τ g⁻¹ = (τ g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hτ.2 g g⁻¹, mul_inv_cancel, isAntiInvolution_map_one hτ]

section BiInvariantTheory

variable {K G H : Type*} [CommRing K] [Group G] [Group H]

/-- A function `f : G → K` is `(H, H)`-bi-invariant along `ι : H →* G` if left and right
translations by `ι(H)` leave `f` unchanged. -/
def IsBiInvariant (ι : H →* G) (f : G → K) : Prop :=
  ∀ (h₁ h₂ : H) (g : G), f (ι h₁ * g * ι h₂) = f g

/-- The `K`-submodule of `(H, H)`-bi-invariant functions `G → K`. -/
def biInvariantSubmodule (ι : H →* G) : Submodule K (G → K) :=
  ⟨⟨⟨{f | IsBiInvariant ι f}, fun {f₁ f₂} hf₁ hf₂ h₁ h₂ g => by
      change f₁ (ι h₁ * g * ι h₂) + f₂ (ι h₁ * g * ι h₂) = f₁ g + f₂ g
      rw [hf₁ h₁ h₂ g, hf₂ h₁ h₂ g]⟩, fun _ _ _ => rfl⟩, fun c {f} hf h₁ h₂ g => by
    change c * f (ι h₁ * g * ι h₂) = c * f g
    rw [hf h₁ h₂ g]⟩

/-- Membership in `biInvariantSubmodule` is equivalent to `IsBiInvariant`. -/
@[scoped simp]
theorem mem_biInvariantSubmodule {ι : H →* G} {f : G → K} :
    f ∈ biInvariantSubmodule ι ↔ IsBiInvariant ι f := Iff.rfl

/-- A function `f : G → K` is `Ad(ι(H))`-conjugation-invariant if `f (ι h * g * (ι h)⁻¹) = f g`. -/
def IsConjInvariant (ι : H →* G) (f : G → K) : Prop :=
  ∀ (h : H) (g : G), f (ι h * g * (ι h)⁻¹) = f g

/-- The `K`-submodule of `Ad(ι(H))`-conjugation-invariant functions `G → K`. -/
def conjSubmodule (ι : H →* G) : Submodule K (G → K) :=
  ⟨⟨⟨{f | IsConjInvariant ι f}, fun {f₁ f₂} hf₁ hf₂ h g => by
      change f₁ (ι h * g * (ι h)⁻¹) + f₂ (ι h * g * (ι h)⁻¹) = f₁ g + f₂ g
      rw [hf₁ h g, hf₂ h g]⟩, fun _ _ => rfl⟩, fun c {f} hf h g => by
    change c * f (ι h * g * (ι h)⁻¹) = c * f g
    rw [hf h g]⟩

/-- Canonical linear equivalence between `(diagHom ι, diagHom ι)`-bi-invariant functions on
`G × H` and `Ad(ι(H))`-conjugation-invariant functions on `G`. -/
def biConjEquiv (ι : H →* G) :
    biInvariantSubmodule (K := K) (diagHom ι) ≃ₗ[K] conjSubmodule (K := K) ι where
  toFun F := ⟨fun g => F.1 (g, 1), fun h g => by simpa [diagHom] using F.2 h h⁻¹ (g, 1)⟩
  invFun f := ⟨fun p => f.1 (p.1 * (ι p.2)⁻¹), fun h₁ h₂ p => by
    dsimp [diagHom]
    have eq_arg : ι h₁ * p.1 * ι h₂ * (ι (h₁ * p.2 * h₂))⁻¹ =
        ι h₁ * (p.1 * (ι p.2)⁻¹) * (ι h₁)⁻¹ := by simp [mul_assoc]
    rw [eq_arg]
    exact f.2 h₁ (p.1 * (ι p.2)⁻¹)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv F := Subtype.ext (funext fun ⟨g, h⟩ => by simpa [diagHom] using F.2 1 h⁻¹ (g, h))
  right_inv _ := Subtype.ext (funext fun _ => by simp)

end BiInvariantTheory

/-- Product anti-involution `(g, h) ↦ (τG g, τH h)` on `G × H`. -/
def prodAnti {G H : Type*} (τG : G → G) (τH : H → H) (p : G × H) : G × H := (τG p.1, τH p.2)

/-- Product of two anti-involutions is an anti-involution on `G × H`. -/
theorem isAntiInvolution_prodAnti {G H : Type*} [Group G] [Group H]
    {τG : G → G} {τH : H → H} (hG : IsAntiInvolution τG) (hH : IsAntiInvolution τH) :
    IsAntiInvolution (prodAnti τG τH) :=
  ⟨fun ⟨g, h⟩ => by simp [prodAnti, hG.1 g, hH.1 h],
   fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => by simp [prodAnti, hG.2 g₁ g₂, hH.2 h₁ h₂]⟩

/-- Gelfand-Kazhdan diagonal reduction: compatible anti-involutions `(τG, τH)` fixing all
`Ad(ι(H))`-conjugation-invariant functions on `G` also fix all `(diagHom ι, diagHom ι)`-bi-invariant
functions on `G × H`. -/
theorem biInvariant_prodAnti_of_conj {K G H : Type*} [CommRing K] [Group G] [Group H]
    {ι : H →* G} {τG : G → G} {τH : H → H}
    (hG : IsAntiInvolution τG) (hCompat : ∀ h : H, τG (ι h) = ι (τH h))
    (hConjFix : ∀ f : G → K, IsConjInvariant ι f → ∀ g : G, f (τG g) = f g)
    {F : G × H → K} (hF : IsBiInvariant (diagHom ι) F) (p : G × H) :
    Function.Bijective (biConjEquiv (K := K) ι) ∧ F (prodAnti τG τH p) = F p := by
  refine ⟨(biConjEquiv (K := K) ι).bijective, ?_⟩
  let f : G → K := fun g => F (g, 1)
  have hf : IsConjInvariant ι f := (biConjEquiv (K := K) ι ⟨F, hF⟩).2
  have expandF : ∀ q : G × H, F q = f (q.1 * (ι q.2)⁻¹) := fun ⟨q₁, q₂⟩ => by
    simpa [f, diagHom] using (hF 1 q₂⁻¹ (q₁, q₂)).symm
  rw [expandF (prodAnti τG τH p), expandF p]
  dsimp [prodAnti]
  have inv_eq : (ι (τH p.2))⁻¹ = τG ((ι p.2)⁻¹) := by
    rw [← hCompat p.2, isAntiInvolution_map_inv hG]
  rw [inv_eq, ← hG.2 ((ι p.2)⁻¹) p.1, hConjFix f hf ((ι p.2)⁻¹ * p.1)]
  simpa [mul_assoc] using (hf p.2 ((ι p.2)⁻¹ * p.1)).symm

section FiniteConv

variable {K G H : Type*} [CommRing K] [Group G] [Fintype G] [Group H]

/-- Convolution `(f₁ ⋆ f₂)(x) = ∑ y, f₁(y) f₂(y⁻¹ x)` on a finite group `G`. -/
def groupConv (f₁ f₂ : G → K) (x : G) : K := ∑ y : G, f₁ y * f₂ (y⁻¹ * x)

/-- Convolution of `(H, H)`-bi-invariant functions on a finite group is `(H, H)`-bi-invariant. -/
theorem isBiInvariant_groupConv {ι : H →* G} {f₁ f₂ : G → K}
    (hf₁ : IsBiInvariant ι f₁) (hf₂ : IsBiInvariant ι f₂) :
    IsBiInvariant ι (groupConv f₁ f₂) := by
  intro h₁ h₂ x
  dsimp [groupConv]
  let eL : G ≃ G := ⟨fun y => ι h₁ * y, fun y => (ι h₁)⁻¹ * y,
    inv_mul_cancel_left (ι h₁), mul_inv_cancel_left (ι h₁)⟩
  rw [← Equiv.sum_comp eL]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp [eL]
  have h_fst : f₁ (ι h₁ * y) = f₁ y := by simpa using hf₁ h₁ 1 y
  have eq_arg : (ι h₁ * y)⁻¹ * (ι h₁ * x * ι h₂) = ι 1 * (y⁻¹ * x) * ι h₂ := by simp [mul_assoc]
  rw [h_fst, eq_arg, hf₂ 1 h₂ (y⁻¹ * x)]

/-- An anti-involution reverses convolution: `(f₁ ⋆ f₂)(τ x) = ((f₂ ∘ τ) ⋆ (f₁ ∘ τ))(x)`. -/
theorem groupConv_antiInvolution {τ : G → G} (hτ : IsAntiInvolution τ) (f₁ f₂ : G → K) (x : G) :
    groupConv f₁ f₂ (τ x) = groupConv (f₂ ∘ τ) (f₁ ∘ τ) x := by
  dsimp [groupConv]
  let e : G ≃ G :=
    { toFun := fun z => τ (z⁻¹ * x)
      invFun := fun y => τ (y⁻¹ * τ x)
      left_inv := fun z => by
        dsimp
        rw [hτ.2 (τ (z⁻¹ * x))⁻¹ (τ x), hτ.1 x, isAntiInvolution_map_inv hτ, hτ.1 (z⁻¹ * x)]
        simp
      right_inv := fun y => by
        dsimp
        rw [hτ.2 (τ (y⁻¹ * τ x))⁻¹ x, isAntiInvolution_map_inv hτ, hτ.1 (y⁻¹ * τ x)]
        simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp [e, Function.comp]
  have eq_arg : (τ (z⁻¹ * x))⁻¹ * τ x = τ z := by
    rw [hτ.2 z⁻¹ x, isAntiInvolution_map_inv hτ, mul_inv_rev, inv_inv]
    simp
  rw [eq_arg, mul_comm]

/-- Classical Gelfand / Gelfand-Kazhdan commutativity theorem: if an anti-involution `τ` fixes
every `(H, H)`-bi-invariant function on a finite group `G`, then `(H, H)`-bi-invariant convolution
is commutative. -/
theorem gelfand_kazhdan_conv_comm {ι : H →* G} {τ : G → G} (hτ : IsAntiInvolution τ)
    (hFix : ∀ f : G → K, IsBiInvariant ι f → ∀ g : G, f (τ g) = f g)
    {K₁ K₂ : G → K} (hK₁ : IsBiInvariant ι K₁) (hK₂ : IsBiInvariant ι K₂) :
    groupConv K₁ K₂ = groupConv K₂ K₁ := by
  funext x
  have hConvBi : IsBiInvariant ι (groupConv K₁ K₂) := isBiInvariant_groupConv hK₁ hK₂
  have hK₁τ : K₁ ∘ τ = K₁ := funext (hFix K₁ hK₁)
  have hK₂τ : K₂ ∘ τ = K₂ := funext (hFix K₂ hK₂)
  calc
    groupConv K₁ K₂ x = groupConv K₁ K₂ (τ x) := (hFix _ hConvBi x).symm
    _ = groupConv (K₂ ∘ τ) (K₁ ∘ τ) x := groupConv_antiInvolution hτ K₁ K₂ x
    _ = groupConv K₂ K₁ x := by rw [hK₁τ, hK₂τ]

/-- Double-coset criterion: if every `τ g` lies in the `(H, H)`-double coset of `g`, then
`(H, H)`-bi-invariant convolution commutes. -/
theorem conv_comm_of_doubleCoset {ι : H →* G} {τ : G → G} (hτ : IsAntiInvolution τ)
    (hCoset : ∀ g : G, ∃ h₁ h₂ : H, τ g = ι h₁ * g * ι h₂)
    {K₁ K₂ : G → K} (hK₁ : IsBiInvariant ι K₁) (hK₂ : IsBiInvariant ι K₂) :
    groupConv K₁ K₂ = groupConv K₂ K₁ :=
  gelfand_kazhdan_conv_comm hτ
    (fun f hf g => by
      rcases hCoset g with ⟨h₁, h₂, hEq⟩
      rw [hEq, hf h₁ h₂ g]) hK₁ hK₂

end FiniteConv

/-- Proportionality criterion: if any nonzero vector of `W` spans `W`, then `W` is
finite-dimensional over `K` with `Module.finrank K W ≤ 1`. -/
theorem finrank_le_one_of_proportional {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (W : Submodule K E) (hProp : ∀ w₁ ∈ W, w₁ ≠ 0 → ∀ w₂ ∈ W, ∃ c : K, w₂ = c • w₁) :
    Module.Finite K W ∧ Module.finrank K W ≤ 1 := by
  by_cases hExists : ∃ w₁ ∈ W, w₁ ≠ 0
  · rcases hExists with ⟨w₁, hw₁Mem, hw₁Ne⟩
    have hLe : W ≤ Submodule.span K {w₁} := fun w₂ hw₂Mem => by
      rcases hProp w₁ hw₁Mem hw₁Ne w₂ hw₂Mem with ⟨c, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton w₁))
    refine ⟨FiniteDimensional.of_injective (Submodule.inclusion hLe)
      (Submodule.inclusion_injective hLe), ?_⟩
    exact (Submodule.finrank_mono hLe).trans_eq (finrank_span_singleton hw₁Ne)
  · push Not at hExists
    have hBot : W = ⊥ := by
      ext w
      exact ⟨fun hw => (Submodule.mem_bot K).mpr (hExists w hw),
        fun h0 => (Submodule.mem_bot K).mp h0 ▸ W.zero_mem⟩
    rw [hBot]
    exact ⟨inferInstance, by simp⟩

/-- Exact multiplicity-one criterion: if `W` contains `w₀ ≠ 0` spanning `W`, then
`Module.finrank K W = 1`. -/
theorem finrank_eq_one_of_proportional {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (W : Submodule K E) {w₀ : E} (hw₀Mem : w₀ ∈ W) (hw₀Ne : w₀ ≠ 0)
    (hProp : ∀ w ∈ W, ∃ c : K, w = c • w₀) :
    Module.finrank K W = 1 := by
  have hEq : W = Submodule.span K {w₀} := le_antisymm
    (fun w hw => by
      rcases hProp w hw with ⟨c, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton w₀)))
    ((Submodule.span_singleton_le_iff_mem w₀ W).mpr hw₀Mem)
  rw [hEq, finrank_span_singleton hw₀Ne]

/-- Commutative endomorphism algebra criterion: if all `K`-linear endomorphisms of `U` commute,
then `U` is finite-dimensional over `K` with `Module.finrank K U ≤ 1`. -/
theorem finrank_le_one_of_end_comm {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    (hComm : ∀ L₁ L₂ : U →ₗ[K] U, L₁ ∘ₗ L₂ = L₂ ∘ₗ L₁) :
    Module.Finite K U ∧ Module.finrank K U ≤ 1 := by
  have hTop : Module.Finite K (⊤ : Submodule K U) ∧
      Module.finrank K (⊤ : Submodule K U) ≤ 1 := by
    apply finrank_le_one_of_proportional
    intro u₁ _ hu₁ u₂ _
    by_contra hNotSpan
    have hNotMem : u₂ ∉ Submodule.span K ({u₁} : Set U) := fun hMem => by
      rcases Submodule.mem_span_singleton.mp hMem with ⟨c, rfl⟩
      exact hNotSpan ⟨c, rfl⟩
    have hProj : Module.Projective K (U ⧸ Submodule.span K ({u₁} : Set U)) :=
      Module.Projective.of_basis (Module.Basis.ofVectorSpace K _)
    rcases Submodule.exists_dual_map_eq_bot_of_notMem hNotMem hProj with ⟨α, hαu₂, hBot⟩
    have hαu₁ : α u₁ = 0 := by
      have hMemMap : α u₁ ∈ Submodule.map α (Submodule.span K ({u₁} : Set U)) :=
        Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton u₁))
      rwa [hBot, Submodule.mem_bot] at hMemMap
    have hEq := LinearMap.congr_fun
      (hComm (LinearMap.smulRight α u₁) (LinearMap.smulRight α u₂)) u₂
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul, hαu₁] at hEq
    rw [zero_smul, smul_zero, ← mul_smul] at hEq
    exact hu₁ ((smul_eq_zero.mp hEq).resolve_left (mul_ne_zero hαu₂ hαu₂))
  have _ : Module.Finite K (⊤ : Submodule K U) := hTop.1
  exact ⟨Module.Finite.equiv Submodule.topEquiv, by simpa [finrank_top] using hTop.2⟩

/-- Spherical matrix-coefficient function `g ↦ P (π g w₁) w₂` associated to `P`. -/
def sphericalCoeff {K G W : Type*} [CommRing K] [Group G] [AddCommGroup W] [Module K W]
    (P : W →ₗ[K] W →ₗ[K] K) (π : G →* Module.End K W) (w₁ w₂ : W) (g : G) : K :=
  P (π g w₁) w₂

/-- If `P` intertwines `π` with `π ∘ τ` for an `H`-preserving anti-involution `τ`, then the
spherical matrix coefficient of two `H`-fixed vectors is `(H, H)`-bi-invariant. -/
theorem isBiInvariant_sphericalCoeff {K G H W : Type*} [CommRing K] [Group G] [Group H]
    [AddCommGroup W] [Module K W]
    {ι : H →* G} {π : G →* Module.End K W} {P : W →ₗ[K] W →ₗ[K] K} {τ : G → G}
    (hSub : ∀ h : H, ∃ h' : H, τ (ι h) = ι h')
    (hAdj : ∀ (g : G) (x y : W), P (π g x) y = P x (π (τ g) y))
    {w₁ w₂ : W} (hw₁ : w₁ ∈ fixedSubmodule ι π) (hw₂ : w₂ ∈ fixedSubmodule ι π) :
    IsBiInvariant ι (sphericalCoeff P π w₁ w₂) := by
  intro h₁ h₂ g
  dsimp [sphericalCoeff]
  rw [map_mul, map_mul]
  change P (π (ι h₁) (π g (π (ι h₂) w₁))) w₂ = P (π g w₁) w₂
  rw [hw₁ h₂, hAdj (ι h₁)]
  rcases hSub h₁ with ⟨h₁', hEq⟩
  rw [hEq, hw₂ h₁']

/-- General Gelfand-Kazhdan finite-dimensionality and multiplicity-one theorem over `G`. -/
theorem gelfand_kazhdan_fixed_le_one {K G H W : Type*} [Field K] [Group G] [Group H]
    [AddCommGroup W] [Module K W]
    {ι : H →* G} {π : G →* Module.End K W} {P : W →ₗ[K] W →ₗ[K] K} {τ : G → G}
    (hτ : IsAntiInvolution τ) (hSub : ∀ h : H, ∃ h' : H, τ (ι h) = ι h')
    (hSymm : ∀ x y : W, P x y = P y x) (hNondeg : ∀ y : W, y ≠ 0 → ∃ z : W, P z y ≠ 0)
    (hAdj : ∀ (g : G) (x y : W), P (π g x) y = P x (π (τ g) y))
    (hFix : ∀ f : G → K, IsBiInvariant ι f → ∀ g : G, f (τ g) = f g)
    (hSpan : Submodule.span K (Set.range π) = ⊤) :
    Module.Finite K (fixedSubmodule ι π) ∧ Module.finrank K (fixedSubmodule ι π) ≤ 1 := by
  apply finrank_le_one_of_proportional
  intro w₁ hw₁ hu₁ w₂ hw₂
  have hCoeffSymm : ∀ A : Module.End K W, P (A w₁) w₂ = P (A w₂) w₁ := by
    intro A
    have hMemTop : A ∈ (⊤ : Submodule K (Module.End K W)) := Submodule.mem_top
    rw [← hSpan] at hMemTop
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ _ h₁ => by simp [h₁]) hMemTop
    rintro _ ⟨g, rfl⟩
    have hEq := hFix (sphericalCoeff P π w₁ w₂)
      (isBiInvariant_sphericalCoeff hSub hAdj hw₁ hw₂) g
    dsimp [sphericalCoeff] at hEq
    rw [hAdj (τ g) w₁ w₂, hτ.1 g, hSymm w₁ (π g w₂)] at hEq
    exact hEq.symm
  by_contra hNotProp
  have hNotMem : w₂ ∉ Submodule.span K ({w₁} : Set W) := fun hMem => by
    rcases Submodule.mem_span_singleton.mp hMem with ⟨c, rfl⟩
    exact hNotProp ⟨c, rfl⟩
  have hProj : Module.Projective K (W ⧸ Submodule.span K ({w₁} : Set W)) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace K _)
  rcases Submodule.exists_dual_map_eq_bot_of_notMem hNotMem hProj with ⟨α, hαw₂, hBot⟩
  have hαw₁ : α w₁ = 0 := by
    have hMemMap : α w₁ ∈ Submodule.map α (Submodule.span K ({w₁} : Set W)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton w₁))
    rwa [hBot, Submodule.mem_bot] at hMemMap
  rcases hNondeg w₁ hu₁ with ⟨z, hz⟩
  have hEval := hCoeffSymm (LinearMap.smulRight α z)
  simp only [LinearMap.smulRight_apply, hαw₁, zero_smul, map_zero, LinearMap.zero_apply,
    map_smul] at hEval
  change 0 = α w₂ * P z w₁ at hEval
  exact mul_ne_zero hαw₂ hz hEval.symm

/-- Bernstein-Sun-Zhu-AGRS rank-one transpose symmetry finite-dimensionality and multiplicity-one
bound for `(H, ψ)`-twisted Bessel branching submodules. -/
theorem twisted_finrank_le_one_of_symm {K G H V₁ V₀ : Type*} [Field K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀) (ψ : H →* Kˣ)
    (hSymm : ∀ B₁ ∈ twistedSubmodule ι ρ₁ ρ₀ ψ, ∀ B₂ ∈ twistedSubmodule ι ρ₁ ρ₀ ψ,
      ∀ (v₁ w₁ : V₁) (v₀ w₀ : V₀), B₁ v₁ v₀ * B₂ w₁ w₀ = B₂ v₁ v₀ * B₁ w₁ w₀) :
    Module.Finite K (twistedSubmodule ι ρ₁ ρ₀ ψ) ∧
      Module.finrank K (twistedSubmodule ι ρ₁ ρ₀ ψ) ≤ 1 := by
  let _ : AddCommGroup (V₀ →ₗ[K] K) := LinearMap.addCommGroup
  let _ : AddCommGroup (V₁ →ₗ[K] V₀ →ₗ[K] K) := LinearMap.addCommGroup
  apply finrank_le_one_of_proportional
  intro B₁ hB₁ hB₁Ne B₂ hB₂
  have hExists : ∃ p : V₁ × V₀, B₁ p.1 p.2 ≠ 0 := by
    by_contra hAllZero
    push Not at hAllZero
    exact hB₁Ne (LinearMap.ext fun v₁ => LinearMap.ext fun v₀ => hAllZero (v₁, v₀))
  rcases hExists with ⟨⟨u₁, u₀⟩, huNe⟩
  refine ⟨B₂ u₁ u₀ * (B₁ u₁ u₀)⁻¹, LinearMap.ext fun w₁ => LinearMap.ext fun w₀ => ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  calc
    B₂ w₁ w₀ = (B₁ u₁ u₀)⁻¹ * (B₁ u₁ u₀ * B₂ w₁ w₀) := by
      rw [← mul_assoc, inv_mul_cancel₀ huNe, one_mul]
    _ = (B₁ u₁ u₀)⁻¹ * (B₂ u₁ u₀ * B₁ w₁ w₀) := by rw [hSymm B₁ hB₁ B₂ hB₂ u₁ w₁ u₀ w₀]
    _ = B₂ u₁ u₀ * (B₁ u₁ u₀)⁻¹ * B₁ w₁ w₀ := by ring

/-- Sun-Zhu / AGRS untwisted branching finite-dimensionality and multiplicity-one bound. -/
theorem branching_finrank_le_one_of_symm {K G H V₁ V₀ : Type*} [Field K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀)
    (hSymm : ∀ B₁ ∈ branchingSubmodule ι ρ₁ ρ₀, ∀ B₂ ∈ branchingSubmodule ι ρ₁ ρ₀,
      ∀ (v₁ w₁ : V₁) (v₀ w₀ : V₀), B₁ v₁ v₀ * B₂ w₁ w₀ = B₂ v₁ v₀ * B₁ w₁ w₀) :
    Module.Finite K (branchingSubmodule ι ρ₁ ρ₀) ∧
      Module.finrank K (branchingSubmodule ι ρ₁ ρ₀) ≤ 1 := by
  have hBound := twisted_finrank_le_one_of_symm ι ρ₁ ρ₀ 1 (by
    simpa [twistedSubmodule_one] using hSymm)
  rwa [twistedSubmodule_one] at hBound

/-- Schur endomorphism scalarity + splitting intertwiner finite-dimensionality and multiplicity-one
theorem. -/
theorem branching_le_one_of_schur {K G H V₁ V₀ : Type*} [Field K] [Group G] [Group H]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    (ι : H →* G) (ρ₁ : G →* Module.End K V₁) (ρ₀ : H →* Module.End K V₀)
    (hSchur : ∀ T : Module.Dual K V₀ →ₗ[K] Module.Dual K V₀,
      IsIntertwiner (contragredientRep ρ₀) (contragredientRep ρ₀) T →
        ∃ c : K, ∀ φ : Module.Dual K V₀, T φ = c • φ)
    (hSplit : ∀ B₁ ∈ branchingSubmodule ι ρ₁ ρ₀, B₁ ≠ 0 →
      ∃ S : Module.Dual K V₀ →ₗ[K] V₁,
        IsIntertwiner (contragredientRep ρ₀) (ρ₁.comp ι) S ∧
          ∀ v₁ : V₁, ∀ B ∈ branchingSubmodule ι ρ₁ ρ₀, B (S (B₁ v₁)) = B v₁) :
    Module.Finite K (branchingSubmodule ι ρ₁ ρ₀) ∧
      Module.finrank K (branchingSubmodule ι ρ₁ ρ₀) ≤ 1 := by
  let _ : AddCommGroup (V₀ →ₗ[K] K) := LinearMap.addCommGroup
  let _ : AddCommGroup (V₁ →ₗ[K] V₀ →ₗ[K] K) := LinearMap.addCommGroup
  apply finrank_le_one_of_proportional
  intro B₁ hB₁ hB₁Ne B₂ hB₂
  rcases hSplit B₁ hB₁ hB₁Ne with ⟨S, hSInt, hSInv⟩
  have hB₂Int := (isBranchingForm_iff_intertwiner ι ρ₁ ρ₀ B₂).mp hB₂
  rcases hSchur (B₂ ∘ₗ S) (isIntertwiner_comp hB₂Int hSInt) with ⟨c, hc⟩
  refine ⟨c, LinearMap.ext fun v₁ => LinearMap.ext fun v₀ => ?_⟩
  have hEq : B₂ v₁ = c • B₁ v₁ := by
    rw [← hSInv v₁ B₂ hB₂]
    exact hc (B₁ v₁)
  exact LinearMap.congr_fun hEq v₀

/-! ### 3. Odd-Codimension Gan-Gross-Prasad / Bessel Stage Reduction -/

/-- Ambient Hermitian rank `n + (2 * r + 1)` at Bessel reduction stage `r` over base rank `n`. -/
def oddCodimRank (n r : ℕ) : ℕ := n + (2 * r + 1)

/-- At base stage `r = 0`, `oddCodimRank n 0 = n + 1` is the codimension-one pair. -/
@[scoped simp]
theorem oddCodimRank_zero (n : ℕ) : oddCodimRank n 0 = n + 1 := by simp [oddCodimRank]

/-- Advancing the Bessel stage by one increments the ambient Hermitian rank by `2`. -/
theorem oddCodimRank_succ (n r : ℕ) : oddCodimRank n (r + 1) = oddCodimRank n r + 2 := by
  dsimp [oddCodimRank]
  omega

/-- Guarded odd codimension difference: for `n ≤ oddCodimRank n r`, the codimension is `2 * r + 1`
and is odd. -/
theorem oddCodimRank_codim_odd (n r : ℕ) (hle : n ≤ oddCodimRank n r) :
    oddCodimRank n r - n = 2 * r + 1 ∧ Odd (oddCodimRank n r - n) := by
  have hSub : oddCodimRank n r - n = 2 * r + 1 := by
    dsimp [oddCodimRank] at hle ⊢
    omega
  exact ⟨hSub, hSub ▸ ⟨r, rfl⟩⟩

/-- Dimension `2 * m + 1` of the single-stage Heisenberg unipotent radical. -/
def heisenbergDim (m : ℕ) : ℕ := 2 * m + 1

/-- Iterated sum of Heisenberg step dimensions across `r` Bessel stages equals
`r * (2 * n + 2 * r + 1)`. -/
theorem sum_heisenbergDim_stages (n r : ℕ) :
    (∑ j ∈ Finset.range r, heisenbergDim (oddCodimRank n j)) =
      r * (2 * n + 2 * r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp [heisenbergDim, oddCodimRank]
    ring

section BesselStage

variable {G H G' H' V₁ V₀ V₁' V₀' : Type*} [Group G] [Group H] [Group G'] [Group H']

/-- Pulling back a `(H', ψ')`-twisted branching form along equivariant transition maps yields an
`(H, ψ)`-twisted branching form. -/
theorem isTwistedForm_besselPullback {K : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁'] [Module K V₁'] [AddCommGroup V₀'] [Module K V₀']
    {ι : H →* G} {ρ₁ : G →* Module.End K V₁} {ρ₀ : H →* Module.End K V₀} {ψ : H →* Kˣ}
    {ι' : H' →* G'} {ρ₁' : G' →* Module.End K V₁'} {ρ₀' : H' →* Module.End K V₀'} {ψ' : H' →* Kˣ}
    (α : H →* H') (q₁ : V₁ →ₗ[K] V₁') (q₀ : V₀ →ₗ[K] V₀')
    (hq₁ : ∀ (h : H) (v₁ : V₁), q₁ (ρ₁ (ι h) v₁) = ρ₁' (ι' (α h)) (q₁ v₁))
    (hq₀ : ∀ (h : H) (v₀ : V₀), q₀ (ρ₀ h v₀) = ρ₀' (α h) (q₀ v₀))
    (hψ : ∀ h : H, ψ' (α h) = ψ h)
    {B' : V₁' →ₗ[K] V₀' →ₗ[K] K} (hB' : IsTwistedForm ι' ρ₁' ρ₀' ψ' B') :
    IsTwistedForm ι ρ₁ ρ₀ ψ (besselPullback q₁ q₀ B') := fun h v₁ v₀ => by
  simp only [besselPullback_apply, hq₁ h v₁, hq₀ h v₀, hB' (α h) (q₁ v₁) (q₀ v₀), hψ h]

/-- Linear stage map between twisted Bessel branching submodules induced by equivariant quotients
`(q₁, q₀)`. -/
def besselStageMap {K : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁'] [Module K V₁'] [AddCommGroup V₀'] [Module K V₀']
    {ι : H →* G} {ρ₁ : G →* Module.End K V₁} {ρ₀ : H →* Module.End K V₀} {ψ : H →* Kˣ}
    {ι' : H' →* G'} {ρ₁' : G' →* Module.End K V₁'} {ρ₀' : H' →* Module.End K V₀'} {ψ' : H' →* Kˣ}
    (α : H →* H') (q₁ : V₁ →ₗ[K] V₁') (q₀ : V₀ →ₗ[K] V₀')
    (hq₁ : ∀ (h : H) (v₁ : V₁), q₁ (ρ₁ (ι h) v₁) = ρ₁' (ι' (α h)) (q₁ v₁))
    (hq₀ : ∀ (h : H) (v₀ : V₀), q₀ (ρ₀ h v₀) = ρ₀' (α h) (q₀ v₀))
    (hψ : ∀ h : H, ψ' (α h) = ψ h) :
    twistedSubmodule ι' ρ₁' ρ₀' ψ' →ₗ[K] twistedSubmodule ι ρ₁ ρ₀ ψ where
  toFun B' := ⟨besselPullback q₁ q₀ B'.1, isTwistedForm_besselPullback α q₁ q₀ hq₁ hq₀ hψ B'.2⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)

/-- Surjective coinvariant projections `(q₁, q₀)` make `besselStageMap` injective, transferring
finite-dimensionality and bounding the next-stage twisted branching multiplicity. -/
theorem finrank_twisted_le_of_surjective {K : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁'] [Module K V₁'] [AddCommGroup V₀'] [Module K V₀']
    {ι : H →* G} {ρ₁ : G →* Module.End K V₁} {ρ₀ : H →* Module.End K V₀} {ψ : H →* Kˣ}
    {ι' : H' →* G'} {ρ₁' : G' →* Module.End K V₁'} {ρ₀' : H' →* Module.End K V₀'} {ψ' : H' →* Kˣ}
    [Module.Finite K (twistedSubmodule ι ρ₁ ρ₀ ψ)]
    (α : H →* H') (q₁ : V₁ →ₗ[K] V₁') (q₀ : V₀ →ₗ[K] V₀')
    (hq₁ : ∀ (h : H) (v₁ : V₁), q₁ (ρ₁ (ι h) v₁) = ρ₁' (ι' (α h)) (q₁ v₁))
    (hq₀ : ∀ (h : H) (v₀ : V₀), q₀ (ρ₀ h v₀) = ρ₀' (α h) (q₀ v₀))
    (hψ : ∀ h : H, ψ' (α h) = ψ h)
    (hSurj₁ : Function.Surjective q₁) (hSurj₀ : Function.Surjective q₀) :
    Function.Injective (besselStageMap α q₁ q₀ hq₁ hq₀ hψ) ∧
      Module.Finite K (twistedSubmodule ι' ρ₁' ρ₀' ψ') ∧
      Module.finrank K (twistedSubmodule ι' ρ₁' ρ₀' ψ') ≤
        Module.finrank K (twistedSubmodule ι ρ₁ ρ₀ ψ) := by
  let _ : AddCommGroup (V₀ →ₗ[K] K) := LinearMap.addCommGroup
  let _ : AddCommGroup (V₁ →ₗ[K] V₀ →ₗ[K] K) := LinearMap.addCommGroup
  let _ : AddCommGroup (V₀' →ₗ[K] K) := LinearMap.addCommGroup
  let _ : AddCommGroup (V₁' →ₗ[K] V₀' →ₗ[K] K) := LinearMap.addCommGroup
  have hInj : Function.Injective (besselStageMap α q₁ q₀ hq₁ hq₀ hψ) := fun B₁' B₂' hEq => by
    refine Subtype.ext (LinearMap.ext fun v₁' => LinearMap.ext fun v₀' => ?_)
    rcases hSurj₁ v₁' with ⟨v₁, rfl⟩
    rcases hSurj₀ v₀' with ⟨v₀, rfl⟩
    exact LinearMap.congr_fun (LinearMap.congr_fun (congrArg Subtype.val hEq) v₁) v₀
  exact ⟨hInj, FiniteDimensional.of_injective _ hInj,
    LinearMap.finrank_le_finrank_of_injective hInj⟩

end BesselStage

/-- Monotonicity of `Module.finrank` along an injective Bessel stage-reduction tower. -/
theorem bessel_tower_finrank_mono {K : Type*} [Field K]
    (M : ℕ → Type*) [∀ r, AddCommGroup (M r)] [∀ r, Module K (M r)] [∀ r, FiniteDimensional K (M r)]
    (step : ∀ r : ℕ, M (r + 1) →ₗ[K] M r) (hInj : ∀ r : ℕ, Function.Injective (step r))
    {r s : ℕ} (hrs : r ≤ s) : Module.finrank K (M s) ≤ Module.finrank K (M r) := by
  induction hrs with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans (LinearMap.finrank_le_finrank_of_injective (hInj m)) ih

/-- Inductive odd-codimension Bessel multiplicity-one bound across all stages `r : ℕ`. -/
theorem bessel_tower_finrank_le_one {K : Type*} [Field K]
    (M : ℕ → Type*) [∀ r, AddCommGroup (M r)] [∀ r, Module K (M r)] [∀ r, FiniteDimensional K (M r)]
    (step : ∀ r : ℕ, M (r + 1) →ₗ[K] M r) (hInj : ∀ r : ℕ, Function.Injective (step r))
    (hBase : Module.finrank K (M 0) ≤ 1) (r : ℕ) : Module.finrank K (M r) ≤ 1 :=
  le_trans (bessel_tower_finrank_mono M step hInj (Nat.zero_le r)) hBase

/-- Exact `0`-or-`1` branching dichotomy at every odd-codimension Bessel stage `r : ℕ`. -/
theorem bessel_tower_dichotomy {K : Type*} [Field K]
    (M : ℕ → Type*) [∀ r, AddCommGroup (M r)] [∀ r, Module K (M r)] [∀ r, FiniteDimensional K (M r)]
    (step : ∀ r : ℕ, M (r + 1) →ₗ[K] M r) (hInj : ∀ r : ℕ, Function.Injective (step r))
    (hBase : Module.finrank K (M 0) ≤ 1) (r : ℕ) :
    Module.finrank K (M r) = 0 ∨ Module.finrank K (M r) = 1 := by
  have hLe := bessel_tower_finrank_le_one M step hInj hBase r
  omega

/-! ### 4. Closed Ground Realizations and Sharpness Counterexamples -/

/-- The transposition subgroup `⟨swap 0 1⟩` inside `Equiv.Perm (Fin 3)`. -/
def s3Subgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)

/-- Group inversion `σ ↦ σ⁻¹` on `Equiv.Perm (Fin 3)`. -/
def s3InvAnti (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) := σ⁻¹

/-- Closed ground verification that `s3InvAnti` is an anti-involution on `Equiv.Perm (Fin 3)`. -/
theorem isAntiInvolution_s3Inv : IsAntiInvolution s3InvAnti :=
  isAntiInvolution_inv (Equiv.Perm (Fin 3))

private theorem s3Subgroup_cases (h : s3Subgroup) : h.1 = 1 ∨ h.1 = Equiv.swap 0 1 := by
  have hPow : ∀ k : ℤ, (Equiv.swap (0 : Fin 3) 1) ^ k = 1 ∨
      (Equiv.swap (0 : Fin 3) 1) ^ k = Equiv.swap 0 1 := fun k => by
    induction k using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ _ ih =>
      rcases ih with h1 | hs
      · exact Or.inr (by rw [zpow_add_one, h1, one_mul])
      · exact Or.inl (by rw [zpow_add_one, hs, Equiv.swap_mul_self])
    | pred _ ih =>
      rcases ih with h1 | hs
      · exact Or.inr (by rw [zpow_sub_one, Equiv.swap_inv, h1, one_mul])
      · exact Or.inl (by rw [zpow_sub_one, Equiv.swap_inv, hs, Equiv.swap_mul_self])
  rcases Subgroup.mem_zpowers_iff.mp h.2 with ⟨k, hEq⟩
  exact hEq ▸ hPow k

/-- Non-constant `(s3Subgroup, s3Subgroup)`-bi-invariant double-coset indicator on `S₃`. -/
def s3CosetInd (σ : Equiv.Perm (Fin 3)) : ℚ := if σ 2 = 2 then 1 else 0

/-- Closed ground verification that `s3CosetInd` is bi-invariant and non-constant. -/
theorem isBiInvariant_s3CosetInd :
    IsBiInvariant s3Subgroup.subtype s3CosetInd ∧ s3CosetInd 1 ≠ s3CosetInd (Equiv.swap 1 2) := by
  refine ⟨fun h₁ h₂ σ => ?_, by decide⟩
  change (if h₁.1 (σ (h₂.1 2)) = 2 then (1 : ℚ) else 0) = if σ 2 = 2 then 1 else 0
  have hFix : ∀ h : s3Subgroup, h.1 2 = 2 := fun h => by
    rcases s3Subgroup_cases h with hh | hh
    · simp [hh]
    · rw [hh]
      decide
  have hIff : h₁.1 (σ (h₂.1 2)) = 2 ↔ σ 2 = 2 := by
    rw [hFix h₂]
    exact ⟨fun hEq => h₁.1.injective (hEq.trans (hFix h₁).symm), fun hEq => by rw [hEq, hFix h₁]⟩
  simp [hIff]

/-- Rational sign character on `Equiv.Perm (Fin 3)`. -/
def s3SignFunc (σ : Equiv.Perm (Fin 3)) : ℚ := ((Equiv.Perm.sign σ : ℤ) : ℚ)

/-- Closed ground verification that `s3SignFunc` is conjugation-invariant under `s3Subgroup`. -/
theorem isConjInvariant_s3Sign :
    Equiv.swap 0 1 ∈ s3Subgroup ∧ IsConjInvariant s3Subgroup.subtype s3SignFunc := by
  refine ⟨Subgroup.mem_zpowers (Equiv.swap 0 1), fun h σ => ?_⟩
  unfold s3SignFunc
  have hComm : Equiv.Perm.sign (s3Subgroup.subtype h * σ * (s3Subgroup.subtype h)⁻¹) =
      Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign (s3Subgroup.subtype h)),
      mul_assoc, mul_inv_cancel, mul_one]
  rw [hComm]

/-- Every `σ ∈ S₃` has `σ⁻¹` in its `(s3Subgroup, s3Subgroup)`-double coset, forcing commutative
bi-invariant convolution. -/
theorem s3_biInvariant_conv_comm :
    (∀ σ : Equiv.Perm (Fin 3), ∃ h₁ h₂ : s3Subgroup,
      s3InvAnti σ = s3Subgroup.subtype h₁ * σ * s3Subgroup.subtype h₂) ∧
    ∀ K₁ K₂ : Equiv.Perm (Fin 3) → ℚ,
      IsBiInvariant s3Subgroup.subtype K₁ → IsBiInvariant s3Subgroup.subtype K₂ →
        groupConv K₁ K₂ = groupConv K₂ K₁ := by
  have hCoset : ∀ σ : Equiv.Perm (Fin 3), ∃ h₁ h₂ : s3Subgroup,
      s3InvAnti σ = s3Subgroup.subtype h₁ * σ * s3Subgroup.subtype h₂ := by
    have hTri : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (∀ i : Fin 3, ![a, b, c] (![a, b, c] i) = i) ∨
          (∀ i : Fin 3, Equiv.swap 0 1 (![a, b, c] (Equiv.swap 0 1 (![a, b, c] i))) = i) := by
      decide
    intro σ
    have hVec : ∀ i : Fin 3, (![σ 0, σ 1, σ 2] : Fin 3 → Fin 3) i = σ i := fun i => by
      fin_cases i
      · rfl
      · rfl
      · rfl
    rcases hTri (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) with hId | hSw
    · refine ⟨1, 1, ?_⟩
      simp only [s3InvAnti, map_one, one_mul, mul_one]
      exact inv_eq_of_mul_eq_one_left (Equiv.ext fun i => by simpa [hVec] using hId i)
    · refine ⟨⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩,
        ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩,
        inv_eq_of_mul_eq_one_left (Equiv.ext fun i => ?_)⟩
      simpa [Equiv.Perm.mul_apply, hVec] using hSw i
  exact ⟨hCoset, fun _ _ hK₁ hK₂ => conv_comm_of_doubleCoset isAntiInvolution_s3Inv hCoset hK₁ hK₂⟩

/-- Orthogonal zero-sum basis embedding `(Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)` for `s3StdRep`. -/
def embedThree : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  let p : Fin 2 → (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj
  LinearMap.pi ![p 0 + p 1, -p 0 + p 1, (-2 : ℚ) • p 1]

/-- Orthogonal projection `(Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)` splitting `embedThree`. -/
def projThree : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  let q : Fin 3 → (Fin 3 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj
  LinearMap.pi ![(1 / 2 : ℚ) • (q 0 - q 1), (1 / 6 : ℚ) • (q 0 + q 1 - (2 : ℚ) • q 2)]

private theorem embedThree_vals (v : Fin 2 → ℚ) :
    embedThree v 0 = v 0 + v 1 ∧ embedThree v 1 = -v 0 + v 1 ∧ embedThree v 2 = -2 * v 1 :=
  ⟨rfl, rfl, by simp [embedThree]⟩

private theorem projThree_vals (u : Fin 3 → ℚ) :
    projThree u 0 = (1 / 2 : ℚ) * (u 0 - u 1) ∧
      projThree u 1 = (1 / 6 : ℚ) * (u 0 + u 1 - 2 * u 2) :=
  ⟨by simp [projThree], by simp [projThree]⟩

private theorem permAct_sum_zero (σ : Equiv.Perm (Fin 3)) (v : Fin 2 → ℚ) :
    embedThree (projThree (LinearMap.funLeft ℚ ℚ ⇑(σ⁻¹) (embedThree v))) =
      LinearMap.funLeft ℚ ℚ ⇑(σ⁻¹) (embedThree v) := by
  let u : Fin 3 → ℚ := LinearMap.funLeft ℚ ℚ ⇑(σ⁻¹) (embedThree v)
  have hSum : u 0 + u 1 + u 2 = 0 := by
    have hEqSum : (∑ i : Fin 3, u i) = ∑ i : Fin 3, embedThree v i :=
      Equiv.sum_comp σ⁻¹ (fun i => embedThree v i)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hEqSum
    have hv := embedThree_vals v
    rw [hEqSum, hv.1, hv.2.1, hv.2.2]
    ring
  change embedThree (projThree u) = u
  have hp := projThree_vals u
  have he := embedThree_vals (projThree u)
  ext j
  fin_cases j
  · dsimp
    rw [he.1, hp.1, hp.2]
    linarith
  · dsimp
    rw [he.2.1, hp.1, hp.2]
    linarith
  · dsimp
    rw [he.2.2, hp.2]
    linarith

private theorem fin2_ext {u w : Fin 2 → ℚ} (h0 : u 0 = w 0) (h1 : u 1 = w 1) : u = w := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

/-- Concrete irreducible two-dimensional representation of `Equiv.Perm (Fin 3)` on `Fin 2 → ℚ`. -/
def s3StdRep : Equiv.Perm (Fin 3) →* Module.End ℚ (Fin 2 → ℚ) where
  toFun σ := projThree ∘ₗ LinearMap.funLeft ℚ ℚ ⇑(σ⁻¹) ∘ₗ embedThree
  map_one' := LinearMap.ext fun v => by
    have hv := embedThree_vals v
    have hp := projThree_vals (embedThree v)
    have hId : LinearMap.funLeft ℚ ℚ ⇑(1 : Equiv.Perm (Fin 3))⁻¹ (embedThree v) = embedThree v := by
      simp
    refine fin2_ext ?_ ?_
    · change projThree (LinearMap.funLeft ℚ ℚ ⇑(1 : Equiv.Perm (Fin 3))⁻¹ (embedThree v)) 0 = v 0
      rw [hId, hp.1, hv.1, hv.2.1]
      ring
    · change projThree (LinearMap.funLeft ℚ ℚ ⇑(1 : Equiv.Perm (Fin 3))⁻¹ (embedThree v)) 1 = v 1
      rw [hId, hp.2, hv.1, hv.2.1, hv.2.2]
      ring
  map_mul' σ₁ σ₂ := LinearMap.ext fun v => by
    change projThree (LinearMap.funLeft ℚ ℚ ⇑((σ₁ * σ₂)⁻¹) (embedThree v)) =
      projThree (LinearMap.funLeft ℚ ℚ ⇑(σ₁⁻¹)
        (embedThree (projThree (LinearMap.funLeft ℚ ℚ ⇑(σ₂⁻¹) (embedThree v)))))
    rw [permAct_sum_zero σ₂ v]
    congr 1

/-- Pointwise evaluation of `s3StdRep`. -/
@[scoped simp]
theorem s3StdRep_apply (σ : Equiv.Perm (Fin 3)) (v : Fin 2 → ℚ) :
    s3StdRep σ v = projThree (LinearMap.funLeft ℚ ℚ ⇑(σ⁻¹) (embedThree v)) := rfl

/-- Symmetric positive-definite `S₃`-invariant bilinear form `2 x₀ y₀ + 6 x₁ y₁` on `Fin 2 → ℚ`. -/
def s3InnerForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => 2 * x 0 * y 0 + 6 * x 1 * y 1)
    (fun _ _ _ => by
      dsimp
      ring)
    (fun _ _ _ => by
      dsimp
      ring)
    (fun _ _ _ => by
      dsimp
      ring)
    (fun _ _ _ => by
      dsimp
      ring)

/-- Closed ground verification that `s3InnerForm` is `S₃`-invariant and intertwines `s3StdRep`
with `contragredientRep s3StdRep`. -/
theorem isBranchingForm_s3Inner :
    IsBranchingForm (MonoidHom.id (Equiv.Perm (Fin 3))) s3StdRep s3StdRep s3InnerForm ∧
      IsIntertwiner s3StdRep (contragredientRep s3StdRep) s3InnerForm := by
  have hDot : ∀ x y : Fin 2 → ℚ,
      s3InnerForm x y = ∑ i : Fin 3, embedThree x i * embedThree y i := fun x y => by
    rw [Fin.sum_univ_three]
    have hx := embedThree_vals x
    have hy := embedThree_vals y
    unfold s3InnerForm
    rw [LinearMap.mk₂_apply, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
    ring
  have hBr : IsBranchingForm (MonoidHom.id _) s3StdRep s3StdRep s3InnerForm := fun σ x y => by
    rw [hDot, hDot, MonoidHom.id_apply, s3StdRep_apply, s3StdRep_apply,
      permAct_sum_zero σ x, permAct_sum_zero σ y]
    exact Equiv.sum_comp σ⁻¹ (fun i => embedThree x i * embedThree y i)
  exact ⟨hBr, (isBranchingForm_iff_intertwiner (MonoidHom.id _) s3StdRep s3StdRep
    s3InnerForm).mp hBr⟩

private theorem s3StdRep_swap_eval (σ : Equiv.Perm (Fin 3)) (v : Fin 2 → ℚ) :
    s3StdRep σ v 0 = (1 / 2 : ℚ) * (embedThree v (σ⁻¹ 0) - embedThree v (σ⁻¹ 1)) ∧
      s3StdRep σ v 1 = (1 / 6 : ℚ) *
        (embedThree v (σ⁻¹ 0) + embedThree v (σ⁻¹ 1) - 2 * embedThree v (σ⁻¹ 2)) :=
  projThree_vals (LinearMap.funLeft ℚ ℚ ⇑(σ⁻¹) (embedThree v))

private theorem s3StdRep_swap01_basis :
    s3StdRep (Equiv.swap 0 1) ![1, 0] = -![1, 0] ∧
      s3StdRep (Equiv.swap 0 1) ![0, 1] = ![0, 1] := by
  have hs : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hv0 := embedThree_vals ![1, 0]
  have hv1 := embedThree_vals ![0, 1]
  have hp0 := s3StdRep_swap_eval (Equiv.swap 0 1) ![1, 0]
  have hp1 := s3StdRep_swap_eval (Equiv.swap 0 1) ![0, 1]
  refine ⟨fin2_ext (by
      rw [hp0.1, Equiv.swap_inv, hs.1, hs.2.1, hv0.1, hv0.2.1]
      norm_num) (by
      rw [hp0.2, Equiv.swap_inv, hs.1, hs.2.1, hs.2.2, hv0.1, hv0.2.1, hv0.2.2]
      norm_num),
    fin2_ext (by
      rw [hp1.1, Equiv.swap_inv, hs.1, hs.2.1, hv1.1, hv1.2.1]
      norm_num) (by
      rw [hp1.2, Equiv.swap_inv, hs.1, hs.2.1, hs.2.2, hv1.1, hv1.2.1, hv1.2.2]
      norm_num)⟩

/-- Closed ground multiplicity-one theorem: `fixedSubmodule s3Subgroup.subtype s3StdRep` has
exact `ℚ`-dimension `1`. -/
theorem finrank_s3_fixed_eq_one :
    Module.finrank ℚ (fixedSubmodule s3Subgroup.subtype s3StdRep) = 1 := by
  let w₀ : Fin 2 → ℚ := ![0, 1]
  have hw₀Mem : w₀ ∈ fixedSubmodule s3Subgroup.subtype s3StdRep := fun h => by
    change (s3StdRep h.1) w₀ = w₀
    rcases s3Subgroup_cases h with hh | hh
    · rw [hh, map_one]
      rfl
    · rw [hh]
      exact s3StdRep_swap01_basis.2
  have hw₀Ne : w₀ ≠ 0 := fun hZero => by
    have hEval := congrFun hZero 1
    norm_num [w₀] at hEval
  apply finrank_eq_one_of_proportional _ hw₀Mem hw₀Ne
  intro w hw
  have hCoord0 := congrFun (hw ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩) 0
  have hs : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hp := (s3StdRep_swap_eval (Equiv.swap 0 1) w).1
  have hv := embedThree_vals w
  change s3StdRep (Equiv.swap 0 1) w 0 = w 0 at hCoord0
  rw [hp, Equiv.swap_inv, hs.1, hs.2, hv.1, hv.2.1] at hCoord0
  have hw0 : w 0 = 0 := by linarith
  exact ⟨w 1, fin2_ext (by simp [w₀, hw0]) (by simp [w₀])⟩

/-- Closed ground multiplicity-one theorem: `branchingSubmodule (MonoidHom.id _) s3StdRep s3StdRep`
has exact `ℚ`-dimension `1`. -/
theorem finrank_s3_branching_eq_one :
    Module.finrank ℚ (branchingSubmodule (MonoidHom.id (Equiv.Perm (Fin 3))) s3StdRep s3StdRep) =
      1 := by
  let _ : AddCommGroup ((Fin 2 → ℚ) →ₗ[ℚ] ℚ) := LinearMap.addCommGroup
  let _ : AddCommGroup ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ) := LinearMap.addCommGroup
  have hNe : s3InnerForm ≠ 0 := fun hZero => by
    have hEval := LinearMap.congr_fun (LinearMap.congr_fun hZero ![1, 0]) ![1, 0]
    norm_num [s3InnerForm] at hEval
  apply finrank_eq_one_of_proportional _ isBranchingForm_s3Inner.1 hNe
  intro B hB
  let e₀ : Fin 2 → ℚ := ![1, 0]
  let e₁ : Fin 2 → ℚ := ![0, 1]
  have hAct01 := s3StdRep_swap01_basis
  have hB01 : B e₀ e₁ = 0 := by
    have hInv := hB (Equiv.swap 0 1) e₀ e₁
    simp only [MonoidHom.id_apply, e₀, e₁, hAct01.1, hAct01.2, map_neg, LinearMap.neg_apply] at hInv
    linarith
  have hB10 : B e₁ e₀ = 0 := by
    have hInv := hB (Equiv.swap 0 1) e₁ e₀
    simp only [MonoidHom.id_apply, e₀, e₁, hAct01.1, hAct01.2, map_neg] at hInv
    linarith
  have hs : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hv0 := embedThree_vals e₀
  have hv1 := embedThree_vals e₁
  have hp0 := s3StdRep_swap_eval (Equiv.swap 1 2) e₀
  have hp1 := s3StdRep_swap_eval (Equiv.swap 1 2) e₁
  have hAct12_0 : s3StdRep (Equiv.swap 1 2) e₀ = (1 / 2 : ℚ) • e₀ + (1 / 2 : ℚ) • e₁ :=
    fin2_ext (by
      rw [hp0.1, Equiv.swap_inv, hs.1, hs.2.1, hv0.1, hv0.2.2]
      norm_num [e₀, e₁]) (by
      rw [hp0.2, Equiv.swap_inv, hs.1, hs.2.1, hs.2.2, hv0.1, hv0.2.1, hv0.2.2]
      norm_num [e₀, e₁])
  have hAct12_1 : s3StdRep (Equiv.swap 1 2) e₁ = (3 / 2 : ℚ) • e₀ - (1 / 2 : ℚ) • e₁ :=
    fin2_ext (by
      rw [hp1.1, Equiv.swap_inv, hs.1, hs.2.1, hv1.1, hv1.2.2]
      norm_num [e₀, e₁]) (by
      rw [hp1.2, Equiv.swap_inv, hs.1, hs.2.1, hs.2.2, hv1.1, hv1.2.1, hv1.2.2]
      norm_num [e₀, e₁])
  have hDiag : B e₁ e₁ = 3 * B e₀ e₀ := by
    have hInv := hB (Equiv.swap 1 2) e₀ e₁
    simp only [MonoidHom.id_apply, hAct12_0, hAct12_1, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB01, hB10] at hInv
    linarith
  refine ⟨(1 / 2 : ℚ) * B e₀ e₀, LinearMap.ext fun u => LinearMap.ext fun v => ?_⟩
  have hu : u = u 0 • e₀ + u 1 • e₁ := fin2_ext (by simp [e₀, e₁]) (by simp [e₀, e₁])
  have hv : v = v 0 • e₀ + v 1 • e₁ := fin2_ext (by simp [e₀, e₁]) (by simp [e₀, e₁])
  conv_lhs => rw [hu, hv]
  unfold s3InnerForm
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB01, hB10, hDiag, LinearMap.mk₂_apply]
  ring

/-- Unit-valued sign character `Equiv.Perm (Fin 3) →* ℚˣ`. -/
def s3SignChar : Equiv.Perm (Fin 3) →* ℚˣ :=
  (Units.map (Int.castRingHom ℚ).toMonoidHom).comp Equiv.Perm.sign

/-- Sign-twisted two-dimensional representation of `Equiv.Perm (Fin 3)` on `Fin 2 → ℚ`. -/
def s3AltRep : Equiv.Perm (Fin 3) →* Module.End ℚ (Fin 2 → ℚ) where
  toFun σ := (s3SignChar σ : ℚ) • s3StdRep σ
  map_one' := by simp
  map_mul' σ₁ σ₂ := LinearMap.ext fun v => funext fun j => by
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp,
      LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Closed ground verification that `s3InnerForm` is an `(S₃, s3SignChar)`-twisted branching form
for `(s3StdRep, s3AltRep)`. -/
theorem isTwistedForm_s3Inner :
    IsTwistedForm (MonoidHom.id (Equiv.Perm (Fin 3))) s3StdRep s3AltRep s3SignChar s3InnerForm := by
  intro σ u v
  have hStep : s3InnerForm (s3StdRep σ u) (s3StdRep σ v) = s3InnerForm u v :=
    isBranchingForm_s3Inner.1 σ u v
  change s3InnerForm (s3StdRep σ u) ((s3SignChar σ : ℚ) • s3StdRep σ v) =
    (s3SignChar σ : ℚ) • s3InnerForm u v
  rw [map_smul, hStep]

/-- Reducible direct-sum representation `s3StdRep ⊕ s3StdRep` on `(Fin 2 → ℚ) × (Fin 2 → ℚ)`. -/
def s3DoubleRep : Equiv.Perm (Fin 3) →* Module.End ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)) where
  toFun σ := (s3StdRep σ).prodMap (s3StdRep σ)
  map_one' := LinearMap.ext fun ⟨_, _⟩ => by simp
  map_mul' _ _ := LinearMap.ext fun ⟨_, _⟩ => by simp [mul_apply_eq_comp]

/-- Sharpness counterexample (irreducibility dropped): branching `s3DoubleRep` against `s3StdRep`
has multiplicity `2`, strictly exceeding `1`. -/
theorem finrank_s3DoubleRep_eq_two :
    Module.finrank ℚ
      (branchingSubmodule (MonoidHom.id (Equiv.Perm (Fin 3))) s3DoubleRep s3StdRep) = 2 := by
  let _ : AddCommGroup ((Fin 2 → ℚ) →ₗ[ℚ] ℚ) := LinearMap.addCommGroup
  let _ : AddCommGroup ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ) := LinearMap.addCommGroup
  let _ : AddCommGroup (((Fin 2 → ℚ) × (Fin 2 → ℚ)) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ) :=
    LinearMap.addCommGroup
  let inl : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) × (Fin 2 → ℚ) := LinearMap.inl ℚ _ _
  let inr : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) × (Fin 2 → ℚ) := LinearMap.inr ℚ _ _
  let fst : (Fin 2 → ℚ) × (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.fst ℚ _ _
  let snd : (Fin 2 → ℚ) × (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.snd ℚ _ _
  let splitEquiv :
      branchingSubmodule (MonoidHom.id (Equiv.Perm (Fin 3))) s3DoubleRep s3StdRep ≃ₗ[ℚ]
        branchingSubmodule (MonoidHom.id (Equiv.Perm (Fin 3))) s3StdRep s3StdRep ×
          branchingSubmodule (MonoidHom.id (Equiv.Perm (Fin 3))) s3StdRep s3StdRep :=
    { toFun := fun B =>
        (⟨B.1.comp inl, fun σ u v => by simpa [inl, s3DoubleRep] using B.2 σ (u, 0) v⟩,
         ⟨B.1.comp inr, fun σ u v => by simpa [inr, s3DoubleRep] using B.2 σ (0, u) v⟩)
      invFun := fun P =>
        ⟨P.1.1.comp fst + P.2.1.comp snd, fun σ u v =>
          congrArg₂ (· + ·) (P.1.2 σ u.1 v) (P.2.2 σ u.2 v)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun B => Subtype.ext (LinearMap.ext fun ⟨u₁, u₂⟩ => LinearMap.ext fun v => by
        change B.1 (u₁, 0) v + B.1 (0, u₂) v = B.1 (u₁, u₂) v
        have hPair : ((u₁, 0) : (Fin 2 → ℚ) × (Fin 2 → ℚ)) + (0, u₂) = (u₁, u₂) :=
          Prod.ext (by simp) (by simp)
        rw [← hPair, map_add, LinearMap.add_apply])
      right_inv := fun P => Prod.ext
        (Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [inl, fst, snd]))
        (Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [inr, fst, snd])) }
  rw [splitEquiv.finrank_eq, Module.finrank_prod, finrank_s3_branching_eq_one]

/-- Indicator of `swap 0 1` on `Equiv.Perm (Fin 3)`. -/
def swapZeroInd (σ : Equiv.Perm (Fin 3)) : ℚ := if σ = Equiv.swap 0 1 then 1 else 0

/-- Indicator of `swap 1 2` on `Equiv.Perm (Fin 3)`. -/
def swapTwoInd (σ : Equiv.Perm (Fin 3)) : ℚ := if σ = Equiv.swap 1 2 then 1 else 0

/-- Sharpness counterexample (Gelfand-Kazhdan transpose condition dropped): for the trivial
subgroup `⊥` of `Equiv.Perm (Fin 3)`, bi-invariant convolution is non-commutative and the fixed
subspace of `s3StdRep` has dimension `2 > 1`. -/
theorem s3_bot_noncomm_and_finrank_two :
    IsBiInvariant (⊥ : Subgroup (Equiv.Perm (Fin 3))).subtype swapZeroInd ∧
      IsBiInvariant (⊥ : Subgroup (Equiv.Perm (Fin 3))).subtype swapTwoInd ∧
      groupConv swapZeroInd swapTwoInd ≠ groupConv swapTwoInd swapZeroInd ∧
      Module.finrank ℚ
        (fixedSubmodule (⊥ : Subgroup (Equiv.Perm (Fin 3))).subtype s3StdRep) = 2 := by
  have hBotBi : ∀ f : Equiv.Perm (Fin 3) → ℚ,
      IsBiInvariant (⊥ : Subgroup (Equiv.Perm (Fin 3))).subtype f := by
    rintro f ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ σ
    rw [Subgroup.mem_bot] at hh₁ hh₂
    subst hh₁
    subst hh₂
    simp
  refine ⟨hBotBi _, hBotBi _, fun hEq => ?_, ?_⟩
  · let g₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hEval := congrFun hEq g₀
    have hLhs : groupConv swapZeroInd swapTwoInd g₀ = 1 := by
      dsimp [groupConv]
      rw [Fintype.sum_eq_single (Equiv.swap 0 1)]
      · simp [swapZeroInd, swapTwoInd, g₀]
      · exact fun _ hy => by simp [swapZeroInd, hy]
    have hRhs : groupConv swapTwoInd swapZeroInd g₀ = 0 := by
      dsimp [groupConv]
      rw [Fintype.sum_eq_single (Equiv.swap 1 2)]
      · have hNeSwap : Equiv.swap (1 : Fin 3) 2 * g₀ ≠ Equiv.swap 0 1 := fun hBad =>
          (by decide : ((Equiv.swap (1 : Fin 3) 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) :
            Equiv.Perm (Fin 3)) 0) ≠ Equiv.swap (0 : Fin 3) 1 0) (Equiv.Perm.ext_iff.mp hBad 0)
        simp [swapTwoInd, swapZeroInd, hNeSwap]
      · exact fun _ hy => by simp [swapTwoInd, hy]
    rw [hLhs, hRhs] at hEval
    norm_num at hEval
  · have hTop : fixedSubmodule (⊥ : Subgroup (Equiv.Perm (Fin 3))).subtype s3StdRep = ⊤ := by
      ext v
      simp only [mem_fixedSubmodule, Submodule.mem_top, iff_true]
      rintro ⟨h, hh⟩
      rw [Subgroup.mem_bot] at hh
      subst hh
      simp
    rw [hTop, finrank_top, Module.finrank_pi]
    simp

end RepresentationTheory.RealReductive.UnitaryBranchingBound
