module

public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic

import PaperLib.RepresentationTheory.PolynomialFunctor.CoinvariantSymmetric

/-!
# Module-Level Schur Functors, Homogeneous Polynomial Scaling, and Schur–Weyl Evaluation

This module develops the equivariant homomorphism model of module-level Schur functors
$\mathbb{S}_\pi(V) = \mathrm{Hom}_{\mathfrak{S}_\iota}(M_\pi, V^{\otimes \iota})$ over arbitrary
commutative semirings, their covariant functoriality and general linear actions, degree-$|\iota|$
homogeneous polynomial rescaling with nontrivial rational witnesses, and the canonical
single-summand and direct-sum Schur–Weyl evaluation pairings.

## Main declarations

* `Representation.SchurFunctor`, `Representation.SchurFunctor.map`,
  `Representation.SchurFunctor.congr`, `Representation.SchurFunctor.precomp`,
  `Representation.SchurFunctor.congrRep`: Hom Schur functor module and bivariant functoriality.
* `Representation.SchurFunctor.endMonoidHom`, `Representation.SchurFunctor.glRepresentation`,
  `Representation.SchurFunctor.glRepresentation_toLin_eq_tensorPowerIntertwiningRep`:
  $\mathrm{End}_R(V)$-action, $\mathrm{GL}_R(V)$-representation, and `TauCeti` bridge.
* `Representation.IsHomogeneousPolyMap`, `Representation.SchurFunctor.isHomogeneousPolyMap_map`,
  `Representation.SchurFunctor.not_isHomogeneousPolyMap_map_trivial_rat_of_ne`: degree-$d$
  homogeneity and nontrivial degree separation over $\mathbb{Q}$.
* `Representation.SchurFunctor.evalBilin`, `Representation.SchurFunctor.evalLinearMap`,
  `Representation.SchurFunctor.evalIntertwiningMap`,
  `Representation.SchurFunctor.evalLinearMap_comp_map`,
  `Representation.SchurFunctor.directSumEvalLinearMap`,
  `Representation.SchurFunctor.directSumEvalIntertwiningMap`,
  `Representation.SchurFunctor.directSumEvalLinearMap_comp_lmap`: single-summand and direct-sum
  Schur–Weyl evaluation pairings, $\mathfrak{S}_\iota$-equivariance, and naturality.
-/

public section

open DirectSum
open scoped TensorProduct

universe u v v' v'' w x x' x'' z

namespace Representation
/-! ### Module-Level Hom Schur Functors and Functoriality -/

/-- The module-level Hom Schur functor $\mathbb{S}_\pi(V) =
\mathrm{Hom}_{\mathfrak{S}_\iota}(M_\pi, V^{\otimes \iota})$ associated to an index type $\iota$,
an $R$-module $V$, and an $\mathfrak{S}_\iota$-representation $\rho_\pi$ on $M_\pi$. -/
abbrev SchurFunctor (R : Type u) (ι : Type w) (V : Type v) {Mπ : Type x} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid Mπ] [Module R Mπ]
    (ρπ : Representation R (Equiv.Perm ι) Mπ) : Type _ :=
  ρπ.IntertwiningMap (PiTensorProduct.reindexRepresentation R V ι)

/-- Definitional identification of `Representation.SchurFunctor` with
`Representation.IntertwiningMap` into `PiTensorProduct.reindexRepresentation`. -/
lemma schurFunctor_def (R : Type u) (ι : Type w) (V : Type v) {Mπ : Type x} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid Mπ] [Module R Mπ]
    (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    SchurFunctor R ι V ρπ =
      ρπ.IntertwiningMap (PiTensorProduct.reindexRepresentation R V ι) :=
  rfl

section SchurFunctorBasic
variable {R : Type u} {ι : Type w} [CommSemiring R]

namespace SchurFunctor
section CovariantMap
variable {V : Type v} {W : Type v'} {U : Type v''} {Mπ : Type x}
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid U] [Module R U] [AddCommMonoid Mπ] [Module R Mπ]

/-- Covariant $R$-linear map $\mathbb{S}_\pi(f) : \mathbb{S}_\pi(V) \to \mathbb{S}_\pi(W)$ induced
by an $R$-linear map $f : V \to W$ via post-composition with $f^{\otimes \iota}$. -/
noncomputable def map (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : V →ₗ[R] W) :
    SchurFunctor R ι V ρπ →ₗ[R] SchurFunctor R ι W ρπ :=
  IntertwiningMap.llcomp ρπ (PiTensorProduct.reindexRepresentation R V ι)
    (PiTensorProduct.reindexRepresentation R W ι) (PiTensorProduct.diagIntertwiningMap ι f)

@[simp, grind =] lemma map_apply_apply (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : V →ₗ[R] W)
    (Φ : SchurFunctor R ι V ρπ) (m : Mπ) :
    map ρπ f Φ m = (PiTensorProduct.map fun _ : ι ↦ f) (Φ m) := by
  simp [map, ← IntertwiningMap.comp_def]

@[simp, grind =] lemma map_toLinearMap (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : V →ₗ[R] W)
    (Φ : SchurFunctor R ι V ρπ) :
    (map ρπ f Φ).toLinearMap = (PiTensorProduct.map fun _ : ι ↦ f) ∘ₗ Φ.toLinearMap :=
  LinearMap.ext (map_apply_apply ρπ f Φ)

/-- Functoriality of `Representation.SchurFunctor.map` on identity maps:
$\mathbb{S}_\pi(\mathrm{id}_V) = \mathrm{id}_{\mathbb{S}_\pi(V)}$. -/
@[simp] theorem map_id (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    map ρπ (LinearMap.id : V →ₗ[R] V) = LinearMap.id := by ext Φ m; simp

/-- Covariant composition law for `Representation.SchurFunctor.map`:
$\mathbb{S}_\pi(g \circ f) = \mathbb{S}_\pi(g) \circ \mathbb{S}_\pi(f)$. -/
theorem map_comp (ρπ : Representation R (Equiv.Perm ι) Mπ) (g : W →ₗ[R] U) (f : V →ₗ[R] W) :
    map ρπ (g ∘ₗ f) = map ρπ g ∘ₗ map ρπ f := by ext Φ m; simp [PiTensorProduct.map_comp]

/-- Canonical $R$-linear isomorphism $\mathbb{S}_\pi(V) \simeq_R \mathbb{S}_\pi(W)$ induced by an
$R$-linear isomorphism $e : V \simeq_R W$. -/
noncomputable def congr (ρπ : Representation R (Equiv.Perm ι) Mπ) (e : V ≃ₗ[R] W) :
    SchurFunctor R ι V ρπ ≃ₗ[R] SchurFunctor R ι W ρπ :=
  LinearEquiv.ofLinearMap (map ρπ e.toLinearMap) (map ρπ e.symm.toLinearMap)
    (by rw [← map_comp, LinearEquiv.comp_symm, map_id])
    (by rw [← map_comp, LinearEquiv.symm_comp, map_id])

lemma congr_def (ρπ : Representation R (Equiv.Perm ι) Mπ) (e : V ≃ₗ[R] W) :
    (congr ρπ e).toLinearMap = map ρπ e.toLinearMap := by rfl

@[simp, grind =] lemma congr_apply_apply (ρπ : Representation R (Equiv.Perm ι) Mπ) (e : V ≃ₗ[R] W)
    (Φ : SchurFunctor R ι V ρπ) (m : Mπ) :
    congr ρπ e Φ m = (PiTensorProduct.map fun _ : ι ↦ e.toLinearMap) (Φ m) :=
  map_apply_apply ρπ e.toLinearMap Φ m

@[simp, grind =] lemma congr_symm (ρπ : Representation R (Equiv.Perm ι) Mπ) (e : V ≃ₗ[R] W) :
    (congr ρπ e).symm = congr ρπ e.symm := by rfl

@[simp] lemma congr_refl (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    congr ρπ (LinearEquiv.refl R V) = LinearEquiv.refl R (SchurFunctor R ι V ρπ) := by ext Φ m; simp

lemma congr_trans (ρπ : Representation R (Equiv.Perm ι) Mπ) (e₁ : V ≃ₗ[R] W) (e₂ : W ≃ₗ[R] U) :
    (congr ρπ e₁).trans (congr ρπ e₂) = congr ρπ (e₁.trans e₂) := by
  apply LinearEquiv.toLinearMap_injective
  rw [LinearEquiv.coe_trans, congr_def, congr_def, congr_def, LinearEquiv.coe_trans, map_comp]
end CovariantMap

section RepFunctoriality
variable (V : Type v) [AddCommMonoid V] [Module R V] {Mπ₁ : Type x} {Mπ₂ : Type x'} {Mπ₃ : Type x''}
variable [AddCommMonoid Mπ₁] [Module R Mπ₁] [AddCommMonoid Mπ₂] [Module R Mπ₂]
  [AddCommMonoid Mπ₃] [Module R Mπ₃]
variable {ρπ₁ : Representation R (Equiv.Perm ι) Mπ₁}
  {ρπ₂ : Representation R (Equiv.Perm ι) Mπ₂}
  {ρπ₃ : Representation R (Equiv.Perm ι) Mπ₃}

/-- Contravariant $R$-linear map $\mathbb{S}_{\pi_2}(V) \to \mathbb{S}_{\pi_1}(V)$ induced by
pre-composing with $\psi : \rho_{\pi_1} \to \rho_{\pi_2}$. -/
noncomputable def precomp (ψ : ρπ₁.IntertwiningMap ρπ₂) :
    SchurFunctor R ι V ρπ₂ →ₗ[R] SchurFunctor R ι V ρπ₁ :=
  (IntertwiningMap.llcomp ρπ₁ ρπ₂ (PiTensorProduct.reindexRepresentation R V ι)).flip ψ

lemma precomp_def (ψ : ρπ₁.IntertwiningMap ρπ₂) :
    precomp V ψ =
      (IntertwiningMap.llcomp ρπ₁ ρπ₂
        (PiTensorProduct.reindexRepresentation R V ι)).flip ψ := by rfl

@[simp, grind =]
lemma precomp_apply_apply (ψ : ρπ₁.IntertwiningMap ρπ₂) (Φ : SchurFunctor R ι V ρπ₂) (m : Mπ₁) :
    precomp V ψ Φ m = Φ (ψ m) := by rfl

@[simp] lemma precomp_id (ρπ : Representation R (Equiv.Perm ι) Mπ₁) :
    precomp V (IntertwiningMap.id ρπ) = LinearMap.id := by ext Φ m; rfl

lemma precomp_comp (ψ₂ : ρπ₂.IntertwiningMap ρπ₃) (ψ₁ : ρπ₁.IntertwiningMap ρπ₂) :
    precomp V (ψ₂.comp ψ₁) = precomp V ψ₁ ∘ₗ precomp V ψ₂ := by ext Φ m; rfl

/-- Canonical $R$-linear isomorphism $\mathbb{S}_{\pi_1}(V) \simeq_R \mathbb{S}_{\pi_2}(V)$ induced
by an $\mathfrak{S}_\iota$-equivariant isomorphism $e : \rho_{\pi_1} \simeq \rho_{\pi_2}$. -/
noncomputable def congrRep (e : ρπ₁.Equiv ρπ₂) :
    SchurFunctor R ι V ρπ₁ ≃ₗ[R] SchurFunctor R ι V ρπ₂ :=
  LinearEquiv.ofLinearMap (precomp V e.symm.toIntertwiningMap) (precomp V e.toIntertwiningMap)
    (by ext Φ m; simp) (by ext Φ m; simp)

lemma congrRep_def (e : ρπ₁.Equiv ρπ₂) :
    (congrRep V e).toLinearMap = precomp V e.symm.toIntertwiningMap := by rfl

@[simp, grind =]
lemma congrRep_apply_apply (e : ρπ₁.Equiv ρπ₂) (Φ : SchurFunctor R ι V ρπ₁) (m : Mπ₂) :
    congrRep V e Φ m = Φ (e.symm m) := by rfl

@[simp, grind =]
lemma congrRep_symm (e : ρπ₁.Equiv ρπ₂) : (congrRep V e).symm = congrRep V e.symm := by rfl

@[simp] lemma congrRep_refl (ρπ : Representation R (Equiv.Perm ι) Mπ₁) :
    congrRep V (Equiv.refl ρπ) = LinearEquiv.refl R (SchurFunctor R ι V ρπ) := by ext Φ m; rfl

lemma congrRep_trans (e₁ : ρπ₁.Equiv ρπ₂) (e₂ : ρπ₂.Equiv ρπ₃) :
    (congrRep V e₁).trans (congrRep V e₂) = congrRep V (e₁.trans e₂) := by ext Φ m; rfl
end RepFunctoriality

section EndAndGL
variable (V : Type v) {Mπ : Type x} [AddCommMonoid V] [Module R V] [AddCommMonoid Mπ] [Module R Mπ]

/-- Multiplicative monoid homomorphism $\mathrm{End}_R(V) \to \mathrm{End}_R(\mathbb{S}_\pi(V))$
sending each endomorphism $f$ to $\mathbb{S}_\pi(f)$. -/
noncomputable def endMonoidHom (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    Module.End R V →* Module.End R (SchurFunctor R ι V ρπ) where
  toFun f := map ρπ f
  map_one' := map_id ρπ
  map_mul' f g := map_comp ρπ f g

lemma endMonoidHom_def (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : Module.End R V) :
    endMonoidHom V ρπ f = map ρπ f := by rfl

@[simp, grind =]
lemma endMonoidHom_apply (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : Module.End R V)
    (Φ : SchurFunctor R ι V ρπ) :
    endMonoidHom V ρπ f Φ = map ρπ f Φ := by rfl

@[grind =]
lemma endMonoidHom_apply_apply (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : Module.End R V)
    (Φ : SchurFunctor R ι V ρπ) (m : Mπ) :
    endMonoidHom V ρπ f Φ m = (PiTensorProduct.map fun _ : ι ↦ f) (Φ m) :=
  map_apply_apply ρπ f Φ m

/-- Canonical $R$-linear representation of the general linear group $\mathrm{GL}_R(V) =
\mathrm{End}_R(V)^\times$ on $\mathbb{S}_\pi(V)$. -/
noncomputable def glRepresentation (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    Representation R (Module.End R V)ˣ (SchurFunctor R ι V ρπ) :=
  (endMonoidHom V ρπ).comp (Units.coeHom (Module.End R V))

lemma glRepresentation_def (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    glRepresentation V ρπ = (endMonoidHom V ρπ).comp (Units.coeHom (Module.End R V)) := by rfl

@[simp, grind =]
lemma glRepresentation_apply (ρπ : Representation R (Equiv.Perm ι) Mπ) (g : (Module.End R V)ˣ) :
    glRepresentation V ρπ g = map ρπ (g : V →ₗ[R] V) := by rfl

@[grind =] lemma glRepresentation_apply_apply (ρπ : Representation R (Equiv.Perm ι) Mπ)
    (g : (Module.End R V)ˣ) (Φ : SchurFunctor R ι V ρπ) (m : Mπ) :
    glRepresentation V ρπ g Φ m = (PiTensorProduct.map fun _ : ι ↦ (g : V →ₗ[R] V)) (Φ m) :=
  map_apply_apply ρπ (g : V →ₗ[R] V) Φ m
end EndAndGL
end SchurFunctor
end SchurFunctorBasic

namespace SchurFunctor
section PermTensorEquiv
variable {k : Type u} [CommSemiring k] (n d : ℕ) {Mπ : Type x} [AddCommMonoid Mπ] [Module k Mπ]

/-- Canonical $k$-linear identification between
`Representation.SchurFunctor k (Fin d) (Fin n → k) ρπ` and
`ρπ.IntertwiningMap (TauCeti.permTensorAction k n d)` induced by `TauCeti.permTensorAction_def`. -/
noncomputable def permTensorActionEquiv (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ) :
    SchurFunctor k (Fin d) (Fin n → k) ρπ ≃ₗ[k]
      ρπ.IntertwiningMap (TauCeti.permTensorAction k n d) where
  toFun Φ := ⟨Φ.toLinearMap, fun σ ↦ by
    simpa only [TauCeti.permTensorAction_def] using Φ.isIntertwining' σ⟩
  invFun Ψ := ⟨Ψ.toLinearMap, fun σ ↦ by
    simpa only [TauCeti.permTensorAction_def] using Ψ.isIntertwining' σ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permTensorActionEquiv_def (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ)
    (Φ : SchurFunctor k (Fin d) (Fin n → k) ρπ) :
    (permTensorActionEquiv n d ρπ Φ).toLinearMap = Φ.toLinearMap := by rfl

@[simp, grind =]
lemma permTensorActionEquiv_apply_apply (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ)
    (Φ : SchurFunctor k (Fin d) (Fin n → k) ρπ) (m : Mπ) :
    permTensorActionEquiv n d ρπ Φ m = Φ m := by rfl

@[simp, grind =]
lemma permTensorActionEquiv_symm_apply_apply (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ)
    (Ψ : ρπ.IntertwiningMap (TauCeti.permTensorAction k n d)) (m : Mπ) :
    (permTensorActionEquiv n d ρπ).symm Ψ m = Ψ m := by rfl
end PermTensorEquiv

section ClassicalGLBridge
variable {k : Type u} [CommRing k] {n d : ℕ} {Mπ : Type x} [AddCommGroup Mπ] [Module k Mπ]

/-- Over a commutative ring $k$, `Representation.SchurFunctor.glRepresentation` on $V = k^n$ with
$\iota = \{0, \dots, d - 1\}$ agrees along `Matrix.GeneralLinearGroup.toLin` with
`TauCeti.tensorPowerIntertwiningRep` under `Representation.SchurFunctor.permTensorActionEquiv`. -/
theorem glRepresentation_toLin_eq_tensorPowerIntertwiningRep
    (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ) (g : Matrix.GeneralLinearGroup (Fin n) k) :
    (permTensorActionEquiv n d ρπ).conj
        (glRepresentation (Fin n → k) ρπ (Matrix.GeneralLinearGroup.toLin g)) =
      TauCeti.tensorPowerIntertwiningRep ρπ g := by
  have hlin :
      ((Matrix.GeneralLinearGroup.toLin g : (Module.End k (Fin n → k))ˣ) :
          (Fin n → k) →ₗ[k] (Fin n → k)) =
        TauCeti.stdRep k n g := by ext v; simp [Matrix.GeneralLinearGroup.coe_toLin]
  ext Ψ m
  simp [LinearEquiv.conj_apply, hlin, TauCeti.tensorPowerIntertwiningRep_apply_apply]

/-- Canonical $\mathrm{GL}_n(k)$-equivariant isomorphism between the `toLin` pullback of
`Representation.SchurFunctor.glRepresentation` and `TauCeti.tensorPowerIntertwiningRep`. -/
noncomputable def glRepresentationToLinEquiv (n d : ℕ)
    (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ) :
    Representation.Equiv
      ((glRepresentation (Fin n → k) ρπ).comp Matrix.GeneralLinearGroup.toLin.toMonoidHom)
      (TauCeti.tensorPowerIntertwiningRep ρπ) :=
  Representation.Equiv.mk (permTensorActionEquiv n d ρπ) fun g ↦ by
    rw [← glRepresentation_toLin_eq_tensorPowerIntertwiningRep ρπ g]
    ext Φ m
    simp [LinearEquiv.conj_apply]

lemma glRepresentationToLinEquiv_def (n d : ℕ) (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ) :
    (glRepresentationToLinEquiv n d ρπ).toLinearEquiv = permTensorActionEquiv n d ρπ := by rfl

@[simp, grind =] lemma glRepresentationToLinEquiv_apply_apply (n d : ℕ)
    (ρπ : Representation k (Equiv.Perm (Fin d)) Mπ)
    (Φ : SchurFunctor k (Fin d) (Fin n → k) ρπ) (m : Mπ) :
    glRepresentationToLinEquiv n d ρπ Φ m = Φ m := by rfl
end ClassicalGLBridge
end SchurFunctor

/-! ### Homogeneous Polynomial Map Predicate and Nontrivial Degree Witnesses -/

section HomogeneousPolyMap
variable {R : Type u} [CommSemiring R]

section Predicate
variable {V : Type v} {W : Type v'} {A : Type x} {B : Type x'}
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

/-- A map $P : \mathrm{Hom}_R(V, W) \to \mathrm{Hom}_R(A, B)$ is homogeneous of degree $d$ if
$P(c \cdot f) = c^d \cdot P(f)$ for all $c \in R$ and $f : V \to W$. -/
def IsHomogeneousPolyMap (P : (V →ₗ[R] W) → (A →ₗ[R] B)) (d : ℕ) : Prop :=
  ∀ (c : R) (f : V →ₗ[R] W), P (c • f) = c ^ d • P f

lemma isHomogeneousPolyMap_def (P : (V →ₗ[R] W) → (A →ₗ[R] B)) (d : ℕ) :
    IsHomogeneousPolyMap P d = ∀ (c : R) (f : V →ₗ[R] W), P (c • f) = c ^ d • P f := by rfl

@[simp, grind =] lemma isHomogeneousPolyMap_iff {P : (V →ₗ[R] W) → (A →ₗ[R] B)} {d : ℕ} :
    IsHomogeneousPolyMap P d ↔ ∀ (c : R) (f : V →ₗ[R] W), P (c • f) = c ^ d • P f := Iff.rfl

/-- The zero map $\mathrm{Hom}_R(V, W) \to \mathrm{Hom}_R(A, B)$ is homogeneous of every degree
$d \in \mathbb{N}$. -/
theorem IsHomogeneousPolyMap.zero (d : ℕ) :
    IsHomogeneousPolyMap (fun _ : V →ₗ[R] W ↦ (0 : A →ₗ[R] B)) d := fun c _ ↦ by rw [smul_zero]

/-- Composition of homogeneous maps of degrees $d_1$ and $d_2$ is homogeneous of degree
$d_1 \cdot d_2$. -/
theorem IsHomogeneousPolyMap.comp {C : Type z} {D : Type w} [AddCommMonoid C] [Module R C]
    [AddCommMonoid D] [Module R D] {Q : (A →ₗ[R] B) → (C →ₗ[R] D)}
    {P : (V →ₗ[R] W) → (A →ₗ[R] B)} {d₁ d₂ : ℕ}
    (hQ : IsHomogeneousPolyMap Q d₂) (hP : IsHomogeneousPolyMap P d₁) :
    IsHomogeneousPolyMap (Q ∘ P) (d₁ * d₂) := fun c f ↦ by
  change Q (P (c • f)) = c ^ (d₁ * d₂) • Q (P f)
  rw [hP c f, hQ (c ^ d₁) (P f), pow_mul]
end Predicate

/-- The identity map on $\mathrm{Hom}_R(V, W)$ is homogeneous of degree $1$. -/
theorem IsHomogeneousPolyMap.id {V : Type v} {W : Type v'} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] : IsHomogeneousPolyMap (fun f : V →ₗ[R] W ↦ f) 1 :=
  fun c f ↦ by rw [pow_one]

namespace SchurFunctor
variable {ι : Type w} [Fintype ι] {V : Type v} {W : Type v'} {Mπ : Type x}
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Mπ] [Module R Mπ]

/-- When $\iota$ is finite, rescaling $f : V \to W$ by $c \in R$ scales $\mathbb{S}_\pi(c \cdot f)$
by $c^{|\iota|}$. -/
theorem map_smul_linearMap (ρπ : Representation R (Equiv.Perm ι) Mπ) (c : R) (f : V →ₗ[R] W) :
    map ρπ (c • f) = c ^ Fintype.card ι • map ρπ f := by
  ext Φ m
  simp [PiTensorProduct.map_const_smul]

/-- When $\iota$ is finite, `Representation.SchurFunctor.map ρπ` is a homogeneous polynomial map
of degree $|\iota|$. -/
theorem isHomogeneousPolyMap_map (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    IsHomogeneousPolyMap (map ρπ (V := V) (W := W)) (Fintype.card ι) :=
  map_smul_linearMap ρπ
end SchurFunctor
end HomogeneousPolyMap

section RationalWitnesses
namespace SchurFunctor
private noncomputable def ratTrivialUnitIntertwiner (d : ℕ) :
    SchurFunctor ℚ (Fin d) ℚ (Representation.trivial ℚ (Equiv.Perm (Fin d)) ℚ) where
  toLinearMap :=
    { toFun := fun q ↦ q • PiTensorProduct.tprod ℚ (fun _ : Fin d ↦ (1 : ℚ))
      map_add' := fun x y ↦ add_smul x y _
      map_smul' := fun c x ↦ by simp [mul_smul] }
  isIntertwining' σ := by ext; simp

private lemma ratTrivialProduct_unit (d : ℕ) :
    PiTensorProduct.lift (MultilinearMap.mkPiRing ℚ (Fin d) (1 : ℚ))
        (ratTrivialUnitIntertwiner d 1) = 1 := by
  simp [ratTrivialUnitIntertwiner]

/-- Over $\mathbb{Q}$, the Hom Schur functor module associated to $V = \mathbb{Q}$ and the trivial
$\mathfrak{S}_d$-representation on $\mathbb{Q}$ is nontrivial for every $d \in \mathbb{N}$. -/
instance instNontrivialTrivialRat (d : ℕ) :
    Nontrivial
      (SchurFunctor ℚ (Fin d) ℚ (Representation.trivial ℚ (Equiv.Perm (Fin d)) ℚ)) := by
  refine ⟨ratTrivialUnitIntertwiner d, 0, fun h0 ↦ one_ne_zero (α := ℚ) ?_⟩
  have h1 :
      PiTensorProduct.lift (MultilinearMap.mkPiRing ℚ (Fin d) (1 : ℚ))
        (ratTrivialUnitIntertwiner d 1) = 0 := by rw [h0]; simp
  exact (ratTrivialProduct_unit d).symm.trans h1

/-- Positive witness: for every $d \in \mathbb{N}$, `Representation.SchurFunctor.map` for the
trivial $\mathfrak{S}_d$-representation on $V = W = \mathbb{Q}$ is homogeneous of degree $d$. -/
theorem isHomogeneousPolyMap_map_trivial_rat (d : ℕ) :
    IsHomogeneousPolyMap
      (map (V := ℚ) (W := ℚ) (Representation.trivial ℚ (Equiv.Perm (Fin d)) ℚ)) d := by
  simpa only [Fintype.card_fin] using
    isHomogeneousPolyMap_map (V := ℚ) (W := ℚ)
      (Representation.trivial ℚ (Equiv.Perm (Fin d)) ℚ)

/-- Negative witness: whenever $d \ne d'$, `Representation.SchurFunctor.map` for the trivial
$\mathfrak{S}_d$-representation on $V = W = \mathbb{Q}$ is not homogeneous of degree $d'$. -/
theorem not_isHomogeneousPolyMap_map_trivial_rat_of_ne {d d' : ℕ} (hne : d ≠ d') :
    ¬ IsHomogeneousPolyMap
        (map (V := ℚ) (W := ℚ) (Representation.trivial ℚ (Equiv.Perm (Fin d)) ℚ)) d' := by
  intro hhom
  have hdeg := isHomogeneousPolyMap_map_trivial_rat d 2 (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  have hdeg' := hhom 2 (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  have heq :
      ((2 : ℚ) ^ d • map (Representation.trivial ℚ (Equiv.Perm (Fin d)) ℚ)
          (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (ratTrivialUnitIntertwiner d) 1 =
        ((2 : ℚ) ^ d' • map (Representation.trivial ℚ (Equiv.Perm (Fin d)) ℚ)
          (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (ratTrivialUnitIntertwiner d) 1 :=
    congr_arg (fun L ↦ L (ratTrivialUnitIntertwiner d) 1) (hdeg.symm.trans hdeg')
  have hprod :=
    congr_arg (PiTensorProduct.lift (MultilinearMap.mkPiRing ℚ (Fin d) (1 : ℚ))) heq
  simp only [LinearMap.smul_apply, IntertwiningMap.smul_apply, map_id, LinearMap.id_apply,
    map_smul, ratTrivialProduct_unit, smul_eq_mul, mul_one] at hprod
  have hcast : ((2 ^ d : ℕ) : ℚ) = ((2 ^ d' : ℕ) : ℚ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hprod
  exact hne (Nat.pow_right_injective (by decide : 1 < 2) (Nat.cast_injective hcast))
end SchurFunctor
end RationalWitnesses

/-! ### Schur–Weyl Canonical Evaluation and Direct-Sum Evaluation -/

section SchurWeylEvaluation
variable {R : Type u} {ι : Type w} [CommSemiring R]

namespace SchurFunctor
section SingleSummand
variable (V : Type v) {Mπ : Type x} [AddCommMonoid V] [Module R V] [AddCommMonoid Mπ] [Module R Mπ]

/-- Bilinear Schur–Weyl evaluation map $\mathbb{S}_\pi(V) \to M_\pi \to V^{\otimes \iota}$ sending
$(\Phi, m) \mapsto \Phi(m)$. -/
noncomputable def evalBilin (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    SchurFunctor R ι V ρπ →ₗ[R] Mπ →ₗ[R] (⨂[R] _ : ι, V) :=
  IntertwiningMap.toLinearMapl ρπ (PiTensorProduct.reindexRepresentation R V ι)

lemma evalBilin_def (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    evalBilin V ρπ =
      IntertwiningMap.toLinearMapl ρπ (PiTensorProduct.reindexRepresentation R V ι) := by rfl

@[simp, grind =] lemma evalBilin_apply (ρπ : Representation R (Equiv.Perm ι) Mπ)
    (Φ : SchurFunctor R ι V ρπ) (m : Mπ) : evalBilin V ρπ Φ m = Φ m := by rfl

/-- Canonical $R$-linear Schur–Weyl evaluation pairing
$\mathrm{ev}_{\pi, V} : \mathbb{S}_\pi(V) \otimes_R M_\pi \to V^{\otimes \iota}$ sending
$\Phi \otimes m \mapsto \Phi(m)$. -/
noncomputable def evalLinearMap (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    SchurFunctor R ι V ρπ ⊗[R] Mπ →ₗ[R] (⨂[R] _ : ι, V) :=
  TensorProduct.lift (evalBilin V ρπ)

lemma evalLinearMap_def (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    evalLinearMap V ρπ = TensorProduct.lift (evalBilin V ρπ) := by rfl

@[simp, grind =] lemma evalLinearMap_tmul (ρπ : Representation R (Equiv.Perm ι) Mπ)
    (Φ : SchurFunctor R ι V ρπ) (m : Mπ) : evalLinearMap V ρπ (Φ ⊗ₜ[R] m) = Φ m := by rfl

/-- The Schur–Weyl evaluation map $\mathbb{S}_\pi(V) \otimes_R M_\pi \to V^{\otimes \iota}$ bundled
as an $\mathfrak{S}_\iota$-intertwining map (with trivial action on $\mathbb{S}_\pi(V)$). -/
noncomputable def evalIntertwiningMap (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    ((Representation.trivial R (Equiv.Perm ι)
        (SchurFunctor R ι V ρπ)).tprod ρπ).IntertwiningMap
      (PiTensorProduct.reindexRepresentation R V ι) where
  toLinearMap := evalLinearMap V ρπ
  isIntertwining' σ :=
    TensorProduct.ext' fun Φ m ↦ by
      simpa only [LinearMap.comp_apply, tprod_apply, TensorProduct.map_tmul, trivial_apply,
        evalLinearMap_tmul] using
        IntertwiningMap.isIntertwining ρπ (PiTensorProduct.reindexRepresentation R V ι) Φ σ m

@[simp, grind =] lemma evalIntertwiningMap_toLinearMap (ρπ : Representation R (Equiv.Perm ι) Mπ) :
    (evalIntertwiningMap V ρπ).toLinearMap = evalLinearMap V ρπ := by rfl

@[simp, grind =] lemma evalIntertwiningMap_tmul (ρπ : Representation R (Equiv.Perm ι) Mπ)
    (Φ : SchurFunctor R ι V ρπ) (m : Mπ) : evalIntertwiningMap V ρπ (Φ ⊗ₜ[R] m) = Φ m := by rfl
end SingleSummand

section SingleSummandNaturality
variable {V : Type v} {W : Type v'} {Mπ : Type x}
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid Mπ]
  [Module R Mπ]

/-- Naturality of Schur–Weyl evaluation under $f : V \to W$:
$\mathrm{ev}_{\pi, W} \circ (\mathbb{S}_\pi(f) \otimes \mathrm{id}_{M_\pi}) =
f^{\otimes \iota} \circ \mathrm{ev}_{\pi, V}$. -/
theorem evalLinearMap_comp_map (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : V →ₗ[R] W) :
    evalLinearMap W ρπ ∘ₗ TensorProduct.map (map ρπ f) LinearMap.id =
      (PiTensorProduct.map fun _ : ι ↦ f) ∘ₗ evalLinearMap V ρπ :=
  TensorProduct.ext' fun Φ m ↦ by simp

/-- Elementwise naturality of `Representation.SchurFunctor.evalLinearMap` under $f : V \to W$. -/
theorem evalLinearMap_map_apply (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : V →ₗ[R] W)
    (z : SchurFunctor R ι V ρπ ⊗[R] Mπ) :
    evalLinearMap W ρπ (TensorProduct.map (map ρπ f) LinearMap.id z) =
      (PiTensorProduct.map fun _ : ι ↦ f) (evalLinearMap V ρπ z) :=
  DFunLike.congr_fun (evalLinearMap_comp_map ρπ f) z
end SingleSummandNaturality

section SingleSummandEquivariance
variable (V : Type v) {Mπ : Type x} [AddCommMonoid V] [Module R V] [AddCommMonoid Mπ] [Module R Mπ]

/-- Equivariance of `Representation.SchurFunctor.evalLinearMap` under $\mathrm{End}_R(V)$ via
`Representation.SchurFunctor.endMonoidHom` and the diagonal tensor action. -/
theorem evalLinearMap_comp_endMonoidHom (ρπ : Representation R (Equiv.Perm ι) Mπ)
    (f : Module.End R V) :
    evalLinearMap V ρπ ∘ₗ TensorProduct.map (endMonoidHom V ρπ f) LinearMap.id =
      (PiTensorProduct.map fun _ : ι ↦ f) ∘ₗ evalLinearMap V ρπ :=
  evalLinearMap_comp_map ρπ f

/-- Equivariance of `Representation.SchurFunctor.evalLinearMap` under $\mathrm{GL}_R(V) =
\mathrm{End}_R(V)^\times$ via `Representation.SchurFunctor.glRepresentation`. -/
theorem evalLinearMap_comp_glRepresentation (ρπ : Representation R (Equiv.Perm ι) Mπ)
    (g : (Module.End R V)ˣ) :
    evalLinearMap V ρπ ∘ₗ TensorProduct.map (glRepresentation V ρπ g) LinearMap.id =
      (PiTensorProduct.map fun _ : ι ↦ (g : V →ₗ[R] V)) ∘ₗ evalLinearMap V ρπ :=
  evalLinearMap_comp_map ρπ (g : V →ₗ[R] V)
end SingleSummandEquivariance

section DirectSumEvaluation
variable {Λ : Type z} [DecidableEq Λ] {Mfam : Λ → Type x}
variable [∀ a, AddCommMonoid (Mfam a)] [∀ a, Module R (Mfam a)]

section FixedModule
variable (V : Type v) [AddCommMonoid V] [Module R V]
  (ρfam : ∀ a : Λ, Representation R (Equiv.Perm ι) (Mfam a))

/-- Indexed direct-sum Schur–Weyl evaluation pairing $\mathrm{ev}_{\Lambda, V} :
\bigoplus_{a \in \Lambda} (\mathbb{S}_{\pi_a}(V) \otimes_R M_{\pi_a}) \to V^{\otimes \iota}$. -/
noncomputable def directSumEvalLinearMap :
    (⨁ a : Λ, SchurFunctor R ι V (ρfam a) ⊗[R] Mfam a) →ₗ[R] (⨂[R] _ : ι, V) :=
  DirectSum.toModule R Λ (⨂[R] _ : ι, V) fun a ↦ evalLinearMap V (ρfam a)

lemma directSumEvalLinearMap_def :
    directSumEvalLinearMap V ρfam =
      DirectSum.toModule R Λ (⨂[R] _ : ι, V) fun a ↦ evalLinearMap V (ρfam a) := by rfl

@[simp, grind =]
lemma directSumEvalLinearMap_lof (a : Λ) (z : SchurFunctor R ι V (ρfam a) ⊗[R] Mfam a) :
    directSumEvalLinearMap V ρfam
        (DirectSum.lof R Λ (fun b ↦ SchurFunctor R ι V (ρfam b) ⊗[R] Mfam b) a z) =
      evalLinearMap V (ρfam a) z := by rw [directSumEvalLinearMap_def, DirectSum.toModule_lof]

@[simp, grind =] lemma directSumEvalLinearMap_comp_lof (a : Λ) :
    directSumEvalLinearMap V ρfam ∘ₗ
        DirectSum.lof R Λ (fun b ↦ SchurFunctor R ι V (ρfam b) ⊗[R] Mfam b) a =
      evalLinearMap V (ρfam a) :=
  LinearMap.ext (directSumEvalLinearMap_lof V ρfam a)

/-- Bundled $\mathfrak{S}_\iota$-intertwining map for indexed direct-sum Schur–Weyl evaluation
$\bigoplus_{a \in \Lambda} (\mathbb{S}_{\pi_a}(V) \otimes_R M_{\pi_a}) \to V^{\otimes \iota}$. -/
noncomputable def directSumEvalIntertwiningMap :
    (Representation.directSum fun a ↦
        (Representation.trivial R (Equiv.Perm ι)
          (SchurFunctor R ι V (ρfam a))).tprod (ρfam a)).IntertwiningMap
      (PiTensorProduct.reindexRepresentation R V ι) where
  toLinearMap := directSumEvalLinearMap V ρfam
  isIntertwining' σ :=
    DirectSum.linearMap_ext R fun a ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, directSum_apply, DirectSum.lmap_lof,
        directSumEvalLinearMap_lof]
      exact IntertwiningMap.isIntertwining
        ((Representation.trivial R (Equiv.Perm ι) (SchurFunctor R ι V (ρfam a))).tprod (ρfam a))
        (PiTensorProduct.reindexRepresentation R V ι) (evalIntertwiningMap V (ρfam a)) σ z

@[simp, grind =] lemma directSumEvalIntertwiningMap_toLinearMap :
    (directSumEvalIntertwiningMap V ρfam).toLinearMap = directSumEvalLinearMap V ρfam := by rfl

@[simp, grind =]
lemma directSumEvalIntertwiningMap_lof (a : Λ) (z : SchurFunctor R ι V (ρfam a) ⊗[R] Mfam a) :
    directSumEvalIntertwiningMap V ρfam
        (DirectSum.lof R Λ (fun b ↦ SchurFunctor R ι V (ρfam b) ⊗[R] Mfam b) a z) =
      evalLinearMap V (ρfam a) z :=
  directSumEvalLinearMap_lof V ρfam a z
end FixedModule

/-- Naturality of indexed direct-sum Schur–Weyl evaluation under $f : V \to W$:
$\mathrm{ev}_{\Lambda, W} \circ \bigoplus_{a \in \Lambda} (\mathbb{S}_{\pi_a}(f) \otimes
\mathrm{id}_{M_{\pi_a}}) = f^{\otimes \iota} \circ \mathrm{ev}_{\Lambda, V}$. -/
theorem directSumEvalLinearMap_comp_lmap {V : Type v} {W : Type v'}
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρfam : ∀ a : Λ, Representation R (Equiv.Perm ι) (Mfam a)) (f : V →ₗ[R] W) :
    directSumEvalLinearMap W ρfam ∘ₗ
        DirectSum.lmap (fun a ↦ TensorProduct.map (map (ρfam a) f) LinearMap.id) =
      (PiTensorProduct.map fun _ : ι ↦ f) ∘ₗ directSumEvalLinearMap V ρfam :=
  DirectSum.linearMap_ext R fun a ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.comp_apply, DirectSum.lmap_lof, directSumEvalLinearMap_lof]
    exact evalLinearMap_map_apply (ρfam a) f z

/-- Elementwise naturality of `Representation.SchurFunctor.directSumEvalLinearMap` under
$f : V \to W$. -/
theorem directSumEvalLinearMap_lmap_apply {V : Type v} {W : Type v'}
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρfam : ∀ a : Λ, Representation R (Equiv.Perm ι) (Mfam a)) (f : V →ₗ[R] W)
    (x : ⨁ a : Λ, SchurFunctor R ι V (ρfam a) ⊗[R] Mfam a) :
    directSumEvalLinearMap W ρfam
        (DirectSum.lmap (fun a ↦ TensorProduct.map (map (ρfam a) f) LinearMap.id) x) =
      (PiTensorProduct.map fun _ : ι ↦ f) (directSumEvalLinearMap V ρfam x) :=
  DFunLike.congr_fun (directSumEvalLinearMap_comp_lmap ρfam f) x
end DirectSumEvaluation
end SchurFunctor
end SchurWeylEvaluation
end Representation
