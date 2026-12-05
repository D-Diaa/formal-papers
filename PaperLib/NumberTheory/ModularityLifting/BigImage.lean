module

public import PaperLib.RepresentationTheory.GaloisDeformation.InfinitesimalLift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Framed Deformations Along Ring Homomorphisms, Taylor–Wiles Big Image, and the 3–5 Switch

This module develops representation-theoretic and group-theoretic foundations of modularity
lifting for $\mathrm{GL}_n$ and $\mathrm{GL}_2$ representations:

1. **Framed lifts, strict congruence kernels, and unframed deformations**: for any commutative
   ring homomorphism $\pi : A \to k$ and $\bar{\rho} : G \to \mathrm{GL}_n(k)$, we define framed
   lifts (`Matrix.GeneralLinearGroup.IsFramedLiftAlong`,
   `Matrix.GeneralLinearGroup.FramedLiftAlong`), the strict congruence kernel
   `Matrix.GeneralLinearGroup.strictCongruenceKer`, matrix conjugation
   `Matrix.GeneralLinearGroup.conjRep`, strict equivalence
   `Matrix.GeneralLinearGroup.AreStrictlyEquivAlong`, the unframed deformation quotient
   `Matrix.GeneralLinearGroup.UnframedDeformationAlong` with invariant trace and determinant maps
   (`Matrix.GeneralLinearGroup.deformationTrace`, `Matrix.GeneralLinearGroup.deformationDet`),
   functorial pushforward (`Matrix.GeneralLinearGroup.pushforwardFramedLiftAlong`,
   `Matrix.GeneralLinearGroup.pushforwardDeformationAlong`), and dual-number compatibility with
   `Matrix.GeneralLinearGroup.IsInfinitesimalLift` and `Matrix.GeneralLinearGroup.IsAdjointCocycle`.
2. **Archimedean complex conjugation and totally odd $\mathrm{GL}_2$ representations**: we define
   `AlgebraicClosure.IsArchimedeanConj`, prove $c^2 = 1$ and $c \ne 1$, construct an archimedean
   complex conjugation (`AlgebraicClosure.exists_isArchimedeanConj`), and define
   `Matrix.GeneralLinearGroup.IsTotallyOddRep`.
3. **Projective kernels, Taylor–Wiles big image, and the $3$–$5$ residual switch**: we define
   `Matrix.GeneralLinearGroup.IsScalarGL2`, `Matrix.GeneralLinearGroup.projectiveKer`,
   `Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup`, and
   `Matrix.GeneralLinearGroup.HasTaylorWilesBigImage`, construct
   `Matrix.GeneralLinearGroup.gl2ProjectivePermHom`, prove $|\mathbb{P}^1(\mathbb{F}_3)| = 4$,
   solvability of $\mathrm{GL}_2(\mathbb{F}_3)$ and its homomorphic images, non-solvability of
   $\mathrm{GL}_2(\mathbb{F}_5)$, and mod-$p$ lattice reduction and residual switch transfer
   (`Matrix.GeneralLinearGroup.modPReduction`).

## Main declarations

- `Matrix.GeneralLinearGroup.IsFramedLiftAlong`, `Matrix.GeneralLinearGroup.FramedLiftAlong`,
  `Matrix.GeneralLinearGroup.strictCongruenceKer`, `Matrix.GeneralLinearGroup.conjRep`,
  `Matrix.GeneralLinearGroup.AreStrictlyEquivAlong`,
  `Matrix.GeneralLinearGroup.UnframedDeformationAlong`,
  `Matrix.GeneralLinearGroup.deformationTrace`, `Matrix.GeneralLinearGroup.deformationDet`,
  `Matrix.GeneralLinearGroup.pushforwardFramedLiftAlong`,
  `Matrix.GeneralLinearGroup.pushforwardDeformationAlong`,
  `Matrix.GeneralLinearGroup.isFramedLiftAlong_fstHom_iff_isInfinitesimalLift`,
  `Matrix.GeneralLinearGroup.areStrictlyEquivAlong_fstHom_infinitesimalLiftOfCocycle_iff`.
- `AlgebraicClosure.IsArchimedeanConj`, `AlgebraicClosure.IsArchimedeanConj.mul_self`,
  `AlgebraicClosure.IsArchimedeanConj.sq_eq_one`, `AlgebraicClosure.IsArchimedeanConj.ne_one`,
  `AlgebraicClosure.not_isArchimedeanConj_one`, `AlgebraicClosure.exists_isArchimedeanConj`.
- `Matrix.GeneralLinearGroup.IsTotallyOddRep`, `Matrix.GeneralLinearGroup.IsScalarGL2`,
  `Matrix.GeneralLinearGroup.projectiveKer`,
  `Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup`,
  `Matrix.GeneralLinearGroup.HasTaylorWilesBigImage`,
  `Matrix.GeneralLinearGroup.gl2ProjectivePermHom`,
  `Matrix.GeneralLinearGroup.mem_ker_gl2ProjectivePermHom_iff`,
  `Matrix.GeneralLinearGroup.natCard_projectivization_fin_two_zmod_three`,
  `Matrix.GeneralLinearGroup.isSolvable_gl2_zmod_three`,
  `Matrix.GeneralLinearGroup.isSolvable_range_gl2_zmod_three`,
  `Matrix.GeneralLinearGroup.not_isSolvable_gl2_zmod_five`,
  `Matrix.GeneralLinearGroup.modPReduction`,
  `Matrix.GeneralLinearGroup.modPReduction_residual_switch`.
-/

@[expose] public section

open scoped commutatorElement MatrixGroups

namespace Matrix.GeneralLinearGroup

/-! ### Framed lifts, strict congruence kernels, and unframed deformations -/

section FramedDeformation
variable {n A k G : Type*} [DecidableEq n] [Fintype n] [CommRing A] [CommRing k] [Monoid G]
/-- A monoid homomorphism $\rho : G \to \mathrm{GL}_n(A)$ is a *framed lift* of
$\bar{\rho} : G \to \mathrm{GL}_n(k)$ along $\pi : A \to k$ if
$\mathrm{GL}_n(\pi) \circ \rho = \bar{\rho}$. -/
def IsFramedLiftAlong (π : A →+* k) (ρ₀ : G →* GL n k) (ρ : G →* GL n A) : Prop :=
  (map π).comp ρ = ρ₀

/-- Definitional unfolding of `IsFramedLiftAlong`. -/
theorem isFramedLiftAlong_def (π : A →+* k) (ρ₀ : G →* GL n k) (ρ : G →* GL n A) :
    IsFramedLiftAlong π ρ₀ ρ = ((map π).comp ρ = ρ₀) := rfl

/-- Equivalence characterization of `IsFramedLiftAlong`. -/
@[simp, grind =] theorem isFramedLiftAlong_iff {π : A →+* k} {ρ₀ : G →* GL n k}
    {ρ : G →* GL n A} : IsFramedLiftAlong π ρ₀ ρ ↔ ∀ g : G, map π (ρ g) = ρ₀ g := DFunLike.ext_iff

/-- Composition form of `IsFramedLiftAlong`. -/
theorem IsFramedLiftAlong.comp_eq {π : A →+* k} {ρ₀ : G →* GL n k} {ρ : G →* GL n A}
    (hρ : IsFramedLiftAlong π ρ₀ ρ) : (map π).comp ρ = ρ₀ := hρ

/-- Pointwise reduction identity for `IsFramedLiftAlong`. -/
theorem IsFramedLiftAlong.map_apply {π : A →+* k} {ρ₀ : G →* GL n k} {ρ : G →* GL n A}
    (hρ : IsFramedLiftAlong π ρ₀ ρ) (g : G) : map π (ρ g) = ρ₀ g := isFramedLiftAlong_iff.mp hρ g

/-- Every representation is a framed lift of itself along `RingHom.id k`. -/
theorem isFramedLiftAlong_id (ρ₀ : G →* GL n k) :
    IsFramedLiftAlong (RingHom.id k) ρ₀ ρ₀ := by rw [isFramedLiftAlong_iff]; intro g; simp

/-- The trivial representation lifts the trivial representation along any ring homomorphism. -/
theorem isFramedLiftAlong_one (π : A →+* k) :
    IsFramedLiftAlong π (1 : G →* GL n k) (1 : G →* GL n A) := by
  rw [isFramedLiftAlong_iff]; intro g; simp

/-- Subtype of framed lifts of $\bar{\rho} : G \to \mathrm{GL}_n(k)$ along $\pi : A \to k$. -/
def FramedLiftAlong (π : A →+* k) (ρ₀ : G →* GL n k) : Type _ :=
  {ρ : G →* GL n A // IsFramedLiftAlong π ρ₀ ρ}

/-- Definitional unfolding of `FramedLiftAlong`. -/
theorem framedLiftAlong_def (π : A →+* k) (ρ₀ : G →* GL n k) :
    FramedLiftAlong π ρ₀ = {ρ : G →* GL n A // IsFramedLiftAlong π ρ₀ ρ} := rfl

/-- Coercion from `FramedLiftAlong π ρ₀` to the underlying homomorphism $G \to \mathrm{GL}_n(A)$. -/
instance instCoeOutFramedLiftAlong (π : A →+* k) (ρ₀ : G →* GL n k) :
    CoeOut (FramedLiftAlong π ρ₀) (G →* GL n A) := ⟨Subtype.val⟩

/-- Extensionality for `FramedLiftAlong` by equality of underlying homomorphisms. -/
@[ext] theorem FramedLiftAlong.ext {π : A →+* k} {ρ₀ : G →* GL n k}
    {ρ₁ ρ₂ : FramedLiftAlong π ρ₀} (h : ρ₁.1 = ρ₂.1) : ρ₁ = ρ₂ := Subtype.ext h

/-- Every `FramedLiftAlong` element satisfies `IsFramedLiftAlong`. -/
theorem FramedLiftAlong.isFramedLiftAlong {π : A →+* k} {ρ₀ : G →* GL n k}
    (ρ : FramedLiftAlong π ρ₀) : IsFramedLiftAlong π ρ₀ ρ.1 := ρ.2

/-- Pointwise reduction identity for a bundled `FramedLiftAlong`. -/
@[simp, grind =] theorem FramedLiftAlong.map_apply {π : A →+* k} {ρ₀ : G →* GL n k}
    (ρ : FramedLiftAlong π ρ₀) (g : G) : map π (ρ.1 g) = ρ₀ g := ρ.2.map_apply g

variable (n) in
/-- The *strict congruence kernel* $\widehat{\mathrm{GL}}_n(\pi) = \ker(\mathrm{GL}_n(\pi))$ along
a ring homomorphism $\pi : A \to k$. -/
def strictCongruenceKer (π : A →+* k) : Subgroup (GL n A) := (map π).ker

variable (n) in
/-- Definitional unfolding of `strictCongruenceKer`. -/
theorem strictCongruenceKer_def (π : A →+* k) : strictCongruenceKer n π = (map π).ker := rfl

variable (n) in
/-- The strict congruence kernel $\widehat{\mathrm{GL}}_n(\pi)$ is normal in $\mathrm{GL}_n(A)$. -/
instance instNormalStrictCongruenceKer (π : A →+* k) : (strictCongruenceKer n π).Normal :=
  (map π).normal_ker

/-- Membership in `strictCongruenceKer n π` means `map π u = 1`. -/
@[simp, grind =] theorem mem_strictCongruenceKer_iff {π : A →+* k} {u : GL n A} :
    u ∈ strictCongruenceKer n π ↔ map π u = 1 := Iff.rfl

/-- An invertible matrix $u \in \mathrm{GL}_n(A)$ lies in `strictCongruenceKer n π` if and only if
its entrywise $\pi$-reduction is $I_n \in M_n(k)$. -/
theorem mem_strictCongruenceKer_iff_map_val_eq_one {π : A →+* k} {u : GL n A} :
    u ∈ strictCongruenceKer n π ↔ (u : Matrix n n A).map π = 1 := by
  rw [mem_strictCongruenceKer_iff, Units.ext_iff]; rfl

/-- Conjugation of $\rho : G \to \mathrm{GL}_n(A)$ by $u \in \mathrm{GL}_n(A)$, sending
$g \mapsto u \rho(g) u^{-1}$. -/
def conjRep (u : GL n A) (ρ : G →* GL n A) : G →* GL n A := (MulAut.conj u).toMonoidHom.comp ρ

/-- Definitional unfolding of `conjRep`. -/
theorem conjRep_def (u : GL n A) (ρ : G →* GL n A) :
    conjRep u ρ = (MulAut.conj u).toMonoidHom.comp ρ := rfl

/-- Pointwise evaluation of `conjRep u ρ` at $g \in G$. -/
@[simp, grind =] theorem conjRep_apply (u : GL n A) (ρ : G →* GL n A) (g : G) :
    conjRep u ρ g = u * ρ g * u⁻¹ := rfl

/-- Conjugating a representation by $1 \in \mathrm{GL}_n(A)$ acts as the identity. -/
@[simp] theorem conjRep_one (ρ : G →* GL n A) : conjRep 1 ρ = ρ := by ext g : 1; simp

/-- Conjugating successively by $v$ and $u$ coincides with conjugating by $u v$. -/
@[simp] theorem conjRep_mul (u v : GL n A) (ρ : G →* GL n A) :
    conjRep (u * v) ρ = conjRep u (conjRep v ρ) := by ext g : 1; simp [mul_assoc]

/-- Matrix trace is invariant under `Matrix.GeneralLinearGroup.conjRep`. -/
theorem trace_conjRep_apply (u : GL n A) (ρ : G →* GL n A) (g : G) :
    ((conjRep u ρ g : GL n A) : Matrix n n A).trace = ((ρ g : GL n A) : Matrix n n A).trace := by
  rw [conjRep_apply, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- Matrix determinant is invariant under `Matrix.GeneralLinearGroup.conjRep`. -/
theorem det_conjRep_apply (u : GL n A) (ρ : G →* GL n A) (g : G) :
    ((conjRep u ρ g : GL n A) : Matrix n n A).det = ((ρ g : GL n A) : Matrix n n A).det := by
  rw [conjRep_apply, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm ((u : Matrix n n A).det), ← Matrix.det_mul, Units.mul_inv, Matrix.det_one,
    one_mul]

/-- Conjugation by `strictCongruenceKer n π` preserves `IsFramedLiftAlong π ρ₀`. -/
theorem IsFramedLiftAlong.conjRep {π : A →+* k} {ρ₀ : G →* GL n k} {ρ : G →* GL n A}
    (hρ : IsFramedLiftAlong π ρ₀ ρ) {u : GL n A} (hu : u ∈ strictCongruenceKer n π) :
    IsFramedLiftAlong π ρ₀ (conjRep u ρ) := by
  rw [isFramedLiftAlong_iff]; intro g
  rw [conjRep_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    mem_strictCongruenceKer_iff.mp hu, hρ.map_apply g, one_mul, inv_one, mul_one]

/-- Conjugation by `strictCongruenceKer n π` preserves and reflects `IsFramedLiftAlong`. -/
theorem isFramedLiftAlong_conjRep_iff {π : A →+* k} {ρ₀ : G →* GL n k} {ρ : G →* GL n A}
    {u : GL n A} (hu : u ∈ strictCongruenceKer n π) :
    IsFramedLiftAlong π ρ₀ (conjRep u ρ) ↔ IsFramedLiftAlong π ρ₀ ρ :=
  ⟨fun h ↦ by
    have h' := h.conjRep ((strictCongruenceKer n π).inv_mem hu)
    rwa [← conjRep_mul, inv_mul_cancel, conjRep_one] at h',
    fun h ↦ h.conjRep hu⟩

/-- Two representations $\rho_1, \rho_2 : G \to \mathrm{GL}_n(A)$ are *strictly equivalent* along
$\pi : A \to k$ if $\rho_2 = \mathrm{conj}_u(\rho_1)$ for some
$u \in \widehat{\mathrm{GL}}_n(\pi)$. -/
def AreStrictlyEquivAlong (π : A →+* k) (ρ₁ ρ₂ : G →* GL n A) : Prop :=
  ∃ u ∈ strictCongruenceKer n π, ρ₂ = conjRep u ρ₁

/-- Definitional unfolding of `AreStrictlyEquivAlong`. -/
theorem areStrictlyEquivAlong_def (π : A →+* k) (ρ₁ ρ₂ : G →* GL n A) :
    AreStrictlyEquivAlong π ρ₁ ρ₂ = (∃ u ∈ strictCongruenceKer n π, ρ₂ = conjRep u ρ₁) := rfl

/-- Equivalence characterization of `AreStrictlyEquivAlong`. -/
@[simp, grind =] theorem areStrictlyEquivAlong_iff {π : A →+* k} {ρ₁ ρ₂ : G →* GL n A} :
    AreStrictlyEquivAlong π ρ₁ ρ₂ ↔ ∃ u ∈ strictCongruenceKer n π, ρ₂ = conjRep u ρ₁ := Iff.rfl

/-- Strict equivalence along $\pi$ is reflexive. -/
theorem AreStrictlyEquivAlong.refl (π : A →+* k) (ρ : G →* GL n A) :
    AreStrictlyEquivAlong π ρ ρ := ⟨1, (strictCongruenceKer n π).one_mem, (conjRep_one ρ).symm⟩

/-- Strict equivalence along $\pi$ is symmetric. -/
theorem AreStrictlyEquivAlong.symm {π : A →+* k} {ρ₁ ρ₂ : G →* GL n A}
    (h : AreStrictlyEquivAlong π ρ₁ ρ₂) : AreStrictlyEquivAlong π ρ₂ ρ₁ := by
  rcases h with ⟨u, hu, rfl⟩
  refine ⟨u⁻¹, (strictCongruenceKer n π).inv_mem hu, ?_⟩
  rw [← conjRep_mul, inv_mul_cancel, conjRep_one]

/-- Strict equivalence along $\pi$ is transitive. -/
theorem AreStrictlyEquivAlong.trans {π : A →+* k} {ρ₁ ρ₂ ρ₃ : G →* GL n A}
    (h₁₂ : AreStrictlyEquivAlong π ρ₁ ρ₂) (h₂₃ : AreStrictlyEquivAlong π ρ₂ ρ₃) :
    AreStrictlyEquivAlong π ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨u₁, hu₁, rfl⟩; rcases h₂₃ with ⟨u₂, hu₂, rfl⟩
  exact ⟨u₂ * u₁, (strictCongruenceKer n π).mul_mem hu₂ hu₁, (conjRep_mul u₂ u₁ ρ₁).symm⟩

/-- `AreStrictlyEquivAlong π` is an equivalence relation on $G \to \mathrm{GL}_n(A)$. -/
theorem equivalence_areStrictlyEquivAlong (π : A →+* k) :
    Equivalence (AreStrictlyEquivAlong (G := G) (n := n) π) :=
  ⟨AreStrictlyEquivAlong.refl π, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of strict equivalence on `FramedLiftAlong π ρ₀`. -/
def strictEquivAlongSetoid (π : A →+* k) (ρ₀ : G →* GL n k) : Setoid (FramedLiftAlong π ρ₀) where
  r ρ₁ ρ₂ := AreStrictlyEquivAlong π ρ₁.1 ρ₂.1
  iseqv := ⟨fun ρ ↦ AreStrictlyEquivAlong.refl π ρ.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional unfolding of `strictEquivAlongSetoid`. -/
theorem strictEquivAlongSetoid_def (π : A →+* k) (ρ₀ : G →* GL n k)
    (ρ₁ ρ₂ : FramedLiftAlong π ρ₀) :
    strictEquivAlongSetoid π ρ₀ ρ₁ ρ₂ = AreStrictlyEquivAlong π ρ₁.1 ρ₂.1 := rfl

/-- Relation characterization of `strictEquivAlongSetoid`. -/
@[simp, grind =] theorem strictEquivAlongSetoid_rel {π : A →+* k} {ρ₀ : G →* GL n k}
    {ρ₁ ρ₂ : FramedLiftAlong π ρ₀} :
    strictEquivAlongSetoid π ρ₀ ρ₁ ρ₂ ↔ AreStrictlyEquivAlong π ρ₁.1 ρ₂.1 := Iff.rfl

/-- The quotient $\mathcal{D}_{\bar{\rho}}(\pi)$ of framed lifts of $\bar{\rho}$ along $\pi$ by
strict equivalence. -/
def UnframedDeformationAlong (π : A →+* k) (ρ₀ : G →* GL n k) : Type _ :=
  Quotient (strictEquivAlongSetoid π ρ₀)

/-- Definitional unfolding of `UnframedDeformationAlong`. -/
theorem unframedDeformationAlong_def (π : A →+* k) (ρ₀ : G →* GL n k) :
    UnframedDeformationAlong π ρ₀ = Quotient (strictEquivAlongSetoid π ρ₀) := rfl

/-- Quotient projection sending a framed lift along $\pi$ to its unframed deformation class. -/
def UnframedDeformationAlong.mk {π : A →+* k} {ρ₀ : G →* GL n k}
    (ρ : FramedLiftAlong π ρ₀) : UnframedDeformationAlong π ρ₀ :=
  Quotient.mk (strictEquivAlongSetoid π ρ₀) ρ

/-- Definitional unfolding of `UnframedDeformationAlong.mk`. -/
theorem UnframedDeformationAlong.mk_def {π : A →+* k} {ρ₀ : G →* GL n k}
    (ρ : FramedLiftAlong π ρ₀) :
    UnframedDeformationAlong.mk ρ = Quotient.mk (strictEquivAlongSetoid π ρ₀) ρ := rfl

/-- Every unframed deformation class is represented by a framed lift. -/
theorem UnframedDeformationAlong.mk_surjective {π : A →+* k} {ρ₀ : G →* GL n k} :
    Function.Surjective (UnframedDeformationAlong.mk (π := π) (ρ₀ := ρ₀)) :=
  Quotient.mk_surjective

/-- Equality of quotient classes in `UnframedDeformationAlong` is strict equivalence. -/
@[simp, grind =] theorem UnframedDeformationAlong.mk_eq_mk_iff {π : A →+* k} {ρ₀ : G →* GL n k}
    {ρ₁ ρ₂ : FramedLiftAlong π ρ₀} :
    UnframedDeformationAlong.mk ρ₁ = UnframedDeformationAlong.mk ρ₂ ↔
      AreStrictlyEquivAlong π ρ₁.1 ρ₂.1 := Quotient.eq

/-- Well-defined trace function $G \to A$ on `UnframedDeformationAlong π ρ₀`. -/
def deformationTrace {π : A →+* k} {ρ₀ : G →* GL n k} :
    UnframedDeformationAlong π ρ₀ → G → A :=
  Quotient.lift (s := strictEquivAlongSetoid π ρ₀)
    (fun ρ : FramedLiftAlong π ρ₀ ↦ fun g ↦ ((ρ.1 g : GL n A) : Matrix n n A).trace)
    fun _ _ h ↦ by
      rcases strictEquivAlongSetoid_rel.mp h with ⟨_, _, hu⟩; funext g; rw [hu, trace_conjRep_apply]

/-- Definitional unfolding of `deformationTrace`. -/
theorem deformationTrace_def {π : A →+* k} {ρ₀ : G →* GL n k} (x : UnframedDeformationAlong π ρ₀) :
    deformationTrace x =
      Quotient.lift (s := strictEquivAlongSetoid π ρ₀)
        (fun ρ : FramedLiftAlong π ρ₀ ↦ fun g ↦ ((ρ.1 g : GL n A) : Matrix n n A).trace)
        (fun _ _ h ↦ by
          rcases strictEquivAlongSetoid_rel.mp h with ⟨_, _, hu⟩
          funext g; rw [hu, trace_conjRep_apply]) x := rfl

/-- Evaluation of `deformationTrace` on a quotient class `UnframedDeformationAlong.mk ρ`. -/
@[simp, grind =] theorem deformationTrace_mk {π : A →+* k} {ρ₀ : G →* GL n k}
    (ρ : FramedLiftAlong π ρ₀) (g : G) :
    deformationTrace (UnframedDeformationAlong.mk ρ) g =
      ((ρ.1 g : GL n A) : Matrix n n A).trace := rfl

/-- Well-defined determinant function $G \to A$ on `UnframedDeformationAlong π ρ₀`. -/
def deformationDet {π : A →+* k} {ρ₀ : G →* GL n k} :
    UnframedDeformationAlong π ρ₀ → G → A :=
  Quotient.lift (s := strictEquivAlongSetoid π ρ₀)
    (fun ρ : FramedLiftAlong π ρ₀ ↦ fun g ↦ ((ρ.1 g : GL n A) : Matrix n n A).det)
    fun _ _ h ↦ by
      rcases strictEquivAlongSetoid_rel.mp h with ⟨_, _, hu⟩; funext g; rw [hu, det_conjRep_apply]

/-- Definitional unfolding of `deformationDet`. -/
theorem deformationDet_def {π : A →+* k} {ρ₀ : G →* GL n k} (x : UnframedDeformationAlong π ρ₀) :
    deformationDet x =
      Quotient.lift (s := strictEquivAlongSetoid π ρ₀)
        (fun ρ : FramedLiftAlong π ρ₀ ↦ fun g ↦ ((ρ.1 g : GL n A) : Matrix n n A).det)
        (fun _ _ h ↦ by
          rcases strictEquivAlongSetoid_rel.mp h with ⟨_, _, hu⟩
          funext g; rw [hu, det_conjRep_apply]) x := rfl

/-- Evaluation of `deformationDet` on a quotient class `UnframedDeformationAlong.mk ρ`. -/
@[simp, grind =] theorem deformationDet_mk {π : A →+* k} {ρ₀ : G →* GL n k}
    (ρ : FramedLiftAlong π ρ₀) (g : G) :
    deformationDet (UnframedDeformationAlong.mk ρ) g =
      ((ρ.1 g : GL n A) : Matrix n n A).det := rfl

end FramedDeformation

/-! ### Functorial pushforward and dual-number compatibility -/

section PushforwardAndDualNumber
variable {n A₁ A₂ A₃ k G : Type*} [DecidableEq n] [Fintype n]
  [CommRing A₁] [CommRing A₂] [CommRing A₃] [CommRing k] [Monoid G]
/-- If $\pi_2 \circ f = \pi_1$, then $\mathrm{GL}_n(f)$ maps $\widehat{\mathrm{GL}}_n(\pi_1)$ into
$\widehat{\mathrm{GL}}_n(\pi_2)$. -/
theorem map_mem_strictCongruenceKer {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} {f : A₁ →+* A₂}
    (hπ : π₂.comp f = π₁) {u : GL n A₁} (hu : u ∈ strictCongruenceKer n π₁) :
    map f u ∈ strictCongruenceKer n π₂ := by
  rw [mem_strictCongruenceKer_iff, ← map_comp_apply, ← map_comp, hπ]; exact hu

/-- Post-composition with $\mathrm{GL}_n(f)$ carries framed lifts along $\pi_1$ to framed lifts
along $\pi_2$ whenever $\pi_2 \circ f = \pi_1$. -/
theorem IsFramedLiftAlong.pushforward {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} {f : A₁ →+* A₂}
    (hπ : π₂.comp f = π₁) {ρ₀ : G →* GL n k} {ρ : G →* GL n A₁}
    (hρ : IsFramedLiftAlong π₁ ρ₀ ρ) : IsFramedLiftAlong π₂ ρ₀ ((map f).comp ρ) := by
  rw [isFramedLiftAlong_def, ← MonoidHom.comp_assoc, ← map_comp, hπ, hρ.comp_eq]

/-- Functorial pushforward of bundled framed lifts along $f : A_1 \to A_2$ with $\pi_2 \circ f =
\pi_1$. -/
def pushforwardFramedLiftAlong {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} (f : A₁ →+* A₂)
    (hπ : π₂.comp f = π₁) {ρ₀ : G →* GL n k} (ρ : FramedLiftAlong π₁ ρ₀) :
    FramedLiftAlong π₂ ρ₀ := ⟨(map f).comp ρ.1, ρ.2.pushforward hπ⟩

/-- Definitional unfolding of `pushforwardFramedLiftAlong`. -/
theorem pushforwardFramedLiftAlong_def {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} (f : A₁ →+* A₂)
    (hπ : π₂.comp f = π₁) {ρ₀ : G →* GL n k} (ρ : FramedLiftAlong π₁ ρ₀) :
    pushforwardFramedLiftAlong f hπ ρ = ⟨(map f).comp ρ.1, ρ.2.pushforward hπ⟩ := rfl

/-- Pointwise evaluation of `pushforwardFramedLiftAlong f hπ ρ` at $g \in G$. -/
@[simp, grind =] theorem coe_pushforwardFramedLiftAlong_apply {π₁ : A₁ →+* k} {π₂ : A₂ →+* k}
    (f : A₁ →+* A₂) (hπ : π₂.comp f = π₁) {ρ₀ : G →* GL n k} (ρ : FramedLiftAlong π₁ ρ₀)
    (g : G) : (pushforwardFramedLiftAlong f hπ ρ).1 g = map f (ρ.1 g) := rfl

/-- Pushing forward a framed lift along $\mathrm{id}_{A_1}$ is the identity. -/
@[simp] theorem pushforwardFramedLiftAlong_id {π₁ : A₁ →+* k} {ρ₀ : G →* GL n k}
    (ρ : FramedLiftAlong π₁ ρ₀) :
    pushforwardFramedLiftAlong (RingHom.id A₁) (π₁.comp_id) ρ = ρ := by ext g i j; rfl

/-- Composition compatibility of `pushforwardFramedLiftAlong`. -/
@[simp] theorem pushforwardFramedLiftAlong_comp {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} {π₃ : A₃ →+* k}
    (f : A₁ →+* A₂) (g : A₂ →+* A₃) (hπ₁ : π₂.comp f = π₁) (hπ₂ : π₃.comp g = π₂)
    (hπ₁₃ : π₃.comp (g.comp f) = π₁) {ρ₀ : G →* GL n k} (ρ : FramedLiftAlong π₁ ρ₀) :
    pushforwardFramedLiftAlong g hπ₂ (pushforwardFramedLiftAlong f hπ₁ ρ) =
      pushforwardFramedLiftAlong (g.comp f) hπ₁₃ ρ := by ext x i j; rfl

/-- Post-composition with `map f` commutes with `conjRep`. -/
theorem map_comp_conjRep (f : A₁ →+* A₂) (u : GL n A₁) (ρ : G →* GL n A₁) :
    (map f).comp (conjRep u ρ) = conjRep (map f u) ((map f).comp ρ) := by ext g : 1; simp

/-- Post-composition with $\mathrm{GL}_n(f)$ preserves strict equivalence whenever
$\pi_2 \circ f = \pi_1$. -/
theorem AreStrictlyEquivAlong.pushforward {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} {f : A₁ →+* A₂}
    (hπ : π₂.comp f = π₁) {ρ₁ ρ₂ : G →* GL n A₁} (h : AreStrictlyEquivAlong π₁ ρ₁ ρ₂) :
    AreStrictlyEquivAlong π₂ ((map f).comp ρ₁) ((map f).comp ρ₂) := by
  rcases h with ⟨u, hu, rfl⟩
  exact ⟨map f u, map_mem_strictCongruenceKer hπ hu, map_comp_conjRep f u ρ₁⟩

/-- Functorial pushforward $f_* : \mathcal{D}_{\bar{\rho}}(\pi_1) \to
\mathcal{D}_{\bar{\rho}}(\pi_2)$ on unframed deformation classes. -/
def pushforwardDeformationAlong {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} (f : A₁ →+* A₂)
    (hπ : π₂.comp f = π₁) {ρ₀ : G →* GL n k} :
    UnframedDeformationAlong π₁ ρ₀ → UnframedDeformationAlong π₂ ρ₀ :=
  Quotient.map' (s₁ := strictEquivAlongSetoid π₁ ρ₀) (s₂ := strictEquivAlongSetoid π₂ ρ₀)
    (pushforwardFramedLiftAlong f hπ)
    fun _ _ h ↦ strictEquivAlongSetoid_rel.mpr
      ((strictEquivAlongSetoid_rel.mp h).pushforward hπ)

/-- Definitional unfolding of `pushforwardDeformationAlong`. -/
theorem pushforwardDeformationAlong_def {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} (f : A₁ →+* A₂)
    (hπ : π₂.comp f = π₁) {ρ₀ : G →* GL n k} (x : UnframedDeformationAlong π₁ ρ₀) :
    pushforwardDeformationAlong f hπ x =
      Quotient.map' (s₁ := strictEquivAlongSetoid π₁ ρ₀) (s₂ := strictEquivAlongSetoid π₂ ρ₀)
        (pushforwardFramedLiftAlong f hπ)
        (fun _ _ h ↦ strictEquivAlongSetoid_rel.mpr
          ((strictEquivAlongSetoid_rel.mp h).pushforward hπ)) x := rfl

/-- Action of `pushforwardDeformationAlong f hπ` on a quotient class. -/
@[simp, grind =] theorem pushforwardDeformationAlong_mk {π₁ : A₁ →+* k} {π₂ : A₂ →+* k}
    (f : A₁ →+* A₂) (hπ : π₂.comp f = π₁) {ρ₀ : G →* GL n k} (ρ : FramedLiftAlong π₁ ρ₀) :
    pushforwardDeformationAlong f hπ (UnframedDeformationAlong.mk ρ) =
      UnframedDeformationAlong.mk (pushforwardFramedLiftAlong f hπ ρ) := rfl

/-- Pushing forward unframed deformations along $\mathrm{id}_{A_1}$ is the identity map. -/
@[simp] theorem pushforwardDeformationAlong_id {π₁ : A₁ →+* k} {ρ₀ : G →* GL n k}
    (x : UnframedDeformationAlong π₁ ρ₀) :
    pushforwardDeformationAlong (RingHom.id A₁) (π₁.comp_id) x = x := by
  obtain ⟨ρ, rfl⟩ := UnframedDeformationAlong.mk_surjective x
  rw [pushforwardDeformationAlong_mk, pushforwardFramedLiftAlong_id]

/-- Functoriality of `pushforwardDeformationAlong` under composition $(g \circ f)_* = g_* \circ
f_*$. -/
theorem pushforwardDeformationAlong_comp {π₁ : A₁ →+* k} {π₂ : A₂ →+* k} {π₃ : A₃ →+* k}
    (f : A₁ →+* A₂) (g : A₂ →+* A₃) (hπ₁ : π₂.comp f = π₁) (hπ₂ : π₃.comp g = π₂)
    {ρ₀ : G →* GL n k} (x : UnframedDeformationAlong π₁ ρ₀) :
    pushforwardDeformationAlong (g.comp f) (by rw [← RingHom.comp_assoc, hπ₂, hπ₁]) x =
      pushforwardDeformationAlong g hπ₂ (pushforwardDeformationAlong f hπ₁ x) := by
  obtain ⟨ρ, rfl⟩ := UnframedDeformationAlong.mk_surjective x
  rw [pushforwardDeformationAlong_mk, pushforwardDeformationAlong_mk,
    pushforwardDeformationAlong_mk, pushforwardFramedLiftAlong_comp]

/-- Along $\mathrm{fst} : k[\varepsilon] \to k$, `IsFramedLiftAlong` coincides with
`IsInfinitesimalLift`. -/
theorem isFramedLiftAlong_fstHom_iff_isInfinitesimalLift {ρ₀ : G →* GL n k}
    {ρ : G →* GL n (DualNumber k)} :
    IsFramedLiftAlong (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k) ρ₀ ρ ↔
      IsInfinitesimalLift ρ₀ ρ := Iff.rfl

/-- Along $\mathrm{fst} : k[\varepsilon] \to k$, two cocycle lifts are strictly equivalent if and
only if their adjoint $1$-cocycles are cohomologous. -/
theorem areStrictlyEquivAlong_fstHom_infinitesimalLiftOfCocycle_iff {ρ₀ : G →* GL n k}
    {c₁ c₂ : G → Matrix n n k} (hc₁ : IsAdjointCocycle ρ₀ c₁) (hc₂ : IsAdjointCocycle ρ₀ c₂) :
    AreStrictlyEquivAlong (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k)
        (infinitesimalLiftOfCocycle hc₁) (infinitesimalLiftOfCocycle hc₂) ↔
      AreAdjointCohomologous ρ₀ c₁ c₂ := by
  rw [← exists_ker_conj_infinitesimalLiftOfCocycle_iff hc₁ hc₂, areStrictlyEquivAlong_iff]
  refine ⟨fun ⟨u, hu, hconj⟩ ↦ ⟨u⁻¹, (strictCongruenceKer n _).inv_mem hu, fun g ↦ ?_⟩,
    fun ⟨u, hu, hconj⟩ ↦ ⟨u⁻¹, (strictCongruenceKer n _).inv_mem hu, ?_⟩⟩
  · rw [inv_inv, ← conjRep_apply, ← hconj]
  · ext g : 1; rw [conjRep_apply, inv_inv, ← hconj g]

/-- Non-vacuity and non-tautology witness for `IsFramedLiftAlong` over any `[Nontrivial k]`. -/
theorem exists_isFramedLiftAlong_and_not [Nontrivial k] :
    (∃ ρ : GL (Fin 2) k →* GL (Fin 2) (DualNumber k),
      IsFramedLiftAlong (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k)
        (MonoidHom.id (GL (Fin 2) k)) ρ) ∧
    (∃ ρ : GL (Fin 2) k →* GL (Fin 2) (DualNumber k),
      ¬ IsFramedLiftAlong (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k)
        (MonoidHom.id (GL (Fin 2) k)) ρ) := by
  refine ⟨⟨(map (TrivSqZeroExt.inlHom k k)).comp (MonoidHom.id (GL (Fin 2) k)), ?_⟩, ?_⟩
  · rw [isFramedLiftAlong_fstHom_iff_isInfinitesimalLift, isInfinitesimalLift_map_inlHom_comp_iff]
  · simpa only [isFramedLiftAlong_fstHom_iff_isInfinitesimalLift] using
      exists_not_isInfinitesimalLift_fin_two (R := k)

end PushforwardAndDualNumber

end Matrix.GeneralLinearGroup

/-! ### Archimedean complex conjugation in $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ -/

namespace AlgebraicClosure

/-- An automorphism $c \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ is an *archimedean
complex conjugation* if $\iota \circ c = \overline{(\cdot)} \circ \iota$ for some ring homomorphism
$\iota : \overline{\mathbb{Q}} \to \mathbb{C}$. -/
def IsArchimedeanConj (c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : Prop :=
  ∃ ι : AlgebraicClosure ℚ →+* ℂ, ∀ x : AlgebraicClosure ℚ, ι (c x) = starRingEnd ℂ (ι x)

/-- Definitional unfolding of `IsArchimedeanConj`. -/
theorem isArchimedeanConj_def (c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    IsArchimedeanConj c =
      (∃ ι : AlgebraicClosure ℚ →+* ℂ,
        ∀ x : AlgebraicClosure ℚ, ι (c x) = starRingEnd ℂ (ι x)) := rfl

/-- Equivalence characterization of `IsArchimedeanConj`. -/
@[simp, grind =] theorem isArchimedeanConj_iff {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} :
    IsArchimedeanConj c ↔
      ∃ ι : AlgebraicClosure ℚ →+* ℂ,
        ∀ x : AlgebraicClosure ℚ, ι (c x) = starRingEnd ℂ (ι x) := Iff.rfl

/-- Every archimedean complex conjugation $c \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
satisfies $c \cdot c = 1$. -/
theorem IsArchimedeanConj.mul_self {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc : IsArchimedeanConj c) : c * c = 1 := by
  rcases hc with ⟨ι, hι⟩
  ext x; apply ι.injective
  rw [AlgEquiv.mul_apply, hι (c x), hι x, RingHomCompTriple.comp_apply, RingHom.id_apply,
    AlgEquiv.one_apply]

/-- Every archimedean complex conjugation $c \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
satisfies $c^2 = 1$. -/
theorem IsArchimedeanConj.sq_eq_one {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc : IsArchimedeanConj c) : c ^ 2 = 1 := by rw [sq, hc.mul_self]

/-- The identity automorphism $1 \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ is not an
archimedean complex conjugation. -/
theorem not_isArchimedeanConj_one :
    ¬ IsArchimedeanConj (1 : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := by
  rintro ⟨ι, hι⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by decide : 0 < 2)
  have him : (ι α).im = 0 := Complex.conj_eq_iff_im.mp (hι α).symm
  have hsq : ι α * ι α = -1 := by rw [← sq, ← map_pow, hα, map_neg, map_one]
  have hre : (ι α).re * (ι α).re = -1 := by
    simpa [Complex.mul_re, him] using congr_arg Complex.re hsq
  nlinarith [sq_nonneg (ι α).re]

/-- Every archimedean complex conjugation $c \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
satisfies $c \ne 1$. -/
theorem IsArchimedeanConj.ne_one {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc : IsArchimedeanConj c) : c ≠ 1 := by rintro rfl; exact not_isArchimedeanConj_one hc

/-- There exists an archimedean complex conjugation in
$\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$. -/
theorem exists_isArchimedeanConj :
    ∃ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArchimedeanConj c := by
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
    IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)
  let σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
    algebraicClosure.algEquivOfAlgEquiv (Complex.conjAe.restrictScalars ℚ)
  refine ⟨e.trans (σ.trans e.symm),
    (algebraicClosure ℚ ℂ).val.toRingHom.comp e.toRingHom, fun x ↦ ?_⟩
  change (((algebraicClosure ℚ ℂ).val (e (e.symm (σ (e x)))))) =
    starRingEnd ℂ ((algebraicClosure ℚ ℂ).val (e x))
  rw [AlgEquiv.apply_symm_apply]; rfl

/-- The absolute Galois group $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ is nontrivial. -/
instance instNontrivialAlgEquivRatAlgebraicClosure :
    Nontrivial (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := by
  obtain ⟨c, hc⟩ := exists_isArchimedeanConj; exact ⟨⟨c, 1, hc.ne_one⟩⟩

end AlgebraicClosure

/-! ### Totally odd representations, projective kernels, and Taylor–Wiles big image -/

namespace Matrix.GeneralLinearGroup

universe u

section TotallyOdd
variable {I G A : Type*} [Monoid G] [CommRing A]
/-- A representation $\rho : G \to \mathrm{GL}_2(A)$ is *totally odd* relative to $c : I \to G$ if
$\det \rho(c_v) = -1$ in $A$ for every $v \in I$. -/
def IsTotallyOddRep (c : I → G) (ρ : G →* GL (Fin 2) A) : Prop :=
  ∀ v : I, ((ρ (c v) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).det = -1

/-- Definitional unfolding of `IsTotallyOddRep`. -/
theorem isTotallyOddRep_def (c : I → G) (ρ : G →* GL (Fin 2) A) :
    IsTotallyOddRep c ρ =
      ∀ v : I, ((ρ (c v) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).det = -1 := rfl

/-- Equivalence characterization of `IsTotallyOddRep`. -/
@[simp, grind =] theorem isTotallyOddRep_iff {c : I → G} {ρ : G →* GL (Fin 2) A} :
    IsTotallyOddRep c ρ ↔
      ∀ v : I, ((ρ (c v) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).det = -1 := Iff.rfl

/-- `IsTotallyOddRep` is invariant under `conjRep`. -/
theorem isTotallyOddRep_conjRep_iff (c : I → G) (u : GL (Fin 2) A)
    (ρ : G →* GL (Fin 2) A) :
    IsTotallyOddRep c (conjRep u ρ) ↔ IsTotallyOddRep c ρ := by
  rw [isTotallyOddRep_iff, isTotallyOddRep_iff]
  exact forall_congr' fun v ↦ by rw [det_conjRep_apply]

/-- The reflection matrix $\mathrm{diag}(1, -1) \in \mathrm{GL}_2(R)$ of determinant $-1$. -/
def oddReflectionGL2 (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![1, 0], ![0, -1]]
  inv := Matrix.of ![![1, 0], ![0, -1]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Definitional unfolding of `oddReflectionGL2`. -/
theorem oddReflectionGL2_def (R : Type*) [CommRing R] :
    oddReflectionGL2 R =
      ⟨Matrix.of ![![1, 0], ![0, -1]], Matrix.of ![![1, 0], ![0, -1]],
        (oddReflectionGL2 R).val_inv, (oddReflectionGL2 R).inv_val⟩ := rfl

/-- The determinant of `oddReflectionGL2 R` is $-1$. -/
@[simp, grind =] theorem det_oddReflectionGL2 (R : Type*) [CommRing R] :
    ((oddReflectionGL2 R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det = -1 := by
  simp [oddReflectionGL2, Matrix.det_fin_two]

/-- The identity representation on `GL (Fin 2) A` is totally odd at `oddReflectionGL2 A`. -/
theorem isTotallyOddRep_id_oddReflectionGL2 :
    IsTotallyOddRep (fun _ : ℤ ↦ oddReflectionGL2 A) (MonoidHom.id (GL (Fin 2) A)) :=
  fun _ ↦ det_oddReflectionGL2 A

/-- The trivial representation over `ℤ` is not totally odd at `oddReflectionGL2 ℤ`. -/
theorem not_isTotallyOddRep_one_int :
    ¬ IsTotallyOddRep (fun _ : ℤ ↦ oddReflectionGL2 ℤ) (1 : GL (Fin 2) ℤ →* GL (Fin 2) ℤ) := by
  intro h; have h0 := h 0; simp at h0

/-- Non-vacuity and non-tautology witness for `IsTotallyOddRep` over $\mathbb{Z}$. -/
theorem exists_isTotallyOddRep_and_not_int :
    (∃ ρ : GL (Fin 2) ℤ →* GL (Fin 2) ℤ,
      IsTotallyOddRep (fun _ : ℤ ↦ oddReflectionGL2 ℤ) ρ) ∧
    (∃ ρ : GL (Fin 2) ℤ →* GL (Fin 2) ℤ,
      ¬ IsTotallyOddRep (fun _ : ℤ ↦ oddReflectionGL2 ℤ) ρ) :=
  ⟨⟨MonoidHom.id _, isTotallyOddRep_id_oddReflectionGL2⟩, ⟨1, not_isTotallyOddRep_one_int⟩⟩

end TotallyOdd

section BigImageDefs
variable {G R : Type*} [Group G] [CommRing R]
/-- A matrix $M \in \mathrm{GL}_2(R)$ is *scalar* if $M = u I_2$ for some unit $u \in R^\times$. -/
def IsScalarGL2 (M : GL (Fin 2) R) : Prop :=
  ∃ u : Rˣ, (M : Matrix (Fin 2) (Fin 2) R) = Matrix.scalar (Fin 2) (u : R)

/-- Definitional unfolding of `IsScalarGL2`. -/
theorem isScalarGL2_def (M : GL (Fin 2) R) :
    IsScalarGL2 M = ∃ u : Rˣ, (M : Matrix (Fin 2) (Fin 2) R) = Matrix.scalar (Fin 2) (u : R) := rfl

/-- Equivalence characterization of `IsScalarGL2`. -/
@[simp, grind =] theorem isScalarGL2_iff {M : GL (Fin 2) R} :
    IsScalarGL2 M ↔ ∃ u : Rˣ, (M : Matrix (Fin 2) (Fin 2) R) = Matrix.scalar (Fin 2) (u : R) :=
  Iff.rfl

/-- A matrix in `GL (Fin 2) R` satisfies `IsScalarGL2` iff it lies in `(scalar (Fin 2)).range`. -/
theorem isScalarGL2_iff_mem_range_scalar {M : GL (Fin 2) R} :
    IsScalarGL2 M ↔ M ∈ (scalar (Fin 2)).range := by
  rw [isScalarGL2_iff, MonoidHom.mem_range]
  refine exists_congr fun u ↦ ?_; rw [Units.ext_iff, coe_scalar, eq_comm]

/-- A matrix in `GL (Fin 2) R` satisfies `IsScalarGL2` iff it lies in `Subgroup.center`. -/
theorem isScalarGL2_iff_mem_center {M : GL (Fin 2) R} :
    IsScalarGL2 M ↔ M ∈ Subgroup.center (GL (Fin 2) R) := by
  rw [isScalarGL2_iff_mem_range_scalar, center_eq_range_scalar]

/-- The identity matrix in `GL (Fin 2) R` is scalar. -/
theorem isScalarGL2_one : IsScalarGL2 (1 : GL (Fin 2) R) :=
  isScalarGL2_iff_mem_center.mpr (Subgroup.one_mem _)

/-- Over any commutative ring $R$ with $2 \ne 0$, the reflection matrix $\mathrm{diag}(1, -1)$
is not scalar. -/
theorem not_isScalarGL2_oddReflectionGL2 (h2 : (2 : R) ≠ 0) :
    ¬ IsScalarGL2 (oddReflectionGL2 R) := by
  rintro ⟨u, hu⟩
  have h00 : (1 : R) = (u : R) := by
    simpa [oddReflectionGL2] using congr_fun (congr_fun hu 0) 0
  have h11 : (-1 : R) = (u : R) := by
    simpa [oddReflectionGL2] using congr_fun (congr_fun hu 1) 1
  exact h2 (by linear_combination h00 - h11)

/-- Non-vacuity and non-tautology witness for `IsScalarGL2` over $\mathbb{Z}$. -/
theorem exists_isScalarGL2_and_not_int :
    (∃ M : GL (Fin 2) ℤ, IsScalarGL2 M) ∧ (∃ M : GL (Fin 2) ℤ, ¬ IsScalarGL2 M) :=
  ⟨⟨1, isScalarGL2_one⟩, ⟨oddReflectionGL2 ℤ, not_isScalarGL2_oddReflectionGL2 (by decide)⟩⟩

/-- Scalar matrices in `GL (Fin 2) R` are closed under multiplication. -/
theorem IsScalarGL2.mul {M N : GL (Fin 2) R} (hM : IsScalarGL2 M) (hN : IsScalarGL2 N) :
    IsScalarGL2 (M * N) :=
  isScalarGL2_iff_mem_center.mpr ((Subgroup.center (GL (Fin 2) R)).mul_mem
    (isScalarGL2_iff_mem_center.mp hM) (isScalarGL2_iff_mem_center.mp hN))

/-- Scalar matrices in `GL (Fin 2) R` are closed under inversion. -/
theorem IsScalarGL2.inv {M : GL (Fin 2) R} (hM : IsScalarGL2 M) : IsScalarGL2 M⁻¹ :=
  isScalarGL2_iff_mem_center.mpr
    ((Subgroup.center (GL (Fin 2) R)).inv_mem (isScalarGL2_iff_mem_center.mp hM))

/-- Every scalar matrix in `GL (Fin 2) R` commutes with all elements of `GL (Fin 2) R`. -/
theorem IsScalarGL2.comm {M : GL (Fin 2) R} (hM : IsScalarGL2 M) (N : GL (Fin 2) R) :
    M * N = N * M := (Subgroup.mem_center_iff.mp (isScalarGL2_iff_mem_center.mp hM) N).symm

/-- The *projective kernel* $\ker(\mathrm{Proj}\,\bar{\rho}) = \{g \in G \mid \bar{\rho}(g)
\text{ is scalar}\} \trianglelefteq G$ of $\bar{\rho} : G \to \mathrm{GL}_2(R)$. -/
def projectiveKer (ρ : G →* GL (Fin 2) R) : Subgroup G where
  carrier := {g : G | IsScalarGL2 (ρ g)}
  one_mem' := by change IsScalarGL2 (ρ 1); rw [_root_.map_one]; exact isScalarGL2_one
  mul_mem' {a b} ha hb := by change IsScalarGL2 (ρ (a * b)); rw [_root_.map_mul]; exact ha.mul hb
  inv_mem' {a} ha := by change IsScalarGL2 (ρ a⁻¹); rw [_root_.map_inv]; exact ha.inv

/-- Definitional unfolding of `projectiveKer`. -/
theorem projectiveKer_def (ρ : G →* GL (Fin 2) R) :
    (projectiveKer ρ : Set G) = {g : G | IsScalarGL2 (ρ g)} := rfl

/-- Membership criterion for `projectiveKer ρ`. -/
@[simp, grind =] theorem mem_projectiveKer_iff {ρ : G →* GL (Fin 2) R} {g : G} :
    g ∈ projectiveKer ρ ↔ IsScalarGL2 (ρ g) := Iff.rfl

/-- `projectiveKer ρ` equals the preimage of `Subgroup.center (GL (Fin 2) R)` under `ρ`. -/
theorem projectiveKer_eq_comap_center (ρ : G →* GL (Fin 2) R) :
    projectiveKer ρ = (Subgroup.center (GL (Fin 2) R)).comap ρ := by
  ext g; exact isScalarGL2_iff_mem_center

/-- The projective kernel $\ker(\mathrm{Proj}\,\bar{\rho})$ is a normal subgroup of $G$. -/
instance instNormalProjectiveKer (ρ : G →* GL (Fin 2) R) : (projectiveKer ρ).Normal := by
  rw [projectiveKer_eq_comap_center]; infer_instance

/-- Over a field $k$, $\bar{\rho} : G \to \mathrm{GL}_2(k)$ is *absolutely irreducible on a
subgroup* $H \le G$ if for every field extension $k'/k$ in the same universe, the image of $H$ in
$\mathrm{GL}_2(k')$ admits no $1$-dimensional $H$-invariant $k'$-subspace of $(k')^2$. -/
def IsAbsIrreducibleOnSubgroup {k : Type u} [Field k] (H : Subgroup G)
    (ρ : G →* GL (Fin 2) k) : Prop :=
  ∀ (k' : Type u) [Field k'] [Algebra k k'] (W : Submodule k' (Fin 2 → k')),
    Module.finrank k' W = 1 →
      ¬ ∀ h ∈ H, ∀ v ∈ W,
        ((ρ h : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') *ᵥ v ∈ W

/-- Definitional unfolding of `IsAbsIrreducibleOnSubgroup`. -/
theorem isAbsIrreducibleOnSubgroup_def {k : Type u} [Field k] (H : Subgroup G)
    (ρ : G →* GL (Fin 2) k) :
    IsAbsIrreducibleOnSubgroup H ρ =
      ∀ (k' : Type u) [Field k'] [Algebra k k'] (W : Submodule k' (Fin 2 → k')),
        Module.finrank k' W = 1 →
          ¬ ∀ h ∈ H, ∀ v ∈ W,
            ((ρ h : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') *ᵥ v ∈ W :=
  rfl

/-- Equivalence characterization of `IsAbsIrreducibleOnSubgroup`. -/
@[simp, grind =] theorem isAbsIrreducibleOnSubgroup_iff {k : Type u} [Field k] {H : Subgroup G}
    {ρ : G →* GL (Fin 2) k} :
    IsAbsIrreducibleOnSubgroup H ρ ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'] (W : Submodule k' (Fin 2 → k')),
        Module.finrank k' W = 1 →
          ¬ ∀ h ∈ H, ∀ v ∈ W,
            ((ρ h : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') *ᵥ v ∈ W :=
  Iff.rfl

/-- `IsAbsIrreducibleOnSubgroup` is monotone in the subgroup. -/
theorem IsAbsIrreducibleOnSubgroup.mono {k : Type u} [Field k] {H₁ H₂ : Subgroup G}
    {ρ : G →* GL (Fin 2) k} (h : IsAbsIrreducibleOnSubgroup H₁ ρ) (hle : H₁ ≤ H₂) :
    IsAbsIrreducibleOnSubgroup H₂ ρ :=
  fun k' _ _ W hW hinvar ↦ h k' W hW fun g hg v hv ↦ hinvar g (hle hg) v hv

/-- A representation $\bar{\rho} : G \to \mathrm{GL}_2(k)$ satisfies the *Taylor–Wiles big-image
condition* for $(p, G_{\mathrm{cyc}})$ if $\bar{\rho}$ is absolutely irreducible on
$G_{\mathrm{cyc}}$ and, when $p = 5$, whenever
$G_{\mathrm{cyc}} / \ker(\mathrm{Proj}\,\bar{\rho}|_{G_{\mathrm{cyc}}) \simeq A_5$, one has
$\ker(\mathrm{Proj}\,\bar{\rho}) \not\subseteq G_{\mathrm{cyc}}$. -/
def HasTaylorWilesBigImage {k : Type u} [Field k] (p : ℕ) (G_cyc : Subgroup G)
    (ρ : G →* GL (Fin 2) k) : Prop :=
  IsAbsIrreducibleOnSubgroup G_cyc ρ ∧
    (p = 5 →
      Nonempty ((G_cyc ⧸ projectiveKer (ρ.comp G_cyc.subtype)) ≃* alternatingGroup (Fin 5)) →
        ¬ projectiveKer ρ ≤ G_cyc)

/-- Definitional unfolding of `HasTaylorWilesBigImage`. -/
theorem hasTaylorWilesBigImage_def {k : Type u} [Field k] (p : ℕ) (G_cyc : Subgroup G)
    (ρ : G →* GL (Fin 2) k) :
    HasTaylorWilesBigImage p G_cyc ρ =
      (IsAbsIrreducibleOnSubgroup G_cyc ρ ∧
        (p = 5 →
          Nonempty ((G_cyc ⧸ projectiveKer (ρ.comp G_cyc.subtype)) ≃* alternatingGroup (Fin 5)) →
            ¬ projectiveKer ρ ≤ G_cyc)) := rfl

/-- Equivalence characterization of `HasTaylorWilesBigImage`. -/
@[simp, grind =] theorem hasTaylorWilesBigImage_iff {k : Type u} [Field k] {p : ℕ}
    {G_cyc : Subgroup G} {ρ : G →* GL (Fin 2) k} :
    HasTaylorWilesBigImage p G_cyc ρ ↔
      IsAbsIrreducibleOnSubgroup G_cyc ρ ∧
        (p = 5 →
          Nonempty ((G_cyc ⧸ projectiveKer (ρ.comp G_cyc.subtype)) ≃* alternatingGroup (Fin 5)) →
            ¬ projectiveKer ρ ≤ G_cyc) := Iff.rfl

/-- `HasTaylorWilesBigImage` implies `IsAbsIrreducibleOnSubgroup` on `G_cyc`. -/
theorem HasTaylorWilesBigImage.isAbsIrreducibleOnSubgroup {k : Type u} [Field k] {p : ℕ}
    {G_cyc : Subgroup G} {ρ : G →* GL (Fin 2) k} (h : HasTaylorWilesBigImage p G_cyc ρ) :
    IsAbsIrreducibleOnSubgroup G_cyc ρ := h.1

/-- For `p ≠ 5`, `IsAbsIrreducibleOnSubgroup` suffices for `HasTaylorWilesBigImage`. -/
theorem hasTaylorWilesBigImage_of_ne_five {k : Type u} [Field k] {p : ℕ} (hp : p ≠ 5)
    {G_cyc : Subgroup G} {ρ : G →* GL (Fin 2) k} (hirr : IsAbsIrreducibleOnSubgroup G_cyc ρ) :
    HasTaylorWilesBigImage p G_cyc ρ := ⟨hirr, fun h5 ↦ (hp h5).elim⟩

/-- The trivial representation is never absolutely irreducible on any subgroup. -/
theorem not_isAbsIrreducibleOnSubgroup_one {k : Type u} [Field k] (H : Subgroup G) :
    ¬ IsAbsIrreducibleOnSubgroup H (1 : G →* GL (Fin 2) k) := by
  intro hirr
  have he₀ : (![1, 0] : Fin 2 → k) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  refine hirr k (Submodule.span k {![1, 0]}) (finrank_span_singleton he₀) fun h _ v hv ↦ ?_
  have h1 : (((1 : G →* GL (Fin 2) k) h : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map
      (algebraMap k k) = 1 := by ext i j; simp [Matrix.one_apply]
  simpa [h1] using hv

/-- The trivial representation never satisfies `HasTaylorWilesBigImage`. -/
theorem not_hasTaylorWilesBigImage_one {k : Type u} [Field k] (p : ℕ) (G_cyc : Subgroup G) :
    ¬ HasTaylorWilesBigImage p G_cyc (1 : G →* GL (Fin 2) k) :=
  fun h ↦ not_isAbsIrreducibleOnSubgroup_one G_cyc h.1

/-- Over any field $k$, the identity representation of $\mathrm{GL}_2(k)$ is absolutely irreducible
on $\top \le \mathrm{GL}_2(k)$. -/
theorem isAbsIrreducibleOnSubgroup_top_id {k : Type u} [Field k] :
    IsAbsIrreducibleOnSubgroup (⊤ : Subgroup (GL (Fin 2) k)) (MonoidHom.id (GL (Fin 2) k)) := by
  intro k' _ _ W hW hinvar
  obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := k') (V := W)).mp hW
  let T₀₁ : GL (Fin 2) k :=
    { val := Matrix.of ![![1, 1], ![0, 1]], inv := Matrix.of ![![1, -1], ![0, 1]],
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  let T₁₀ : GL (Fin 2) k :=
    { val := Matrix.of ![![1, 0], ![1, 1]], inv := Matrix.of ![![1, 0], ![-1, 1]],
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  obtain ⟨c, hc⟩ := hspan ⟨_, hinvar T₀₁ (Subgroup.mem_top T₀₁) v.1 v.2⟩
  have hc0 : c * v.1 0 = v.1 0 + v.1 1 := by
    simpa [T₀₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun (congr_arg Subtype.val hc) 0
  have hc1 : c * v.1 1 = v.1 1 := by
    simpa [T₀₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun (congr_arg Subtype.val hc) 1
  have hv1 : v.1 1 = 0 := by
    by_contra hv1
    have hc_eq : c = 1 := mul_right_cancel₀ hv1 (hc1.trans (one_mul _).symm)
    rw [hc_eq, one_mul, left_eq_add] at hc0; exact hv1 hc0
  obtain ⟨d, hd⟩ := hspan ⟨_, hinvar T₁₀ (Subgroup.mem_top T₁₀) v.1 v.2⟩
  have hd1 : d * v.1 1 = v.1 0 + v.1 1 := by
    simpa [T₁₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun (congr_arg Subtype.val hd) 1
  have hv0_eq : v.1 0 = 0 := by rw [hv1, mul_zero, add_zero] at hd1; exact hd1.symm
  refine hv0 (Subtype.ext ?_); ext i; fin_cases i
  · exact hv0_eq
  · exact hv1

/-- Non-vacuity and non-tautology witness for `HasTaylorWilesBigImage` over $\mathbb{Q}$ at
$p = 3$. -/
theorem exists_hasTaylorWilesBigImage_and_not_rat :
    (∃ ρ : GL (Fin 2) ℚ →* GL (Fin 2) ℚ,
      HasTaylorWilesBigImage 3 (⊤ : Subgroup (GL (Fin 2) ℚ)) ρ) ∧
    (∃ ρ : GL (Fin 2) ℚ →* GL (Fin 2) ℚ,
      ¬ HasTaylorWilesBigImage 3 (⊤ : Subgroup (GL (Fin 2) ℚ)) ρ) :=
  ⟨⟨MonoidHom.id _,
      hasTaylorWilesBigImage_of_ne_five (by decide) isAbsIrreducibleOnSubgroup_top_id⟩,
    ⟨1, not_hasTaylorWilesBigImage_one 3 ⊤⟩⟩

end BigImageDefs

/-! ### Projective action, solvability of $\mathrm{GL}_2(\mathbb{F}_3)$, and non-solvability of
$\mathrm{GL}_2(\mathbb{F}_5)$ -/

section ThreeFiveDichotomy

/-- The projective permutation homomorphism
$\Psi_k : \mathrm{GL}_2(k) \to \mathrm{Sym}(\mathbb{P}^1(k))$. -/
def gl2ProjectivePermHom (k : Type*) [Field k] :
    GL (Fin 2) k →* Equiv.Perm (Projectivization k (Fin 2 → k)) :=
  MulAction.toPermHom (GL (Fin 2) k) (Projectivization k (Fin 2 → k))

/-- Definitional unfolding of `gl2ProjectivePermHom`. -/
theorem gl2ProjectivePermHom_def (k : Type*) [Field k] :
    gl2ProjectivePermHom k =
      MulAction.toPermHom (GL (Fin 2) k) (Projectivization k (Fin 2 → k)) := rfl

/-- Action of `gl2ProjectivePermHom k g` on a point of $\mathbb{P}^1(k)$. -/
@[simp, grind =] theorem gl2ProjectivePermHom_apply {k : Type*} [Field k] (g : GL (Fin 2) k)
    (x : Projectivization k (Fin 2 → k)) : gl2ProjectivePermHom k g x = g • x := rfl

/-- An invertible matrix $g \in \mathrm{GL}_2(k)$ lies in $\ker(\Psi_k)$ if and only if $g$ is
scalar (`IsScalarGL2 g`). -/
theorem mem_ker_gl2ProjectivePermHom_iff {k : Type*} [Field k] {g : GL (Fin 2) k} :
    g ∈ (gl2ProjectivePermHom k).ker ↔ IsScalarGL2 g := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  constructor
  · intro hg
    have he₀ : (![1, 0] : Fin 2 → k) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have he₁ : (![0, 1] : Fin 2 → k) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 1)
    have he : (![1, 1] : Fin 2 → k) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have h0 := hg (Projectivization.mk k ![1, 0] he₀)
    rw [gl2ProjectivePermHom_apply, Equiv.Perm.one_apply, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff] at h0
    obtain ⟨a, ha⟩ := h0
    have ha0 : (g : Matrix (Fin 2) (Fin 2) k) 0 0 = (a : k) := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (congr_fun ha 0).symm
    have ha1 : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (congr_fun ha 1).symm
    have h1 := hg (Projectivization.mk k ![0, 1] he₁)
    rw [gl2ProjectivePermHom_apply, Equiv.Perm.one_apply, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff] at h1
    obtain ⟨b, hb⟩ := h1
    have hb0 : (g : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (congr_fun hb 0).symm
    have hb1 : (g : Matrix (Fin 2) (Fin 2) k) 1 1 = (b : k) := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (congr_fun hb 1).symm
    have h2 := hg (Projectivization.mk k ![1, 1] he)
    rw [gl2ProjectivePermHom_apply, Equiv.Perm.one_apply, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff] at h2
    obtain ⟨c, hc⟩ := h2
    have hc0 : (c : k) = (a : k) := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha0, hb0] using
        congr_fun hc 0
    have hc1 : (c : k) = (b : k) := by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha1, hb1] using
        congr_fun hc 1
    have hab : (b : k) = (a : k) := hc1.symm.trans hc0
    refine ⟨a, ?_⟩; ext i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.scalar_apply] using ha0
    · simpa [Matrix.scalar_apply] using hb0
    · simpa [Matrix.scalar_apply] using ha1
    · simpa [Matrix.scalar_apply, hab] using hb1
  · rintro ⟨u, hu⟩ x
    induction x using Projectivization.ind with | h v hv =>
    rw [gl2ProjectivePermHom_apply, Equiv.Perm.one_apply, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff]
    refine ⟨u, ?_⟩; ext i
    have hgv : (g • v) i = (u : k) * v i := by
      change ((g : Matrix (Fin 2) (Fin 2) k) *ᵥ v) i = (u : k) * v i
      rw [hu, Matrix.scalar_apply, Matrix.mulVec_diagonal]
    simp [Units.smul_def, hgv]

/-- The kernel of `gl2ProjectivePermHom k` equals the center of `GL (Fin 2) k`. -/
theorem ker_gl2ProjectivePermHom_eq_center (k : Type*) [Field k] :
    (gl2ProjectivePermHom k).ker = Subgroup.center (GL (Fin 2) k) := by
  ext g; rw [mem_ker_gl2ProjectivePermHom_iff, isScalarGL2_iff_mem_center]

/-- The kernel of `gl2ProjectivePermHom k` is commutative. -/
instance instIsMulCommutativeKerGL2ProjectivePermHom (k : Type*) [Field k] :
    IsMulCommutative (gl2ProjectivePermHom k).ker := by
  rw [ker_gl2ProjectivePermHom_eq_center]; infer_instance

/-- The projective line $\mathbb{P}^1(k)$ over a finite field $k$ has `Fintype.card` equal to
$|k| + 1$. -/
theorem fintypeCard_projectivization_fin_two (k : Type*) [Field k] [Fintype k]
    [Fintype (Projectivization k (Fin 2 → k))] :
    Fintype.card (Projectivization k (Fin 2 → k)) = Fintype.card k + 1 := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Projectivization.card_of_finrank_two k (Fin 2 → k) (Module.finrank_fin_fun (R := k))]

/-- The projective line $\mathbb{P}^1(\mathbb{F}_3)$ has `Nat.card` equal to $4$. -/
theorem natCard_projectivization_fin_two_zmod_three :
    Nat.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) = 4 := by
  rw [Projectivization.card_of_finrank_two (ZMod 3) (Fin 2 → ZMod 3)
    (Module.finrank_fin_fun (R := ZMod 3))]; simp

/-- The finite general linear group $\mathrm{GL}_2(\mathbb{F}_3)$ is solvable. -/
instance instIsSolvableGLFinTwoZModThree : Group.IsSolvable (GL (Fin 2) (ZMod 3)) := by
  have hperm : Group.IsSolvable (Equiv.Perm (Projectivization (ZMod 3) (Fin 2 → ZMod 3))) :=
    Equiv.Perm.isSolvable (by rw [natCard_projectivization_fin_two_zmod_three])
  exact Group.isSolvable_of_ker_le_range
    (gl2ProjectivePermHom (ZMod 3)).ker.subtype (gl2ProjectivePermHom (ZMod 3)) (by simp)

/-- Theorem form: $\mathrm{GL}_2(\mathbb{F}_3)$ is a solvable group. -/
theorem isSolvable_gl2_zmod_three : Group.IsSolvable (GL (Fin 2) (ZMod 3)) := inferInstance

/-- For every group $G$ and $\rho : G \to \mathrm{GL}_2(\mathbb{F}_3)$, `ρ.range` is solvable. -/
theorem isSolvable_range_gl2_zmod_three {G : Type*} [Group G]
    (ρ : G →* GL (Fin 2) (ZMod 3)) : Group.IsSolvable ρ.range := inferInstance

/-- First matrix $X = \begin{pmatrix} 0 & 1 \\ 4 & 1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{F}_5)$ in the commutator-conjugacy witness. -/
def gl2ZModFiveX : GL (Fin 2) (ZMod 5) :=
  ⟨Matrix.of ![![0, 1], ![4, 1]], Matrix.of ![![1, 4], ![1, 0]], by decide, by decide⟩

/-- Second matrix $Y = \begin{pmatrix} 0 & 1 \\ 4 & 0 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{F}_5)$ in the commutator-conjugacy witness. -/
def gl2ZModFiveY : GL (Fin 2) (ZMod 5) :=
  ⟨Matrix.of ![![0, 1], ![4, 0]], Matrix.of ![![0, 4], ![1, 0]], by decide, by decide⟩

/-- Third matrix $Z = \begin{pmatrix} 1 & 3 \\ 2 & 2 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{F}_5)$ in the commutator-conjugacy witness. -/
def gl2ZModFiveZ : GL (Fin 2) (ZMod 5) :=
  ⟨Matrix.of ![![1, 3], ![2, 2]], Matrix.of ![![2, 2], ![3, 1]], by decide, by decide⟩

/-- The witness matrix `gl2ZModFiveX` is non-identity in `GL (Fin 2) (ZMod 5)`. -/
theorem gl2ZModFiveX_ne_one : gl2ZModFiveX ≠ 1 := by decide

/-- Commutator-conjugacy identity `X = Z * ⁅X, Y * X * Y⁻¹⁆ * Z⁻¹` in `GL (Fin 2) (ZMod 5)`. -/
theorem gl2ZModFiveX_eq_conj_commutator :
    gl2ZModFiveX =
      gl2ZModFiveZ * ⁅gl2ZModFiveX, gl2ZModFiveY * gl2ZModFiveX * gl2ZModFiveY⁻¹⁆ *
        gl2ZModFiveZ⁻¹ := by decide

/-- `gl2ZModFiveX` lies in every term of the derived series of `GL (Fin 2) (ZMod 5)`. -/
theorem gl2ZModFiveX_mem_derivedSeries (m : ℕ) :
    gl2ZModFiveX ∈ Subgroup.derivedSeries (GL (Fin 2) (ZMod 5)) m := by
  induction m with
  | zero => exact Subgroup.mem_top gl2ZModFiveX
  | succ m ih =>
    rw [gl2ZModFiveX_eq_conj_commutator, (Subgroup.derivedSeries_normal _ _).mem_comm_iff,
      inv_mul_cancel_left]
    exact Subgroup.commutator_mem_commutator ih
      ((Subgroup.derivedSeries_normal _ _).conj_mem _ ih _)

/-- The finite general linear group $\mathrm{GL}_2(\mathbb{F}_5)$ is not solvable. -/
theorem not_isSolvable_gl2_zmod_five : ¬ Group.IsSolvable (GL (Fin 2) (ZMod 5)) :=
  Group.not_isSolvable_of_mem_derivedSeries gl2ZModFiveX_ne_one gl2ZModFiveX_mem_derivedSeries

end ThreeFiveDichotomy

/-! ### Mod-$p$ lattice reduction and residual switch -/

section ModPReduction
variable {p : ℕ} [Fact p.Prime] {n G : Type*} [DecidableEq n] [Fintype n] [Monoid G]
/-- Mod-$p$ reduction $\bar{\rho}_p = \mathrm{GL}_n(\mathrm{toZMod}) \circ \rho : G \to
\mathrm{GL}_n(\mathbb{F}_p)$ of $\rho : G \to \mathrm{GL}_n(\mathbb{Z}_p)$. -/
noncomputable def modPReduction (ρ : G →* GL n ℤ_[p]) : G →* GL n (ZMod p) :=
  (map (PadicInt.toZMod (p := p))).comp ρ

/-- Definitional unfolding of `modPReduction`. -/
theorem modPReduction_def (ρ : G →* GL n ℤ_[p]) :
    modPReduction ρ = (map (PadicInt.toZMod (p := p))).comp ρ := rfl

/-- Pointwise evaluation of `modPReduction ρ` at $g \in G$. -/
@[simp, grind =] theorem modPReduction_apply (ρ : G →* GL n ℤ_[p]) (g : G) :
    modPReduction ρ g = map (PadicInt.toZMod (p := p)) (ρ g) := rfl

private theorem coeRingHom_injective : Function.Injective (PadicInt.Coe.ringHom (p := p)) :=
  fun _ _ h ↦ PadicInt.coe_inj.mp h

/-- If the `ℚ_[p]`-extension of `ρ` is conjugate to `ρ₀` and `ρ₀ g = 1`, then `ρ g = 1`. -/
theorem apply_eq_one_of_conjRep_coeRingHom {ρ : G →* GL n ℤ_[p]} {ρ₀ : G →* GL n ℚ_[p]}
    (hconj : ∃ u : GL n ℚ_[p], conjRep u ((map (PadicInt.Coe.ringHom (p := p))).comp ρ) = ρ₀)
    {g : G} (hg : ρ₀ g = 1) : ρ g = 1 := by
  rcases hconj with ⟨u, rfl⟩
  rw [conjRep_apply, MonoidHom.comp_apply, mul_inv_eq_iff_eq_mul, one_mul, mul_eq_left] at hg
  exact map_injective coeRingHom_injective (hg.trans (_root_.map_one _).symm)

/-- If the $\mathbb{Q}_p$-extension of $\rho : G \to \mathrm{GL}_n(\mathbb{Z}_p)$ is
$\mathrm{GL}_n(\mathbb{Q}_p)$-conjugate to $\rho_0$, then $\rho_0|_{I_q} = 1$ implies
$\bar{\rho}_p|_{I_q} = 1$. -/
theorem modPReduction_eq_one_of_conjRep_coeRingHom {ρ : G →* GL n ℤ_[p]} {ρ₀ : G →* GL n ℚ_[p]}
    (hconj : ∃ u : GL n ℚ_[p], conjRep u ((map (PadicInt.Coe.ringHom (p := p))).comp ρ) = ρ₀)
    {I_q : Set G} (hI : ∀ g ∈ I_q, ρ₀ g = 1) : ∀ g ∈ I_q, modPReduction ρ g = 1 := by
  intro g hg
  rw [modPReduction_apply, apply_eq_one_of_conjRep_coeRingHom hconj (hI g hg), _root_.map_one]

/-- If the $\mathbb{Q}_p$-extension of $\rho$ is $\mathrm{GL}_n(\mathbb{Q}_p)$-conjugate to
$\rho_0$ and $\mathrm{tr}(\rho_0(\mathrm{frob}_q)) = a_q$ ($a_q \in \mathbb{Z}$), then
$\mathrm{tr}(\bar{\rho}_p(\mathrm{frob}_q)) = (a_q \bmod p)$. -/
theorem trace_modPReduction_eq_intCast_of_conjRep_coeRingHom {ρ : G →* GL n ℤ_[p]}
    {ρ₀ : G →* GL n ℚ_[p]}
    (hconj : ∃ u : GL n ℚ_[p], conjRep u ((map (PadicInt.Coe.ringHom (p := p))).comp ρ) = ρ₀)
    (frob_q : G) {a_q : ℤ}
    (htr : ((ρ₀ frob_q : GL n ℚ_[p]) : Matrix n n ℚ_[p]).trace = (a_q : ℚ_[p])) :
    ((modPReduction ρ frob_q : GL n (ZMod p)) : Matrix n n (ZMod p)).trace = (a_q : ZMod p) := by
  rcases hconj with ⟨u, rfl⟩
  rw [trace_conjRep_apply, MonoidHom.comp_apply] at htr
  have hmap_tr :
      ((map (PadicInt.Coe.ringHom (p := p)) (ρ frob_q) : GL n ℚ_[p]) : Matrix n n ℚ_[p]).trace =
        PadicInt.Coe.ringHom (((ρ frob_q : GL n ℤ_[p]) : Matrix n n ℤ_[p]).trace) := by
    change Matrix.trace ((ρ frob_q : Matrix n n ℤ_[p]).map (PadicInt.Coe.ringHom (p := p))) = _
    exact (AddMonoidHom.map_trace (PadicInt.Coe.ringHom (p := p))
      (ρ frob_q : Matrix n n ℤ_[p])).symm
  have hint : ((ρ frob_q : GL n ℤ_[p]) : Matrix n n ℤ_[p]).trace = (a_q : ℤ_[p]) :=
    coeRingHom_injective (by rw [← hmap_tr, htr, map_intCast])
  change Matrix.trace ((ρ frob_q : Matrix n n ℤ_[p]).map (PadicInt.toZMod (p := p))) =
    (a_q : ZMod p)
  rw [← AddMonoidHom.map_trace (PadicInt.toZMod (p := p)), hint, map_intCast]

/-- If the $\mathbb{Q}_p$-extension of $\rho$ is $\mathrm{GL}_n(\mathbb{Q}_p)$-conjugate to
$\rho_0$ and $\det(\rho_0(\mathrm{frob}_q)) = d_q$ ($d_q \in \mathbb{Z}$), then
$\det(\bar{\rho}_p(\mathrm{frob}_q)) = (d_q \bmod p)$. -/
theorem det_modPReduction_eq_intCast_of_conjRep_coeRingHom {ρ : G →* GL n ℤ_[p]}
    {ρ₀ : G →* GL n ℚ_[p]}
    (hconj : ∃ u : GL n ℚ_[p], conjRep u ((map (PadicInt.Coe.ringHom (p := p))).comp ρ) = ρ₀)
    (frob_q : G) {d_q : ℤ}
    (hdet : ((ρ₀ frob_q : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det = (d_q : ℚ_[p])) :
    ((modPReduction ρ frob_q : GL n (ZMod p)) : Matrix n n (ZMod p)).det = (d_q : ZMod p) := by
  rcases hconj with ⟨u, rfl⟩
  rw [det_conjRep_apply, MonoidHom.comp_apply] at hdet
  have hmap_det :
      ((map (PadicInt.Coe.ringHom (p := p)) (ρ frob_q) : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det =
        PadicInt.Coe.ringHom (((ρ frob_q : GL n ℤ_[p]) : Matrix n n ℤ_[p]).det) := by
    change (RingHom.mapMatrix (PadicInt.Coe.ringHom (p := p))
      (ρ frob_q : Matrix n n ℤ_[p])).det = _
    exact (RingHom.map_det (PadicInt.Coe.ringHom (p := p))
      (ρ frob_q : Matrix n n ℤ_[p])).symm
  have hint : ((ρ frob_q : GL n ℤ_[p]) : Matrix n n ℤ_[p]).det = (d_q : ℤ_[p]) :=
    coeRingHom_injective (by rw [← hmap_det, hdet, map_intCast])
  change (RingHom.mapMatrix (PadicInt.toZMod (p := p))
    (ρ frob_q : Matrix n n ℤ_[p])).det = (d_q : ZMod p)
  rw [← RingHom.map_det (PadicInt.toZMod (p := p)), hint, map_intCast]

/-- **Residual switch for mod-$p$ representations**: if $\rho : G \to \mathrm{GL}_n(\mathbb{Z}_p)$
has $\mathbb{Q}_p$-extension conjugate to $\rho_0 : G \to \mathrm{GL}_n(\mathbb{Q}_p)$ and a second
integral representation $\rho' : G \to \mathrm{GL}_n(\mathbb{Z}_p)$ has mod-$p$ reduction
$\mathrm{GL}_n(\mathbb{F}_p)$-conjugate to $\bar{\rho}_p$, then $\bar{\rho}'_p$ is trivial on any
$I_q \subseteq G$ with $\rho_0|_{I_q} = 1$ and shares the mod-$p$ Frobenius traces $(a_q \bmod p)$
and determinants $(d_q \bmod p)$. -/
theorem modPReduction_residual_switch {ρ ρ' : G →* GL n ℤ_[p]} {ρ₀ : G →* GL n ℚ_[p]}
    (hconj : ∃ u : GL n ℚ_[p], conjRep u ((map (PadicInt.Coe.ringHom (p := p))).comp ρ) = ρ₀)
    (hconj_mod : ∃ v : GL n (ZMod p), modPReduction ρ' = conjRep v (modPReduction ρ))
    {I_q : Set G} (hI : ∀ g ∈ I_q, ρ₀ g = 1) (frob_q : G) {a_q d_q : ℤ}
    (htr : ((ρ₀ frob_q : GL n ℚ_[p]) : Matrix n n ℚ_[p]).trace = (a_q : ℚ_[p]))
    (hdet : ((ρ₀ frob_q : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det = (d_q : ℚ_[p])) :
    (∀ g ∈ I_q, modPReduction ρ' g = 1) ∧
      ((modPReduction ρ' frob_q : GL n (ZMod p)) : Matrix n n (ZMod p)).trace = (a_q : ZMod p) ∧
      ((modPReduction ρ' frob_q : GL n (ZMod p)) : Matrix n n (ZMod p)).det = (d_q : ZMod p) := by
  rcases hconj_mod with ⟨v, hv⟩
  refine ⟨fun g hg ↦ ?_, ?_, ?_⟩
  · rw [hv, conjRep_apply, modPReduction_eq_one_of_conjRep_coeRingHom hconj hI g hg, mul_one,
      mul_inv_cancel]
  · rw [hv, trace_conjRep_apply]
    exact trace_modPReduction_eq_intCast_of_conjRep_coeRingHom hconj frob_q htr
  · rw [hv, det_conjRep_apply]
    exact det_modPReduction_eq_intCast_of_conjRep_coeRingHom hconj frob_q hdet

end ModPReduction

end Matrix.GeneralLinearGroup
