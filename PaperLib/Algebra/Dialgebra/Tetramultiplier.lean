module

public import PaperLib.Algebra.Dialgebra.LeftSymmetric

/-!
# Tetramultipliers and Actor Characterization for Diassociative Algebras

Reusable theory of tetramultipliers on dialgebras over a commutative ring `R`, the canonical
dialgebra structure on `Tetramultiplier R L`, the inner tetramultiplier homomorphism
`Tetramultiplier.inner`, its kernel-annihilator identification, and the recovery of all thirty
Loday diassociative action identities from a dialgebra homomorphism into `Tetramultiplier R D`.

## Main declarations
- `Tetramultiplier`, `Tetramultiplier.ext`, `Tetramultiplier.instAddCommGroup`,
  `Tetramultiplier.instModule`, `Tetramultiplier.instDialgebraRing`,
  `Tetramultiplier.instDialgebraModule`, `Tetramultiplier.instDiassociativeRing`,
  `Tetramultiplier.vdash_assoc`
- `Tetramultiplier.inner`, `Tetramultiplier.ker_inner_eq_annihilator`
- `IsDiassociativeAction`, `Tetramultiplier.leftDashvOfHom`, `Tetramultiplier.rightDashvOfHom`,
  `Tetramultiplier.leftVdashOfHom`, `Tetramultiplier.rightVdashOfHom`,
  `Tetramultiplier.isDiassociativeAction_of_hom`

## References
Developed following R. Fernández-Casado, *Relations between crossed modules of different
algebras*, Ph.D. thesis, University of Santiago de Compostela, 2015, and J.-L. Loday,
*Dialgebras*, in *Dialgebras and Related Operads*, Lecture Notes in Math. 1763, Springer,
2001, pp. 7–66.
-/

public section

universe u v w

/-! ### 1. Tetramultipliers and their `R`-module structure -/

/-- A *tetramultiplier* on an `R`-dialgebra `L` is a quadruple `(l^⊣, r^⊣, l^⊢, r^⊢)` of
`R`-linear endomorphisms of `L` satisfying the fifteen compatibility axioms of
Fernández-Casado (2015). -/
@[ext]
structure Tetramultiplier (R : Type u) (L : Type v) [CommRing R] [DialgebraRing L]
    [DialgebraModule R L] where
  /-- Left `dashv` component `l^⊣ : L →ₗ[R] L`. -/
  lDashv : L →ₗ[R] L
  /-- Right `dashv` component `r^⊣ : L →ₗ[R] L`. -/
  rDashv : L →ₗ[R] L
  /-- Left `vdash` component `l^⊢ : L →ₗ[R] L`. -/
  lVdash : L →ₗ[R] L
  /-- Right `vdash` component `r^⊢ : L →ₗ[R] L`. -/
  rVdash : L →ₗ[R] L
  lDashv_vdash : ∀ a b : L, lDashv (DialgebraRing.vdash a b) = DialgebraRing.dashv (lDashv a) b
  lDashv_dashv : ∀ a b : L, lDashv (DialgebraRing.dashv a b) = DialgebraRing.dashv (lDashv a) b
  lVdash_dashv : ∀ a b : L, lVdash (DialgebraRing.dashv a b) = DialgebraRing.dashv (lVdash a) b
  lVdash_vdash_eq_lDashv : ∀ a b : L,
    lVdash (DialgebraRing.vdash a b) = DialgebraRing.vdash (lDashv a) b
  lVdash_vdash : ∀ a b : L, lVdash (DialgebraRing.vdash a b) = DialgebraRing.vdash (lVdash a) b
  rDashv_dashv_eq_lVdash : ∀ a b : L,
    DialgebraRing.dashv (rDashv a) b = DialgebraRing.dashv a (lVdash b)
  rDashv_dashv : ∀ a b : L, DialgebraRing.dashv (rDashv a) b = DialgebraRing.dashv a (lDashv b)
  rVdash_dashv : ∀ a b : L, DialgebraRing.dashv (rVdash a) b = DialgebraRing.vdash a (lDashv b)
  rDashv_vdash : ∀ a b : L, DialgebraRing.vdash (rDashv a) b = DialgebraRing.vdash a (lVdash b)
  rVdash_vdash : ∀ a b : L, DialgebraRing.vdash (rVdash a) b = DialgebraRing.vdash a (lVdash b)
  rDashv_dashv_self_eq_rVdash : ∀ a b : L,
    rDashv (DialgebraRing.dashv a b) = DialgebraRing.dashv a (rVdash b)
  rDashv_dashv_self : ∀ a b : L,
    rDashv (DialgebraRing.dashv a b) = DialgebraRing.dashv a (rDashv b)
  rDashv_vdash_self : ∀ a b : L,
    rDashv (DialgebraRing.vdash a b) = DialgebraRing.vdash a (rDashv b)
  rVdash_dashv_self : ∀ a b : L,
    rVdash (DialgebraRing.dashv a b) = DialgebraRing.vdash a (rVdash b)
  rVdash_vdash_self : ∀ a b : L,
    rVdash (DialgebraRing.vdash a b) = DialgebraRing.vdash a (rVdash b)

namespace Tetramultiplier

section ModuleStructure

variable {R : Type u} {L : Type v} [CommRing R] [DialgebraRing L] [DialgebraModule R L]

instance instZero : Zero (Tetramultiplier R L) where
  zero :=
    { lDashv := 0, rDashv := 0, lVdash := 0, rVdash := 0
      lDashv_vdash := by simp, lDashv_dashv := by simp, lVdash_dashv := by simp
      lVdash_vdash_eq_lDashv := by simp, lVdash_vdash := by simp, rDashv_dashv_eq_lVdash := by simp
      rDashv_dashv := by simp, rVdash_dashv := by simp, rDashv_vdash := by simp
      rVdash_vdash := by simp, rDashv_dashv_self_eq_rVdash := by simp
      rDashv_dashv_self := by simp, rDashv_vdash_self := by simp
      rVdash_dashv_self := by simp, rVdash_vdash_self := by simp }

instance instAdd : Add (Tetramultiplier R L) where
  add t₁ t₂ :=
    { lDashv := t₁.lDashv + t₂.lDashv, rDashv := t₁.rDashv + t₂.rDashv
      lVdash := t₁.lVdash + t₂.lVdash, rVdash := t₁.rVdash + t₂.rVdash
      lDashv_vdash := fun a b ↦ by simp [t₁.lDashv_vdash, t₂.lDashv_vdash, DialgebraRing.add_dashv]
      lDashv_dashv := fun a b ↦ by simp [t₁.lDashv_dashv, t₂.lDashv_dashv, DialgebraRing.add_dashv]
      lVdash_dashv := fun a b ↦ by simp [t₁.lVdash_dashv, t₂.lVdash_dashv, DialgebraRing.add_dashv]
      lVdash_vdash_eq_lDashv := fun a b ↦ by
        simp [t₁.lVdash_vdash_eq_lDashv, t₂.lVdash_vdash_eq_lDashv, DialgebraRing.add_vdash]
      lVdash_vdash := fun a b ↦ by simp [t₁.lVdash_vdash, t₂.lVdash_vdash, DialgebraRing.add_vdash]
      rDashv_dashv_eq_lVdash := fun a b ↦ by
        simp [DialgebraRing.add_dashv, DialgebraRing.dashv_add,
          t₁.rDashv_dashv_eq_lVdash, t₂.rDashv_dashv_eq_lVdash]
      rDashv_dashv := fun a b ↦ by
        simp [DialgebraRing.add_dashv, DialgebraRing.dashv_add, t₁.rDashv_dashv, t₂.rDashv_dashv]
      rVdash_dashv := fun a b ↦ by
        simp [DialgebraRing.add_dashv, DialgebraRing.vdash_add, t₁.rVdash_dashv, t₂.rVdash_dashv]
      rDashv_vdash := fun a b ↦ by
        simp [DialgebraRing.add_vdash, DialgebraRing.vdash_add, t₁.rDashv_vdash, t₂.rDashv_vdash]
      rVdash_vdash := fun a b ↦ by
        simp [DialgebraRing.add_vdash, DialgebraRing.vdash_add, t₁.rVdash_vdash, t₂.rVdash_vdash]
      rDashv_dashv_self_eq_rVdash := fun a b ↦ by
        simp [DialgebraRing.dashv_add,
          t₁.rDashv_dashv_self_eq_rVdash, t₂.rDashv_dashv_self_eq_rVdash]
      rDashv_dashv_self := fun a b ↦ by
        simp [DialgebraRing.dashv_add, t₁.rDashv_dashv_self, t₂.rDashv_dashv_self]
      rDashv_vdash_self := fun a b ↦ by
        simp [DialgebraRing.vdash_add, t₁.rDashv_vdash_self, t₂.rDashv_vdash_self]
      rVdash_dashv_self := fun a b ↦ by
        simp [DialgebraRing.vdash_add, t₁.rVdash_dashv_self, t₂.rVdash_dashv_self]
      rVdash_vdash_self := fun a b ↦ by
        simp [DialgebraRing.vdash_add, t₁.rVdash_vdash_self, t₂.rVdash_vdash_self] }

instance instNeg : Neg (Tetramultiplier R L) where
  neg t :=
    { lDashv := -t.lDashv, rDashv := -t.rDashv, lVdash := -t.lVdash, rVdash := -t.rVdash
      lDashv_vdash := fun a b ↦ by simp [t.lDashv_vdash, DialgebraRing.neg_dashv]
      lDashv_dashv := fun a b ↦ by simp [t.lDashv_dashv, DialgebraRing.neg_dashv]
      lVdash_dashv := fun a b ↦ by simp [t.lVdash_dashv, DialgebraRing.neg_dashv]
      lVdash_vdash_eq_lDashv := fun a b ↦ by
        simp [t.lVdash_vdash_eq_lDashv, DialgebraRing.neg_vdash]
      lVdash_vdash := fun a b ↦ by simp [t.lVdash_vdash, DialgebraRing.neg_vdash]
      rDashv_dashv_eq_lVdash := fun a b ↦ by
        simp [DialgebraRing.neg_dashv, DialgebraRing.dashv_neg, t.rDashv_dashv_eq_lVdash]
      rDashv_dashv := fun a b ↦ by
        simp [DialgebraRing.neg_dashv, DialgebraRing.dashv_neg, t.rDashv_dashv]
      rVdash_dashv := fun a b ↦ by
        simp [DialgebraRing.neg_dashv, DialgebraRing.vdash_neg, t.rVdash_dashv]
      rDashv_vdash := fun a b ↦ by
        simp [DialgebraRing.neg_vdash, DialgebraRing.vdash_neg, t.rDashv_vdash]
      rVdash_vdash := fun a b ↦ by
        simp [DialgebraRing.neg_vdash, DialgebraRing.vdash_neg, t.rVdash_vdash]
      rDashv_dashv_self_eq_rVdash := fun a b ↦ by
        simp [DialgebraRing.dashv_neg, t.rDashv_dashv_self_eq_rVdash]
      rDashv_dashv_self := fun a b ↦ by simp [DialgebraRing.dashv_neg, t.rDashv_dashv_self]
      rDashv_vdash_self := fun a b ↦ by simp [DialgebraRing.vdash_neg, t.rDashv_vdash_self]
      rVdash_dashv_self := fun a b ↦ by simp [DialgebraRing.vdash_neg, t.rVdash_dashv_self]
      rVdash_vdash_self := fun a b ↦ by simp [DialgebraRing.vdash_neg, t.rVdash_vdash_self] }

instance instSub : Sub (Tetramultiplier R L) where
  sub t₁ t₂ := t₁ + -t₂

instance instAddCommGroup : AddCommGroup (Tetramultiplier R L) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instSMul : SMul R (Tetramultiplier R L) where
  smul r t :=
    { lDashv := r • t.lDashv, rDashv := r • t.rDashv, lVdash := r • t.lVdash, rVdash := r • t.rVdash
      lDashv_vdash := fun a b ↦ by simp [t.lDashv_vdash]
      lDashv_dashv := fun a b ↦ by simp [t.lDashv_dashv]
      lVdash_dashv := fun a b ↦ by simp [t.lVdash_dashv]
      lVdash_vdash_eq_lDashv := fun a b ↦ by simp [t.lVdash_vdash_eq_lDashv]
      lVdash_vdash := fun a b ↦ by simp [t.lVdash_vdash]
      rDashv_dashv_eq_lVdash := fun a b ↦ by simp [t.rDashv_dashv_eq_lVdash]
      rDashv_dashv := fun a b ↦ by simp [t.rDashv_dashv]
      rVdash_dashv := fun a b ↦ by simp [t.rVdash_dashv]
      rDashv_vdash := fun a b ↦ by simp [t.rDashv_vdash]
      rVdash_vdash := fun a b ↦ by simp [t.rVdash_vdash]
      rDashv_dashv_self_eq_rVdash := fun a b ↦ by simp [t.rDashv_dashv_self_eq_rVdash]
      rDashv_dashv_self := fun a b ↦ by simp [t.rDashv_dashv_self]
      rDashv_vdash_self := fun a b ↦ by simp [t.rDashv_vdash_self]
      rVdash_dashv_self := fun a b ↦ by simp [t.rVdash_dashv_self]
      rVdash_vdash_self := fun a b ↦ by simp [t.rVdash_vdash_self] }

instance instModule : Module R (Tetramultiplier R L) where
  one_smul _ := by ext <;> exact one_smul _ _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul _ _

@[simp] theorem zero_lDashv : (0 : Tetramultiplier R L).lDashv = 0 := rfl

@[simp] theorem zero_rDashv : (0 : Tetramultiplier R L).rDashv = 0 := rfl

@[simp] theorem zero_lVdash : (0 : Tetramultiplier R L).lVdash = 0 := rfl

@[simp] theorem zero_rVdash : (0 : Tetramultiplier R L).rVdash = 0 := rfl

@[simp] theorem add_lDashv (t₁ t₂ : Tetramultiplier R L) :
    (t₁ + t₂).lDashv = t₁.lDashv + t₂.lDashv := rfl

@[simp] theorem add_rDashv (t₁ t₂ : Tetramultiplier R L) :
    (t₁ + t₂).rDashv = t₁.rDashv + t₂.rDashv := rfl

@[simp] theorem add_lVdash (t₁ t₂ : Tetramultiplier R L) :
    (t₁ + t₂).lVdash = t₁.lVdash + t₂.lVdash := rfl

@[simp] theorem add_rVdash (t₁ t₂ : Tetramultiplier R L) :
    (t₁ + t₂).rVdash = t₁.rVdash + t₂.rVdash := rfl

@[simp] theorem neg_lDashv (t : Tetramultiplier R L) : (-t).lDashv = -t.lDashv := rfl

@[simp] theorem neg_rDashv (t : Tetramultiplier R L) : (-t).rDashv = -t.rDashv := rfl

@[simp] theorem neg_lVdash (t : Tetramultiplier R L) : (-t).lVdash = -t.lVdash := rfl

@[simp] theorem neg_rVdash (t : Tetramultiplier R L) : (-t).rVdash = -t.rVdash := rfl

@[simp] theorem sub_lDashv (t₁ t₂ : Tetramultiplier R L) :
    (t₁ - t₂).lDashv = t₁.lDashv - t₂.lDashv := by simp [sub_eq_add_neg]

@[simp] theorem sub_rDashv (t₁ t₂ : Tetramultiplier R L) :
    (t₁ - t₂).rDashv = t₁.rDashv - t₂.rDashv := by simp [sub_eq_add_neg]

@[simp] theorem sub_lVdash (t₁ t₂ : Tetramultiplier R L) :
    (t₁ - t₂).lVdash = t₁.lVdash - t₂.lVdash := by simp [sub_eq_add_neg]

@[simp] theorem sub_rVdash (t₁ t₂ : Tetramultiplier R L) :
    (t₁ - t₂).rVdash = t₁.rVdash - t₂.rVdash := by simp [sub_eq_add_neg]

@[simp] theorem smul_lDashv (r : R) (t : Tetramultiplier R L) : (r • t).lDashv = r • t.lDashv := rfl

@[simp] theorem smul_rDashv (r : R) (t : Tetramultiplier R L) : (r • t).rDashv = r • t.rDashv := rfl

@[simp] theorem smul_lVdash (r : R) (t : Tetramultiplier R L) : (r • t).lVdash = r • t.lVdash := rfl

@[simp] theorem smul_rVdash (r : R) (t : Tetramultiplier R L) : (r • t).rVdash = r • t.rVdash := rfl

end ModuleStructure

/-! ### 2. Dialgebra and diassociative algebra structure on `Tetramultiplier R L` -/

section DialgebraStructure

variable {R : Type u} {L : Type v} [CommRing R] [DialgebraRing L] [DialgebraModule R L]

instance instDialgebraRing : DialgebraRing (Tetramultiplier R L) where
  dashv t₁ t₂ :=
    { lDashv := t₁.lDashv.comp t₂.lVdash, rDashv := t₂.rDashv.comp t₁.rDashv
      lVdash := t₁.lVdash.comp t₂.lVdash, rVdash := t₂.rDashv.comp t₁.rVdash
      lDashv_vdash a b := by simp [t₂.lVdash_vdash, t₁.lDashv_vdash]
      lDashv_dashv a b := by simp [t₂.lVdash_dashv, t₁.lDashv_dashv]
      lVdash_dashv a b := by simp [t₂.lVdash_dashv, t₁.lVdash_dashv]
      lVdash_vdash_eq_lDashv a b := by simp [t₂.lVdash_vdash, t₁.lVdash_vdash_eq_lDashv]
      lVdash_vdash a b := by simp [t₂.lVdash_vdash, t₁.lVdash_vdash]
      rDashv_dashv_eq_lVdash a b := by simp [t₂.rDashv_dashv_eq_lVdash, t₁.rDashv_dashv_eq_lVdash]
      rDashv_dashv a b := by simp [t₂.rDashv_dashv_eq_lVdash, t₁.rDashv_dashv]
      rVdash_dashv a b := by simp [t₂.rDashv_dashv_eq_lVdash, t₁.rVdash_dashv]
      rDashv_vdash a b := by simp [t₂.rDashv_vdash, t₁.rDashv_vdash]
      rVdash_vdash a b := by simp [t₂.rDashv_vdash, t₁.rVdash_vdash]
      rDashv_dashv_self_eq_rVdash a b := by
        simp [t₁.rDashv_dashv_self_eq_rVdash, t₂.rDashv_dashv_self]
      rDashv_dashv_self a b := by simp [t₁.rDashv_dashv_self, t₂.rDashv_dashv_self]
      rDashv_vdash_self a b := by simp [t₁.rDashv_vdash_self, t₂.rDashv_vdash_self]
      rVdash_dashv_self a b := by simp [t₁.rVdash_dashv_self, t₂.rDashv_vdash_self]
      rVdash_vdash_self a b := by simp [t₁.rVdash_vdash_self, t₂.rDashv_vdash_self] }
  vdash t₁ t₂ :=
    { lDashv := t₁.lVdash.comp t₂.lDashv, rDashv := t₂.rDashv.comp t₁.rDashv
      lVdash := t₁.lVdash.comp t₂.lVdash, rVdash := t₂.rVdash.comp t₁.rDashv
      lDashv_vdash a b := by simp [t₂.lDashv_vdash, t₁.lVdash_dashv]
      lDashv_dashv a b := by simp [t₂.lDashv_dashv, t₁.lVdash_dashv]
      lVdash_dashv a b := by simp [t₂.lVdash_dashv, t₁.lVdash_dashv]
      lVdash_vdash_eq_lDashv a b := by simp [t₂.lVdash_vdash_eq_lDashv, t₁.lVdash_vdash]
      lVdash_vdash a b := by simp [t₂.lVdash_vdash, t₁.lVdash_vdash]
      rDashv_dashv_eq_lVdash a b := by simp [t₂.rDashv_dashv_eq_lVdash, t₁.rDashv_dashv_eq_lVdash]
      rDashv_dashv a b := by simp [t₂.rDashv_dashv, t₁.rDashv_dashv_eq_lVdash]
      rVdash_dashv a b := by simp [t₂.rVdash_dashv, t₁.rDashv_vdash]
      rDashv_vdash a b := by simp [t₂.rDashv_vdash, t₁.rDashv_vdash]
      rVdash_vdash a b := by simp [t₂.rVdash_vdash, t₁.rDashv_vdash]
      rDashv_dashv_self_eq_rVdash a b := by
        simp [t₁.rDashv_dashv_self, t₂.rDashv_dashv_self_eq_rVdash]
      rDashv_dashv_self a b := by simp [t₁.rDashv_dashv_self, t₂.rDashv_dashv_self]
      rDashv_vdash_self a b := by simp [t₁.rDashv_vdash_self, t₂.rDashv_vdash_self]
      rVdash_dashv_self a b := by simp [t₁.rDashv_dashv_self, t₂.rVdash_dashv_self]
      rVdash_vdash_self a b := by simp [t₁.rDashv_vdash_self, t₂.rVdash_vdash_self] }
  add_dashv _ _ _ := by ext x <;> simp
  dashv_add _ _ _ := by ext x <;> simp
  add_vdash _ _ _ := by ext x <;> simp
  vdash_add _ _ _ := by ext x <;> simp

@[simp] theorem dashv_lDashv (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.dashv t₁ t₂).lDashv = t₁.lDashv.comp t₂.lVdash := rfl

@[simp] theorem dashv_rDashv (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.dashv t₁ t₂).rDashv = t₂.rDashv.comp t₁.rDashv := rfl

@[simp] theorem dashv_lVdash (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.dashv t₁ t₂).lVdash = t₁.lVdash.comp t₂.lVdash := rfl

@[simp] theorem dashv_rVdash (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.dashv t₁ t₂).rVdash = t₂.rDashv.comp t₁.rVdash := rfl

@[simp] theorem vdash_lDashv (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.vdash t₁ t₂).lDashv = t₁.lVdash.comp t₂.lDashv := rfl

@[simp] theorem vdash_rDashv (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.vdash t₁ t₂).rDashv = t₂.rDashv.comp t₁.rDashv := rfl

@[simp] theorem vdash_lVdash (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.vdash t₁ t₂).lVdash = t₁.lVdash.comp t₂.lVdash := rfl

@[simp] theorem vdash_rVdash (t₁ t₂ : Tetramultiplier R L) :
    (DialgebraRing.vdash t₁ t₂).rVdash = t₂.rVdash.comp t₁.rDashv := rfl

instance instDialgebraModule : DialgebraModule R (Tetramultiplier R L) where
  smul_dashv _ _ _ := by ext x <;> simp
  dashv_smul _ _ _ := by ext x <;> simp
  smul_vdash _ _ _ := by ext x <;> simp
  vdash_smul _ _ _ := by ext x <;> simp

/-- Associativity of `dashv` on `Tetramultiplier R L`. -/
theorem dashv_assoc (t₁ t₂ t₃ : Tetramultiplier R L) :
    DialgebraRing.dashv (DialgebraRing.dashv t₁ t₂) t₃ =
      DialgebraRing.dashv t₁ (DialgebraRing.dashv t₂ t₃) := by
  ext <;> simp [LinearMap.comp_assoc]

/-- Right inner interchange on `Tetramultiplier R L`. -/
theorem dashv_dashv_eq_dashv_vdash (t₁ t₂ t₃ : Tetramultiplier R L) :
    DialgebraRing.dashv t₁ (DialgebraRing.dashv t₂ t₃) =
      DialgebraRing.dashv t₁ (DialgebraRing.vdash t₂ t₃) := by
  ext <;> rfl

/-- Mixed associativity on `Tetramultiplier R L`. -/
theorem vdash_dashv (t₁ t₂ t₃ : Tetramultiplier R L) :
    DialgebraRing.dashv (DialgebraRing.vdash t₁ t₂) t₃ =
      DialgebraRing.vdash t₁ (DialgebraRing.dashv t₂ t₃) := by
  ext <;> simp [LinearMap.comp_assoc]

/-- Left inner interchange on `Tetramultiplier R L`. -/
theorem vdash_vdash_eq_dashv_vdash (t₁ t₂ t₃ : Tetramultiplier R L) :
    DialgebraRing.vdash (DialgebraRing.vdash t₁ t₂) t₃ =
      DialgebraRing.vdash (DialgebraRing.dashv t₁ t₂) t₃ := by
  ext <;> rfl

/-- Associativity of `vdash` on `Tetramultiplier R L`. -/
theorem vdash_assoc (t₁ t₂ t₃ : Tetramultiplier R L) :
    DialgebraRing.vdash (DialgebraRing.vdash t₁ t₂) t₃ =
      DialgebraRing.vdash t₁ (DialgebraRing.vdash t₂ t₃) := by
  ext <;> rfl

/-- `Tetramultiplier R L` is unconditionally a diassociative ring whenever `L` is a dialgebra. -/
instance instDiassociativeRing : DiassociativeRing (Tetramultiplier R L) where
  dashv_assoc := dashv_assoc
  dashv_dashv_eq_dashv_vdash' := dashv_dashv_eq_dashv_vdash
  vdash_dashv := vdash_dashv
  vdash_vdash_eq_dashv_vdash' := vdash_vdash_eq_dashv_vdash
  vdash_assoc := vdash_assoc

end DialgebraStructure

/-! ### 3. Inner tetramultipliers and the annihilator kernel theorem -/

section Inner

variable (R : Type u) (L : Type v) [CommRing R] [DiassociativeRing L] [DialgebraModule R L]

private def innerElem (x : L) : Tetramultiplier R L where
  lDashv := DialgebraModule.dashvMap R L x
  rDashv := (DialgebraModule.dashvMap R L).flip x
  lVdash := DialgebraModule.vdashMap R L x
  rVdash := (DialgebraModule.vdashMap R L).flip x
  lDashv_vdash a b := by
    simp only [DialgebraModule.dashvMap_apply]
    rw [← DiassociativeRing.dashv_dashv_eq_dashv_vdash', DiassociativeRing.dashv_assoc]
  lDashv_dashv a b := by simp only [DialgebraModule.dashvMap_apply, DiassociativeRing.dashv_assoc]
  lVdash_dashv a b := by simp only [DialgebraModule.vdashMap_apply, DiassociativeRing.vdash_dashv]
  lVdash_vdash_eq_lDashv a b := by
    simp only [DialgebraModule.vdashMap_apply, DialgebraModule.dashvMap_apply]
    rw [← DiassociativeRing.vdash_assoc, DiassociativeRing.vdash_vdash_eq_dashv_vdash']
  lVdash_vdash a b := by simp only [DialgebraModule.vdashMap_apply, DiassociativeRing.vdash_assoc]
  rDashv_dashv_eq_lVdash a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.dashvMap_apply, DialgebraModule.vdashMap_apply]
    rw [DiassociativeRing.dashv_assoc, DiassociativeRing.dashv_dashv_eq_dashv_vdash']
  rDashv_dashv a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.dashvMap_apply, DiassociativeRing.dashv_assoc]
  rVdash_dashv a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.vdashMap_apply, DialgebraModule.dashvMap_apply,
      DiassociativeRing.vdash_dashv]
  rDashv_vdash a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.dashvMap_apply, DialgebraModule.vdashMap_apply]
    rw [← DiassociativeRing.vdash_vdash_eq_dashv_vdash', DiassociativeRing.vdash_assoc]
  rVdash_vdash a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.vdashMap_apply, DiassociativeRing.vdash_assoc]
  rDashv_dashv_self_eq_rVdash a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.dashvMap_apply, DialgebraModule.vdashMap_apply]
    rw [DiassociativeRing.dashv_assoc, DiassociativeRing.dashv_dashv_eq_dashv_vdash']
  rDashv_dashv_self a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.dashvMap_apply, DiassociativeRing.dashv_assoc]
  rDashv_vdash_self a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.dashvMap_apply, DiassociativeRing.vdash_dashv]
  rVdash_dashv_self a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.vdashMap_apply]
    rw [← DiassociativeRing.vdash_vdash_eq_dashv_vdash', DiassociativeRing.vdash_assoc]
  rVdash_vdash_self a b := by
    simp only [LinearMap.flip_apply, DialgebraModule.vdashMap_apply, DiassociativeRing.vdash_assoc]

/-- The inner tetramultiplier homomorphism `x ↦ (x ⊣ -, - ⊣ x, x ⊢ -, - ⊢ x)` of a
diassociative algebra `L`. -/
def inner : DialgebraHom R L (Tetramultiplier R L) where
  toFun := innerElem R L
  map_add' x y := by ext a <;> simp [innerElem]
  map_smul' r x := by ext a <;> simp [innerElem]
  map_dashv' x y := by
    ext a
    · simp only [innerElem, DialgebraModule.dashvMap_apply, dashv_lDashv, LinearMap.comp_apply,
        DialgebraModule.vdashMap_apply]
      rw [DiassociativeRing.dashv_assoc, DiassociativeRing.dashv_dashv_eq_dashv_vdash']
    · simp only [innerElem, LinearMap.flip_apply, DialgebraModule.dashvMap_apply, dashv_rDashv,
        LinearMap.comp_apply, DiassociativeRing.dashv_assoc]
    · simp only [innerElem, DialgebraModule.vdashMap_apply, dashv_lVdash, LinearMap.comp_apply]
      rw [← DiassociativeRing.vdash_vdash_eq_dashv_vdash', DiassociativeRing.vdash_assoc]
    · simp only [innerElem, LinearMap.flip_apply, DialgebraModule.vdashMap_apply, dashv_rVdash,
        LinearMap.comp_apply, DialgebraModule.dashvMap_apply, DiassociativeRing.vdash_dashv]
  map_vdash' x y := by
    ext a
    · simp only [innerElem, DialgebraModule.dashvMap_apply, vdash_lDashv, LinearMap.comp_apply,
        DialgebraModule.vdashMap_apply, DiassociativeRing.vdash_dashv]
    · simp only [innerElem, LinearMap.flip_apply, DialgebraModule.dashvMap_apply, vdash_rDashv,
        LinearMap.comp_apply]
      rw [← DiassociativeRing.dashv_dashv_eq_dashv_vdash', DiassociativeRing.dashv_assoc]
    · simp only [innerElem, DialgebraModule.vdashMap_apply, vdash_lVdash, LinearMap.comp_apply,
        DiassociativeRing.vdash_assoc]
    · simp only [innerElem, LinearMap.flip_apply, DialgebraModule.vdashMap_apply, vdash_rVdash,
        LinearMap.comp_apply, DialgebraModule.dashvMap_apply]
      rw [← DiassociativeRing.vdash_assoc, DiassociativeRing.vdash_vdash_eq_dashv_vdash']

@[simp] theorem inner_lDashv (x a : L) : (inner R L x).lDashv a = DialgebraRing.dashv x a := by
  change (innerElem R L x).lDashv a = _; dsimp [innerElem]

@[simp] theorem inner_rDashv (x a : L) : (inner R L x).rDashv a = DialgebraRing.dashv a x := by
  change (innerElem R L x).rDashv a = _; dsimp [innerElem]

@[simp] theorem inner_lVdash (x a : L) : (inner R L x).lVdash a = DialgebraRing.vdash x a := by
  change (innerElem R L x).lVdash a = _; dsimp [innerElem]

@[simp] theorem inner_rVdash (x a : L) : (inner R L x).rVdash a = DialgebraRing.vdash a x := by
  change (innerElem R L x).rVdash a = _; dsimp [innerElem]

/-- The kernel of the inner tetramultiplier homomorphism coincides with the two-sided
annihilator of `L`. -/
theorem ker_inner_eq_annihilator :
    LinearMap.ker (inner R L : L →ₗ[R] Tetramultiplier R L) = DialgebraModule.annihilator R L := by
  ext x
  simp only [LinearMap.mem_ker, DialgebraHom.coe_toLinearMap,
    DialgebraModule.mem_annihilator_iff]
  refine ⟨fun hx y ↦ ⟨?_, ?_, ?_, ?_⟩, fun hx ↦ ?_⟩
  · simpa using DFunLike.congr_fun (congrArg Tetramultiplier.lDashv hx) y
  · simpa using DFunLike.congr_fun (congrArg Tetramultiplier.rDashv hx) y
  · simpa using DFunLike.congr_fun (congrArg Tetramultiplier.lVdash hx) y
  · simpa using DFunLike.congr_fun (congrArg Tetramultiplier.rVdash hx) y
  · ext y <;> [exact (hx y).1; exact (hx y).2.1; exact (hx y).2.2.1; exact (hx y).2.2.2]

end Inner

end Tetramultiplier

/-! ### 4. Diassociative actions and the actor recovery theorem -/

section ActionDef
open DialgebraRing (dashv vdash)

/-- Predicate asserting that four `R`-bilinear maps `leftDashv`, `rightDashv`, `leftVdash`,
`rightVdash` between diassociative algebras `P` and `D` satisfy Loday's thirty diassociative
action identities (all five diassociative identities across the six mixed triples `(P, D, D)`,
`(D, P, D)`, `(D, D, P)`, `(P, P, D)`, `(P, D, P)`, and `(D, P, P)`). -/
structure IsDiassociativeAction {R : Type u} {P : Type v} {D : Type w} [CommRing R]
    [DiassociativeRing P] [DialgebraModule R P] [DiassociativeRing D] [DialgebraModule R D]
    (leftDashv : P →ₗ[R] D →ₗ[R] D) (rightDashv : D →ₗ[R] P →ₗ[R] D)
    (leftVdash : P →ₗ[R] D →ₗ[R] D) (rightVdash : D →ₗ[R] P →ₗ[R] D) : Prop where
  dashv_dashv_pdd : ∀ (p : P) (d₁ d₂ : D), dashv (leftDashv p d₁) d₂ = leftDashv p (dashv d₁ d₂)
  dashv_inner_pdd : ∀ (p : P) (d₁ d₂ : D), leftDashv p (dashv d₁ d₂) = leftDashv p (vdash d₁ d₂)
  vdash_dashv_pdd : ∀ (p : P) (d₁ d₂ : D), dashv (leftVdash p d₁) d₂ = leftVdash p (dashv d₁ d₂)
  vdash_inner_pdd : ∀ (p : P) (d₁ d₂ : D), vdash (leftVdash p d₁) d₂ = vdash (leftDashv p d₁) d₂
  vdash_vdash_pdd : ∀ (p : P) (d₁ d₂ : D), vdash (leftVdash p d₁) d₂ = leftVdash p (vdash d₁ d₂)
  dashv_dashv_dpd : ∀ (d₁ : D) (p : P) (d₂ : D),
    dashv (rightDashv d₁ p) d₂ = dashv d₁ (leftDashv p d₂)
  dashv_inner_dpd : ∀ (d₁ : D) (p : P) (d₂ : D),
    dashv d₁ (leftDashv p d₂) = dashv d₁ (leftVdash p d₂)
  vdash_dashv_dpd : ∀ (d₁ : D) (p : P) (d₂ : D),
    dashv (rightVdash d₁ p) d₂ = vdash d₁ (leftDashv p d₂)
  vdash_inner_dpd : ∀ (d₁ : D) (p : P) (d₂ : D),
    vdash (rightVdash d₁ p) d₂ = vdash (rightDashv d₁ p) d₂
  vdash_vdash_dpd : ∀ (d₁ : D) (p : P) (d₂ : D),
    vdash (rightVdash d₁ p) d₂ = vdash d₁ (leftVdash p d₂)
  dashv_dashv_ddp : ∀ (d₁ d₂ : D) (p : P), rightDashv (dashv d₁ d₂) p = dashv d₁ (rightDashv d₂ p)
  dashv_inner_ddp : ∀ (d₁ d₂ : D) (p : P), dashv d₁ (rightDashv d₂ p) = dashv d₁ (rightVdash d₂ p)
  vdash_dashv_ddp : ∀ (d₁ d₂ : D) (p : P), rightDashv (vdash d₁ d₂) p = vdash d₁ (rightDashv d₂ p)
  vdash_inner_ddp : ∀ (d₁ d₂ : D) (p : P), rightVdash (vdash d₁ d₂) p = rightVdash (dashv d₁ d₂) p
  vdash_vdash_ddp : ∀ (d₁ d₂ : D) (p : P), rightVdash (vdash d₁ d₂) p = vdash d₁ (rightVdash d₂ p)
  dashv_dashv_ppd : ∀ (p₁ p₂ : P) (d : D), leftDashv (dashv p₁ p₂) d = leftDashv p₁ (leftDashv p₂ d)
  dashv_inner_ppd : ∀ (p₁ p₂ : P) (d : D),
    leftDashv p₁ (leftDashv p₂ d) = leftDashv p₁ (leftVdash p₂ d)
  vdash_dashv_ppd : ∀ (p₁ p₂ : P) (d : D), leftDashv (vdash p₁ p₂) d = leftVdash p₁ (leftDashv p₂ d)
  vdash_inner_ppd : ∀ (p₁ p₂ : P) (d : D), leftVdash (vdash p₁ p₂) d = leftVdash (dashv p₁ p₂) d
  vdash_vdash_ppd : ∀ (p₁ p₂ : P) (d : D), leftVdash (vdash p₁ p₂) d = leftVdash p₁ (leftVdash p₂ d)
  dashv_dashv_pdp : ∀ (p₁ : P) (d : D) (p₂ : P),
    rightDashv (leftDashv p₁ d) p₂ = leftDashv p₁ (rightDashv d p₂)
  dashv_inner_pdp : ∀ (p₁ : P) (d : D) (p₂ : P),
    leftDashv p₁ (rightDashv d p₂) = leftDashv p₁ (rightVdash d p₂)
  vdash_dashv_pdp : ∀ (p₁ : P) (d : D) (p₂ : P),
    rightDashv (leftVdash p₁ d) p₂ = leftVdash p₁ (rightDashv d p₂)
  vdash_inner_pdp : ∀ (p₁ : P) (d : D) (p₂ : P),
    rightVdash (leftVdash p₁ d) p₂ = rightVdash (leftDashv p₁ d) p₂
  vdash_vdash_pdp : ∀ (p₁ : P) (d : D) (p₂ : P),
    rightVdash (leftVdash p₁ d) p₂ = leftVdash p₁ (rightVdash d p₂)
  dashv_dashv_dpp : ∀ (d : D) (p₁ p₂ : P),
    rightDashv (rightDashv d p₁) p₂ = rightDashv d (dashv p₁ p₂)
  dashv_inner_dpp : ∀ (d : D) (p₁ p₂ : P),
    rightDashv d (dashv p₁ p₂) = rightDashv d (vdash p₁ p₂)
  vdash_dashv_dpp : ∀ (d : D) (p₁ p₂ : P),
    rightDashv (rightVdash d p₁) p₂ = rightVdash d (dashv p₁ p₂)
  vdash_inner_dpp : ∀ (d : D) (p₁ p₂ : P),
    rightVdash (rightVdash d p₁) p₂ = rightVdash (rightDashv d p₁) p₂
  vdash_vdash_dpp : ∀ (d : D) (p₁ p₂ : P),
    rightVdash (rightVdash d p₁) p₂ = rightVdash d (vdash p₁ p₂)

end ActionDef

namespace Tetramultiplier

section ActionMaps

variable {R : Type u} {P : Type v} {D : Type w} [CommRing R]
variable [DialgebraRing P] [DialgebraModule R P] [DialgebraRing D] [DialgebraModule R D]

/-- Left `dashv` action induced by `ψ : DialgebraHom R P (Tetramultiplier R D)`. -/
def leftDashvOfHom (ψ : DialgebraHom R P (Tetramultiplier R D)) : P →ₗ[R] D →ₗ[R] D where
  toFun p := (ψ p).lDashv
  map_add' p₁ p₂ := by rw [map_add, add_lDashv]
  map_smul' r p := by rw [map_smul, smul_lDashv]; rfl

/-- Right `dashv` action induced by `ψ : DialgebraHom R P (Tetramultiplier R D)`. -/
def rightDashvOfHom (ψ : DialgebraHom R P (Tetramultiplier R D)) : D →ₗ[R] P →ₗ[R] D :=
  (LinearMap.mk₂ R (fun p d ↦ (ψ p).rDashv d)
    (fun p₁ p₂ d ↦ by rw [map_add, add_rDashv, LinearMap.add_apply])
    (fun r p d ↦ by rw [map_smul, smul_rDashv, LinearMap.smul_apply])
    (fun p d₁ d₂ ↦ map_add _ _ _) (fun r p d ↦ map_smul _ _ _)).flip

/-- Left `vdash` action induced by `ψ : DialgebraHom R P (Tetramultiplier R D)`. -/
def leftVdashOfHom (ψ : DialgebraHom R P (Tetramultiplier R D)) : P →ₗ[R] D →ₗ[R] D where
  toFun p := (ψ p).lVdash
  map_add' p₁ p₂ := by rw [map_add, add_lVdash]
  map_smul' r p := by rw [map_smul, smul_lVdash]; rfl

/-- Right `vdash` action induced by `ψ : DialgebraHom R P (Tetramultiplier R D)`. -/
def rightVdashOfHom (ψ : DialgebraHom R P (Tetramultiplier R D)) : D →ₗ[R] P →ₗ[R] D :=
  (LinearMap.mk₂ R (fun p d ↦ (ψ p).rVdash d)
    (fun p₁ p₂ d ↦ by rw [map_add, add_rVdash, LinearMap.add_apply])
    (fun r p d ↦ by rw [map_smul, smul_rVdash, LinearMap.smul_apply])
    (fun p d₁ d₂ ↦ map_add _ _ _) (fun r p d ↦ map_smul _ _ _)).flip

@[simp] theorem leftDashvOfHom_apply (ψ : DialgebraHom R P (Tetramultiplier R D)) (p : P) (d : D) :
    leftDashvOfHom ψ p d = (ψ p).lDashv d := by unfold leftDashvOfHom; rfl

@[simp] theorem rightDashvOfHom_apply (ψ : DialgebraHom R P (Tetramultiplier R D)) (d : D) (p : P) :
    rightDashvOfHom ψ d p = (ψ p).rDashv d := by unfold rightDashvOfHom; rfl

@[simp] theorem leftVdashOfHom_apply (ψ : DialgebraHom R P (Tetramultiplier R D)) (p : P) (d : D) :
    leftVdashOfHom ψ p d = (ψ p).lVdash d := by unfold leftVdashOfHom; rfl

@[simp] theorem rightVdashOfHom_apply (ψ : DialgebraHom R P (Tetramultiplier R D)) (d : D) (p : P) :
    rightVdashOfHom ψ d p = (ψ p).rVdash d := by unfold rightVdashOfHom; rfl

private lemma eq_of_annihilator_eq_bot (hann : DialgebraModule.annihilator R D = ⊥) {a b : D}
    (h1 : ∀ y : D, DialgebraRing.dashv a y = DialgebraRing.dashv b y)
    (h2 : ∀ y : D, DialgebraRing.dashv y a = DialgebraRing.dashv y b)
    (h3 : ∀ y : D, DialgebraRing.vdash a y = DialgebraRing.vdash b y)
    (h4 : ∀ y : D, DialgebraRing.vdash y a = DialgebraRing.vdash y b) : a = b := by
  have hmem : a - b ∈ DialgebraModule.annihilator R D := by
    rw [DialgebraModule.mem_annihilator_iff]
    intro y
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg, DialgebraRing.add_dashv, DialgebraRing.neg_dashv, h1 y, add_neg_cancel]
    · rw [sub_eq_add_neg, DialgebraRing.dashv_add, DialgebraRing.dashv_neg, h2 y, add_neg_cancel]
    · rw [sub_eq_add_neg, DialgebraRing.add_vdash, DialgebraRing.neg_vdash, h3 y, add_neg_cancel]
    · rw [sub_eq_add_neg, DialgebraRing.vdash_add, DialgebraRing.vdash_neg, h4 y, add_neg_cancel]
  rw [hann, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

private lemma linearMap_eq_of_submoduleMulDashv_eq_top
    (hmul : DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤) (f g : D →ₗ[R] D)
    (h : ∀ u v : D, f (DialgebraRing.dashv u v) = g (DialgebraRing.dashv u v)) (d : D) :
    f d = g d := by
  have hd : d ∈ DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ := by
    rw [hmul]; exact Submodule.mem_top
  rw [DialgebraModule.submoduleMulDashv_def] at hd
  change d ∈ LinearMap.eqLocus f g
  refine Submodule.span_le.mpr (fun _ hz ↦ ?_) hd
  rcases hz with ⟨u, _, v, _, rfl⟩
  exact h u v

private lemma linearMap_eq_of_submoduleMulVdash_eq_top
    (hmul : DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤) (f g : D →ₗ[R] D)
    (h : ∀ u v : D, f (DialgebraRing.vdash u v) = g (DialgebraRing.vdash u v)) (d : D) :
    f d = g d := by
  have hd : d ∈ DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ := by
    rw [hmul]; exact Submodule.mem_top
  rw [DialgebraModule.submoduleMulVdash_def] at hd
  change d ∈ LinearMap.eqLocus f g
  refine Submodule.span_le.mpr (fun _ hz ↦ ?_) hd
  rcases hz with ⟨u, _, v, _, rfl⟩
  exact h u v

private lemma lDashv_lVdash_eq_lDashv_lDashv
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤))
    (t₁ t₂ : Tetramultiplier R D) (d : D) : t₁.lDashv (t₂.lVdash d) = t₁.lDashv (t₂.lDashv d) := by
  rcases hD with hann | ⟨_, hvdash⟩
  · refine eq_of_annihilator_eq_bot hann (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [← t₁.lDashv_vdash, ← t₂.lVdash_vdash, t₂.lVdash_vdash_eq_lDashv, t₁.lDashv_vdash]
    · rw [← t₁.rDashv_dashv, ← t₂.rDashv_dashv_eq_lVdash, t₂.rDashv_dashv, t₁.rDashv_dashv]
    · rw [← t₁.lVdash_vdash_eq_lDashv, ← t₂.lVdash_vdash,
        t₂.lVdash_vdash_eq_lDashv, t₁.lVdash_vdash_eq_lDashv]
    · rw [← t₁.rVdash_dashv, ← t₂.rDashv_dashv_eq_lVdash, t₂.rDashv_dashv, t₁.rVdash_dashv]
  · refine linearMap_eq_of_submoduleMulVdash_eq_top hvdash
      (t₁.lDashv.comp t₂.lVdash) (t₁.lDashv.comp t₂.lDashv) (fun u v ↦ ?_) d
    simp only [LinearMap.comp_apply, t₂.lVdash_vdash_eq_lDashv, t₁.lDashv_vdash,
      t₂.lDashv_vdash, ← t₁.lDashv_dashv]

private lemma rDashv_lDashv_comm
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤))
    (t₁ t₂ : Tetramultiplier R D) (d : D) : t₂.rDashv (t₁.lDashv d) = t₁.lDashv (t₂.rDashv d) := by
  rcases hD with hann | ⟨hdashv, _⟩
  · refine eq_of_annihilator_eq_bot hann (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [t₂.rDashv_dashv, ← t₁.lDashv_dashv, ← t₂.rDashv_dashv, t₁.lDashv_dashv]
    · rw [← t₂.rDashv_dashv_self, ← t₁.rDashv_dashv, t₂.rDashv_dashv_self, t₁.rDashv_dashv]
    · rw [t₂.rDashv_vdash, ← t₁.lVdash_vdash_eq_lDashv, ← t₂.rDashv_vdash,
        t₁.lVdash_vdash_eq_lDashv]
    · rw [← t₂.rDashv_vdash_self, ← t₁.rVdash_dashv, t₂.rDashv_dashv_self, t₁.rVdash_dashv]
  · refine linearMap_eq_of_submoduleMulDashv_eq_top hdashv
      (t₂.rDashv.comp t₁.lDashv) (t₁.lDashv.comp t₂.rDashv) (fun u v ↦ ?_) d
    simp only [LinearMap.comp_apply, t₁.lDashv_dashv, t₂.rDashv_dashv_self]

private lemma lDashv_rDashv_eq_lDashv_rVdash
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤))
    (t₁ t₂ : Tetramultiplier R D) (d : D) : t₁.lDashv (t₂.rDashv d) = t₁.lDashv (t₂.rVdash d) := by
  rcases hD with hann | ⟨hdashv, _⟩
  · refine eq_of_annihilator_eq_bot hann (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [← t₁.lDashv_vdash, t₂.rDashv_vdash, ← t₂.rVdash_vdash, t₁.lDashv_vdash]
    · rw [← t₁.rDashv_dashv, ← t₂.rDashv_dashv_self,
        t₂.rDashv_dashv_self_eq_rVdash, t₁.rDashv_dashv]
    · rw [← t₁.lVdash_vdash_eq_lDashv, t₂.rDashv_vdash,
        ← t₂.rVdash_vdash, t₁.lVdash_vdash_eq_lDashv]
    · rw [← t₁.rVdash_dashv, ← t₂.rDashv_dashv_self,
        t₂.rDashv_dashv_self_eq_rVdash, t₁.rVdash_dashv]
  · refine linearMap_eq_of_submoduleMulDashv_eq_top hdashv
      (t₁.lDashv.comp t₂.rDashv) (t₁.lDashv.comp t₂.rVdash) (fun u v ↦ ?_) d
    simp only [LinearMap.comp_apply, t₂.rDashv_dashv_self_eq_rVdash, t₁.lDashv_dashv,
      t₂.rVdash_dashv_self, t₁.lDashv_vdash]

private lemma rDashv_lVdash_comm
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤))
    (t₁ t₂ : Tetramultiplier R D) (d : D) : t₂.rDashv (t₁.lVdash d) = t₁.lVdash (t₂.rDashv d) := by
  rcases hD with hann | ⟨hdashv, _⟩
  · refine eq_of_annihilator_eq_bot hann (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [t₂.rDashv_dashv, ← t₁.lVdash_dashv, ← t₂.rDashv_dashv, t₁.lVdash_dashv]
    · rw [← t₂.rDashv_dashv_self, ← t₁.rDashv_dashv_eq_lVdash, t₂.rDashv_dashv_self,
        t₁.rDashv_dashv_eq_lVdash]
    · rw [t₂.rDashv_vdash, ← t₁.lVdash_vdash, ← t₂.rDashv_vdash, t₁.lVdash_vdash]
    · rw [← t₂.rDashv_vdash_self, ← t₁.rVdash_vdash, t₂.rDashv_vdash_self, t₁.rVdash_vdash]
  · refine linearMap_eq_of_submoduleMulDashv_eq_top hdashv
      (t₂.rDashv.comp t₁.lVdash) (t₁.lVdash.comp t₂.rDashv) (fun u v ↦ ?_) d
    simp only [LinearMap.comp_apply, t₁.lVdash_dashv, t₂.rDashv_dashv_self]

private lemma rVdash_lVdash_eq_rVdash_lDashv
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤))
    (t₁ t₂ : Tetramultiplier R D) (d : D) : t₂.rVdash (t₁.lVdash d) = t₂.rVdash (t₁.lDashv d) := by
  rcases hD with hann | ⟨hdashv, _⟩
  · refine eq_of_annihilator_eq_bot hann (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [t₂.rVdash_dashv, ← t₁.lVdash_vdash, t₁.lVdash_vdash_eq_lDashv, ← t₂.rVdash_dashv]
    · rw [← t₂.rDashv_dashv_self_eq_rVdash, ← t₁.rDashv_dashv_eq_lVdash,
        t₁.rDashv_dashv, t₂.rDashv_dashv_self_eq_rVdash]
    · rw [t₂.rVdash_vdash, ← t₁.lVdash_vdash, t₁.lVdash_vdash_eq_lDashv, ← t₂.rVdash_vdash]
    · rw [← t₂.rVdash_vdash_self, ← t₁.rVdash_vdash, t₂.rVdash_vdash_self,
        ← t₂.rVdash_dashv_self, t₁.rVdash_dashv, t₂.rVdash_vdash_self]
  · refine linearMap_eq_of_submoduleMulDashv_eq_top hdashv
      (t₂.rVdash.comp t₁.lVdash) (t₂.rVdash.comp t₁.lDashv) (fun u v ↦ ?_) d
    simp only [LinearMap.comp_apply, t₁.lVdash_dashv, t₂.rVdash_dashv_self, t₁.lDashv_dashv]
    rw [← t₁.lVdash_vdash, t₁.lVdash_vdash_eq_lDashv]

private lemma rVdash_lVdash_comm
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤))
    (t₁ t₂ : Tetramultiplier R D) (d : D) : t₂.rVdash (t₁.lVdash d) = t₁.lVdash (t₂.rVdash d) := by
  rcases hD with hann | ⟨hdashv, _⟩
  · refine eq_of_annihilator_eq_bot hann (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [t₂.rVdash_dashv, ← t₁.lVdash_vdash, ← t₂.rVdash_dashv, t₁.lVdash_dashv]
    · rw [← t₂.rDashv_dashv_self_eq_rVdash, ← t₁.rDashv_dashv_eq_lVdash,
        t₂.rDashv_dashv_self_eq_rVdash, t₁.rDashv_dashv_eq_lVdash]
    · rw [t₂.rVdash_vdash, ← t₁.lVdash_vdash, ← t₂.rVdash_vdash, t₁.lVdash_vdash]
    · rw [← t₂.rVdash_vdash_self, ← t₁.rVdash_vdash, t₂.rVdash_vdash_self, t₁.rVdash_vdash]
  · refine linearMap_eq_of_submoduleMulDashv_eq_top hdashv
      (t₂.rVdash.comp t₁.lVdash) (t₁.lVdash.comp t₂.rVdash) (fun u v ↦ ?_) d
    simp only [LinearMap.comp_apply, t₁.lVdash_dashv, t₂.rVdash_dashv_self, t₁.lVdash_vdash]

private lemma rVdash_rDashv_eq_rVdash_rVdash
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤))
    (t₁ t₂ : Tetramultiplier R D) (d : D) : t₂.rVdash (t₁.rDashv d) = t₂.rVdash (t₁.rVdash d) := by
  rcases hD with hann | ⟨hdashv, _⟩
  · refine eq_of_annihilator_eq_bot hann (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [t₂.rVdash_dashv, t₁.rDashv_vdash, t₂.rVdash_dashv, t₁.rVdash_vdash]
    · rw [← t₂.rDashv_dashv_self_eq_rVdash, ← t₁.rDashv_dashv_self,
        ← t₂.rDashv_dashv_self_eq_rVdash, ← t₁.rDashv_dashv_self_eq_rVdash]
    · rw [t₂.rVdash_vdash, t₁.rDashv_vdash, t₂.rVdash_vdash, t₁.rVdash_vdash]
    · rw [← t₂.rVdash_dashv_self, ← t₁.rDashv_dashv_self,
        ← t₂.rVdash_dashv_self, ← t₁.rDashv_dashv_self_eq_rVdash]
  · refine linearMap_eq_of_submoduleMulDashv_eq_top hdashv
      (t₂.rVdash.comp t₁.rDashv) (t₂.rVdash.comp t₁.rVdash) (fun u v ↦ ?_) d
    simp only [LinearMap.comp_apply, t₁.rDashv_dashv_self_eq_rVdash, t₂.rVdash_dashv_self,
      t₁.rVdash_dashv_self, t₂.rVdash_vdash_self]

end ActionMaps

section ActorRecovery

variable {R : Type u} {P : Type v} {D : Type w} [CommRing R]
variable [DiassociativeRing P] [DialgebraModule R P] [DiassociativeRing D] [DialgebraModule R D]

/-- Actor action-recovery theorem (Fernández-Casado 2015): when `D` has trivial annihilator
or `D ⊣ D = D` and `D ⊢ D = D`, every dialgebra homomorphism `ψ : P → Tetramultiplier R D`
induces a diassociative action of `P` on `D` satisfying all thirty Loday action identities. -/
theorem isDiassociativeAction_of_hom
    (ψ : DialgebraHom R P (Tetramultiplier R D))
    (hD : DialgebraModule.annihilator R D = ⊥ ∨
      (DialgebraModule.submoduleMulDashv (R := R) (A := D) ⊤ ⊤ = ⊤ ∧
        DialgebraModule.submoduleMulVdash (R := R) (A := D) ⊤ ⊤ = ⊤)) :
    IsDiassociativeAction (leftDashvOfHom ψ) (rightDashvOfHom ψ)
      (leftVdashOfHom ψ) (rightVdashOfHom ψ) where
  dashv_dashv_pdd p d₁ d₂ := ((ψ p).lDashv_dashv d₁ d₂).symm
  dashv_inner_pdd p d₁ d₂ := by simp [(ψ p).lDashv_dashv, (ψ p).lDashv_vdash]
  vdash_dashv_pdd p d₁ d₂ := ((ψ p).lVdash_dashv d₁ d₂).symm
  vdash_inner_pdd p d₁ d₂ := by simp [← (ψ p).lVdash_vdash, ← (ψ p).lVdash_vdash_eq_lDashv]
  vdash_vdash_pdd p d₁ d₂ := ((ψ p).lVdash_vdash d₁ d₂).symm
  dashv_dashv_dpd d₁ p d₂ := (ψ p).rDashv_dashv d₁ d₂
  dashv_inner_dpd d₁ p d₂ := by simp [← (ψ p).rDashv_dashv, ← (ψ p).rDashv_dashv_eq_lVdash]
  vdash_dashv_dpd d₁ p d₂ := (ψ p).rVdash_dashv d₁ d₂
  vdash_inner_dpd d₁ p d₂ := by simp [(ψ p).rVdash_vdash, (ψ p).rDashv_vdash]
  vdash_vdash_dpd d₁ p d₂ := (ψ p).rVdash_vdash d₁ d₂
  dashv_dashv_ddp d₁ d₂ p := (ψ p).rDashv_dashv_self d₁ d₂
  dashv_inner_ddp d₁ d₂ p := by
    simp [← (ψ p).rDashv_dashv_self, ← (ψ p).rDashv_dashv_self_eq_rVdash]
  vdash_dashv_ddp d₁ d₂ p := (ψ p).rDashv_vdash_self d₁ d₂
  vdash_inner_ddp d₁ d₂ p := by simp [(ψ p).rVdash_vdash_self, (ψ p).rVdash_dashv_self]
  vdash_vdash_ddp d₁ d₂ p := (ψ p).rVdash_vdash_self d₁ d₂
  dashv_dashv_ppd p₁ p₂ d := by
    simp only [leftDashvOfHom_apply, ψ.map_dashv, dashv_lDashv, LinearMap.comp_apply]
    exact lDashv_lVdash_eq_lDashv_lDashv hD (ψ p₁) (ψ p₂) d
  dashv_inner_ppd p₁ p₂ d := (lDashv_lVdash_eq_lDashv_lDashv hD (ψ p₁) (ψ p₂) d).symm
  vdash_dashv_ppd p₁ p₂ d := by simp [ψ.map_vdash]
  vdash_inner_ppd p₁ p₂ d := by simp [ψ.map_vdash, ψ.map_dashv]
  vdash_vdash_ppd p₁ p₂ d := by simp [ψ.map_vdash]
  dashv_dashv_pdp p₁ d p₂ := rDashv_lDashv_comm hD (ψ p₁) (ψ p₂) d
  dashv_inner_pdp p₁ d p₂ := lDashv_rDashv_eq_lDashv_rVdash hD (ψ p₁) (ψ p₂) d
  vdash_dashv_pdp p₁ d p₂ := rDashv_lVdash_comm hD (ψ p₁) (ψ p₂) d
  vdash_inner_pdp p₁ d p₂ := rVdash_lVdash_eq_rVdash_lDashv hD (ψ p₁) (ψ p₂) d
  vdash_vdash_pdp p₁ d p₂ := rVdash_lVdash_comm hD (ψ p₁) (ψ p₂) d
  dashv_dashv_dpp d p₁ p₂ := by simp [ψ.map_dashv]
  dashv_inner_dpp d p₁ p₂ := by simp [ψ.map_dashv, ψ.map_vdash]
  vdash_dashv_dpp d p₁ p₂ := by simp [ψ.map_dashv]
  vdash_inner_dpp d p₁ p₂ := (rVdash_rDashv_eq_rVdash_rVdash hD (ψ p₁) (ψ p₂) d).symm
  vdash_vdash_dpp d p₁ p₂ := by
    simp only [rightVdashOfHom_apply, ψ.map_vdash, vdash_rVdash, LinearMap.comp_apply]
    exact (rVdash_rDashv_eq_rVdash_rVdash hD (ψ p₁) (ψ p₂) d).symm

end ActorRecovery

end Tetramultiplier
