module

public import PaperLib.Algebra.Dialgebra.LeftSymmetric

/-!
# Second Dialgebra Cohomology and Annihilator Extensions

Reusable second cohomology of dialgebras and left-symmetric dialgebras (`BilinearPair`,
`cocycleSubmodule`, `Cocycle2`, `coboundaryMap`, `coboundarySubmodule`, `H2`), cocycle and
subspace annihilators (`cocycleAnnihilator`, `classAnnihilator`, `subspaceAnnihilator`),
annihilator extensions (`AnnihilatorExt`, LSDA characterization, annihilator formula, and
coboundary shear equivalences), and functorial actions on cochains and cohomology
(`actBilinearPair`, `actH2`, `postcompBilinearPair`, `mapH2`, `equivH2OfLinearEquiv`,
`actPairBilinearPair`, `actPairH2`).

## Main declarations
- `DialgebraModule.BilinearPair`, `DialgebraModule.cocycleSubmodule`,
  `DialgebraModule.Cocycle2`, `DialgebraModule.coboundaryMap`,
  `DialgebraModule.coboundaryMap_mem_cocycleSubmodule`, `DialgebraModule.coboundarySubmodule`,
  `DialgebraModule.H2`, `DialgebraModule.H2.mk`
- `DialgebraModule.cocycleAnnihilator`, `DialgebraModule.cocycleAnnihilator_add_coboundary`,
  `DialgebraModule.classAnnihilator`, `DialgebraModule.subspaceAnnihilator`
- `AnnihilatorExt`, `AnnihilatorExt.fstHom`, `AnnihilatorExt.inrHom`,
  `AnnihilatorExt.leftSymmetric_annihilatorExt_iff`, `AnnihilatorExt.annihilatorExtLSDA`,
  `AnnihilatorExt.shearEquiv`, `AnnihilatorExt.annihilator_annihilatorExt`
- `DialgebraModule.actBilinearPair`, `DialgebraModule.actH2`,
  `DialgebraModule.postcompBilinearPair`, `DialgebraModule.mapH2`,
  `DialgebraModule.equivH2OfLinearEquiv`, `DialgebraModule.actPairBilinearPair`,
  `DialgebraModule.actPairH2`
-/

@[expose] public section

universe u v w w₁

/-! ### 1. Cochains, 2-cocycles, 2-coboundaries, and second cohomology -/

namespace DialgebraModule

/-- A `2`-cochain on an `R`-module `A` with values in `V` is a pair of `R`-bilinear maps. -/
abbrev BilinearPair (R : Type u) (A : Type v) (V : Type w) [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid V] [Module R V] :=
  (A →ₗ[R] A →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V)

section Cocycles
variable (R : Type u) (A : Type v) (V : Type w)
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommGroup V] [Module R V]

/-- The `R`-submodule `Z²(A, V)` of `2`-cocycles on a dialgebra `A` with coefficients in `V`. -/
def cocycleSubmodule : Submodule R (BilinearPair R A V) where
  carrier := {θ : BilinearPair R A V | ∀ x y z : A,
    θ.1 x (DialgebraRing.dashv y z) = θ.1 x (DialgebraRing.vdash y z) ∧
    θ.2 (DialgebraRing.vdash x y) z = θ.2 (DialgebraRing.dashv x y) z ∧
    θ.1 x (DialgebraRing.dashv y z) - θ.1 (DialgebraRing.dashv x y) z =
      θ.2 y (DialgebraRing.dashv x z) - θ.1 (DialgebraRing.vdash y x) z ∧
    θ.2 x (DialgebraRing.vdash y z) - θ.2 (DialgebraRing.vdash x y) z =
      θ.2 y (DialgebraRing.vdash x z) - θ.2 (DialgebraRing.vdash y x) z}
  add_mem' {θ η} hθ hη x y z := by
    rcases hθ x y z with ⟨a1, a2, a3, a4⟩; rcases hη x y z with ⟨b1, b2, b3, b4⟩
    exact ⟨by simp [a1, b1], by simp [a2, b2],
      by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
         rw [add_sub_add_comm, add_sub_add_comm, a3, b3],
      by simp only [Prod.snd_add, LinearMap.add_apply]
         rw [add_sub_add_comm, add_sub_add_comm, a4, b4]⟩
  zero_mem' x y z := by simp
  smul_mem' r {θ} hθ x y z := by
    rcases hθ x y z with ⟨a1, a2, a3, a4⟩
    exact ⟨by simp [a1], by simp [a2],
      by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, ← smul_sub, a3],
      by simp only [Prod.smul_snd, LinearMap.smul_apply, ← smul_sub, a4]⟩

theorem cocycleSubmodule_def : (cocycleSubmodule R A V : Set (BilinearPair R A V)) =
    {θ : BilinearPair R A V | ∀ x y z : A,
      θ.1 x (DialgebraRing.dashv y z) = θ.1 x (DialgebraRing.vdash y z) ∧
      θ.2 (DialgebraRing.vdash x y) z = θ.2 (DialgebraRing.dashv x y) z ∧
      θ.1 x (DialgebraRing.dashv y z) - θ.1 (DialgebraRing.dashv x y) z =
        θ.2 y (DialgebraRing.dashv x z) - θ.1 (DialgebraRing.vdash y x) z ∧
      θ.2 x (DialgebraRing.vdash y z) - θ.2 (DialgebraRing.vdash x y) z =
        θ.2 y (DialgebraRing.vdash x z) - θ.2 (DialgebraRing.vdash y x) z} := rfl

section
variable {R A V}
@[simp, grind =] theorem mem_cocycleSubmodule_iff {θ : BilinearPair R A V} :
    θ ∈ cocycleSubmodule R A V ↔ ∀ x y z : A,
      θ.1 x (DialgebraRing.dashv y z) = θ.1 x (DialgebraRing.vdash y z) ∧
      θ.2 (DialgebraRing.vdash x y) z = θ.2 (DialgebraRing.dashv x y) z ∧
      θ.1 x (DialgebraRing.dashv y z) - θ.1 (DialgebraRing.dashv x y) z =
        θ.2 y (DialgebraRing.dashv x z) - θ.1 (DialgebraRing.vdash y x) z ∧
      θ.2 x (DialgebraRing.vdash y z) - θ.2 (DialgebraRing.vdash x y) z =
        θ.2 y (DialgebraRing.vdash x z) - θ.2 (DialgebraRing.vdash y x) z := Iff.rfl
end

/-- The `R`-module of `2`-cocycles `Z²(A, V)`. -/
def Cocycle2 : Type (max v w) := cocycleSubmodule R A V

instance instAddCommGroupCocycle2 : AddCommGroup (Cocycle2 R A V) :=
  Submodule.addCommGroup (cocycleSubmodule R A V)

instance instModuleCocycle2 : Module R (Cocycle2 R A V) :=
  Submodule.module (cocycleSubmodule R A V)

section
variable {R A V}
/-- Constructs a `2`-cocycle in `Cocycle2 R A V` from a pair and a cocycle proof. -/
def Cocycle2.mk (θ : BilinearPair R A V) (hθ : θ ∈ cocycleSubmodule R A V) : Cocycle2 R A V :=
  ⟨θ, hθ⟩

/-- Underlying `BilinearPair` of a `2`-cocycle. -/
def Cocycle2.val (θ : Cocycle2 R A V) : BilinearPair R A V := Subtype.val θ

/-- Cocycle membership proof of a `2`-cocycle. -/
theorem Cocycle2.mem (θ : Cocycle2 R A V) : θ.val ∈ cocycleSubmodule R A V := θ.2

@[ext] theorem Cocycle2.ext {θ₁ θ₂ : Cocycle2 R A V}
    (h : θ₁.val = θ₂.val) : θ₁ = θ₂ := Subtype.ext h

@[simp] theorem Cocycle2.val_mk (θ : BilinearPair R A V) (hθ : θ ∈ cocycleSubmodule R A V) :
    (Cocycle2.mk θ hθ).val = θ := rfl

@[simp] theorem Cocycle2.val_zero : (0 : Cocycle2 R A V).val = 0 := rfl

@[simp] theorem Cocycle2.val_add (θ₁ θ₂ : Cocycle2 R A V) :
    (θ₁ + θ₂).val = θ₁.val + θ₂.val := rfl

@[simp] theorem Cocycle2.val_sub (θ₁ θ₂ : Cocycle2 R A V) :
    (θ₁ - θ₂).val = θ₁.val - θ₂.val := rfl

@[simp] theorem Cocycle2.val_smul (r : R) (θ : Cocycle2 R A V) :
    (r • θ).val = r • θ.val := rfl
end
end Cocycles

section Coboundaries
variable (R : Type u) (A : Type v) (V : Type w)
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommMonoid V] [Module R V]

/-- The coboundary linear map `δ : Hom_R(A, V) →ₗ[R] BilinearPair R A V`. -/
def coboundaryMap : (A →ₗ[R] V) →ₗ[R] BilinearPair R A V where
  toFun f := ((dashvMap R A).compr₂ f, (vdashMap R A).compr₂ f)
  map_add' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)
  map_smul' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)

theorem coboundaryMap_def (f : A →ₗ[R] V) :
    coboundaryMap R A V f = ((dashvMap R A).compr₂ f, (vdashMap R A).compr₂ f) := rfl

@[simp, grind =] theorem coboundaryMap_apply_fst (f : A →ₗ[R] V) (x y : A) :
    (coboundaryMap R A V f).1 x y = f (DialgebraRing.dashv x y) := rfl

@[simp, grind =] theorem coboundaryMap_apply_snd (f : A →ₗ[R] V) (x y : A) :
    (coboundaryMap R A V f).2 x y = f (DialgebraRing.vdash x y) := rfl
end Coboundaries

section Cohomology
variable (R : Type u) (A : Type v) (V : Type w)
variable [CommRing R] [LeftSymmetricDialgebraRing A] [DialgebraModule R A]
variable [AddCommGroup V] [Module R V]

/-- Every `2`-coboundary of a left-symmetric dialgebra is a `2`-cocycle. -/
theorem coboundaryMap_mem_cocycleSubmodule (f : A →ₗ[R] V) :
    coboundaryMap R A V f ∈ cocycleSubmodule R A V := by
  rw [mem_cocycleSubmodule_iff]; intro x y z
  simp only [coboundaryMap_apply_fst, coboundaryMap_apply_snd, ← map_sub]
  exact ⟨congrArg f (LeftSymmetricDialgebraRing.dashv_dashv_eq_dashv_vdash x y z),
    congrArg f (LeftSymmetricDialgebraRing.vdash_vdash_eq_dashv_vdash x y z),
    congrArg f (LeftSymmetricDialgebraRing.lsd_mixed x y z),
    congrArg f (LeftSymmetricDialgebraRing.lsd_vdash x y z)⟩

/-- The `R`-submodule `B²(A, V)` of `2`-coboundaries inside `Cocycle2 R A V`. -/
def coboundarySubmodule : Submodule R (Cocycle2 R A V) :=
  LinearMap.range
    ({ toFun := fun f ↦ Cocycle2.mk (coboundaryMap R A V f)
        (coboundaryMap_mem_cocycleSubmodule R A V f)
       map_add' := fun f g ↦ Cocycle2.ext (map_add (coboundaryMap R A V) f g)
       map_smul' := fun r f ↦ Cocycle2.ext (by
         simp [RingHom.id_apply, map_smul]) } : (A →ₗ[R] V) →ₗ[R] Cocycle2 R A V)

section
variable {R A V}
@[simp, grind =] theorem mem_coboundarySubmodule_iff {θ : Cocycle2 R A V} :
    θ ∈ coboundarySubmodule R A V ↔
      ∃ f : A →ₗ[R] V, coboundaryMap R A V f = θ.val := by
  simp [coboundarySubmodule, Cocycle2.ext_iff]
end

/-- The second dialgebra cohomology module `H²(A, V) = Z²(A, V) / B²(A, V)`. -/
abbrev H2 := Cocycle2 R A V ⧸ coboundarySubmodule R A V

/-- Canonical quotient map sending a `2`-cocycle to its cohomology class in `H2 R A V`. -/
def H2.mk : Cocycle2 R A V →ₗ[R] H2 R A V := (coboundarySubmodule R A V).mkQ

theorem H2.mk_def : H2.mk R A V = (coboundarySubmodule R A V).mkQ := rfl
variable {R A V}
theorem H2.mk_surjective : Function.Surjective (H2.mk R A V) :=
  (coboundarySubmodule R A V).mkQ_surjective

@[simp, grind =] theorem H2.mk_eq_zero_iff {θ : Cocycle2 R A V} :
    H2.mk R A V θ = 0 ↔ ∃ f : A →ₗ[R] V, coboundaryMap R A V f = θ.val := by
  change (coboundarySubmodule R A V).mkQ θ = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_coboundarySubmodule_iff]

theorem H2.mk_eq_iff {θ₁ θ₂ : Cocycle2 R A V} :
    H2.mk R A V θ₁ = H2.mk R A V θ₂ ↔
      ∃ f : A →ₗ[R] V, coboundaryMap R A V f = θ₁.val - θ₂.val := by
  change (coboundarySubmodule R A V).mkQ θ₁ = (coboundarySubmodule R A V).mkQ θ₂ ↔ _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_coboundarySubmodule_iff, Cocycle2.val_sub]
end Cohomology

/-! ### 2. Cocycle, cohomology-class, and subspace annihilators -/

section CocycleAnnihilator
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommMonoid A] [Module R A] [AddCommMonoid V] [Module R V]

/-- The annihilator `Ann(θ)` of a `2`-cochain `θ : BilinearPair R A V`. -/
def cocycleAnnihilator (θ : BilinearPair R A V) : Submodule R A where
  carrier := {x : A | ∀ y : A,
    θ.1 x y = 0 ∧ θ.1 y x = 0 ∧ θ.2 x y = 0 ∧ θ.2 y x = 0}
  add_mem' {a b} ha hb y :=
    ⟨by simp [(ha y).1, (hb y).1], by simp [(ha y).2.1, (hb y).2.1],
      by simp [(ha y).2.2.1, (hb y).2.2.1], by simp [(ha y).2.2.2, (hb y).2.2.2]⟩
  zero_mem' y := by simp
  smul_mem' r {x} hx y :=
    ⟨by simp [(hx y).1], by simp [(hx y).2.1],
      by simp [(hx y).2.2.1], by simp [(hx y).2.2.2]⟩

theorem cocycleAnnihilator_def (θ : BilinearPair R A V) :
    (cocycleAnnihilator θ : Set A) = {x : A | ∀ y : A,
      θ.1 x y = 0 ∧ θ.1 y x = 0 ∧ θ.2 x y = 0 ∧ θ.2 y x = 0} := rfl

@[simp, grind =] theorem mem_cocycleAnnihilator_iff {θ : BilinearPair R A V} {x : A} :
    x ∈ cocycleAnnihilator θ ↔ ∀ y : A,
      θ.1 x y = 0 ∧ θ.1 y x = 0 ∧ θ.2 x y = 0 ∧ θ.2 y x = 0 := Iff.rfl

@[simp] theorem cocycleAnnihilator_zero :
    cocycleAnnihilator (0 : BilinearPair R A V) = ⊤ := eq_top_iff.mpr fun _ _ _ ↦ by simp

theorem cocycleAnnihilator_inf_le_add (θ η : BilinearPair R A V) :
    cocycleAnnihilator θ ⊓ cocycleAnnihilator η ≤ cocycleAnnihilator (θ + η) := by
  intro x ⟨hθ, hη⟩ y
  rcases hθ y with ⟨a1, a2, a3, a4⟩; rcases hη y with ⟨b1, b2, b3, b4⟩
  simp [a1, a2, a3, a4, b1, b2, b3, b4]

theorem cocycleAnnihilator_le_smul (r : R) (θ : BilinearPair R A V) :
    cocycleAnnihilator θ ≤ cocycleAnnihilator (r • θ) := by
  intro x hx y; rcases hx y with ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]
end CocycleAnnihilator

section CoboundaryAnnihilator
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommGroup V] [Module R V]

/-- The dialgebra annihilator is contained in the annihilator of every `2`-coboundary. -/
theorem annihilator_le_cocycleAnnihilator_coboundary (f : A →ₗ[R] V) :
    annihilator R A ≤ cocycleAnnihilator (coboundaryMap R A V f) := by
  intro x hx y; rcases mem_annihilator_iff.mp hx y with ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]

/-- Adding a `2`-coboundary does not change `annihilator R A ⊓ cocycleAnnihilator θ`. -/
theorem cocycleAnnihilator_add_coboundary (θ : BilinearPair R A V) (f : A →ₗ[R] V) :
    annihilator R A ⊓ cocycleAnnihilator (θ + coboundaryMap R A V f) =
      annihilator R A ⊓ cocycleAnnihilator θ := by
  ext x; simp only [Submodule.mem_inf, mem_annihilator_iff, mem_cocycleAnnihilator_iff,
    Prod.fst_add, Prod.snd_add, LinearMap.add_apply, coboundaryMap_apply_fst,
    coboundaryMap_apply_snd]
  refine ⟨fun ⟨ha, hθ⟩ ↦ ⟨ha, fun y ↦ ?_⟩,
    fun ⟨ha, hθ⟩ ↦ ⟨ha, fun y ↦ ?_⟩⟩
  · rcases ha y with ⟨h1, h2, h3, h4⟩; rcases hθ y with ⟨c1, c2, c3, c4⟩
    simp only [h1, h2, h3, h4, map_zero, add_zero] at c1 c2 c3 c4; exact ⟨c1, c2, c3, c4⟩
  · rcases ha y with ⟨h1, h2, h3, h4⟩; rcases hθ y with ⟨c1, c2, c3, c4⟩
    simp [h1, h2, h3, h4, c1, c2, c3, c4]
end CoboundaryAnnihilator

section SubspaceAnnihilator
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [LeftSymmetricDialgebraRing A] [DialgebraModule R A]
variable [AddCommGroup V] [Module R V]

/-- `annihilator R A ⊓ cocycleAnnihilator θ` depends only on the cohomology class of `θ`. -/
theorem cocycleAnnihilator_inf_annihilator_congr {θ₁ θ₂ : Cocycle2 R A V}
    (h : H2.mk R A V θ₁ = H2.mk R A V θ₂) :
    annihilator R A ⊓ cocycleAnnihilator θ₁.val =
      annihilator R A ⊓ cocycleAnnihilator θ₂.val := by
  obtain ⟨f, hf⟩ := H2.mk_eq_iff.mp h
  have hsum : θ₁.val = θ₂.val + coboundaryMap R A V f := by rw [hf, add_sub_cancel]
  rw [hsum, cocycleAnnihilator_add_coboundary]

/-- Well-defined annihilator `Ann(A) ∩ Ann([θ])` attached to a cohomology class in `H2 R A V`. -/
def classAnnihilator (c : H2 R A V) : Submodule R A :=
  Quotient.liftOn c (fun θ ↦ annihilator R A ⊓ cocycleAnnihilator θ.val)
    fun _ _ h ↦ cocycleAnnihilator_inf_annihilator_congr (Quotient.sound h)

@[simp, grind =] theorem classAnnihilator_mk (θ : Cocycle2 R A V) :
    classAnnihilator (H2.mk R A V θ) = annihilator R A ⊓ cocycleAnnihilator θ.val := rfl

@[simp] theorem classAnnihilator_zero :
    classAnnihilator (0 : H2 R A V) = annihilator R A := by
  change classAnnihilator (H2.mk R A V 0) = annihilator R A
  rw [classAnnihilator_mk, Cocycle2.val_zero, cocycleAnnihilator_zero, inf_top_eq]

/-- The annihilator `Ann(A) ∩ Ann(W)` of a submodule `W ≤ H2 R A V`. -/
def subspaceAnnihilator (W : Submodule R (H2 R A V)) : Submodule R A :=
  ⨅ c ∈ W, classAnnihilator c

theorem subspaceAnnihilator_def (W : Submodule R (H2 R A V)) :
    subspaceAnnihilator W = ⨅ c ∈ W, classAnnihilator c := rfl

theorem mem_subspaceAnnihilator_iff {W : Submodule R (H2 R A V)} {x : A} :
    x ∈ subspaceAnnihilator W ↔ ∀ c ∈ W, x ∈ classAnnihilator c := by
  simp [subspaceAnnihilator_def]

theorem subspaceAnnihilator_le_annihilator (W : Submodule R (H2 R A V)) :
    subspaceAnnihilator W ≤ annihilator R A := by
  have h : subspaceAnnihilator W ≤ classAnnihilator (0 : H2 R A V) :=
    iInf₂_le (0 : H2 R A V) W.zero_mem
  simpa using h

theorem subspaceAnnihilator_eq_iInf_cocycle (W : Submodule R (H2 R A V)) :
    subspaceAnnihilator W = ⨅ (θ : Cocycle2 R A V) (_ : H2.mk R A V θ ∈ W),
      annihilator R A ⊓ cocycleAnnihilator θ.val := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun θ hθ ↦ ?_; rw [← classAnnihilator_mk θ]
    exact iInf₂_le (H2.mk R A V θ) hθ
  · refine le_iInf₂ fun c hc ↦ ?_; obtain ⟨θ, rfl⟩ := H2.mk_surjective c
    rw [classAnnihilator_mk]; exact iInf₂_le θ hc

@[simp] theorem subspaceAnnihilator_bot :
    subspaceAnnihilator (⊥ : Submodule R (H2 R A V)) = annihilator R A := by
  refine le_antisymm (subspaceAnnihilator_le_annihilator ⊥) (le_iInf₂ fun c hc ↦ ?_)
  rw [(Submodule.mem_bot R).mp hc, classAnnihilator_zero]

theorem subspaceAnnihilator_span_eq {ι : Type*} (θ : ι → Cocycle2 R A V) :
    subspaceAnnihilator (Submodule.span R (Set.range (fun i ↦ H2.mk R A V (θ i)))) =
      annihilator R A ⊓ ⨅ i, cocycleAnnihilator (θ i).val := by
  refine le_antisymm ?_ ?_
  · refine le_inf (subspaceAnnihilator_le_annihilator _) (le_iInf fun i ↦ ?_)
    have hmem : H2.mk R A V (θ i) ∈
        Submodule.span R (Set.range (fun j ↦ H2.mk R A V (θ j))) :=
      Submodule.subset_span ⟨i, rfl⟩
    exact le_trans (iInf₂_le (H2.mk R A V (θ i)) hmem) (by simp)
  · intro x hx; rw [Submodule.mem_inf, Submodule.mem_iInf] at hx; rcases hx with ⟨hxa, hxθ⟩
    let S : Submodule R (H2 R A V) :=
      { carrier := {c : H2 R A V | x ∈ classAnnihilator c}
        add_mem' := fun {c₁ c₂} hc₁ hc₂ ↦ by
          obtain ⟨η₁, rfl⟩ := H2.mk_surjective c₁
          obtain ⟨η₂, rfl⟩ := H2.mk_surjective c₂
          change x ∈ classAnnihilator (H2.mk R A V η₁) at hc₁
          change x ∈ classAnnihilator (H2.mk R A V η₂) at hc₂
          rw [classAnnihilator_mk, Submodule.mem_inf] at hc₁ hc₂
          change x ∈ classAnnihilator (H2.mk R A V η₁ + H2.mk R A V η₂)
          rw [← map_add, classAnnihilator_mk, Submodule.mem_inf, Cocycle2.val_add]
          exact ⟨hxa, cocycleAnnihilator_inf_le_add _ _ ⟨hc₁.2, hc₂.2⟩⟩
        zero_mem' := by simp [hxa]
        smul_mem' := fun r {c} hc ↦ by
          obtain ⟨η, rfl⟩ := H2.mk_surjective c
          change x ∈ classAnnihilator (H2.mk R A V η) at hc
          rw [classAnnihilator_mk, Submodule.mem_inf] at hc
          change x ∈ classAnnihilator (r • H2.mk R A V η)
          rw [← map_smul, classAnnihilator_mk, Submodule.mem_inf, Cocycle2.val_smul]
          exact ⟨hxa, cocycleAnnihilator_le_smul r _ hc.2⟩ }
    have hspan : Submodule.span R (Set.range (fun i ↦ H2.mk R A V (θ i))) ≤ S :=
      Submodule.span_le.mpr fun c ⟨i, hi⟩ ↦ by
        subst hi; change x ∈ classAnnihilator (H2.mk R A V (θ i))
        rw [classAnnihilator_mk, Submodule.mem_inf]; exact ⟨hxa, hxθ i⟩
    exact mem_subspaceAnnihilator_iff.mpr fun c hc ↦ hspan hc
end SubspaceAnnihilator

end DialgebraModule

/-! ### 3. Annihilator extensions -/

/-- The annihilator extension `A_θ = A × V` of an `R`-dialgebra `A` by a `2`-cochain `θ`. -/
def AnnihilatorExt {R : Type u} {A : Type v} {V : Type w}
    [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommGroup V] [Module R V]
    (_θ : DialgebraModule.BilinearPair R A V) : Type (max v w) := A × V

namespace AnnihilatorExt
section Basic
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommGroup V] [Module R V]
variable {θ : DialgebraModule.BilinearPair R A V}

/-- Wraps `(x, u) : A × V` into `AnnihilatorExt θ`. -/
def of (p : A × V) : AnnihilatorExt θ := p

/-- Extracts `(x, u) : A × V` from `AnnihilatorExt θ`. -/
def toProd (p : AnnihilatorExt θ) : A × V := p

/-- Constructs `(x, u) : AnnihilatorExt θ`. -/
def mk (x : A) (u : V) : AnnihilatorExt θ := (x, u)

/-- First projection `AnnihilatorExt θ → A`. -/
def fst (p : AnnihilatorExt θ) : A := (toProd p).1

/-- Second projection `AnnihilatorExt θ → V`. -/
def snd (p : AnnihilatorExt θ) : V := (toProd p).2

@[ext] theorem ext {p q : AnnihilatorExt θ} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) :
    p = q := Prod.ext h₁ h₂

@[simp] theorem toProd_of (p : A × V) : toProd (of p : AnnihilatorExt θ) = p := rfl

@[simp] theorem of_toProd (p : AnnihilatorExt θ) : of (toProd p) = p := rfl

@[simp] theorem mk_fst (x : A) (u : V) : (mk x u : AnnihilatorExt θ).fst = x := rfl

@[simp] theorem mk_snd (x : A) (u : V) : (mk x u : AnnihilatorExt θ).snd = u := rfl

@[simp] theorem toProd_mk (x : A) (u : V) : toProd (mk x u : AnnihilatorExt θ) = (x, u) := rfl

@[simp] theorem mk_fst_snd (p : AnnihilatorExt θ) : mk p.fst p.snd = p := rfl

instance instAddCommGroup : AddCommGroup (AnnihilatorExt θ) :=
  inferInstanceAs (AddCommGroup (A × V))

instance instModule : Module R (AnnihilatorExt θ) := inferInstanceAs (Module R (A × V))

instance instNontrivial [Nontrivial A] : Nontrivial (AnnihilatorExt θ) :=
  inferInstanceAs (Nontrivial (A × V))

theorem nontrivial_of_snd [Nontrivial V] : Nontrivial (AnnihilatorExt θ) :=
  inferInstanceAs (Nontrivial (A × V))

@[simp] theorem fst_zero : (0 : AnnihilatorExt θ).fst = 0 := rfl

@[simp] theorem snd_zero : (0 : AnnihilatorExt θ).snd = 0 := rfl

@[simp] theorem fst_add (p q : AnnihilatorExt θ) : (p + q).fst = p.fst + q.fst := rfl

@[simp] theorem snd_add (p q : AnnihilatorExt θ) : (p + q).snd = p.snd + q.snd := rfl

@[simp] theorem fst_sub (p q : AnnihilatorExt θ) : (p - q).fst = p.fst - q.fst := rfl

@[simp] theorem snd_sub (p q : AnnihilatorExt θ) : (p - q).snd = p.snd - q.snd := rfl

@[simp] theorem fst_neg (p : AnnihilatorExt θ) : (-p).fst = -p.fst := rfl

@[simp] theorem snd_neg (p : AnnihilatorExt θ) : (-p).snd = -p.snd := rfl

@[simp] theorem fst_smul (r : R) (p : AnnihilatorExt θ) : (r • p).fst = r • p.fst := rfl

@[simp] theorem snd_smul (r : R) (p : AnnihilatorExt θ) : (r • p).snd = r • p.snd := rfl

/-- Canonical `R`-linear equivalence `AnnihilatorExt θ ≃ₗ[R] A × V`. -/
def toProdLinearEquiv : AnnihilatorExt θ ≃ₗ[R] A × V := LinearEquiv.refl R (A × V)

@[simp] theorem toProdLinearEquiv_apply (p : AnnihilatorExt θ) :
    toProdLinearEquiv p = toProd p := rfl

@[simp] theorem toProdLinearEquiv_symm_apply (p : A × V) :
    (toProdLinearEquiv (θ := θ)).symm p = of p := rfl

/-- Dialgebra ring structure on `AnnihilatorExt θ`. -/
instance instDialgebraRing : DialgebraRing (AnnihilatorExt θ) where
  dashv p q := mk (DialgebraRing.dashv p.fst q.fst) (θ.1 p.fst q.fst)
  vdash p q := mk (DialgebraRing.vdash p.fst q.fst) (θ.2 p.fst q.fst)
  add_dashv p q s := ext (DialgebraRing.add_dashv p.fst q.fst s.fst) (by simp)
  dashv_add p q s := ext (DialgebraRing.dashv_add p.fst q.fst s.fst) (by simp)
  add_vdash p q s := ext (DialgebraRing.add_vdash p.fst q.fst s.fst) (by simp)
  vdash_add p q s := ext (DialgebraRing.vdash_add p.fst q.fst s.fst) (by simp)

@[simp, grind =] theorem fst_dashv (p q : AnnihilatorExt θ) :
    (DialgebraRing.dashv p q).fst = DialgebraRing.dashv p.fst q.fst := rfl

@[simp, grind =] theorem snd_dashv (p q : AnnihilatorExt θ) :
    (DialgebraRing.dashv p q).snd = θ.1 p.fst q.fst := rfl

@[simp, grind =] theorem fst_vdash (p q : AnnihilatorExt θ) :
    (DialgebraRing.vdash p q).fst = DialgebraRing.vdash p.fst q.fst := rfl

@[simp, grind =] theorem snd_vdash (p q : AnnihilatorExt θ) :
    (DialgebraRing.vdash p q).snd = θ.2 p.fst q.fst := rfl

@[simp] theorem dashv_mk (x y : A) (u v : V) :
    DialgebraRing.dashv (mk x u : AnnihilatorExt θ) (mk y v) =
      mk (DialgebraRing.dashv x y) (θ.1 x y) := rfl

@[simp] theorem vdash_mk (x y : A) (u v : V) :
    DialgebraRing.vdash (mk x u : AnnihilatorExt θ) (mk y v) =
      mk (DialgebraRing.vdash x y) (θ.2 x y) := rfl

/-- `R`-dialgebra module structure on `AnnihilatorExt θ`. -/
instance instDialgebraModule : DialgebraModule R (AnnihilatorExt θ) where
  smul_dashv r p q := ext (DialgebraModule.smul_dashv r p.fst q.fst) (by simp)
  dashv_smul r p q := ext (DialgebraModule.dashv_smul r p.fst q.fst) (by simp)
  smul_vdash r p q := ext (DialgebraModule.smul_vdash r p.fst q.fst) (by simp)
  vdash_smul r p q := ext (DialgebraModule.vdash_smul r p.fst q.fst) (by simp)

/-- Canonical surjective dialgebra homomorphism `AnnihilatorExt θ → A`. -/
def fstHom : DialgebraHom R (AnnihilatorExt θ) A where
  toFun := fst; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

@[simp, grind =] theorem fstHom_apply (p : AnnihilatorExt θ) :
    (fstHom (θ := θ) p) = p.fst := rfl

theorem fstHom_surjective : Function.Surjective (fstHom (θ := θ)) := fun x ↦ ⟨mk x 0, rfl⟩

/-- Canonical `R`-linear inclusion `V →ₗ[R] AnnihilatorExt θ` sending `v` to `(0, v)`. -/
def inrHom : V →ₗ[R] AnnihilatorExt θ where
  toFun v := mk 0 v; map_add' _ _ := ext (add_zero 0).symm rfl
  map_smul' _ _ := ext (smul_zero _).symm rfl

@[simp, grind =] theorem inrHom_apply (v : V) : (inrHom (θ := θ) v) = mk 0 v := rfl

theorem inrHom_injective : Function.Injective (inrHom (θ := θ)) := fun _ _ h ↦ congrArg snd h

/-- Shear equivalence `AnnihilatorExt (θ + δf) ≃ᵈ[R] AnnihilatorExt θ`. -/
def shearEquiv (θ : DialgebraModule.BilinearPair R A V) (f : A →ₗ[R] V) :
    DialgebraEquiv R (AnnihilatorExt (θ + DialgebraModule.coboundaryMap R A V f))
      (AnnihilatorExt θ) where
  toFun p := mk p.fst (p.snd - f p.fst); invFun p := mk p.fst (p.snd + f p.fst)
  left_inv p := ext rfl (by simp); right_inv p := ext rfl (by simp)
  map_add' p q := ext rfl (by simp; abel); map_smul' r p := ext rfl (by simp [smul_sub])
  map_dashv' p q := ext rfl (by simp); map_vdash' p q := ext rfl (by simp)

@[simp] theorem shearEquiv_apply (θ : DialgebraModule.BilinearPair R A V) (f : A →ₗ[R] V)
    (p : AnnihilatorExt (θ + DialgebraModule.coboundaryMap R A V f)) :
    shearEquiv θ f p = mk p.fst (p.snd - f p.fst) := rfl

@[simp] theorem shearEquiv_symm_apply (θ : DialgebraModule.BilinearPair R A V) (f : A →ₗ[R] V)
    (p : AnnihilatorExt θ) : (shearEquiv θ f).symm p = mk p.fst (p.snd + f p.fst) := rfl
end Basic

section CocycleCriterion
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [LeftSymmetricDialgebraRing A] [DialgebraModule R A]
variable [AddCommGroup V] [Module R V]

/-- `AnnihilatorExt θ` satisfies the four LSDA identities iff `θ ∈ cocycleSubmodule R A V`. -/
theorem leftSymmetric_annihilatorExt_iff (θ : DialgebraModule.BilinearPair R A V) :
    (∀ x y z : AnnihilatorExt θ,
      DialgebraRing.dashv x (DialgebraRing.dashv y z) =
        DialgebraRing.dashv x (DialgebraRing.vdash y z) ∧
      DialgebraRing.vdash (DialgebraRing.vdash x y) z =
        DialgebraRing.vdash (DialgebraRing.dashv x y) z ∧
      DialgebraRing.dashv x (DialgebraRing.dashv y z) -
          DialgebraRing.dashv (DialgebraRing.dashv x y) z =
        DialgebraRing.vdash y (DialgebraRing.dashv x z) -
          DialgebraRing.dashv (DialgebraRing.vdash y x) z ∧
      DialgebraRing.vdash x (DialgebraRing.vdash y z) -
          DialgebraRing.vdash (DialgebraRing.vdash x y) z =
        DialgebraRing.vdash y (DialgebraRing.vdash x z) -
          DialgebraRing.vdash (DialgebraRing.vdash y x) z) ↔
      θ ∈ DialgebraModule.cocycleSubmodule R A V := by
  rw [DialgebraModule.mem_cocycleSubmodule_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rcases h (mk x 0) (mk y 0) (mk z 0) with ⟨h1, h2, h3, h4⟩
    exact ⟨congrArg snd h1, congrArg snd h2, congrArg snd h3, congrArg snd h4⟩
  · rcases h x.fst y.fst z.fst with ⟨h1, h2, h3, h4⟩
    exact ⟨ext (LeftSymmetricDialgebraRing.dashv_dashv_eq_dashv_vdash _ _ _) h1,
      ext (LeftSymmetricDialgebraRing.vdash_vdash_eq_dashv_vdash _ _ _) h2,
      ext (LeftSymmetricDialgebraRing.lsd_mixed _ _ _) h3,
      ext (LeftSymmetricDialgebraRing.lsd_vdash _ _ _) h4⟩

/-- The LSDA structure on `AnnihilatorExt θ` induced by `θ ∈ cocycleSubmodule R A V`. -/
@[instance_reducible]
def annihilatorExtLSDA {θ : DialgebraModule.BilinearPair R A V}
    (hθ : θ ∈ DialgebraModule.cocycleSubmodule R A V) :
    LeftSymmetricDialgebraRing (AnnihilatorExt θ) where
  dashv_dashv_eq_dashv_vdash' x y z := ((leftSymmetric_annihilatorExt_iff θ).mpr hθ x y z).1
  vdash_vdash_eq_dashv_vdash' x y z := ((leftSymmetric_annihilatorExt_iff θ).mpr hθ x y z).2.1
  lsd_mixed' x y z := ((leftSymmetric_annihilatorExt_iff θ).mpr hθ x y z).2.2.1
  lsd_vdash' x y z := ((leftSymmetric_annihilatorExt_iff θ).mpr hθ x y z).2.2.2

/-- Typeclass LSDA instance on `AnnihilatorExt θ` for a bundled `2`-cocycle `θ`. -/
instance instLeftSymmetricDialgebraRing (θ : DialgebraModule.Cocycle2 R A V) :
    LeftSymmetricDialgebraRing (AnnihilatorExt θ.val) := annihilatorExtLSDA θ.mem
end CocycleCriterion

section AnnihilatorFormula
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommGroup V] [Module R V]

theorem mem_annihilator_iff {θ : DialgebraModule.BilinearPair R A V}
    {p : AnnihilatorExt θ} :
    p ∈ DialgebraModule.annihilator R (AnnihilatorExt θ) ↔
      p.fst ∈ DialgebraModule.annihilator R A ∧
        p.fst ∈ DialgebraModule.cocycleAnnihilator θ := by
  simp only [DialgebraModule.mem_annihilator_iff, DialgebraModule.mem_cocycleAnnihilator_iff,
    AnnihilatorExt.ext_iff, fst_dashv, snd_dashv, fst_vdash, snd_vdash, fst_zero, snd_zero]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨ha, hc⟩ q ↦ ?_⟩
  · rcases h (mk y 0) with ⟨h1, h2, h3, h4⟩; exact ⟨h1.1, h2.1, h3.1, h4.1⟩
  · rcases h (mk y 0) with ⟨h1, h2, h3, h4⟩; exact ⟨h1.2, h2.2, h3.2, h4.2⟩
  · rcases ha q.fst with ⟨a1, a2, a3, a4⟩; rcases hc q.fst with ⟨c1, c2, c3, c4⟩
    exact ⟨⟨a1, c1⟩, ⟨a2, c2⟩, ⟨a3, c3⟩, ⟨a4, c4⟩⟩

/-- `Ann(AnnihilatorExt θ)` equals `(Ann(A) ∩ Ann(θ)) ⊕ V` under `toProdLinearEquiv`. -/
theorem annihilator_annihilatorExt (θ : DialgebraModule.BilinearPair R A V) :
    DialgebraModule.annihilator R (AnnihilatorExt θ) =
      Submodule.comap (toProdLinearEquiv (θ := θ) : AnnihilatorExt θ →ₗ[R] A × V)
        ((DialgebraModule.annihilator R A ⊓ DialgebraModule.cocycleAnnihilator θ).prod ⊤) := by
  ext p
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, toProdLinearEquiv_apply,
    Submodule.mem_prod, Submodule.mem_top, and_true, Submodule.mem_inf]
  exact mem_annihilator_iff

theorem annihilator_eq_range_inr {θ : DialgebraModule.BilinearPair R A V}
    (h : DialgebraModule.annihilator R A ⊓ DialgebraModule.cocycleAnnihilator θ = ⊥) :
    DialgebraModule.annihilator R (AnnihilatorExt θ) = LinearMap.range (inrHom (θ := θ)) := by
  ext p; rw [mem_annihilator_iff, LinearMap.mem_range]
  refine ⟨fun hp ↦ ⟨p.snd, ?_⟩, ?_⟩
  · have hbot : p.fst = 0 := (Submodule.mem_bot R).mp (h ▸ Submodule.mem_inf.mpr hp)
    exact ext hbot.symm rfl
  · rintro ⟨v, rfl⟩; simp [inrHom_apply]
end AnnihilatorFormula

end AnnihilatorExt

/-! ### 4. Automorphism action and functoriality on cochains and H² -/

namespace DialgebraModule

section PrecompAction
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommMonoid V] [Module R V]

/-- Precomposition action of `φ : DialgebraEquiv R A A` on `2`-cochains. -/
def actBilinearPair (φ : DialgebraEquiv R A A) :
    BilinearPair R A V ≃ₗ[R] BilinearPair R A V where
  toFun θ := (θ.1.compl₁₂ (φ : A →ₗ[R] A) (φ : A →ₗ[R] A),
    θ.2.compl₁₂ (φ : A →ₗ[R] A) (φ : A →ₗ[R] A))
  invFun θ := (θ.1.compl₁₂ (φ.symm : A →ₗ[R] A) (φ.symm : A →ₗ[R] A),
    θ.2.compl₁₂ (φ.symm : A →ₗ[R] A) (φ.symm : A →ₗ[R] A))
  left_inv θ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ by simp)
    (LinearMap.ext₂ fun _ _ ↦ by simp)
  right_inv θ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ by simp)
    (LinearMap.ext₂ fun _ _ ↦ by simp)
  map_add' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)
  map_smul' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)

@[simp, grind =] theorem actBilinearPair_apply_fst (φ : DialgebraEquiv R A A)
    (θ : BilinearPair R A V) (x y : A) :
    (actBilinearPair (V := V) φ θ).1 x y = θ.1 (φ x) (φ y) := rfl

@[simp, grind =] theorem actBilinearPair_apply_snd (φ : DialgebraEquiv R A A)
    (θ : BilinearPair R A V) (x y : A) :
    (actBilinearPair (V := V) φ θ).2 x y = θ.2 (φ x) (φ y) := rfl

@[simp] theorem actBilinearPair_refl (θ : BilinearPair R A V) :
    actBilinearPair (DialgebraEquiv.refl : DialgebraEquiv R A A) θ = θ :=
  Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)

theorem actBilinearPair_trans (φ ψ : DialgebraEquiv R A A) (θ : BilinearPair R A V) :
    actBilinearPair (φ.trans ψ) θ = actBilinearPair φ (actBilinearPair ψ θ) :=
  Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)

@[simp] theorem actBilinearPair_symm (φ : DialgebraEquiv R A A) :
    (actBilinearPair (V := V) φ).symm = actBilinearPair φ.symm := rfl

theorem actBilinearPair_coboundary (φ : DialgebraEquiv R A A) (f : A →ₗ[R] V) :
    actBilinearPair φ (coboundaryMap R A V f) =
      coboundaryMap R A V (f.comp (φ : A →ₗ[R] A)) :=
  Prod.ext (LinearMap.ext₂ fun x y ↦ by simp) (LinearMap.ext₂ fun x y ↦ by simp)

theorem cocycleAnnihilator_actBilinearPair (φ : DialgebraEquiv R A A)
    (θ : BilinearPair R A V) :
    cocycleAnnihilator (actBilinearPair φ θ) =
      (cocycleAnnihilator θ).comap (φ : A →ₗ[R] A) := by
  ext x; simp only [Submodule.mem_comap, mem_cocycleAnnihilator_iff, actBilinearPair_apply_fst,
    actBilinearPair_apply_snd]
  refine ⟨fun h y ↦ ?_, fun h y ↦ h (φ y)⟩
  obtain ⟨y', rfl⟩ := φ.surjective y; exact h y'
end PrecompAction

section PrecompCocycle
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A] [AddCommGroup V] [Module R V]

theorem actBilinearPair_mem_cocycle (φ : DialgebraEquiv R A A) (θ : BilinearPair R A V) :
    actBilinearPair φ θ ∈ cocycleSubmodule R A V ↔ θ ∈ cocycleSubmodule R A V := by
  simp only [mem_cocycleSubmodule_iff, actBilinearPair_apply_fst, actBilinearPair_apply_snd]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · obtain ⟨x', rfl⟩ := φ.surjective x; obtain ⟨y', rfl⟩ := φ.surjective y
    obtain ⟨z', rfl⟩ := φ.surjective z
    simpa only [DialgebraEquiv.coe_toLinearEquiv, ← φ.map_dashv, ← φ.map_vdash] using
      h x' y' z'
  · simpa only [DialgebraEquiv.coe_toLinearEquiv, φ.map_dashv, φ.map_vdash] using
      h (φ x) (φ y) (φ z)

theorem annihilator_inf_cocycleAnnihilator_actBilinearPair (φ : DialgebraEquiv R A A)
    (θ : BilinearPair R A V) :
    annihilator R A ⊓ cocycleAnnihilator (actBilinearPair φ θ) =
      (annihilator R A ⊓ cocycleAnnihilator θ).comap (φ : A →ₗ[R] A) := by
  rw [cocycleAnnihilator_actBilinearPair, Submodule.comap_inf]
  congr 1; ext x; exact (mem_annihilator_equiv_iff φ x).symm
end PrecompCocycle

section PrecompH2
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [LeftSymmetricDialgebraRing A] [DialgebraModule R A]
variable [AddCommGroup V] [Module R V]

/-- `R`-linear endomorphism of `H2 R A V` induced by `φ : DialgebraEquiv R A A`. -/
def actH2Hom (φ : DialgebraEquiv R A A) : H2 R A V →ₗ[R] H2 R A V :=
  Submodule.mapQ (coboundarySubmodule R A V) (coboundarySubmodule R A V)
    ({ toFun := fun θ ↦ Cocycle2.mk (actBilinearPair φ θ.val)
        ((actBilinearPair_mem_cocycle φ θ.val).mpr θ.mem)
       map_add' := fun _ _ ↦ Cocycle2.ext (map_add (actBilinearPair φ) _ _)
       map_smul' := fun r _ ↦ Cocycle2.ext (by
         simp [RingHom.id_apply, map_smul]) } : Cocycle2 R A V →ₗ[R] Cocycle2 R A V)
    (fun θ hθ ↦ by
      rw [Submodule.mem_comap, mem_coboundarySubmodule_iff]
      obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp hθ
      refine ⟨f.comp (φ : A →ₗ[R] A), ?_⟩
      change coboundaryMap R A V (f.comp (φ : A →ₗ[R] A)) = actBilinearPair φ θ.val
      rw [← actBilinearPair_coboundary, hf])

@[simp] theorem actH2Hom_mk (φ : DialgebraEquiv R A A) (θ : Cocycle2 R A V) :
    actH2Hom φ (H2.mk R A V θ) = H2.mk R A V (Cocycle2.mk (actBilinearPair φ θ.val)
      ((actBilinearPair_mem_cocycle φ θ.val).mpr θ.mem)) := rfl

/-- Induced `R`-linear equivalence on `H2 R A V` from `φ : DialgebraEquiv R A A`. -/
def actH2 (φ : DialgebraEquiv R A A) : H2 R A V ≃ₗ[R] H2 R A V :=
  LinearEquiv.ofLinearMap (actH2Hom φ) (actH2Hom φ.symm)
    (LinearMap.ext fun c ↦ by
      obtain ⟨θ, rfl⟩ := H2.mk_surjective c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, actH2Hom_mk]
      congr 1; apply Cocycle2.ext
      exact Prod.ext (LinearMap.ext₂ fun x y ↦ by simp) (LinearMap.ext₂ fun x y ↦ by simp))
    (LinearMap.ext fun c ↦ by
      obtain ⟨θ, rfl⟩ := H2.mk_surjective c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, actH2Hom_mk]
      congr 1; apply Cocycle2.ext
      exact Prod.ext (LinearMap.ext₂ fun x y ↦ by simp) (LinearMap.ext₂ fun x y ↦ by simp))

@[simp] theorem actH2_mk (φ : DialgebraEquiv R A A) (θ : Cocycle2 R A V) :
    actH2 φ (H2.mk R A V θ) = H2.mk R A V (Cocycle2.mk (actBilinearPair φ θ.val)
      ((actBilinearPair_mem_cocycle φ θ.val).mpr θ.mem)) := rfl

@[simp] theorem actH2_refl (c : H2 R A V) :
    actH2 (DialgebraEquiv.refl : DialgebraEquiv R A A) c = c := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c; rw [actH2_mk]; congr 1

theorem actH2_id :
    actH2 (DialgebraEquiv.refl : DialgebraEquiv R A A) = LinearEquiv.refl R (H2 R A V) :=
  LinearEquiv.ext actH2_refl

@[simp] theorem actH2_one (c : H2 R A V) : actH2 (1 : DialgebraAut R A) c = c := actH2_refl c

theorem actH2_comp (φ ψ : DialgebraEquiv R A A) (c : H2 R A V) :
    actH2 (φ.trans ψ) c = actH2 φ (actH2 ψ c) := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c; simp only [actH2_mk]; congr 1

theorem actH2_mul (φ ψ : DialgebraAut R A) (c : H2 R A V) :
    actH2 (φ * ψ) c = actH2 ψ (actH2 φ c) := actH2_comp ψ φ c

@[simp] theorem actH2_symm (φ : DialgebraEquiv R A A) :
    (actH2 (V := V) φ).symm = actH2 φ.symm := LinearEquiv.ext fun _ ↦ rfl

theorem classAnnihilator_actH2 (φ : DialgebraEquiv R A A) (c : H2 R A V) :
    classAnnihilator (actH2 φ c) = (classAnnihilator c).comap (φ : A →ₗ[R] A) := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c
  rw [actH2_mk, classAnnihilator_mk, classAnnihilator_mk]
  exact annihilator_inf_cocycleAnnihilator_actBilinearPair φ θ.val

theorem subspaceAnnihilator_comap_actH2 (φ : DialgebraEquiv R A A)
    (W : Submodule R (H2 R A V)) :
    subspaceAnnihilator (W.comap (actH2 (V := V) φ : H2 R A V →ₗ[R] H2 R A V)) =
      (subspaceAnnihilator W).comap (φ.symm : A →ₗ[R] A) := by
  ext x; simp only [Submodule.mem_comap, mem_subspaceAnnihilator_iff, LinearEquiv.coe_coe,
    DialgebraEquiv.coe_toLinearEquiv]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc' : (actH2 (V := V) φ) ((actH2 (V := V) φ.symm) c) = c := by
      rw [← actH2_symm]; exact (actH2 (V := V) φ).apply_symm_apply c
    have hx := h (actH2 φ.symm c) (by simpa [Submodule.mem_comap, hc'] using hc)
    rw [classAnnihilator_actH2] at hx; exact hx
  · have hx := h (actH2 φ c) hc
    rw [classAnnihilator_actH2, Submodule.mem_comap] at hx
    simpa [DialgebraEquiv.coe_toLinearEquiv] using hx

theorem subspaceAnnihilator_map_actH2 (φ : DialgebraEquiv R A A)
    (W : Submodule R (H2 R A V)) :
    subspaceAnnihilator (W.map (actH2 (V := V) φ : H2 R A V →ₗ[R] H2 R A V)) =
      (subspaceAnnihilator W).comap (φ : A →ₗ[R] A) := by
  have hmap : W.map (actH2 (V := V) φ : H2 R A V →ₗ[R] H2 R A V) =
      W.comap (actH2 (V := V) φ.symm : H2 R A V →ₗ[R] H2 R A V) := by
    ext c; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
    refine ⟨fun ⟨d, hd, hdc⟩ ↦ ?_, fun hc ↦ ⟨actH2 φ.symm c, hc, ?_⟩⟩
    · rw [← hdc, ← actH2_symm, (actH2 (V := V) φ).symm_apply_apply]; exact hd
    · rw [← actH2_symm]; exact (actH2 (V := V) φ).apply_symm_apply c
  rw [hmap, subspaceAnnihilator_comap_actH2]; rfl

theorem subspaceAnnihilator_map_actH2_eq_bot_iff (φ : DialgebraEquiv R A A)
    (W : Submodule R (H2 R A V)) :
    subspaceAnnihilator (W.map (actH2 (V := V) φ : H2 R A V →ₗ[R] H2 R A V)) = ⊥ ↔
      subspaceAnnihilator W = ⊥ := by
  rw [subspaceAnnihilator_map_actH2]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun y hy ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have hx : x ∈ (subspaceAnnihilator W).comap (φ : A →ₗ[R] A) := hy
    rw [h, Submodule.mem_bot] at hx; simp [hx]
  · rw [h, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr φ.injective]
end PrecompH2

section Postcomp
variable {R : Type u} {A : Type v} {V : Type w} {W : Type w₁}
variable [CommRing R] [AddCommMonoid A] [Module R A]
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Postcomposition of `2`-cochains by an `R`-linear map `M : V →ₗ[R] W`. -/
def postcompBilinearPair (M : V →ₗ[R] W) : BilinearPair R A V →ₗ[R] BilinearPair R A W where
  toFun θ := (θ.1.compr₂ M, θ.2.compr₂ M)
  map_add' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ map_add M _ _)
    (LinearMap.ext₂ fun _ _ ↦ map_add M _ _)
  map_smul' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ map_smul M _ _)
    (LinearMap.ext₂ fun _ _ ↦ map_smul M _ _)

@[simp, grind =] theorem postcompBilinearPair_apply_fst (M : V →ₗ[R] W)
    (θ : BilinearPair R A V) (x y : A) :
    (postcompBilinearPair (A := A) M θ).1 x y = M (θ.1 x y) := rfl

@[simp, grind =] theorem postcompBilinearPair_apply_snd (M : V →ₗ[R] W)
    (θ : BilinearPair R A V) (x y : A) :
    (postcompBilinearPair (A := A) M θ).2 x y = M (θ.2 x y) := rfl

@[simp] theorem postcompBilinearPair_id (θ : BilinearPair R A V) :
    postcompBilinearPair (LinearMap.id : V →ₗ[R] V) θ = θ :=
  Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)

theorem postcompBilinearPair_comp {U : Type*} [AddCommMonoid U] [Module R U]
    (N : W →ₗ[R] U) (M : V →ₗ[R] W) (θ : BilinearPair R A V) :
    postcompBilinearPair (A := A) (N.comp M) θ =
      postcompBilinearPair N (postcompBilinearPair M θ) :=
  Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)
end Postcomp

section PostcompCocycle
variable {R : Type u} {A : Type v} {V : Type w} {W : Type w₁}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem postcompBilinearPair_coboundary (M : V →ₗ[R] W) (f : A →ₗ[R] V) :
    postcompBilinearPair M (coboundaryMap R A V f) = coboundaryMap R A W (M.comp f) :=
  Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) (LinearMap.ext₂ fun _ _ ↦ rfl)

theorem postcompBilinearPair_mem_cocycle (M : V →ₗ[R] W) {θ : BilinearPair R A V}
    (hθ : θ ∈ cocycleSubmodule R A V) :
    postcompBilinearPair M θ ∈ cocycleSubmodule R A W := by
  rw [mem_cocycleSubmodule_iff] at hθ ⊢; intro x y z; rcases hθ x y z with ⟨h1, h2, h3, h4⟩
  refine ⟨congrArg M h1, congrArg M h2, ?_, ?_⟩
  · simp only [postcompBilinearPair_apply_fst, postcompBilinearPair_apply_snd, ← map_sub]
    exact congrArg M h3
  · simp only [postcompBilinearPair_apply_snd, ← map_sub]; exact congrArg M h4
end PostcompCocycle

section ActPairCochain
variable {R : Type u} {A : Type v} {V : Type w} {W : Type w₁}
variable [CommRing R] [DialgebraRing A] [DialgebraModule R A]
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Left action of `(φ, ψ) ∈ Aut(A) × GL_R(V)` on `2`-cochains given by
`((φ, ψ) · θ)(x, y) = ψ(θ(φ⁻¹ x, φ⁻¹ y))`. -/
def actPairBilinearPair (φ : DialgebraEquiv R A A) (ψ : V ≃ₗ[R] W) :
    BilinearPair R A V ≃ₗ[R] BilinearPair R A W where
  toFun θ := postcompBilinearPair (ψ : V →ₗ[R] W) (actBilinearPair φ.symm θ)
  invFun θ := postcompBilinearPair (ψ.symm : W →ₗ[R] V) (actBilinearPair φ θ)
  left_inv θ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ by simp)
    (LinearMap.ext₂ fun _ _ ↦ by simp)
  right_inv θ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ by simp)
    (LinearMap.ext₂ fun _ _ ↦ by simp)
  map_add' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ map_add ψ _ _)
    (LinearMap.ext₂ fun _ _ ↦ map_add ψ _ _)
  map_smul' _ _ := Prod.ext (LinearMap.ext₂ fun _ _ ↦ map_smul ψ _ _)
    (LinearMap.ext₂ fun _ _ ↦ map_smul ψ _ _)

@[simp, grind =] theorem actPairBilinearPair_apply_fst (φ : DialgebraEquiv R A A)
    (ψ : V ≃ₗ[R] W) (θ : BilinearPair R A V) (x y : A) :
    (actPairBilinearPair φ ψ θ).1 x y = ψ (θ.1 (φ.symm x) (φ.symm y)) := rfl

@[simp, grind =] theorem actPairBilinearPair_apply_snd (φ : DialgebraEquiv R A A)
    (ψ : V ≃ₗ[R] W) (θ : BilinearPair R A V) (x y : A) :
    (actPairBilinearPair φ ψ θ).2 x y = ψ (θ.2 (φ.symm x) (φ.symm y)) := rfl
end ActPairCochain

section PostcompH2
variable {R : Type u} {A : Type v} {V : Type w} {W : Type w₁}
variable [CommRing R] [LeftSymmetricDialgebraRing A] [DialgebraModule R A]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Induced `R`-linear map `H2 R A V →ₗ[R] H2 R A W` from `M : V →ₗ[R] W`. -/
def mapH2 (M : V →ₗ[R] W) : H2 R A V →ₗ[R] H2 R A W :=
  Submodule.mapQ (coboundarySubmodule R A V) (coboundarySubmodule R A W)
    ({ toFun := fun θ ↦ Cocycle2.mk (postcompBilinearPair M θ.val)
        (postcompBilinearPair_mem_cocycle M θ.mem)
       map_add' := fun _ _ ↦ Cocycle2.ext (map_add (postcompBilinearPair M) _ _)
       map_smul' := fun r _ ↦ Cocycle2.ext (by
         simp [RingHom.id_apply, map_smul]) } : Cocycle2 R A V →ₗ[R] Cocycle2 R A W)
    (fun θ hθ ↦ by
      rw [Submodule.mem_comap, mem_coboundarySubmodule_iff]
      obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp hθ
      refine ⟨M.comp f, ?_⟩
      change coboundaryMap R A W (M.comp f) = postcompBilinearPair M θ.val
      rw [← postcompBilinearPair_coboundary, hf])

@[simp] theorem mapH2_mk (M : V →ₗ[R] W) (θ : Cocycle2 R A V) :
    mapH2 M (H2.mk R A V θ) = H2.mk R A W (Cocycle2.mk (postcompBilinearPair M θ.val)
      (postcompBilinearPair_mem_cocycle M θ.mem)) := rfl

@[simp] theorem mapH2_id (c : H2 R A V) :
    mapH2 (A := A) (LinearMap.id : V →ₗ[R] V) c = c := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c; rw [mapH2_mk]; congr 1

theorem mapH2_comp {U : Type*} [AddCommGroup U] [Module R U]
    (N : W →ₗ[R] U) (M : V →ₗ[R] W) (c : H2 R A V) :
    mapH2 (A := A) (N.comp M) c = mapH2 N (mapH2 M c) := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c; simp only [mapH2_mk]; congr 1

theorem actH2_mapH2 (φ : DialgebraEquiv R A A) (M : V →ₗ[R] W) (c : H2 R A V) :
    actH2 φ (mapH2 M c) = mapH2 M (actH2 φ c) := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c; rw [actH2_mk, mapH2_mk, mapH2_mk, actH2_mk]; congr 1

/-- Induced `R`-linear equivalence `H2 R A V ≃ₗ[R] H2 R A W` from `ψ : V ≃ₗ[R] W`. -/
def equivH2OfLinearEquiv (ψ : V ≃ₗ[R] W) : H2 R A V ≃ₗ[R] H2 R A W :=
  LinearEquiv.ofLinearMap (mapH2 (A := A) (ψ : V →ₗ[R] W))
    (mapH2 (A := A) (ψ.symm : W →ₗ[R] V))
    (LinearMap.ext fun c ↦ by
      obtain ⟨θ, rfl⟩ := H2.mk_surjective c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, mapH2_mk]
      congr 1; apply Cocycle2.ext
      exact Prod.ext (LinearMap.ext₂ fun x y ↦ by simp) (LinearMap.ext₂ fun x y ↦ by simp))
    (LinearMap.ext fun c ↦ by
      obtain ⟨θ, rfl⟩ := H2.mk_surjective c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, mapH2_mk]
      congr 1; apply Cocycle2.ext
      exact Prod.ext (LinearMap.ext₂ fun x y ↦ by simp) (LinearMap.ext₂ fun x y ↦ by simp))

@[simp] theorem equivH2OfLinearEquiv_mk (ψ : V ≃ₗ[R] W) (θ : Cocycle2 R A V) :
    equivH2OfLinearEquiv (A := A) ψ (H2.mk R A V θ) =
      H2.mk R A W (Cocycle2.mk (postcompBilinearPair (ψ : V →ₗ[R] W) θ.val)
        (postcompBilinearPair_mem_cocycle (ψ : V →ₗ[R] W) θ.mem)) := rfl

/-- Induced left action of `(φ, ψ)` on second cohomology `H2 R A V ≃ₗ[R] H2 R A W`. -/
def actPairH2 (φ : DialgebraEquiv R A A) (ψ : V ≃ₗ[R] W) : H2 R A V ≃ₗ[R] H2 R A W :=
  (actH2 φ.symm).trans (equivH2OfLinearEquiv ψ)

@[simp] theorem actPairH2_mk (φ : DialgebraEquiv R A A) (ψ : V ≃ₗ[R] W)
    (θ : Cocycle2 R A V) :
    actPairH2 φ ψ (H2.mk R A V θ) =
      H2.mk R A W (Cocycle2.mk (actPairBilinearPair φ ψ θ.val)
        (postcompBilinearPair_mem_cocycle (ψ : V →ₗ[R] W)
          ((actBilinearPair_mem_cocycle φ.symm θ.val).mpr θ.mem))) := rfl

@[simp] theorem actPairH2_one (c : H2 R A V) :
    actPairH2 (1 : DialgebraAut R A) (LinearEquiv.refl R V) c = c := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c; rw [actPairH2_mk]; congr 1

theorem actPairH2_mul (φ₁ φ₂ : DialgebraAut R A) (ψ₁ ψ₂ : V ≃ₗ[R] V)
    (c : H2 R A V) :
    actPairH2 (φ₁ * φ₂) (ψ₂.trans ψ₁) c =
      actPairH2 φ₁ ψ₁ (actPairH2 φ₂ ψ₂ c) := by
  obtain ⟨θ, rfl⟩ := H2.mk_surjective c
  rw [actPairH2_mk, actPairH2_mk, actPairH2_mk]; congr 1
end PostcompH2

end DialgebraModule

end
