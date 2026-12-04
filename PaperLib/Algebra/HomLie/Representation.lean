module

public import PaperLib.Algebra.HomLie.Subalgebra
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.DirectSum.Module

/-!
# Representations and Graded Modules of Hom-Lie Algebras

Foundational representation theory of Hom-Lie algebras over an arbitrary commutative ring `R`,
extending `PaperLib.Algebra.HomLie.Basic` and `PaperLib.Algebra.HomLie.Subalgebra`:

- `HomLieModule H V`: a representation `(V, ρ, β)` of a Hom-Lie algebra `H = (L, [·, ·], α)`,
  extending `HomModule R V` with an `R`-bilinear action `act : L →ₗ[R] V →ₗ[R] V` satisfying
  `act [x, y] (β v) = act (α x) (act y v) - act (α y) (act x v)`.
- Canonical constructions: the adjoint representation `HomLieModule.adjoint H`, trivial modules
  `HomLieModule.trivial H M`, restriction along a Hom-Lie morphism `HomLieModule.comap`,
  restriction to a Hom-Lie subalgebra `HomLieModule.restrictSubalgebra`, and invariant submodules
  `HomLieModule.submodule`.
- `HomLieModuleHom`, `HomLieModuleEquiv`: morphisms and equivalences of Hom-`H`-modules, with
  `R`-module structure on `HomLieModuleHom M₁ M₂`.
- `HomLieAlgebra.IsGraded`, `HomLieModule.IsGraded`: `G`-graded Hom-Lie algebras and `G`-graded
  Hom-`H`-modules (preserving grading under both `twist` and bracket/action), with extraction of
  the degree-`0` Hom-Lie subalgebra and degree-`g` Hom-`L₀`-module structures.

## Main declarations

- `HomLieModule`, `HomLieModule.adjoint`, `HomLieModule.trivial`, `HomLieModule.comap`,
  `HomLieModule.restrictSubalgebra`, `HomLieModule.submodule`,
  `HomLieModule.restrictSubalgebraSubmodule`
- `HomLieModuleHom`, `HomLieModuleEquiv`
- `HomLieAlgebra.IsGraded`, `HomLieAlgebra.IsGraded.zeroSubalgebra`,
  `HomLieModule.IsGraded`, `HomLieModule.IsGraded.componentModule`
-/

public section

open PaperLib

universe u v w w₁ w₂ uG

/-! ### 1. Hom-Lie Modules (Representations) -/

/-- A *Hom-`H`-module* (or representation of a Hom-Lie `R`-algebra `H = (L, [·, ·], α)`) consists of
a Hom-module `(V, β)` over `R` together with an `R`-bilinear action `act : L →ₗ[R] V →ₗ[R] V`
satisfying `act [x, y] (β v) = act (α x) (act y v) - act (α y) (act x v)` for all `x, y : L` and
`v : V`. -/
@[ext]
structure HomLieModule {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLieAlgebra R L) (V : Type w) [AddCommGroup V] [Module R V] extends HomModule R V where
  /-- The `R`-bilinear action `L →ₗ[R] V →ₗ[R] V`. -/
  act : L →ₗ[R] V →ₗ[R] V
  /-- Compatibility of the action with the Hom-Lie bracket and twists. -/
  act_bracket_twist' : ∀ (x y : L) (v : V),
    act (H.bracket x y) (twist v) =
      act (H.twist x) (act y v) - act (H.twist y) (act x v)

namespace HomLieModule

section Basic

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
variable {H : HomLieAlgebra R L}

/-- The defining representation identity for a `HomLieModule`. -/
theorem act_bracket_twist (M : HomLieModule H V) (x y : L) (v : V) :
    M.act (H.bracket x y) (M.twist v) =
      M.act (H.twist x) (M.act y v) - M.act (H.twist y) (M.act x v) :=
  M.act_bracket_twist' x y v

/-- Additivity of `M.act` in the Lie algebra argument. -/
theorem act_add_left (M : HomLieModule H V) (x₁ x₂ : L) (v : V) :
    M.act (x₁ + x₂) v = M.act x₁ v + M.act x₂ v :=
  congrArg (fun f ↦ f v) (map_add M.act x₁ x₂)

/-- Additivity of `M.act` in the module argument. -/
theorem act_add_right (M : HomLieModule H V) (x : L) (v₁ v₂ : V) :
    M.act x (v₁ + v₂) = M.act x v₁ + M.act x v₂ :=
  map_add (M.act x) v₁ v₂

/-- Zero action on the left. -/
theorem act_zero_left (M : HomLieModule H V) (v : V) : M.act 0 v = 0 := by
  simp

/-- Zero action on the right. -/
@[simp]
theorem act_zero_right (M : HomLieModule H V) (x : L) : M.act x 0 = 0 := by
  simp

/-- The *adjoint representation* `(L, ad, α)` of any Hom-Lie algebra `H = (L, [·, ·], α)`, where
`ad_x(y) = [x, y]`. Holds without assuming multiplicativity of `H`. -/
def adjoint (H : HomLieAlgebra R L) : HomLieModule H L where
  twist := H.twist
  act := H.bracket
  act_bracket_twist' x y z := by
    have hj := H.hom_jacobi x y z
    have h1 : H.bracket (H.bracket x y) (H.twist z) =
        -H.bracket (H.twist z) (H.bracket x y) := H.bracket_skew _ _
    have h2 : H.bracket (H.twist y) (H.bracket z x) =
        -H.bracket (H.twist y) (H.bracket x z) := by
      rw [H.bracket_skew z x, map_neg]
    rw [h2] at hj
    rw [h1]
    exact eq_sub_of_add_eq (by
      calc -H.bracket (H.twist z) (H.bracket x y) + H.bracket (H.twist y) (H.bracket x z)
          = -H.bracket (H.twist z) (H.bracket x y) + H.bracket (H.twist y) (H.bracket x z) +
              (H.bracket (H.twist x) (H.bracket y z) + (-H.bracket (H.twist y) (H.bracket x z)) +
                H.bracket (H.twist z) (H.bracket x y)) := by rw [hj, add_zero]
        _ = H.bracket (H.twist x) (H.bracket y z) := by abel)

@[simp, grind =]
theorem adjoint_twist (H : HomLieAlgebra R L) (x : L) :
    (adjoint H).twist x = H.twist x := by rfl

@[simp, grind =]
theorem adjoint_act (H : HomLieAlgebra R L) (x y : L) :
    (adjoint H).act x y = H.bracket x y := by rfl

theorem adjoint_toHomModule (H : HomLieAlgebra R L) :
    (adjoint H).toHomModule = H.toHomModule := by rfl

/-- The trivial Hom-`H`-module structure on a Hom-module `M` with zero action. -/
def trivial (H : HomLieAlgebra R L) (M : HomModule R V) : HomLieModule H V where
  toHomModule := M
  act := 0
  act_bracket_twist' _ _ _ := by simp

@[simp, grind =]
theorem trivial_twist (H : HomLieAlgebra R L) (M : HomModule R V) (v : V) :
    (trivial H M).twist v = M.twist v := by rfl

@[simp, grind =]
theorem trivial_act (H : HomLieAlgebra R L) (M : HomModule R V) (x : L) (v : V) :
    (trivial H M).act x v = 0 := by rfl

instance instInhabited (H : HomLieAlgebra R L) : Inhabited (HomLieModule H L) :=
  ⟨trivial H (HomModule.id R L)⟩

end Basic

section PullbackAndSubmodule

variable {R : Type u} {L : Type v} {L' : Type w₁} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
variable [AddCommGroup V] [Module R V]

/-- Pull back a `HomLieModule H V` along a Hom-Lie morphism `f : H' → H`. -/
def comap {H' : HomLieAlgebra R L'} {H : HomLieAlgebra R L}
    (f : HomLieHom H' H) (M : HomLieModule H V) : HomLieModule H' V where
  toHomModule := M.toHomModule
  act := M.act.comp f.toLinearMap
  act_bracket_twist' x y v := by
    simp only [LinearMap.comp_apply, HomLieHom.coe_toLinearMap, HomLieHom.map_bracket,
      HomLieHom.map_twist]
    exact M.act_bracket_twist (f x) (f y) v

@[simp, grind =]
theorem comap_twist {H' : HomLieAlgebra R L'} {H : HomLieAlgebra R L}
    (f : HomLieHom H' H) (M : HomLieModule H V) (v : V) :
    (M.comap f).twist v = M.twist v := by rfl

@[simp, grind =]
theorem comap_act {H' : HomLieAlgebra R L'} {H : HomLieAlgebra R L}
    (f : HomLieHom H' H) (M : HomLieModule H V) (x : L') (v : V) :
    (M.comap f).act x v = M.act (f x) v := by rfl

/-- Restrict a Hom-`H`-module `M` to a Hom-Lie subalgebra `S : HomLieSubalgebra H`. -/
def restrictSubalgebra {H : HomLieAlgebra R L} (M : HomLieModule H V)
    (S : HomLieSubalgebra H) : HomLieModule S.toHomLieAlgebra V :=
  M.comap S.incl

@[simp, grind =]
theorem restrictSubalgebra_twist {H : HomLieAlgebra R L} (M : HomLieModule H V)
    (S : HomLieSubalgebra H) (v : V) :
    (M.restrictSubalgebra S).twist v = M.twist v := by rfl

@[simp, grind =]
theorem restrictSubalgebra_act {H : HomLieAlgebra R L} (M : HomLieModule H V)
    (S : HomLieSubalgebra H) (x : S) (v : V) :
    (M.restrictSubalgebra S).act x v = M.act x.1 v := by rfl

/-- Restrict a Hom-`H`-module `M` to an `R`-submodule `U ≤ V` closed under `M.twist` and
`M.act`. -/
def submodule {H : HomLieAlgebra R L} (M : HomLieModule H V) (U : Submodule R V)
    (htw : ∀ ⦃v : V⦄, v ∈ U → M.twist v ∈ U)
    (hact : ∀ (x : L) ⦃v : V⦄, v ∈ U → M.act x v ∈ U) : HomLieModule H U where
  twist :=
    { toFun := fun v ↦ ⟨M.twist v.1, htw v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add M.twist v₁.1 v₂.1)
      map_smul' := fun r v ↦ Subtype.ext (map_smul M.twist r v.1) }
  act :=
    { toFun := fun x ↦
        { toFun := fun v ↦ ⟨M.act x v.1, hact x v.2⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext (M.act_add_right x v₁.1 v₂.1)
          map_smul' := fun r v ↦ Subtype.ext (map_smul (M.act x) r v.1) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun v ↦ Subtype.ext (M.act_add_left x₁ x₂ v.1)
      map_smul' := fun r x ↦ LinearMap.ext fun v ↦
        Subtype.ext (congrArg (fun f ↦ f v.1) (map_smul M.act r x)) }
  act_bracket_twist' x y v := Subtype.ext (M.act_bracket_twist x y v.1)

@[simp, norm_cast]
theorem coe_submodule_twist {H : HomLieAlgebra R L} (M : HomLieModule H V) (U : Submodule R V)
    (htw : ∀ ⦃v : V⦄, v ∈ U → M.twist v ∈ U)
    (hact : ∀ (x : L) ⦃v : V⦄, v ∈ U → M.act x v ∈ U) (v : U) :
    (((M.submodule U htw hact).twist v : U) : V) = M.twist v := by rfl

@[simp, norm_cast]
theorem coe_submodule_act {H : HomLieAlgebra R L} (M : HomLieModule H V) (U : Submodule R V)
    (htw : ∀ ⦃v : V⦄, v ∈ U → M.twist v ∈ U)
    (hact : ∀ (x : L) ⦃v : V⦄, v ∈ U → M.act x v ∈ U) (x : L) (v : U) :
    (((M.submodule U htw hact).act x v : U) : V) = M.act x v := by rfl

/-- Restrict a Hom-`H`-module `M` simultaneously to a subalgebra `S ≤ H` and an `S`-invariant
submodule `U ≤ V`. -/
def restrictSubalgebraSubmodule {H : HomLieAlgebra R L} (M : HomLieModule H V)
    (S : HomLieSubalgebra H) (U : Submodule R V)
    (htw : ∀ ⦃v : V⦄, v ∈ U → M.twist v ∈ U)
    (hact : ∀ x ∈ S, ∀ ⦃v : V⦄, v ∈ U → M.act x v ∈ U) :
    HomLieModule S.toHomLieAlgebra U :=
  (M.restrictSubalgebra S).submodule U htw fun x _ hv ↦ hact x.1 x.2 hv

@[simp, norm_cast]
theorem coe_restrictSubalgebraSubmodule_twist {H : HomLieAlgebra R L} (M : HomLieModule H V)
    (S : HomLieSubalgebra H) (U : Submodule R V)
    (htw : ∀ ⦃v : V⦄, v ∈ U → M.twist v ∈ U)
    (hact : ∀ x ∈ S, ∀ ⦃v : V⦄, v ∈ U → M.act x v ∈ U) (v : U) :
    (((M.restrictSubalgebraSubmodule S U htw hact).twist v : U) : V) = M.twist v := by rfl

@[simp, norm_cast]
theorem coe_restrictSubalgebraSubmodule_act {H : HomLieAlgebra R L} (M : HomLieModule H V)
    (S : HomLieSubalgebra H) (U : Submodule R V)
    (htw : ∀ ⦃v : V⦄, v ∈ U → M.twist v ∈ U)
    (hact : ∀ x ∈ S, ∀ ⦃v : V⦄, v ∈ U → M.act x v ∈ U) (x : S) (v : U) :
    (((M.restrictSubalgebraSubmodule S U htw hact).act x v : U) : V) = M.act x.1 v := by rfl

end PullbackAndSubmodule

end HomLieModule

/-! ### 2. Morphisms and Equivalences of Hom-Lie Modules -/

/-- A morphism of Hom-`H`-modules `f : M₁ → M₂` is a Hom-module morphism preserving the
`H`-action: `f (x · v) = x · f v` for all `x : L`, `v : V₁`. -/
structure HomLieModuleHom {R : Type u} {L : Type v} {V₁ : Type w} {V₂ : Type w₁}
    [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    {H : HomLieAlgebra R L} (M₁ : HomLieModule H V₁) (M₂ : HomLieModule H V₂) extends
    HomModuleHom M₁.toHomModule M₂.toHomModule where
  /-- Equivariance with respect to the Hom-Lie action. -/
  map_act' : ∀ (x : L) (v : V₁), toLinearMap (M₁.act x v) = M₂.act x (toLinearMap v)

namespace HomLieModuleHom

section Basic

variable {R : Type u} {L : Type v} {V₁ : Type w} {V₂ : Type w₁} {V₃ : Type w₂}
variable [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃]
variable {H : HomLieAlgebra R L}
variable {M₁ : HomLieModule H V₁} {M₂ : HomLieModule H V₂} {M₃ : HomLieModule H V₃}

instance instFunLike : FunLike (HomLieModuleHom M₁ M₂) V₁ V₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

instance instLinearMapClass : LinearMapClass (HomLieModuleHom M₁ M₂) R V₁ V₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[ext]
theorem ext {f g : HomLieModuleHom M₁ M₂} (h : ∀ v : V₁, f v = g v) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_toHomModuleHom (f : HomLieModuleHom M₁ M₂) (v : V₁) :
    f.toHomModuleHom v = f v := by rfl

@[grind =]
theorem coe_toLinearMap (f : HomLieModuleHom M₁ M₂) (v : V₁) :
    f.toLinearMap v = f v := by rfl

@[simp, grind =]
theorem map_twist (f : HomLieModuleHom M₁ M₂) (v : V₁) :
    f (M₁.twist v) = M₂.twist (f v) :=
  f.map_twist' v

@[simp, grind =]
theorem map_act (f : HomLieModuleHom M₁ M₂) (x : L) (v : V₁) :
    f (M₁.act x v) = M₂.act x (f v) :=
  f.map_act' x v

instance instZero : Zero (HomLieModuleHom M₁ M₂) where
  zero :=
    { toLinearMap := 0
      map_twist' := fun _ ↦ by simp
      map_act' := fun _ _ ↦ by simp }

@[simp, grind =]
theorem zero_apply (v : V₁) : (0 : HomLieModuleHom M₁ M₂) v = 0 := by rfl

instance instInhabited : Inhabited (HomLieModuleHom M₁ M₂) := ⟨0⟩

instance instAdd : Add (HomLieModuleHom M₁ M₂) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_twist' := fun v ↦ by simp
      map_act' := fun x v ↦ by simp }

@[simp, grind =]
theorem add_apply (f g : HomLieModuleHom M₁ M₂) (v : V₁) : (f + g) v = f v + g v := by rfl

instance instNeg : Neg (HomLieModuleHom M₁ M₂) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_twist' := fun v ↦ by simp
      map_act' := fun x v ↦ by simp }

@[simp, grind =]
theorem neg_apply (f : HomLieModuleHom M₁ M₂) (v : V₁) : (-f) v = -f v := by rfl

instance instSub : Sub (HomLieModuleHom M₁ M₂) where
  sub f g :=
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_twist' := fun v ↦ by simp
      map_act' := fun x v ↦ by simp }

@[simp, grind =]
theorem sub_apply (f g : HomLieModuleHom M₁ M₂) (v : V₁) : (f - g) v = f v - g v := by rfl

instance instSMul : SMul R (HomLieModuleHom M₁ M₂) where
  smul r f :=
    { toLinearMap := r • f.toLinearMap
      map_twist' := fun v ↦ by simp
      map_act' := fun x v ↦ by simp }

@[simp, grind =]
theorem smul_apply (r : R) (f : HomLieModuleHom M₁ M₂) (v : V₁) :
    (r • f) v = r • f v := by rfl

instance instAddCommGroup : AddCommGroup (HomLieModuleHom M₁ M₂) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

instance instModule : Module R (HomLieModuleHom M₁ M₂) where
  one_smul _ := ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul _ _

/-- Identity morphism of Hom-`H`-modules. -/
def id (M : HomLieModule H V₁) : HomLieModuleHom M M where
  toHomModuleHom := HomModuleHom.id M.toHomModule
  map_act' _ _ := rfl

@[simp, grind =]
theorem id_apply (M : HomLieModule H V₁) (v : V₁) : HomLieModuleHom.id M v = v := by rfl

/-- Composition of morphisms of Hom-`H`-modules. -/
def comp (g : HomLieModuleHom M₂ M₃) (f : HomLieModuleHom M₁ M₂) : HomLieModuleHom M₁ M₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_act' x v := by change g (f (M₁.act x v)) = _; simp

@[simp, grind =]
theorem comp_apply (g : HomLieModuleHom M₂ M₃) (f : HomLieModuleHom M₁ M₂) (v : V₁) :
    (g.comp f) v = g (f v) := by rfl

@[simp]
theorem id_comp (f : HomLieModuleHom M₁ M₂) : (HomLieModuleHom.id M₂).comp f = f := by
  ext; rfl

@[simp]
theorem comp_id (f : HomLieModuleHom M₁ M₂) : f.comp (HomLieModuleHom.id M₁) = f := by
  ext; rfl

end Basic

end HomLieModuleHom

/-- An equivalence (isomorphism) of Hom-`H`-modules. -/
structure HomLieModuleEquiv {R : Type u} {L : Type v} {V₁ : Type w} {V₂ : Type w₁}
    [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    {H : HomLieAlgebra R L} (M₁ : HomLieModule H V₁) (M₂ : HomLieModule H V₂) extends
    HomModuleEquiv M₁.toHomModule M₂.toHomModule where
  /-- Equivariance with respect to the Hom-Lie action. -/
  map_act' : ∀ (x : L) (v : V₁), toLinearEquiv (M₁.act x v) = M₂.act x (toLinearEquiv v)

namespace HomLieModuleEquiv

section Basic

variable {R : Type u} {L : Type v} {V₁ : Type w} {V₂ : Type w₁} {V₃ : Type w₂}
variable [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃]
variable {H : HomLieAlgebra R L}
variable {M₁ : HomLieModule H V₁} {M₂ : HomLieModule H V₂} {M₃ : HomLieModule H V₃}

instance instEquivLike : EquivLike (HomLieModuleEquiv M₁ M₂) V₁ V₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact HomModuleEquiv.ext (LinearEquiv.ext (congrFun h))

instance instLinearEquivClass : LinearEquivClass (HomLieModuleEquiv M₁ M₂) R V₁ V₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[ext]
theorem ext {e₁ e₂ : HomLieModuleEquiv M₁ M₂} (h : ∀ v : V₁, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem coe_toLinearEquiv (e : HomLieModuleEquiv M₁ M₂) (v : V₁) :
    e.toLinearEquiv v = e v := by rfl

@[simp, grind =]
theorem map_twist (e : HomLieModuleEquiv M₁ M₂) (v : V₁) :
    e (M₁.twist v) = M₂.twist (e v) :=
  e.map_twist' v

@[simp, grind =]
theorem map_act (e : HomLieModuleEquiv M₁ M₂) (x : L) (v : V₁) :
    e (M₁.act x v) = M₂.act x (e v) :=
  e.map_act' x v

/-- Underlying `HomLieModuleHom` of a `HomLieModuleEquiv`. -/
def toHomLieModuleHom (e : HomLieModuleEquiv M₁ M₂) : HomLieModuleHom M₁ M₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_twist' := e.map_twist'
  map_act' := e.map_act'

@[simp, grind =]
theorem toHomLieModuleHom_apply (e : HomLieModuleEquiv M₁ M₂) (v : V₁) :
    e.toHomLieModuleHom v = e v := by rfl

/-- Identity equivalence of Hom-`H`-modules. -/
@[refl]
def refl (M : HomLieModule H V₁) : HomLieModuleEquiv M M where
  toLinearEquiv := LinearEquiv.refl R V₁
  map_twist' _ := rfl
  map_act' _ _ := rfl

@[simp, grind =]
theorem refl_apply (M : HomLieModule H V₁) (v : V₁) : HomLieModuleEquiv.refl M v = v := by rfl

instance instInhabited (M : HomLieModule H V₁) : Inhabited (HomLieModuleEquiv M M) :=
  ⟨HomLieModuleEquiv.refl M⟩

/-- Inverse of a Hom-`H`-module equivalence. -/
@[symm]
def symm (e : HomLieModuleEquiv M₁ M₂) : HomLieModuleEquiv M₂ M₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_act' x v := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (M₂.act x v)) =
      e (M₁.act x (e.toLinearEquiv.symm v))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_act]
    simp only [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply])

@[simp, grind =]
theorem symm_apply_apply (e : HomLieModuleEquiv M₁ M₂) (v : V₁) : e.symm (e v) = v :=
  e.toLinearEquiv.symm_apply_apply v

@[simp, grind =]
theorem apply_symm_apply (e : HomLieModuleEquiv M₁ M₂) (v : V₂) : e (e.symm v) = v :=
  e.toLinearEquiv.apply_symm_apply v

/-- Composition of Hom-`H`-module equivalences. -/
@[trans]
def trans (e₁ : HomLieModuleEquiv M₁ M₂) (e₂ : HomLieModuleEquiv M₂ M₃) :
    HomLieModuleEquiv M₁ M₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' v := by change e₂ (e₁ (M₁.twist v)) = _; simp
  map_act' x v := by change e₂ (e₁ (M₁.act x v)) = _; simp

@[simp, grind =]
theorem trans_apply (e₁ : HomLieModuleEquiv M₁ M₂) (e₂ : HomLieModuleEquiv M₂ M₃) (v : V₁) :
    (e₁.trans e₂) v = e₂ (e₁ v) := by rfl

end Basic

end HomLieModuleEquiv

/-! ### 3. Graded Hom-Lie Algebras and Graded Hom-Lie Modules -/

namespace HomLieAlgebra

open DirectSum

/-- A `G`-grading on a Hom-Lie algebra `H = (L, [·, ·], α)` equipped with an internal direct sum
decomposition `ℒ : G → Submodule R L` requires `H.twist (ℒ g) ⊆ ℒ g` and
`H.bracket (ℒ g) (ℒ h) ⊆ ℒ (g + h)` for all `g, h : G`. -/
class IsGraded {R : Type u} {L : Type v} {G : Type uG} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommMonoid G] [DecidableEq G]
    (H : HomLieAlgebra R L) (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ] : Prop where
  /-- `H.twist` preserves every homogeneous component. -/
  twist_mem' : ∀ ⦃g : G⦄ ⦃x : L⦄, x ∈ ℒ g → H.twist x ∈ ℒ g
  /-- `H.bracket` respects the `G`-grading. -/
  bracket_mem' : ∀ ⦃g h : G⦄ ⦃x y : L⦄, x ∈ ℒ g → y ∈ ℒ h → H.bracket x y ∈ ℒ (g + h)

namespace IsGraded

variable {R : Type u} {L : Type v} {G : Type uG} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommMonoid G] [DecidableEq G]
variable {H : HomLieAlgebra R L} (ℒ : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [IsGraded H ℒ]

theorem twist_mem {g : G} {x : L} (hx : x ∈ ℒ g) : H.twist x ∈ ℒ g :=
  twist_mem' hx

theorem bracket_mem {g h : G} {x y : L} (hx : x ∈ ℒ g) (hy : y ∈ ℒ h) :
    H.bracket x y ∈ ℒ (g + h) :=
  bracket_mem' hx hy

/-- The degree-`0` component `ℒ 0` of a `G`-graded Hom-Lie algebra as a `HomLieSubalgebra`. -/
def zeroSubalgebra : HomLieSubalgebra H where
  toSubmodule := ℒ 0
  twist_mem' hx := twist_mem ℒ hx
  bracket_mem' hx hy := show H.bracket _ _ ∈ ℒ 0 by
    simpa only [add_zero] using bracket_mem ℒ hx hy

@[simp]
theorem zeroSubalgebra_toSubmodule :
    (zeroSubalgebra ℒ (H := H)).toSubmodule = ℒ 0 := by rfl

@[simp]
theorem mem_zeroSubalgebra {x : L} : x ∈ zeroSubalgebra ℒ (H := H) ↔ x ∈ ℒ 0 := by rfl

end IsGraded

end HomLieAlgebra

namespace HomLieModule

/-- A `G`-grading on a Hom-`H`-module `(M, ρ, β)` over a `G`-graded Hom-Lie algebra `(H, ℒ)`
with internal direct sum decomposition `𝒱 : G → Submodule R V` requires `M.twist (𝒱 g) ⊆ 𝒱 g`
and `M.act (ℒ g) (𝒱 h) ⊆ 𝒱 (g + h)` for all `g, h : G`. -/
class IsGraded {R : Type u} {L : Type v} {V : Type w} {G : Type uG} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    [AddCommMonoid G] [DecidableEq G]
    {H : HomLieAlgebra R L} (M : HomLieModule H V)
    (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition 𝒱] : Prop where
  /-- `M.twist` preserves every homogeneous component. -/
  twist_mem' : ∀ ⦃g : G⦄ ⦃v : V⦄, v ∈ 𝒱 g → M.twist v ∈ 𝒱 g
  /-- `M.act` respects the `G`-grading. -/
  act_mem' : ∀ ⦃g h : G⦄ ⦃x : L⦄ ⦃v : V⦄, x ∈ ℒ g → v ∈ 𝒱 h → M.act x v ∈ 𝒱 (g + h)

namespace IsGraded

variable {R : Type u} {L : Type v} {V : Type w} {G : Type uG} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
variable [AddCommMonoid G] [DecidableEq G]
variable {H : HomLieAlgebra R L} (M : HomLieModule H V)
variable (ℒ : G → Submodule R L) (𝒱 : G → Submodule R V)
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition 𝒱]

theorem twist_mem [M.IsGraded ℒ 𝒱] {g : G} {v : V} (hv : v ∈ 𝒱 g) : M.twist v ∈ 𝒱 g :=
  twist_mem' (M := M) (ℒ := ℒ) hv

theorem act_mem [M.IsGraded ℒ 𝒱] {g h : G} {x : L} {v : V} (hx : x ∈ ℒ g) (hv : v ∈ 𝒱 h) :
    M.act x v ∈ 𝒱 (g + h) :=
  act_mem' (M := M) hx hv

/-- Any `G`-graded Hom-Lie algebra's adjoint module is a `G`-graded Hom-`H`-module. -/
instance instAdjoint [_root_.HomLieAlgebra.IsGraded H ℒ] :
    (HomLieModule.adjoint H).IsGraded ℒ ℒ where
  twist_mem' _ _ hx := _root_.HomLieAlgebra.IsGraded.twist_mem ℒ hx
  act_mem' _ _ _ _ hx hy := _root_.HomLieAlgebra.IsGraded.bracket_mem ℒ hx hy

/-- Each homogeneous piece `𝒱 g` of a `G`-graded Hom-`H`-module is a Hom-`ℒ₀`-module. -/
def componentModule [_root_.HomLieAlgebra.IsGraded H ℒ] [M.IsGraded ℒ 𝒱] (g : G) :
    HomLieModule (_root_.HomLieAlgebra.IsGraded.zeroSubalgebra ℒ (H := H)).toHomLieAlgebra
      (𝒱 g) :=
  M.restrictSubalgebraSubmodule (_root_.HomLieAlgebra.IsGraded.zeroSubalgebra ℒ (H := H)) (𝒱 g)
    (fun _ hv ↦ twist_mem M ℒ 𝒱 hv)
    (fun x hx _ hv ↦ by
      rw [_root_.HomLieAlgebra.IsGraded.mem_zeroSubalgebra] at hx
      simpa only [zero_add] using act_mem M ℒ 𝒱 hx hv)

@[simp, norm_cast]
theorem coe_componentModule_twist [_root_.HomLieAlgebra.IsGraded H ℒ] [M.IsGraded ℒ 𝒱]
    (g : G) (v : 𝒱 g) :
    (((componentModule M ℒ 𝒱 g).twist v : 𝒱 g) : V) = M.twist v := by rfl

@[simp, norm_cast]
theorem coe_componentModule_act [_root_.HomLieAlgebra.IsGraded H ℒ] [M.IsGraded ℒ 𝒱] (g : G)
    (x : _root_.HomLieAlgebra.IsGraded.zeroSubalgebra ℒ (H := H)) (v : 𝒱 g) :
    (((componentModule M ℒ 𝒱 g).act x v : 𝒱 g) : V) = M.act x.1 v := by rfl

end IsGraded

end HomLieModule
