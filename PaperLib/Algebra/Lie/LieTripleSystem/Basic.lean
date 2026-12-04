module

public import PaperLib.Algebra.Lie.YangBaxter
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Lie Triple Systems, Representations, Actions, Semidirect Products, and Base Change

Foundational theory of Lie triple systems over arbitrary commutative rings `R` (without
characteristic or finite-dimensionality restrictions), building on `LinearMap.IsLieTripleSystem`
from `PaperLib.Algebra.Lie.YangBaxter`:

1. **Morphisms, equivalences, subsystems, center, and derived algebra**: `PaperLib.LieTripleHom`,
   `PaperLib.LieTripleEquiv`, `PaperLib.LieTripleSubalgebra`, `PaperLib.LinearMap.tripleCenter`,
   `PaperLib.LinearMap.tripleDerived`, and equivalence transfer
   `PaperLib.LinearMap.isLieTripleSystem_of_linearEquiv`.
2. **Representations and actions**: `PaperLib.LinearMap.tripleStructureOp`
   (`D(a, b) = θ b a - θ a b`), `PaperLib.LinearMap.IsTripleRep`, adjoint representation
   `PaperLib.LinearMap.tripleAdjointRep`, zero representation
   `PaperLib.LinearMap.zeroTripleRep`, and `PaperLib.LinearMap.IsTripleAction` (including the
   adjoint action when `tripleDerived b ≤ tripleCenter b` and actions on abelian targets).
3. **Semidirect products and scalar base change**: `PaperLib.LinearMap.tripleSemidirect`
   (`L ⋉[θ, wt] L'`), `PaperLib.LinearMap.isLieTripleSystem_tripleSemidirect`,
   `PaperLib.LinearMap.baseChangeBilin`, `PaperLib.LinearMap.baseChangeTrilin`, and preservation
   of Lie triple systems and actions under base change `S ⊗[R] L`.
4. **Non-vacuity and separation witnesses**: `PaperLib.LinearMap.heisenbergTriple` on `Fin 3 → R`,
   proving `IsLieTripleSystem`, `tripleDerived ≤ tripleCenter`, adjoint action, and nontriviality
   over any nontrivial commutative ring.

## Main definitions

- `PaperLib.LieTripleHom`, `PaperLib.LieTripleEquiv`, `PaperLib.LieTripleSubalgebra`
- `PaperLib.LinearMap.conjTrilinear`, `PaperLib.LinearMap.tripleCenter`,
  `PaperLib.LinearMap.tripleDerived`, `PaperLib.LinearMap.tripleStructureOp`
- `PaperLib.LinearMap.IsTripleRep`, `PaperLib.LinearMap.tripleAdjointRep`,
  `PaperLib.LinearMap.zeroTripleRep`, `PaperLib.LinearMap.IsTripleAction`
- `PaperLib.LinearMap.tripleSemidirect`, `PaperLib.LinearMap.baseChangeBilin`,
  `PaperLib.LinearMap.baseChangeTrilin`, `PaperLib.LinearMap.baseChangeAction`,
  `PaperLib.LinearMap.heisenbergTriple`

## Main results

- `PaperLib.LieTripleSubalgebra.isLieTripleSystem`,
  `PaperLib.LinearMap.isLieTripleSystem_of_linearEquiv`
- `PaperLib.LinearMap.IsLieTripleSystem.isTripleRep_tripleAdjointRep`,
  `PaperLib.LinearMap.IsLieTripleSystem.isTripleAction_tripleAdjointRep`
- `PaperLib.LinearMap.isLieTripleSystem_tripleSemidirect`
- `PaperLib.LinearMap.isLieTripleSystem_baseChangeTrilin`,
  `PaperLib.LinearMap.isTripleAction_baseChangeAction`
- `PaperLib.LinearMap.isLieTripleSystem_heisenbergTriple`

## References

- N. Jacobson, *Lie and Jordan Triple Systems*, Amer. J. Math. 71 (1949), 149–170.
  DOI: 10.2307/2372102.
- W. G. Lister, *A Structure Theory of Lie Triple Systems*, Trans. Amer. Math. Soc. 72 (1952),
  217–242. DOI: 10.1090/s0002-9947-1952-0045702-9.
- K. Yamaguti, *On the Lie Triple System and its Generalization*, J. Sci. Hiroshima Univ. Ser. A
  21 (1958), 155–160. DOI: 10.32917/hmj/1555639527.
- B. Harris, *Cohomology of Lie Triple Systems and Lie Algebras With Involution*,
  Trans. Amer. Math. Soc. 98 (1961), 148–162. DOI: 10.1090/s0002-9947-1961-0120313-0.
-/

public section

namespace PaperLib

open scoped TensorProduct

/-! ### Part 1: Morphisms, Equivalences, Subalgebras, Center, and Derived Subalgebra -/

section MorphismsAndSubalgebras

variable {R L₁ L₂ L₃ : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁]
variable [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]

/-- A morphism of Lie triple systems `(L₁, b₁) → (L₂, b₂)` is an `R`-linear map preserving the
ternary bracket. -/
structure LieTripleHom
    (b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁)
    (b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂ →ₗ[R] L₂) extends L₁ →ₗ[R] L₂ where
  /-- Preservation of the ternary bracket. -/
  map_triple' : ∀ x y z : L₁, toFun (b₁ x y z) = b₂ (toFun x) (toFun y) (toFun z)

namespace LieTripleHom

variable {b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁}
variable {b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂ →ₗ[R] L₂}
variable {b₃ : L₃ →ₗ[R] L₃ →ₗ[R] L₃ →ₗ[R] L₃}

instance : FunLike (LieTripleHom b₁ b₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

instance : LinearMapClass (LieTripleHom b₁ b₂) R L₁ L₂ where
  map_add f := f.toLinearMap.map_add'
  map_smulₛₗ f := f.toLinearMap.map_smul'

@[ext]
theorem ext {f g : LieTripleHom b₁ b₂} (h : ∀ x : L₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_toLinearMap (f : LieTripleHom b₁ b₂) : ⇑f.toLinearMap = f := rfl

@[simp, grind =]
theorem map_triple (f : LieTripleHom b₁ b₂) (x y z : L₁) :
    f (b₁ x y z) = b₂ (f x) (f y) (f z) :=
  f.map_triple' x y z

/-- The identity morphism of a Lie triple system. -/
@[expose] def id (b : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁) : LieTripleHom b b where
  toLinearMap := LinearMap.id
  map_triple' _ _ _ := rfl

@[simp, grind =]
theorem id_apply (b : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁) (x : L₁) : id b x = x := rfl

/-- Composition of morphisms of Lie triple systems. -/
@[expose] def comp (g : LieTripleHom b₂ b₃) (f : LieTripleHom b₁ b₂) : LieTripleHom b₁ b₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_triple' x y z := by simp

@[simp, grind =]
theorem comp_apply (g : LieTripleHom b₂ b₃) (f : LieTripleHom b₁ b₂) (x : L₁) :
    g.comp f x = g (f x) := rfl

end LieTripleHom

/-- An isomorphism of Lie triple systems `(L₁, b₁) ≃ (L₂, b₂)`. -/
structure LieTripleEquiv
    (b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁)
    (b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂ →ₗ[R] L₂) extends L₁ ≃ₗ[R] L₂ where
  /-- Preservation of the ternary bracket. -/
  map_triple' : ∀ x y z : L₁, toFun (b₁ x y z) = b₂ (toFun x) (toFun y) (toFun z)

namespace LieTripleEquiv

variable {b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁}
variable {b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂ →ₗ[R] L₂}
variable {b₃ : L₃ →ₗ[R] L₃ →ₗ[R] L₃ →ₗ[R] L₃}

instance : EquivLike (LieTripleEquiv b₁ b₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr 1
    exact DFunLike.coe_injective h₁

instance : LinearEquivClass (LieTripleEquiv b₁ b₂) R L₁ L₂ where
  map_add e := e.toLinearEquiv.map_add'
  map_smulₛₗ e := e.toLinearEquiv.map_smul'

@[ext]
theorem ext {e₁ e₂ : LieTripleEquiv b₁ b₂} (h : ∀ x : L₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem coe_toLinearEquiv (e : LieTripleEquiv b₁ b₂) : ⇑e.toLinearEquiv = e := rfl

@[simp, grind =]
theorem map_triple (e : LieTripleEquiv b₁ b₂) (x y z : L₁) :
    e (b₁ x y z) = b₂ (e x) (e y) (e z) :=
  e.map_triple' x y z

@[simp, grind =]
theorem apply_symm_apply (e : LieTripleEquiv b₁ b₂) (y : L₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : LieTripleEquiv b₁ b₂) (x : L₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- View a `LieTripleEquiv` as a `LieTripleHom`. -/
@[expose] def toLieTripleHom (e : LieTripleEquiv b₁ b₂) : LieTripleHom b₁ b₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_triple' := e.map_triple'

@[simp, grind =]
theorem coe_toLieTripleHom (e : LieTripleEquiv b₁ b₂) : ⇑e.toLieTripleHom = e := rfl

/-- The identity isomorphism of a Lie triple system. -/
@[expose] def refl (b : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁) : LieTripleEquiv b b where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_triple' _ _ _ := rfl

@[simp, grind =]
theorem refl_apply (b : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁) (x : L₁) : refl b x = x := rfl

/-- Inverse of a Lie triple system isomorphism. -/
@[expose] def symm (e : LieTripleEquiv b₁ b₂) : LieTripleEquiv b₂ b₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_triple' x y z := by
    apply e.toLinearEquiv.injective
    simp

@[simp, grind =]
theorem symm_symm (e : LieTripleEquiv b₁ b₂) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- Composition of Lie triple system isomorphisms. -/
@[expose] def trans (e₁ : LieTripleEquiv b₁ b₂) (e₂ : LieTripleEquiv b₂ b₃) :
    LieTripleEquiv b₁ b₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_triple' x y z := by simp

@[simp, grind =]
theorem trans_apply (e₁ : LieTripleEquiv b₁ b₂) (e₂ : LieTripleEquiv b₂ b₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end LieTripleEquiv

end MorphismsAndSubalgebras

section SubalgebrasAndInvariants

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A subsystem (Lie triple subalgebra) of `(L, b)` is an `R`-submodule closed under `b`. -/
@[ext]
structure LieTripleSubalgebra (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) where
  /-- Underlying `R`-submodule. -/
  carrier : Submodule R L
  /-- Closure under the ternary bracket. -/
  triple_mem' : ∀ {x y z : L}, x ∈ carrier → y ∈ carrier → z ∈ carrier → b x y z ∈ carrier

namespace LieTripleSubalgebra

variable {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}

instance : SetLike (LieTripleSubalgebra b) L where
  coe S := S.carrier
  coe_injective S T h := by
    cases S
    cases T
    congr 1
    exact SetLike.coe_injective h

instance : AddSubgroupClass (LieTripleSubalgebra b) L where
  zero_mem S := S.carrier.zero_mem
  add_mem {S _ _} hx hy := S.carrier.add_mem hx hy
  neg_mem {S _} hx := S.carrier.neg_mem hx

instance : SMulMemClass (LieTripleSubalgebra b) R L where
  smul_mem {S r _} hx := S.carrier.smul_mem r hx

@[simp, grind =]
theorem mem_carrier {S : LieTripleSubalgebra b} {x : L} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

theorem triple_mem (S : LieTripleSubalgebra b) {x y z : L} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) : b x y z ∈ S :=
  S.triple_mem' hx hy hz

/-- Induced `R`-trilinear bracket on a `LieTripleSubalgebra`. -/
def bracket (S : LieTripleSubalgebra b) : S →ₗ[R] S →ₗ[R] S →ₗ[R] S :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦ ⟨b x.1 y.1 z.1, S.triple_mem x.2 y.2 z.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))

@[simp, grind =]
theorem coe_bracket_apply (S : LieTripleSubalgebra b) (x y z : S) :
    (S.bracket x y z : L) = b x.1 y.1 z.1 := by rfl

/-- Inclusion of a `LieTripleSubalgebra` into the ambient Lie triple system. -/
@[expose] def subtype (S : LieTripleSubalgebra b) : LieTripleHom S.bracket b where
  toLinearMap := Submodule.subtype S.carrier
  map_triple' x y z := S.coe_bracket_apply x y z

@[simp, grind =]
theorem coe_subtype (S : LieTripleSubalgebra b) (x : S) : (S.subtype x : L) = x := rfl

/-- A subsystem of a Lie triple system is itself a Lie triple system. -/
theorem isLieTripleSystem (S : LieTripleSubalgebra b) (hb : LinearMap.IsLieTripleSystem b) :
    LinearMap.IsLieTripleSystem S.bracket := by
  have hb0 := (LinearMap.isLieTripleSystem_iff b).mp hb
  rw [LinearMap.isLieTripleSystem_iff]
  refine ⟨fun x z ↦ Subtype.ext (hb0.1 x.1 z.1), fun x y z ↦ Subtype.ext (hb0.2.1 x.1 y.1 z.1),
    fun u v x y z ↦ Subtype.ext (hb0.2.2 u.1 v.1 x.1 y.1 z.1)⟩

end LieTripleSubalgebra

namespace LinearMap

open _root_.LinearMap (IsLieTripleSystem isLieTripleSystem_iff)

/-- Transport an `R`-trilinear bracket along an `R`-linear equivalence `L₁ ≃ₗ[R] L₂`. -/
def conjTrilinear {L₁ L₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (b : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁) (e : L₁ ≃ₗ[R] L₂) :
    L₂ →ₗ[R] L₂ →ₗ[R] L₂ →ₗ[R] L₂ :=
  LinearMap.mk₂ R
    (fun x y ↦ e.toLinearMap ∘ₗ b (e.symm x) (e.symm y) ∘ₗ e.symm.toLinearMap)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

@[simp, grind =]
theorem conjTrilinear_apply {L₁ L₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (b : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁) (e : L₁ ≃ₗ[R] L₂) (x y z : L₂) :
    conjTrilinear b e x y z = e (b (e.symm x) (e.symm y) (e.symm z)) := by rfl

/-- Transporting a Lie triple system bracket along an `R`-linear equivalence yields a Lie triple
system. -/
theorem isLieTripleSystem_of_linearEquiv {L₁ L₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    {b : L₁ →ₗ[R] L₁ →ₗ[R] L₁ →ₗ[R] L₁} (hb : IsLieTripleSystem b) (e : L₁ ≃ₗ[R] L₂) :
    IsLieTripleSystem (conjTrilinear b e) := by
  have hb0 := (isLieTripleSystem_iff b).mp hb
  rw [isLieTripleSystem_iff]
  refine ⟨fun x z ↦ by simp [hb0.1], fun x y z ↦ ?_, fun u v x y z ↦ ?_⟩
  · simp only [conjTrilinear_apply, ← map_add, hb0.2.1, map_zero]
  · rw [conjTrilinear_apply, conjTrilinear_apply, LinearEquiv.symm_apply_apply, hb0.2.2,
      map_add, map_add]
    simp only [conjTrilinear_apply, LinearEquiv.symm_apply_apply]

/-- The center `C(L) = {x ∈ L | ∀ y z, b x y z = 0}` of a Lie triple system. -/
def tripleCenter (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) : Submodule R L where
  carrier := {x : L | ∀ y z : L, b x y z = 0}
  zero_mem' y z := by simp
  add_mem' hx hy y z := by simp [hx y z, hy y z]
  smul_mem' r x hx y z := by simp [hx y z]

@[grind =]
theorem mem_tripleCenter_iff (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) (x : L) :
    x ∈ tripleCenter b ↔ ∀ y z : L, b x y z = 0 := Iff.rfl

/-- Central elements annihilate the second bracket argument. -/
theorem tripleCenter_mid {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hb : IsLieTripleSystem b)
    {y : L} (hy : y ∈ tripleCenter b) (x z : L) : b x y z = 0 := by
  rw [hb.swap_left, hy x z, neg_zero]

/-- Central elements annihilate the third bracket argument. -/
theorem tripleCenter_right {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hb : IsLieTripleSystem b)
    {z : L} (hz : z ∈ tripleCenter b) (x y : L) : b x y z = 0 := by
  have h := (isLieTripleSystem_iff b).mp hb |>.2.1 x y z
  rw [hz x y, hb.swap_left z y x, hz y x, neg_zero, add_zero, add_zero] at h
  exact h

/-- The center `C(L)` as a subsystem of `(L, b)`. -/
def tripleCenterSubalgebra (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) : LieTripleSubalgebra b where
  carrier := tripleCenter b
  triple_mem' hx _ _ y z := by simp [hx _ _]

/-- The derived submodule `L¹ = span_R {b x y z | x, y, z ∈ L}` of a Lie triple system. -/
def tripleDerived (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) : Submodule R L :=
  Submodule.span R {w : L | ∃ x y z : L, b x y z = w}

theorem triple_mem_tripleDerived (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) (x y z : L) :
    b x y z ∈ tripleDerived b :=
  Submodule.subset_span ⟨x, y, z, rfl⟩

theorem tripleDerived_le_iff (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) (N : Submodule R L) :
    tripleDerived b ≤ N ↔ ∀ x y z : L, b x y z ∈ N := by
  rw [tripleDerived, Submodule.span_le]
  exact ⟨fun h x y z ↦ h ⟨x, y, z, rfl⟩, fun h _ ⟨x, y, z, hw⟩ ↦ hw ▸ h x y z⟩

/-- The derived subsystem `L¹` as a `LieTripleSubalgebra`. -/
def tripleDerivedSubalgebra (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) : LieTripleSubalgebra b where
  carrier := tripleDerived b
  triple_mem' _ _ _ := triple_mem_tripleDerived b _ _ _

end LinearMap

end SubalgebrasAndInvariants

/-! ### Part 2: Representations, Structure Operators, Adjoint Representation, and Actions -/

namespace LinearMap

open _root_.LinearMap (IsLieTripleSystem isLieTripleSystem_iff)

section Representations

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]

/-- Structure endomorphism `D(a, b) = θ b a - θ a b` associated to `θ : L →ₗ[R] L →ₗ[R] End R V`. -/
def tripleStructureOp (θ : L →ₗ[R] L →ₗ[R] Module.End R V) :
    L →ₗ[R] L →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun a b ↦ θ b a - θ a b)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])

@[simp, grind =]
theorem tripleStructureOp_apply (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a b : L) :
    tripleStructureOp θ a b = θ b a - θ a b := by rfl

@[grind =]
theorem tripleStructureOp_self (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a : L) :
    tripleStructureOp θ a a = 0 := sub_self _

theorem tripleStructureOp_swap (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a b : L) :
    tripleStructureOp θ b a = -tripleStructureOp θ a b := by
  simp [neg_sub]

/-- A bilinear map `θ : L →ₗ[R] L →ₗ[R] Module.End R V` is a *representation* of `(L, b)` on `V`
if it satisfies Yamaguti's two module identities. -/
class IsTripleRep (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) : Prop where
  /-- First Yamaguti module identity. -/
  rep_assoc (a b_1 c d : L) :
    θ c d ∘ₗ θ a b_1 - θ b_1 d ∘ₗ θ a c - θ a (b b_1 c d) +
      tripleStructureOp θ b_1 c ∘ₗ θ a d = 0
  /-- Second Yamaguti module identity. -/
  rep_deriv (a b_1 c d : L) :
    θ c d ∘ₗ tripleStructureOp θ a b_1 - tripleStructureOp θ a b_1 ∘ₗ θ c d +
      θ (b a b_1 c) d + θ c (b a b_1 d) = 0

theorem isTripleRep_def (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) :
    IsTripleRep b θ ↔
      (∀ a b_1 c d : L,
        θ c d ∘ₗ θ a b_1 - θ b_1 d ∘ₗ θ a c - θ a (b b_1 c d) +
          tripleStructureOp θ b_1 c ∘ₗ θ a d = 0) ∧
      (∀ a b_1 c d : L,
        θ c d ∘ₗ tripleStructureOp θ a b_1 - tripleStructureOp θ a b_1 ∘ₗ θ c d +
          θ (b a b_1 c) d + θ c (b a b_1 d) = 0) :=
  ⟨fun h ↦ ⟨h.rep_assoc, h.rep_deriv⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[grind =]
theorem isTripleRep_iff (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) :
    IsTripleRep b θ ↔
      (∀ a b_1 c d : L,
        θ c d ∘ₗ θ a b_1 - θ b_1 d ∘ₗ θ a c - θ a (b b_1 c d) +
          tripleStructureOp θ b_1 c ∘ₗ θ a d = 0) ∧
      (∀ a b_1 c d : L,
        θ c d ∘ₗ tripleStructureOp θ a b_1 - tripleStructureOp θ a b_1 ∘ₗ θ c d +
          θ (b a b_1 c) d + θ c (b a b_1 d) = 0) :=
  isTripleRep_def b θ

/-- Pointwise form of the first Yamaguti module identity. -/
theorem IsTripleRep.assoc_apply {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    {θ : L →ₗ[R] L →ₗ[R] Module.End R V} (hθ : IsTripleRep b θ)
    (a b_1 c d : L) (v : V) :
    θ c d (θ a b_1 v) - θ b_1 d (θ a c v) - θ a (b b_1 c d) v +
      tripleStructureOp θ b_1 c (θ a d v) = 0 := by
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] using DFunLike.congr_fun (hθ.rep_assoc a b_1 c d) v

/-- Pointwise form of the second Yamaguti module identity. -/
theorem IsTripleRep.deriv_apply {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    {θ : L →ₗ[R] L →ₗ[R] Module.End R V} (hθ : IsTripleRep b θ)
    (a b_1 c d : L) (v : V) :
    θ c d (tripleStructureOp θ a b_1 v) - tripleStructureOp θ a b_1 (θ c d v) +
      θ (b a b_1 c) d v + θ c (b a b_1 d) v = 0 := by
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] using DFunLike.congr_fun (hθ.rep_deriv a b_1 c d) v

/-- Derivation commutator identity for `tripleStructureOp θ` in any representation. -/
theorem IsTripleRep.structureOp_deriv {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    {θ : L →ₗ[R] L →ₗ[R] Module.End R V} (hθ : IsTripleRep b θ)
    (a b_1 c d : L) :
    tripleStructureOp θ c d ∘ₗ tripleStructureOp θ a b_1 -
      tripleStructureOp θ a b_1 ∘ₗ tripleStructureOp θ c d +
      tripleStructureOp θ (b a b_1 c) d + tripleStructureOp θ c (b a b_1 d) = 0 := by
  ext v
  have h1 := hθ.deriv_apply a b_1 d c v
  have h2 := hθ.deriv_apply a b_1 c d v
  simp only [tripleStructureOp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, map_sub] at h1 h2 ⊢
  trans
    ((θ d c (θ b_1 a v) - θ d c (θ a b_1 v) - (θ b_1 a (θ d c v) - θ a b_1 (θ d c v)) +
        θ (b a b_1 d) c v + θ d (b a b_1 c) v) -
      (θ c d (θ b_1 a v) - θ c d (θ a b_1 v) - (θ b_1 a (θ c d v) - θ a b_1 (θ c d v)) +
        θ (b a b_1 c) d v + θ c (b a b_1 d) v))
  · abel
  · rw [h1, h2, sub_zero]

/-- Adjoint representation `θ_ad a b c = b c a b` of a Lie triple system on itself. -/
def tripleAdjointRep (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) :
    L →ₗ[R] L →ₗ[R] Module.End R L :=
  LinearMap.mk₂ R
    (fun a c ↦
      { toFun := fun x ↦ b x a c
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by simp })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

@[simp, grind =]
theorem tripleAdjointRep_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) (a c x : L) :
    tripleAdjointRep b a c x = b x a c := by rfl

@[grind =]
theorem tripleStructureOp_tripleAdjointRep {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) (a c x : L) :
    tripleStructureOp (tripleAdjointRep b) a c x = b a c x := by
  simp only [tripleStructureOp_apply, LinearMap.sub_apply, tripleAdjointRep_apply]
  have hcyc := (isLieTripleSystem_iff b).mp hb |>.2.1 a c x
  rw [hb.swap_left c x a]
  trans (b a c x - (b a c x + b c x a + b x a c))
  · abel
  · rw [hcyc, sub_zero]

/-- Every Lie triple system `(L, b)` acts on itself via `tripleAdjointRep b`. -/
theorem IsLieTripleSystem.isTripleRep_tripleAdjointRep {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) : IsTripleRep b (tripleAdjointRep b) := by
  have hb0 := (isLieTripleSystem_iff b).mp hb
  rw [isTripleRep_iff]
  refine ⟨fun a b_1 c d ↦ LinearMap.ext fun x ↦ ?_, fun a b_1 c d ↦ LinearMap.ext fun x ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      tripleAdjointRep_apply, tripleStructureOp_tripleAdjointRep hb, LinearMap.zero_apply]
    have hderiv := hb0.2.2 x a b_1 c d
    rw [hb.swap_left b_1 (b x a c) d, hderiv]
    abel
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      tripleAdjointRep_apply, tripleStructureOp_tripleAdjointRep hb, LinearMap.zero_apply]
    have hderiv := hb0.2.2 a b_1 x c d
    rw [hderiv]
    abel

end Representations

section ZeroRep

/-- The trivial zero representation of `(L, b)` on `V`. -/
def zeroTripleRep (R L V : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] :
    L →ₗ[R] L →ₗ[R] Module.End R V := 0

@[simp, grind =]
theorem zeroTripleRep_apply {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] (a c : L) (v : V) :
    zeroTripleRep R L V a c v = 0 := by rfl

theorem isTripleRep_zeroTripleRep {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) :
    IsTripleRep b (zeroTripleRep R L V) := by
  rw [isTripleRep_iff]
  refine ⟨fun _ _ _ _ ↦ LinearMap.ext fun _ ↦ by simp,
    fun _ _ _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩

end ZeroRep

section Actions

variable {R L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup L'] [Module R L']

/-- An *action* of `(L, b)` on `(L', b')` is a representation `θ` of `(L, b)` on `L'` taking
values in the center `tripleCenter b'` and annihilating all ternary brackets in `L'`. -/
class IsTripleAction (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L')
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') : Prop extends IsTripleRep b θ where
  /-- Action values lie in the center of `L'`. -/
  act_mem_center (x y : L) (u : L') : θ x y u ∈ tripleCenter b'
  /-- Action operators annihilate ternary brackets in `L'`. -/
  act_triple_eq_zero (x y : L) (u v w : L') : θ x y (b' u v w) = 0

theorem isTripleAction_def (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L')
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') :
    IsTripleAction b b' θ ↔
      IsTripleRep b θ ∧
      (∀ (x y : L) (u : L'), θ x y u ∈ tripleCenter b') ∧
      (∀ (x y : L) (u v w : L'), θ x y (b' u v w) = 0) :=
  ⟨fun h ↦ ⟨h.toIsTripleRep, h.act_mem_center, h.act_triple_eq_zero⟩,
    fun ⟨h1, h2, h3⟩ ↦ { toIsTripleRep := h1, act_mem_center := h2, act_triple_eq_zero := h3 }⟩

@[grind =]
theorem isTripleAction_iff (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L')
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') :
    IsTripleAction b b' θ ↔
      IsTripleRep b θ ∧
      (∀ (x y : L) (u : L'), θ x y u ∈ tripleCenter b') ∧
      (∀ (x y : L) (u v w : L'), θ x y (b' u v w) = 0) :=
  isTripleAction_def b b' θ

theorem IsTripleAction.structureOp_mem_center {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    {b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L'} {θ : L →ₗ[R] L →ₗ[R] Module.End R L'}
    (hθ : IsTripleAction b b' θ) (x y : L) (u : L') :
    tripleStructureOp θ x y u ∈ tripleCenter b' :=
  (tripleCenter b').sub_mem (hθ.act_mem_center y x u) (hθ.act_mem_center x y u)

theorem IsTripleAction.structureOp_triple_eq_zero {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    {b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L'} {θ : L →ₗ[R] L →ₗ[R] Module.End R L'}
    (hθ : IsTripleAction b b' θ) (x y : L) (u v w : L') :
    tripleStructureOp θ x y (b' u v w) = 0 := by
  simp [hθ.act_triple_eq_zero]

/-- If `tripleDerived b ≤ tripleCenter b`, the adjoint representation of `(L, b)` is an action of
`L` on itself. -/
theorem IsLieTripleSystem.isTripleAction_tripleAdjointRep {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) (hder : tripleDerived b ≤ tripleCenter b) :
    IsTripleAction b b (tripleAdjointRep b) where
  toIsTripleRep := IsLieTripleSystem.isTripleRep_tripleAdjointRep hb
  act_mem_center x y u := hder (triple_mem_tripleDerived b u x y)
  act_triple_eq_zero x y u v w := hder (triple_mem_tripleDerived b u v w) x y

/-- Any representation of `(L, b)` on an abelian module `(L', 0)` is an action. -/
theorem isTripleAction_of_eq_zero {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    {θ : L →ₗ[R] L →ₗ[R] Module.End R L'} (hθ : IsTripleRep b θ) :
    IsTripleAction b (0 : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L') θ where
  toIsTripleRep := hθ
  act_mem_center _ _ _ _ _ := rfl
  act_triple_eq_zero _ _ _ _ _ := by simp

end Actions

/-! ### Part 3: Semidirect Product and Scalar Base Change -/

section SemidirectProduct

variable {R L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup L'] [Module R L']

/-- Semidirect product trilinear bracket on `L × L'` of weight `wt : R` attached to `θ`. -/
def tripleSemidirect (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L')
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') (wt : R) :
    (L × L') →ₗ[R] (L × L') →ₗ[R] (L × L') →ₗ[R] (L × L') :=
  LinearMap.mk₂ R
    (fun p q ↦
      { toFun := fun r ↦
          (b p.1 q.1 r.1,
            tripleStructureOp θ p.1 q.1 r.2 + θ q.1 r.1 p.2 - θ p.1 r.1 q.2 +
              wt • b' p.2 q.2 r.2)
        map_add' := fun r₁ r₂ ↦ by
          refine Prod.ext (map_add _ _ _) ?_
          simp only [Prod.snd_add, Prod.fst_add, map_add, LinearMap.add_apply, smul_add]
          abel
        map_smul' := fun c r ↦ by
          refine Prod.ext (map_smul _ _ _) ?_
          simp only [Prod.smul_def, RingHom.id_apply, map_smul, LinearMap.smul_apply,
            smul_add, smul_sub, smul_comm c wt] })
    (fun p₁ p₂ q ↦ LinearMap.ext fun r ↦ by
      refine Prod.ext (by simp) ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        map_add, LinearMap.add_apply, smul_add]
      abel)
    (fun c p q ↦ LinearMap.ext fun r ↦ by
      refine Prod.ext (by simp) ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_def, map_smul,
        LinearMap.smul_apply, smul_add, smul_sub, smul_comm c wt])
    (fun p q₁ q₂ ↦ LinearMap.ext fun r ↦ by
      refine Prod.ext (by simp) ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        map_add, LinearMap.add_apply, smul_add]
      abel)
    (fun c p q ↦ LinearMap.ext fun r ↦ by
      refine Prod.ext (by simp) ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_def, map_smul,
        LinearMap.smul_apply, smul_add, smul_sub, smul_comm c wt])

@[simp, grind =]
theorem tripleSemidirect_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L')
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') (wt : R) (p q r : L × L') :
    tripleSemidirect b b' θ wt p q r =
      (b p.1 q.1 r.1,
        tripleStructureOp θ p.1 q.1 r.2 + θ q.1 r.1 p.2 - θ p.1 r.1 q.2 +
          wt • b' p.2 q.2 r.2) := by
  rw [tripleSemidirect, LinearMap.mk₂_apply]
  rfl

private lemma semidirect_snd_deriv_expand
    (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) (b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L')
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') (wt : R)
    (hb' : IsLieTripleSystem b') (hθ : IsTripleAction b b' θ)
    (a c x y z : L) (p q u v w : L') :
    (tripleSemidirect b b' θ wt (a, p) (c, q)
        (tripleSemidirect b b' θ wt (x, u) (y, v) (z, w))).2 =
      ((tripleSemidirect b b' θ wt
          (tripleSemidirect b b' θ wt (a, p) (c, q) (x, u)) (y, v) (z, w)).2 +
        (tripleSemidirect b b' θ wt (x, u)
          (tripleSemidirect b b' θ wt (a, p) (c, q) (y, v)) (z, w)).2 +
        (tripleSemidirect b b' θ wt (x, u) (y, v)
          (tripleSemidirect b b' θ wt (a, p) (c, q) (z, w))).2) := by
  rw [← sub_eq_zero]
  have hc1 := hθ.act_mem_center
  have hc2 := hθ.structureOp_mem_center
  have hz1 := hθ.act_triple_eq_zero
  have hz2 := hθ.structureOp_triple_eq_zero
  simp only [tripleSemidirect_apply, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    hc1 _ _ _ _ _, hc2 _ _ _ _ _,
    tripleCenter_mid hb' (hc1 _ _ _) _ _, tripleCenter_mid hb' (hc2 _ _ _) _ _,
    tripleCenter_right hb' (hc1 _ _ _) _ _, tripleCenter_right hb' (hc2 _ _ _) _ _,
    hz1, hz2, smul_zero, add_zero, sub_zero, zero_add]
  have hp := hθ.assoc_apply c x y z p
  have hq := hθ.assoc_apply a x y z q
  have hu := hθ.deriv_apply a c y z u
  have hv := hθ.deriv_apply a c x z v
  have hw := DFunLike.congr_fun (hθ.toIsTripleRep.structureOp_deriv a c x y) w
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at hw
  have hb'w := (isLieTripleSystem_iff b').mp hb' |>.2.2 p q u v w
  have hp' : θ c (b x y z) p - θ y z (θ c x p) + θ x z (θ c y p) -
      tripleStructureOp θ x y (θ c z p) = 0 := by
    rw [← neg_zero, ← hp]; abel
  have hq' : θ a (b x y z) q - θ y z (θ a x q) + θ x z (θ a y q) -
      tripleStructureOp θ x y (θ a z q) = 0 := by
    rw [← neg_zero, ← hq]; abel
  have hu' : tripleStructureOp θ a c (θ y z u) - θ y z (tripleStructureOp θ a c u) -
      θ (b a c y) z u - θ y (b a c z) u = 0 := by
    rw [← neg_zero, ← hu]; abel
  have hw' : tripleStructureOp θ a c (tripleStructureOp θ x y w) -
      tripleStructureOp θ x y (tripleStructureOp θ a c w) -
      tripleStructureOp θ (b a c x) y w - tripleStructureOp θ x (b a c y) w = 0 := by
    rw [← neg_zero, ← hw]; abel
  have hb'w' : b' p q (b' u v w) - b' (b' p q u) v w - b' u (b' p q v) w -
      b' u v (b' p q w) = 0 := by
    rw [hb'w]; abel
  have hrearr :
      (tripleStructureOp θ a c (tripleStructureOp θ x y w) +
          tripleStructureOp θ a c (θ y z u) - tripleStructureOp θ a c (θ x z v) +
          θ c (b x y z) p - θ a (b x y z) q + wt • wt • b' p q (b' u v w)) -
        ((tripleStructureOp θ (b a c x) y w +
            (θ y z (tripleStructureOp θ a c u) + θ y z (θ c x p) - θ y z (θ a x q)) -
            θ (b a c x) z v + wt • wt • b' (b' p q u) v w) +
          (tripleStructureOp θ x (b a c y) w + θ (b a c y) z u -
            (θ x z (tripleStructureOp θ a c v) + θ x z (θ c y p) - θ x z (θ a y q)) +
            wt • wt • b' u (b' p q v) w) +
          (tripleStructureOp θ x y (tripleStructureOp θ a c w) +
            tripleStructureOp θ x y (θ c z p) - tripleStructureOp θ x y (θ a z q) +
            θ y (b a c z) u - θ x (b a c z) v + wt • wt • b' u v (b' p q w))) =
        (θ c (b x y z) p - θ y z (θ c x p) + θ x z (θ c y p) -
            tripleStructureOp θ x y (θ c z p)) -
          (θ a (b x y z) q - θ y z (θ a x q) + θ x z (θ a y q) -
            tripleStructureOp θ x y (θ a z q)) +
          (tripleStructureOp θ a c (θ y z u) - θ y z (tripleStructureOp θ a c u) -
            θ (b a c y) z u - θ y (b a c z) u) +
          (θ x z (tripleStructureOp θ a c v) - tripleStructureOp θ a c (θ x z v) +
            θ (b a c x) z v + θ x (b a c z) v) +
          (tripleStructureOp θ a c (tripleStructureOp θ x y w) -
            tripleStructureOp θ x y (tripleStructureOp θ a c w) -
            tripleStructureOp θ (b a c x) y w - tripleStructureOp θ x (b a c y) w) +
          wt • wt • (b' p q (b' u v w) - b' (b' p q u) v w - b' u (b' p q v) w -
            b' u v (b' p q w)) := by
    simp only [smul_sub]
    abel
  rw [hrearr, hp', hq', hu', hv, hw', hb'w']
  simp

/-- The semidirect product `(L × L', tripleSemidirect b b' θ wt)` is a Lie triple system whenever
`θ` is an action of `L` on `L'`. -/
theorem isLieTripleSystem_tripleSemidirect
    {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hb : IsLieTripleSystem b)
    {b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L'} (hb' : IsLieTripleSystem b')
    {θ : L →ₗ[R] L →ₗ[R] Module.End R L'} (hθ : IsTripleAction b b' θ) (wt : R) :
    IsLieTripleSystem (tripleSemidirect b b' θ wt) := by
  have hb0 := (isLieTripleSystem_iff b).mp hb
  have hb'0 := (isLieTripleSystem_iff b').mp hb'
  rw [isLieTripleSystem_iff]
  refine ⟨fun ⟨x, u⟩ ⟨z, w⟩ ↦ ?_, fun ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩ ↦ ?_,
    fun ⟨a, p⟩ ⟨c, q⟩ ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩ ↦ ?_⟩
  · ext
    · simp [hb0.1]
    · simp [hb'0.1]
  · ext
    · simp [hb0.2.1]
    · simp only [Prod.snd_add, Prod.snd_zero, tripleSemidirect_apply, tripleStructureOp_apply,
        LinearMap.sub_apply]
      have h1 : (θ z y u - θ y z u) + θ y z u - θ z y u = 0 := by abel
      have h2 : (θ x z v - θ z x v) + θ z x v - θ x z v = 0 := by abel
      have h3 : (θ y x w - θ x y w) + θ x y w - θ y x w = 0 := by abel
      have hrearr :
          (θ y x w - θ x y w + θ y z u - θ x z v + wt • b' u v w) +
              (θ z y u - θ y z u + θ z x v - θ y x w + wt • b' v w u) +
              (θ x z v - θ z x v + θ x y w - θ z y u + wt • b' w u v) =
            ((θ z y u - θ y z u) + θ y z u - θ z y u) +
              ((θ x z v - θ z x v) + θ z x v - θ x z v) +
              ((θ y x w - θ x y w) + θ x y w - θ y x w) +
              wt • (b' u v w + b' v w u + b' w u v) := by
        simp only [smul_add]; abel
      rw [hrearr, h1, h2, h3, hb'0.2.1]
      simp
  · ext
    · simp only [tripleSemidirect_apply, Prod.fst_add]
      exact hb0.2.2 a c x y z
    · exact semidirect_snd_deriv_expand b b' θ wt hb' hθ a c x y z p q u v w

end SemidirectProduct

/-! ### Part 4: Scalar Base Change -/

section BaseChange

variable {R : Type*} [CommRing R]

@[elab_as_elim]
private lemma tmul_induction₂ {S M₁ M₂ : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {P : (S ⊗[R] M₁) → (S ⊗[R] M₂) → Prop}
    (ht : ∀ (s₁ s₂ : S) (x₁ : M₁) (x₂ : M₂), P (s₁ ⊗ₜ x₁) (s₂ ⊗ₜ x₂))
    (ha₁ : ∀ x₁ y₁ x₂, P x₁ x₂ → P y₁ x₂ → P (x₁ + y₁) x₂)
    (ha₂ : ∀ x₁ x₂ y₂, P x₁ x₂ → P x₁ y₂ → P x₁ (x₂ + y₂))
    (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) : P x₁ x₂ := by
  induction x₁ using TensorProduct.inductionOn with
  | tmul s₁ m₁ =>
    induction x₂ using TensorProduct.inductionOn with
    | tmul s₂ m₂ => exact ht s₁ s₂ m₁ m₂
    | add a b iha ihb => exact ha₂ _ a b iha ihb
  | add a b iha ihb => exact ha₁ a b x₂ iha ihb

@[elab_as_elim]
private lemma tmul_induction₃ {S M₁ M₂ M₃ : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    {P : (S ⊗[R] M₁) → (S ⊗[R] M₂) → (S ⊗[R] M₃) → Prop}
    (ht : ∀ (s₁ s₂ s₃ : S) (x₁ : M₁) (x₂ : M₂) (x₃ : M₃), P (s₁ ⊗ₜ x₁) (s₂ ⊗ₜ x₂) (s₃ ⊗ₜ x₃))
    (ha₁ : ∀ x₁ y₁ x₂ x₃, P x₁ x₂ x₃ → P y₁ x₂ x₃ → P (x₁ + y₁) x₂ x₃)
    (ha₂ : ∀ x₁ x₂ y₂ x₃, P x₁ x₂ x₃ → P x₁ y₂ x₃ → P x₁ (x₂ + y₂) x₃)
    (ha₃ : ∀ x₁ x₂ x₃ y₃, P x₁ x₂ x₃ → P x₁ x₂ y₃ → P x₁ x₂ (x₃ + y₃))
    (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) (x₃ : S ⊗[R] M₃) : P x₁ x₂ x₃ := by
  induction x₁, x₂ using tmul_induction₂ (R := R) (S := S) with
  | ht s₁ s₂ m₁ m₂ =>
    induction x₃ using TensorProduct.inductionOn with
    | tmul s₃ m₃ => exact ht s₁ s₂ s₃ m₁ m₂ m₃
    | add a b iha ihb => exact ha₃ _ _ a b iha ihb
  | ha₁ a b c iha ihb => exact ha₁ a b c x₃ iha ihb
  | ha₂ a b c iha ihb => exact ha₂ a b c x₃ iha ihb

@[elab_as_elim]
private lemma tmul_induction₄ {S M₁ M₂ M₃ M₄ : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄]
    {P : (S ⊗[R] M₁) → (S ⊗[R] M₂) → (S ⊗[R] M₃) → (S ⊗[R] M₄) → Prop}
    (ht : ∀ (s₁ s₂ s₃ s₄ : S) (x₁ : M₁) (x₂ : M₂) (x₃ : M₃) (x₄ : M₄),
      P (s₁ ⊗ₜ x₁) (s₂ ⊗ₜ x₂) (s₃ ⊗ₜ x₃) (s₄ ⊗ₜ x₄))
    (ha₁ : ∀ x₁ y₁ x₂ x₃ x₄, P x₁ x₂ x₃ x₄ → P y₁ x₂ x₃ x₄ → P (x₁ + y₁) x₂ x₃ x₄)
    (ha₂ : ∀ x₁ x₂ y₂ x₃ x₄, P x₁ x₂ x₃ x₄ → P x₁ y₂ x₃ x₄ → P x₁ (x₂ + y₂) x₃ x₄)
    (ha₃ : ∀ x₁ x₂ x₃ y₃ x₄, P x₁ x₂ x₃ x₄ → P x₁ x₂ y₃ x₄ → P x₁ x₂ (x₃ + y₃) x₄)
    (ha₄ : ∀ x₁ x₂ x₃ x₄ y₄, P x₁ x₂ x₃ x₄ → P x₁ x₂ x₃ y₄ → P x₁ x₂ x₃ (x₄ + y₄))
    (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) (x₃ : S ⊗[R] M₃) (x₄ : S ⊗[R] M₄) :
    P x₁ x₂ x₃ x₄ := by
  induction x₁, x₂, x₃ using tmul_induction₃ (R := R) (S := S) with
  | ht s₁ s₂ s₃ m₁ m₂ m₃ =>
    induction x₄ using TensorProduct.inductionOn with
    | tmul s₄ m₄ => exact ht s₁ s₂ s₃ s₄ m₁ m₂ m₃ m₄
    | add a b iha ihb => exact ha₄ _ _ _ a b iha ihb
  | ha₁ a b c d iha ihb => exact ha₁ a b c d x₄ iha ihb
  | ha₂ a b c d iha ihb => exact ha₂ a b c d x₄ iha ihb
  | ha₃ a b c d iha ihb => exact ha₃ a b c d x₄ iha ihb

@[elab_as_elim]
private lemma tmul_induction₅ {S M₁ M₂ M₃ M₄ M₅ : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄]
    [AddCommGroup M₅] [Module R M₅]
    {P : (S ⊗[R] M₁) → (S ⊗[R] M₂) → (S ⊗[R] M₃) → (S ⊗[R] M₄) → (S ⊗[R] M₅) → Prop}
    (ht : ∀ (s₁ s₂ s₃ s₄ s₅ : S) (x₁ : M₁) (x₂ : M₂) (x₃ : M₃) (x₄ : M₄) (x₅ : M₅),
      P (s₁ ⊗ₜ x₁) (s₂ ⊗ₜ x₂) (s₃ ⊗ₜ x₃) (s₄ ⊗ₜ x₄) (s₅ ⊗ₜ x₅))
    (ha₁ : ∀ x₁ y₁ x₂ x₃ x₄ x₅, P x₁ x₂ x₃ x₄ x₅ → P y₁ x₂ x₃ x₄ x₅ → P (x₁ + y₁) x₂ x₃ x₄ x₅)
    (ha₂ : ∀ x₁ x₂ y₂ x₃ x₄ x₅, P x₁ x₂ x₃ x₄ x₅ → P x₁ y₂ x₃ x₄ x₅ → P x₁ (x₂ + y₂) x₃ x₄ x₅)
    (ha₃ : ∀ x₁ x₂ x₃ y₃ x₄ x₅, P x₁ x₂ x₃ x₄ x₅ → P x₁ x₂ y₃ x₄ x₅ → P x₁ x₂ (x₃ + y₃) x₄ x₅)
    (ha₄ : ∀ x₁ x₂ x₃ x₄ y₄ x₅, P x₁ x₂ x₃ x₄ x₅ → P x₁ x₂ x₃ y₄ x₅ → P x₁ x₂ x₃ (x₄ + y₄) x₅)
    (ha₅ : ∀ x₁ x₂ x₃ x₄ x₅ y₅, P x₁ x₂ x₃ x₄ x₅ → P x₁ x₂ x₃ x₄ y₅ → P x₁ x₂ x₃ x₄ (x₅ + y₅))
    (x₁ : S ⊗[R] M₁) (x₂ : S ⊗[R] M₂) (x₃ : S ⊗[R] M₃) (x₄ : S ⊗[R] M₄) (x₅ : S ⊗[R] M₅) :
    P x₁ x₂ x₃ x₄ x₅ := by
  induction x₁, x₂, x₃, x₄ using tmul_induction₄ (R := R) (S := S) with
  | ht s₁ s₂ s₃ s₄ m₁ m₂ m₃ m₄ =>
    induction x₅ using TensorProduct.inductionOn with
    | tmul s₅ m₅ => exact ht s₁ s₂ s₃ s₄ s₅ m₁ m₂ m₃ m₄ m₅
    | add a b iha ihb => exact ha₅ _ _ _ _ a b iha ihb
  | ha₁ a b c d e iha ihb => exact ha₁ a b c d e x₅ iha ihb
  | ha₂ a b c d e iha ihb => exact ha₂ a b c d e x₅ iha ihb
  | ha₃ a b c d e iha ihb => exact ha₃ a b c d e x₅ iha ihb
  | ha₄ a b c d e iha ihb => exact ha₄ a b c d e x₅ iha ihb

/-- Base change of an `R`-bilinear map `φ : M →ₗ[R] N →ₗ[R] P` to an `S`-bilinear map
`(S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P)`. -/
def baseChangeBilin (S : Type*) [CommRing S] [Algebra R S]
    {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (φ : M →ₗ[R] N →ₗ[R] P) :
    (S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦ s • ((LinearMap.baseChangeHom R S N P).comp φ)
      map_add' := fun s₁ s₂ ↦ add_smul s₁ s₂ _
      map_smul' := fun c s ↦ mul_smul c s _ }

@[simp, grind =]
theorem baseChangeBilin_tmul {S M N P : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (φ : M →ₗ[R] N →ₗ[R] P) (s₁ s₂ : S) (x : M) (y : N) :
    baseChangeBilin S φ (s₁ ⊗ₜ x) (s₂ ⊗ₜ y) = (s₁ * s₂) ⊗ₜ φ x y := by
  simp [baseChangeBilin, TensorProduct.smul_tmul']

/-- `baseChangeBilin S` as an `R`-linear map. -/
def baseChangeBilinHom (S M N P : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] :
    (M →ₗ[R] N →ₗ[R] P) →ₗ[R] (S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P) where
  toFun := baseChangeBilin S
  map_add' φ₁ φ₂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s₁ x
    apply TensorProduct.AlgebraTensorModule.ext
    intro s₂ y
    simp [TensorProduct.tmul_add]
  map_smul' r φ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s₁ x
    apply TensorProduct.AlgebraTensorModule.ext
    intro s₂ y
    simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Base change of an `R`-trilinear map `ψ : M →ₗ[R] N →ₗ[R] P →ₗ[R] Q` to an `S`-trilinear map. -/
def baseChangeTrilin (S : Type*) [CommRing S] [Algebra R S]
    {M N P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (ψ : M →ₗ[R] N →ₗ[R] P →ₗ[R] Q) :
    (S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P) →ₗ[S] (S ⊗[R] Q) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦ s • ((baseChangeBilinHom (R := R) S N P Q).comp ψ)
      map_add' := fun s₁ s₂ ↦ add_smul s₁ s₂ _
      map_smul' := fun c s ↦ mul_smul c s _ }

@[simp, grind =]
theorem baseChangeTrilin_tmul {S M N P Q : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (ψ : M →ₗ[R] N →ₗ[R] P →ₗ[R] Q)
    (s₁ s₂ s₃ : S) (x : M) (y : N) (z : P) :
    baseChangeTrilin S ψ (s₁ ⊗ₜ x) (s₂ ⊗ₜ y) (s₃ ⊗ₜ z) =
      (s₁ * s₂ * s₃) ⊗ₜ ψ x y z := by
  simp [baseChangeTrilin, baseChangeBilinHom, TensorProduct.smul_tmul', mul_assoc]

private lemma baseChangeTrilin_skew {S L : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup L] [Module R L]
    {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hb : IsLieTripleSystem b)
    (x y z : S ⊗[R] L) :
    baseChangeTrilin S b x y z + baseChangeTrilin S b y x z = 0 := by
  induction x, y, z using tmul_induction₃ (R := R) (S := S) with
  | ht sx sy sz mx my mz =>
    simp only [baseChangeTrilin_tmul]
    rw [mul_comm sy sx, hb.swap_left mx my mz, TensorProduct.tmul_neg, add_neg_cancel]
  | ha₁ a c y z ha hc =>
    simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, ha, hc, add_zero]
  | ha₂ x a c z ha hc =>
    simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, ha, hc, add_zero]
  | ha₃ x y a c ha hc =>
    simp only [map_add]; rw [add_add_add_comm, ha, hc, add_zero]

/-- Base change of a Lie triple system `(L, b)` to `S ⊗[R] L` is a Lie triple system over `S`. -/
theorem isLieTripleSystem_baseChangeTrilin {S L : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup L] [Module R L]
    {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hb : IsLieTripleSystem b) :
    IsLieTripleSystem (baseChangeTrilin S b) := by
  have hb0 := (isLieTripleSystem_iff b).mp hb
  rw [isLieTripleSystem_iff]
  refine ⟨fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_⟩
  · induction x, z using tmul_induction₂ (R := R) (S := S) with
    | ht sx sz mx mz => simp [hb0.1]
    | ha₁ a c z ha hc =>
      simp only [map_add, LinearMap.add_apply, ha, hc, zero_add, add_zero]
      rw [add_comm]
      exact baseChangeTrilin_skew hb a c z
    | ha₂ x a c ha hc => simp [map_add, ha, hc]
  · induction x, y, z using tmul_induction₃ (R := R) (S := S) with
    | ht sx sy sz mx my mz =>
      simp only [baseChangeTrilin_tmul]
      have hmul1 : sy * sz * sx = sx * sy * sz := by ring
      have hmul2 : sz * sx * sy = sx * sy * sz := by ring
      rw [hmul1, hmul2, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, hb0.2.1,
        TensorProduct.tmul_zero]
    | ha₁ a c y z ha hc =>
      simp only [map_add, LinearMap.add_apply]
      have hrearr :
          baseChangeTrilin S b a y z + baseChangeTrilin S b c y z +
              (baseChangeTrilin S b y z a + baseChangeTrilin S b y z c) +
              (baseChangeTrilin S b z a y + baseChangeTrilin S b z c y) =
            (baseChangeTrilin S b a y z + baseChangeTrilin S b y z a +
              baseChangeTrilin S b z a y) +
            (baseChangeTrilin S b c y z + baseChangeTrilin S b y z c +
              baseChangeTrilin S b z c y) := by abel
      rw [hrearr, ha, hc, add_zero]
    | ha₂ x a c z ha hc =>
      simp only [map_add, LinearMap.add_apply]
      have hrearr :
          baseChangeTrilin S b x a z + baseChangeTrilin S b x c z +
              (baseChangeTrilin S b a z x + baseChangeTrilin S b c z x) +
              (baseChangeTrilin S b z x a + baseChangeTrilin S b z x c) =
            (baseChangeTrilin S b x a z + baseChangeTrilin S b a z x +
              baseChangeTrilin S b z x a) +
            (baseChangeTrilin S b x c z + baseChangeTrilin S b c z x +
              baseChangeTrilin S b z x c) := by abel
      rw [hrearr, ha, hc, add_zero]
    | ha₃ x y a c ha hc =>
      simp only [map_add, LinearMap.add_apply]
      have hrearr :
          baseChangeTrilin S b x y a + baseChangeTrilin S b x y c +
              (baseChangeTrilin S b y a x + baseChangeTrilin S b y c x) +
              (baseChangeTrilin S b a x y + baseChangeTrilin S b c x y) =
            (baseChangeTrilin S b x y a + baseChangeTrilin S b y a x +
              baseChangeTrilin S b a x y) +
            (baseChangeTrilin S b x y c + baseChangeTrilin S b y c x +
              baseChangeTrilin S b c x y) := by abel
      rw [hrearr, ha, hc, add_zero]
  · induction u, v, x, y, z using tmul_induction₅ (R := R) (S := S) with
    | ht su sv sx sy sz mu mv mx my mz =>
      rw [baseChangeTrilin_tmul, baseChangeTrilin_tmul, hb0.2.2,
        TensorProduct.tmul_add, TensorProduct.tmul_add,
        baseChangeTrilin_tmul, baseChangeTrilin_tmul,
        baseChangeTrilin_tmul, baseChangeTrilin_tmul,
        baseChangeTrilin_tmul, baseChangeTrilin_tmul]
      have hm0 : su * sv * (sx * sy * sz) = su * sv * sx * sy * sz := by ring
      have hm1 : sx * (su * sv * sy) * sz = su * sv * sx * sy * sz := by ring
      have hm2 : sx * sy * (su * sv * sz) = su * sv * sx * sy * sz := by ring
      rw [hm0, hm1, hm2]
    | ha₁ a c v x y z ha hc =>
      have hl :
          baseChangeTrilin S b (a + c) v (baseChangeTrilin S b x y z) =
            baseChangeTrilin S b a v (baseChangeTrilin S b x y z) +
            baseChangeTrilin S b c v (baseChangeTrilin S b x y z) := by
        simp only [map_add, LinearMap.add_apply]
      have hr :
          baseChangeTrilin S b (baseChangeTrilin S b (a + c) v x) y z +
              baseChangeTrilin S b x (baseChangeTrilin S b (a + c) v y) z +
              baseChangeTrilin S b x y (baseChangeTrilin S b (a + c) v z) =
            (baseChangeTrilin S b (baseChangeTrilin S b a v x) y z +
              baseChangeTrilin S b x (baseChangeTrilin S b a v y) z +
              baseChangeTrilin S b x y (baseChangeTrilin S b a v z)) +
            (baseChangeTrilin S b (baseChangeTrilin S b c v x) y z +
              baseChangeTrilin S b x (baseChangeTrilin S b c v y) z +
              baseChangeTrilin S b x y (baseChangeTrilin S b c v z)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hl, hr, ha, hc]
    | ha₂ u a c x y z ha hc =>
      have hl :
          baseChangeTrilin S b u (a + c) (baseChangeTrilin S b x y z) =
            baseChangeTrilin S b u a (baseChangeTrilin S b x y z) +
            baseChangeTrilin S b u c (baseChangeTrilin S b x y z) := by
        simp only [map_add, LinearMap.add_apply]
      have hr :
          baseChangeTrilin S b (baseChangeTrilin S b u (a + c) x) y z +
              baseChangeTrilin S b x (baseChangeTrilin S b u (a + c) y) z +
              baseChangeTrilin S b x y (baseChangeTrilin S b u (a + c) z) =
            (baseChangeTrilin S b (baseChangeTrilin S b u a x) y z +
              baseChangeTrilin S b x (baseChangeTrilin S b u a y) z +
              baseChangeTrilin S b x y (baseChangeTrilin S b u a z)) +
            (baseChangeTrilin S b (baseChangeTrilin S b u c x) y z +
              baseChangeTrilin S b x (baseChangeTrilin S b u c y) z +
              baseChangeTrilin S b x y (baseChangeTrilin S b u c z)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hl, hr, ha, hc]
    | ha₃ u v a c y z ha hc =>
      have hl :
          baseChangeTrilin S b u v (baseChangeTrilin S b (a + c) y z) =
            baseChangeTrilin S b u v (baseChangeTrilin S b a y z) +
            baseChangeTrilin S b u v (baseChangeTrilin S b c y z) := by
        simp only [map_add, LinearMap.add_apply]
      have hr :
          baseChangeTrilin S b (baseChangeTrilin S b u v (a + c)) y z +
              baseChangeTrilin S b (a + c) (baseChangeTrilin S b u v y) z +
              baseChangeTrilin S b (a + c) y (baseChangeTrilin S b u v z) =
            (baseChangeTrilin S b (baseChangeTrilin S b u v a) y z +
              baseChangeTrilin S b a (baseChangeTrilin S b u v y) z +
              baseChangeTrilin S b a y (baseChangeTrilin S b u v z)) +
            (baseChangeTrilin S b (baseChangeTrilin S b u v c) y z +
              baseChangeTrilin S b c (baseChangeTrilin S b u v y) z +
              baseChangeTrilin S b c y (baseChangeTrilin S b u v z)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hl, hr, ha, hc]
    | ha₄ u v x a c z ha hc =>
      have hl :
          baseChangeTrilin S b u v (baseChangeTrilin S b x (a + c) z) =
            baseChangeTrilin S b u v (baseChangeTrilin S b x a z) +
            baseChangeTrilin S b u v (baseChangeTrilin S b x c z) := by
        simp only [map_add, LinearMap.add_apply]
      have hr :
          baseChangeTrilin S b (baseChangeTrilin S b u v x) (a + c) z +
              baseChangeTrilin S b x (baseChangeTrilin S b u v (a + c)) z +
              baseChangeTrilin S b x (a + c) (baseChangeTrilin S b u v z) =
            (baseChangeTrilin S b (baseChangeTrilin S b u v x) a z +
              baseChangeTrilin S b x (baseChangeTrilin S b u v a) z +
              baseChangeTrilin S b x a (baseChangeTrilin S b u v z)) +
            (baseChangeTrilin S b (baseChangeTrilin S b u v x) c z +
              baseChangeTrilin S b x (baseChangeTrilin S b u v c) z +
              baseChangeTrilin S b x c (baseChangeTrilin S b u v z)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hl, hr, ha, hc]
    | ha₅ u v x y a c ha hc =>
      have hl :
          baseChangeTrilin S b u v (baseChangeTrilin S b x y (a + c)) =
            baseChangeTrilin S b u v (baseChangeTrilin S b x y a) +
            baseChangeTrilin S b u v (baseChangeTrilin S b x y c) := by
        simp only [map_add]
      have hr :
          baseChangeTrilin S b (baseChangeTrilin S b u v x) y (a + c) +
              baseChangeTrilin S b x (baseChangeTrilin S b u v y) (a + c) +
              baseChangeTrilin S b x y (baseChangeTrilin S b u v (a + c)) =
            (baseChangeTrilin S b (baseChangeTrilin S b u v x) y a +
              baseChangeTrilin S b x (baseChangeTrilin S b u v y) a +
              baseChangeTrilin S b x y (baseChangeTrilin S b u v a)) +
            (baseChangeTrilin S b (baseChangeTrilin S b u v x) y c +
              baseChangeTrilin S b x (baseChangeTrilin S b u v y) c +
              baseChangeTrilin S b x y (baseChangeTrilin S b u v c)) := by
        simp only [map_add]; abel
      rw [hl, hr, ha, hc]

/-- Base change of an action `θ : L →ₗ[R] L →ₗ[R] Module.End R L'` to `S ⊗[R] L` acting on
`S ⊗[R] L'`. -/
def baseChangeAction (S : Type*) [CommRing S] [Algebra R S]
    {L L' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') :
    (S ⊗[R] L) →ₗ[S] (S ⊗[R] L) →ₗ[S] Module.End S (S ⊗[R] L') :=
  baseChangeTrilin S θ

theorem baseChangeAction_def (S : Type*) [CommRing S] [Algebra R S]
    {L L' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L') :
    baseChangeAction S θ = baseChangeTrilin S θ := by
  rfl

@[simp, grind =]
theorem baseChangeAction_tmul {S L L' : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L')
    (s₁ s₂ s₃ : S) (x y : L) (u : L') :
    baseChangeAction S θ (s₁ ⊗ₜ x) (s₂ ⊗ₜ y) (s₃ ⊗ₜ u) =
      (s₁ * s₂ * s₃) ⊗ₜ θ x y u :=
  baseChangeTrilin_tmul θ s₁ s₂ s₃ x y u

@[grind =]
theorem tripleStructureOp_baseChangeAction_tmul {S L L' : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (θ : L →ₗ[R] L →ₗ[R] Module.End R L')
    (s₁ s₂ s₃ : S) (x y : L) (u : L') :
    tripleStructureOp (baseChangeAction S θ) (s₁ ⊗ₜ x) (s₂ ⊗ₜ y) (s₃ ⊗ₜ u) =
      (s₁ * s₂ * s₃) ⊗ₜ tripleStructureOp θ x y u := by
  simp only [tripleStructureOp_apply, LinearMap.sub_apply, baseChangeAction_tmul,
    TensorProduct.tmul_sub]
  rw [mul_comm s₂ s₁]

/-- Base change preserves representations of Lie triple systems. -/
theorem isTripleRep_baseChangeAction (S : Type*) [CommRing S] [Algebra R S]
    {L V : Type*} [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) :
    IsTripleRep (baseChangeTrilin S b) (baseChangeAction S θ) := by
  rw [isTripleRep_iff]
  refine ⟨fun a c d e ↦ LinearMap.ext fun v ↦ ?_, fun a c d e ↦ LinearMap.ext fun v ↦ ?_⟩
  · induction a, c, d, e, v using tmul_induction₅ (R := R) (S := S) with
    | ht sa sc sd se sv ma mc md me mv =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        baseChangeAction_tmul, baseChangeTrilin_tmul, tripleStructureOp_baseChangeAction_tmul,
        LinearMap.zero_apply]
      have hm1 : sd * se * (sa * sc * sv) = sa * sc * sd * se * sv := by ring
      have hm2 : sc * se * (sa * sd * sv) = sa * sc * sd * se * sv := by ring
      have hm3 : sa * (sc * sd * se) * sv = sa * sc * sd * se * sv := by ring
      have hm4 : sc * sd * (sa * se * sv) = sa * sc * sd * se * sv := by ring
      rw [hm1, hm2, hm3, hm4, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub,
        ← TensorProduct.tmul_add, hθ.assoc_apply ma mc md me mv, TensorProduct.tmul_zero]
    | ha₁ x y c d e v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d e (baseChangeAction S θ (x + y) c v) -
              baseChangeAction S θ c e (baseChangeAction S θ (x + y) d v) -
              baseChangeAction S θ (x + y) (baseChangeTrilin S b c d e) v +
              tripleStructureOp (baseChangeAction S θ) c d
                (baseChangeAction S θ (x + y) e v)) =
            (baseChangeAction S θ d e (baseChangeAction S θ x c v) -
              baseChangeAction S θ c e (baseChangeAction S θ x d v) -
              baseChangeAction S θ x (baseChangeTrilin S b c d e) v +
              tripleStructureOp (baseChangeAction S θ) c d (baseChangeAction S θ x e v)) +
            (baseChangeAction S θ d e (baseChangeAction S θ y c v) -
              baseChangeAction S θ c e (baseChangeAction S θ y d v) -
              baseChangeAction S θ y (baseChangeTrilin S b c d e) v +
              tripleStructureOp (baseChangeAction S θ) c d (baseChangeAction S θ y e v)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₂ a x y d e v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d e (baseChangeAction S θ a (x + y) v) -
              baseChangeAction S θ (x + y) e (baseChangeAction S θ a d v) -
              baseChangeAction S θ a (baseChangeTrilin S b (x + y) d e) v +
              tripleStructureOp (baseChangeAction S θ) (x + y) d
                (baseChangeAction S θ a e v)) =
            (baseChangeAction S θ d e (baseChangeAction S θ a x v) -
              baseChangeAction S θ x e (baseChangeAction S θ a d v) -
              baseChangeAction S θ a (baseChangeTrilin S b x d e) v +
              tripleStructureOp (baseChangeAction S θ) x d (baseChangeAction S θ a e v)) +
            (baseChangeAction S θ d e (baseChangeAction S θ a y v) -
              baseChangeAction S θ y e (baseChangeAction S θ a d v) -
              baseChangeAction S θ a (baseChangeTrilin S b y d e) v +
              tripleStructureOp (baseChangeAction S θ) y d (baseChangeAction S θ a e v)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₃ a c x y e v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ (x + y) e (baseChangeAction S θ a c v) -
              baseChangeAction S θ c e (baseChangeAction S θ a (x + y) v) -
              baseChangeAction S θ a (baseChangeTrilin S b c (x + y) e) v +
              tripleStructureOp (baseChangeAction S θ) c (x + y)
                (baseChangeAction S θ a e v)) =
            (baseChangeAction S θ x e (baseChangeAction S θ a c v) -
              baseChangeAction S θ c e (baseChangeAction S θ a x v) -
              baseChangeAction S θ a (baseChangeTrilin S b c x e) v +
              tripleStructureOp (baseChangeAction S θ) c x (baseChangeAction S θ a e v)) +
            (baseChangeAction S θ y e (baseChangeAction S θ a c v) -
              baseChangeAction S θ c e (baseChangeAction S θ a y v) -
              baseChangeAction S θ a (baseChangeTrilin S b c y e) v +
              tripleStructureOp (baseChangeAction S θ) c y (baseChangeAction S θ a e v)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₄ a c d x y v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d (x + y) (baseChangeAction S θ a c v) -
              baseChangeAction S θ c (x + y) (baseChangeAction S θ a d v) -
              baseChangeAction S θ a (baseChangeTrilin S b c d (x + y)) v +
              tripleStructureOp (baseChangeAction S θ) c d
                (baseChangeAction S θ a (x + y) v)) =
            (baseChangeAction S θ d x (baseChangeAction S θ a c v) -
              baseChangeAction S θ c x (baseChangeAction S θ a d v) -
              baseChangeAction S θ a (baseChangeTrilin S b c d x) v +
              tripleStructureOp (baseChangeAction S θ) c d (baseChangeAction S θ a x v)) +
            (baseChangeAction S θ d y (baseChangeAction S θ a c v) -
              baseChangeAction S θ c y (baseChangeAction S θ a d v) -
              baseChangeAction S θ a (baseChangeTrilin S b c d y) v +
              tripleStructureOp (baseChangeAction S θ) c d (baseChangeAction S θ a y v)) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₅ a c d e x y hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d e (baseChangeAction S θ a c (x + y)) -
              baseChangeAction S θ c e (baseChangeAction S θ a d (x + y)) -
              baseChangeAction S θ a (baseChangeTrilin S b c d e) (x + y) +
              tripleStructureOp (baseChangeAction S θ) c d
                (baseChangeAction S θ a e (x + y))) =
            (baseChangeAction S θ d e (baseChangeAction S θ a c x) -
              baseChangeAction S θ c e (baseChangeAction S θ a d x) -
              baseChangeAction S θ a (baseChangeTrilin S b c d e) x +
              tripleStructureOp (baseChangeAction S θ) c d (baseChangeAction S θ a e x)) +
            (baseChangeAction S θ d e (baseChangeAction S θ a c y) -
              baseChangeAction S θ c e (baseChangeAction S θ a d y) -
              baseChangeAction S θ a (baseChangeTrilin S b c d e) y +
              tripleStructureOp (baseChangeAction S θ) c d (baseChangeAction S θ a e y)) := by
        simp only [map_add]; abel
      rw [hrearr, hx, hy, add_zero]
  · induction a, c, d, e, v using tmul_induction₅ (R := R) (S := S) with
    | ht sa sc sd se sv ma mc md me mv =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        baseChangeAction_tmul, baseChangeTrilin_tmul, tripleStructureOp_baseChangeAction_tmul,
        LinearMap.zero_apply]
      have hm1 : sd * se * (sa * sc * sv) = sa * sc * sd * se * sv := by ring
      have hm2 : sa * sc * (sd * se * sv) = sa * sc * sd * se * sv := by ring
      have hm3 : sa * sc * sd * se * sv = sa * sc * sd * se * sv := rfl
      have hm4 : sd * (sa * sc * se) * sv = sa * sc * sd * se * sv := by ring
      rw [hm1, hm2, hm3, hm4, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add,
        ← TensorProduct.tmul_add, hθ.deriv_apply ma mc md me mv, TensorProduct.tmul_zero]
    | ha₁ x y c d e v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) (x + y) c v) -
              tripleStructureOp (baseChangeAction S θ) (x + y) c (baseChangeAction S θ d e v) +
              baseChangeAction S θ (baseChangeTrilin S b (x + y) c d) e v +
              baseChangeAction S θ d (baseChangeTrilin S b (x + y) c e) v) =
            (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) x c v) -
              tripleStructureOp (baseChangeAction S θ) x c (baseChangeAction S θ d e v) +
              baseChangeAction S θ (baseChangeTrilin S b x c d) e v +
              baseChangeAction S θ d (baseChangeTrilin S b x c e) v) +
            (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) y c v) -
              tripleStructureOp (baseChangeAction S θ) y c (baseChangeAction S θ d e v) +
              baseChangeAction S θ (baseChangeTrilin S b y c d) e v +
              baseChangeAction S θ d (baseChangeTrilin S b y c e) v) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₂ a x y d e v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) a (x + y) v) -
              tripleStructureOp (baseChangeAction S θ) a (x + y) (baseChangeAction S θ d e v) +
              baseChangeAction S θ (baseChangeTrilin S b a (x + y) d) e v +
              baseChangeAction S θ d (baseChangeTrilin S b a (x + y) e) v) =
            (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) a x v) -
              tripleStructureOp (baseChangeAction S θ) a x (baseChangeAction S θ d e v) +
              baseChangeAction S θ (baseChangeTrilin S b a x d) e v +
              baseChangeAction S θ d (baseChangeTrilin S b a x e) v) +
            (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) a y v) -
              tripleStructureOp (baseChangeAction S θ) a y (baseChangeAction S θ d e v) +
              baseChangeAction S θ (baseChangeTrilin S b a y d) e v +
              baseChangeAction S θ d (baseChangeTrilin S b a y e) v) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₃ a c x y e v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ (x + y) e (tripleStructureOp (baseChangeAction S θ) a c v) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ (x + y) e v) +
              baseChangeAction S θ (baseChangeTrilin S b a c (x + y)) e v +
              baseChangeAction S θ (x + y) (baseChangeTrilin S b a c e) v) =
            (baseChangeAction S θ x e (tripleStructureOp (baseChangeAction S θ) a c v) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ x e v) +
              baseChangeAction S θ (baseChangeTrilin S b a c x) e v +
              baseChangeAction S θ x (baseChangeTrilin S b a c e) v) +
            (baseChangeAction S θ y e (tripleStructureOp (baseChangeAction S θ) a c v) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ y e v) +
              baseChangeAction S θ (baseChangeTrilin S b a c y) e v +
              baseChangeAction S θ y (baseChangeTrilin S b a c e) v) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₄ a c d x y v hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d (x + y) (tripleStructureOp (baseChangeAction S θ) a c v) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ d (x + y) v) +
              baseChangeAction S θ (baseChangeTrilin S b a c d) (x + y) v +
              baseChangeAction S θ d (baseChangeTrilin S b a c (x + y)) v) =
            (baseChangeAction S θ d x (tripleStructureOp (baseChangeAction S θ) a c v) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ d x v) +
              baseChangeAction S θ (baseChangeTrilin S b a c d) x v +
              baseChangeAction S θ d (baseChangeTrilin S b a c x) v) +
            (baseChangeAction S θ d y (tripleStructureOp (baseChangeAction S θ) a c v) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ d y v) +
              baseChangeAction S θ (baseChangeTrilin S b a c d) y v +
              baseChangeAction S θ d (baseChangeTrilin S b a c y) v) := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [hrearr, hx, hy, add_zero]
    | ha₅ a c d e x y hx hy =>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hy ⊢
      have hrearr :
          (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) a c (x + y)) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ d e (x + y)) +
              baseChangeAction S θ (baseChangeTrilin S b a c d) e (x + y) +
              baseChangeAction S θ d (baseChangeTrilin S b a c e) (x + y)) =
            (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) a c x) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ d e x) +
              baseChangeAction S θ (baseChangeTrilin S b a c d) e x +
              baseChangeAction S θ d (baseChangeTrilin S b a c e) x) +
            (baseChangeAction S θ d e (tripleStructureOp (baseChangeAction S θ) a c y) -
              tripleStructureOp (baseChangeAction S θ) a c (baseChangeAction S θ d e y) +
              baseChangeAction S θ (baseChangeTrilin S b a c d) e y +
              baseChangeAction S θ d (baseChangeTrilin S b a c e) y) := by
        simp only [map_add]; abel
      rw [hrearr, hx, hy, add_zero]

/-- Base change preserves actions of Lie triple systems. -/
theorem isTripleAction_baseChangeAction (S : Type*) [CommRing S] [Algebra R S]
    {L L' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} {b' : L' →ₗ[R] L' →ₗ[R] L' →ₗ[R] L'}
    {θ : L →ₗ[R] L →ₗ[R] Module.End R L'} (hθ : IsTripleAction b b' θ) :
    IsTripleAction (baseChangeTrilin S b) (baseChangeTrilin S b') (baseChangeAction S θ) where
  toIsTripleRep := isTripleRep_baseChangeAction S hθ.toIsTripleRep
  act_mem_center x y u := by
    rw [mem_tripleCenter_iff]
    intro v w
    induction x, y, u, v, w using tmul_induction₅ (R := R) (S := S) with
    | ht sx sy su sv sw mx my mu mv mw => simp [hθ.act_mem_center mx my mu mv mw]
    | ha₁ a c y u v w ha hc => simp [map_add, ha, hc]
    | ha₂ x a c u v w ha hc => simp [map_add, ha, hc]
    | ha₃ x y a c v w ha hc => simp [map_add, ha, hc]
    | ha₄ x y u a c w ha hc => simp [map_add, ha, hc]
    | ha₅ x y u v a c ha hc => simp [map_add, ha, hc]
  act_triple_eq_zero x y u v w := by
    induction x, y, u, v, w using tmul_induction₅ (R := R) (S := S) with
    | ht sx sy su sv sw mx my mu mv mw => simp [hθ.act_triple_eq_zero mx my mu mv mw]
    | ha₁ a c y u v w ha hc => simp [map_add, ha, hc]
    | ha₂ x a c u v w ha hc => simp [map_add, ha, hc]
    | ha₃ x y a c v w ha hc => simp [map_add, ha, hc]
    | ha₄ x y u a c w ha hc => simp [map_add, ha, hc]
    | ha₅ x y u v a c ha hc => simp [map_add, ha, hc]

end BaseChange

/-! ### Part 5: Non-Vacuity Witness (3D Nilpotent Lie Triple System) -/

section Witness

variable {R : Type*} [CommRing R]

/-- Standard 3-dimensional nilpotent Lie triple system on `Fin 3 → R` with `[e₀, e₁, e₀] = e₂`. -/
def heisenbergTriple : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z k ↦ if k = 2 then (x 0 * y 1 - x 1 * y 0) * z 0 else 0
        map_add' := fun z₁ z₂ ↦ funext fun k ↦ by
          by_cases hk : k = 2 <;> simp [hk, mul_add]
        map_smul' := fun r z ↦ funext fun k ↦ by
          by_cases hk : k = 2 <;> simp [hk]; ring })
    (fun x₁ x₂ y ↦ LinearMap.ext fun z ↦ funext fun k ↦ by
      by_cases hk : k = 2 <;> simp [hk]; ring)
    (fun r x y ↦ LinearMap.ext fun z ↦ funext fun k ↦ by
      by_cases hk : k = 2 <;> simp [hk]; ring)
    (fun x y₁ y₂ ↦ LinearMap.ext fun z ↦ funext fun k ↦ by
      by_cases hk : k = 2 <;> simp [hk]; ring)
    (fun r x y ↦ LinearMap.ext fun z ↦ funext fun k ↦ by
      by_cases hk : k = 2 <;> simp [hk]; ring)

@[simp, grind =]
theorem heisenbergTriple_apply (x y z : Fin 3 → R) (k : Fin 3) :
    heisenbergTriple x y z k = if k = 2 then (x 0 * y 1 - x 1 * y 0) * z 0 else 0 := by rfl

theorem isLieTripleSystem_heisenbergTriple :
    IsLieTripleSystem (heisenbergTriple (R := R)) := by
  rw [isLieTripleSystem_iff]
  refine ⟨fun x z ↦ funext fun k ↦ by
      by_cases hk : k = 2
      · simp [hk]; ring
      · simp [hk],
    fun x y z ↦ funext fun k ↦ by
      by_cases hk : k = 2
      · simp [hk]; ring
      · simp [hk],
    fun u v x y z ↦ funext fun k ↦ by by_cases hk : k = 2 <;> simp [hk]⟩

theorem tripleDerived_le_tripleCenter_heisenbergTriple :
    tripleDerived (heisenbergTriple (R := R)) ≤ tripleCenter (heisenbergTriple (R := R)) := by
  rw [tripleDerived, Submodule.span_le]
  rintro w ⟨x, y, z, rfl⟩ u v
  ext k
  by_cases hk : k = 2 <;> simp [hk]

/-- `heisenbergTriple` is non-abelian over any nontrivial commutative ring `R`. -/
theorem heisenbergTriple_ne_zero [Nontrivial R] :
    (heisenbergTriple (R := R)) ≠ 0 := by
  intro h
  have h01 := congrArg (fun f ↦ f ![1, 0, 0] ![0, 1, 0] ![1, 0, 0] 2) h
  simp at h01

end Witness

end LinearMap

end PaperLib
