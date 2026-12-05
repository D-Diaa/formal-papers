module

public import PaperLib.Analysis.OperatorAlgebraClassification.UnitaryK1
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitization

/-!
# Reduced Non-Unital $K_0$ and $K_1$ Groups

For a non-unital complex $C^*$-algebra $A$, this module defines:
- `NonUnitalK0 A := AddMonoidHom.ker (StarProjection.OrderedK0.map (unitizationFst A))`,
- `NonUnitalK1 A := CStarAlgebra.K1Group (Unitization ℂ A)`,

together with functoriality, non-unital homotopy invariance, natural comparison isomorphisms with
`StarProjection.OrderedK0 D` and `CStarAlgebra.K1Group D` for unital $D$, and standard projection
and unitary representatives.

## Main declarations

- `CStarAlgebra.unitizationFst`, `CStarAlgebra.unitizationInl`,
  `CStarAlgebra.starAlgEquivToNonUnital`, `CStarAlgebra.unitizationEquivProd`,
  `CStarAlgebra.unitizationSndEquivHom`: unitization augmentation, scalar section, and unital
  product splitting $\tilde{D} \simeq_{\star a} \mathbb{C} \times D$.
- `CStarAlgebra.NonUnitalK0`, `CStarAlgebra.NonUnitalK0.instAddCommGroup`,
  `CStarAlgebra.NonUnitalK0.incl`, `CStarAlgebra.NonUnitalK0.retract`,
  `CStarAlgebra.NonUnitalK0.map`, `CStarAlgebra.NonUnitalK0.congr`,
  `CStarAlgebra.NonUnitalK0.ofLevelOne`, `CStarAlgebra.NonUnitalK0.ofProj`,
  `CStarAlgebra.NonUnitalK0.map_eq_of_homotopy`, `CStarAlgebra.NonUnitalK0.map_eq_of_homotopic`,
  `CStarAlgebra.NonUnitalK0.unitalEquiv`, `CStarAlgebra.NonUnitalK0.unitalEquiv_natural`,
  `CStarAlgebra.NonUnitalK0.exists_standard_rep`: reduced non-unital $K_0$-group, functoriality,
  homotopy invariance, unital comparison isomorphism, and scalar-normalized standard projection
  representatives.
- `CStarAlgebra.NonUnitalK1`, `CStarAlgebra.NonUnitalK1.instAddCommGroup`,
  `CStarAlgebra.NonUnitalK1.map`, `CStarAlgebra.NonUnitalK1.congr`,
  `CStarAlgebra.NonUnitalK1.map_eq_of_homotopy`, `CStarAlgebra.NonUnitalK1.map_eq_of_homotopic`,
  `CStarAlgebra.NonUnitalK1.exists_unitary_fst_eq_one`,
  `CStarAlgebra.NonUnitalK1.unitalEquiv`, `CStarAlgebra.NonUnitalK1.unitalEquiv_natural`:
  non-unital $K_1$-group, functoriality, homotopy invariance, scalar-normalized unitary
  representatives, and unital comparison isomorphism.
- `CStarAlgebra.scalarProjComplex`, `CStarAlgebra.exists_unitary_conj_eq_scalarProjComplex`,
  `CStarAlgebra.nontrivial_nonUnitalK0_complex`: complex scalar projection normalization and
  `[Nontrivial]` non-vacuity witness for `NonUnitalK0 ℂ`.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

/-! ### Unitization $*$-Homomorphism Helpers -/

section UnitizationHelpers

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- Scalar augmentation map $\tilde{A} \to^{\star}_1 \mathbb{C}$, `(z, a) ↦ z`. -/
def unitizationFst : Unitization ℂ A →⋆ₐ[ℂ] ℂ where
  toFun x := x.fst
  map_one' := Unitization.fst_one
  map_mul' := Unitization.fst_mul
  map_zero' := Unitization.fst_zero
  map_add' := Unitization.fst_add
  commutes' z := by simp [Unitization.algebraMap_eq_inl]
  map_star' := Unitization.fst_star

/-- Evaluation of `unitizationFst A` returns the scalar coordinate `x.fst`. -/
@[simp, grind =] lemma unitizationFst_apply (x : Unitization ℂ A) :
    unitizationFst A x = x.fst := rfl

/-- `unitizationFst A` sends `Unitization.inl z` to `z`. -/
@[grind =] lemma unitizationFst_inl (z : ℂ) :
    unitizationFst A (Unitization.inl z) = z := rfl

/-- `unitizationFst A` vanishes on elements of the embedded algebra `A`. -/
@[grind =] lemma unitizationFst_inr (a : A) :
    unitizationFst A (a : Unitization ℂ A) = 0 := rfl

/-- Scalar section $\mathbb{C} \to^{\star}_1 \tilde{A}$, `z ↦ inl z`. -/
def unitizationInl : ℂ →⋆ₐ[ℂ] Unitization ℂ A where
  toFun := Unitization.inl
  map_one' := Unitization.inl_one A
  map_mul' := Unitization.inl_mul A
  map_zero' := Unitization.inl_zero A
  map_add' := Unitization.inl_add A
  commutes' z := by simp [Unitization.algebraMap_eq_inl]
  map_star' z := Unitization.inl_star z

/-- Evaluation of `unitizationInl A` returns `Unitization.inl z`. -/
@[simp, grind =] lemma unitizationInl_apply (z : ℂ) :
    unitizationInl A z = Unitization.inl z := rfl

/-- `unitizationInl A` is a right inverse section to `unitizationFst A`. -/
@[simp, grind =] lemma unitizationFst_comp_inl :
    (unitizationFst A).comp (unitizationInl A) = StarAlgHom.id ℂ ℂ := by
  ext z; rfl

/-- Naturality of the scalar augmentation map with respect to `Unitization.starMap`. -/
@[simp, grind =] lemma unitizationFst_comp_starMap {B : Type*} [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    (unitizationFst B).comp (Unitization.starMap φ) = unitizationFst A := by
  refine Unitization.starAlgHom_ext ?_
  ext a
  simp

/-- Naturality of the scalar section with respect to `Unitization.starMap`. -/
@[simp, grind =] lemma starMap_comp_unitizationInl {B : Type*} [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    (Unitization.starMap φ).comp (unitizationInl A) = unitizationInl B := by
  ext z <;> simp [Unitization.algebraMap_eq_inl]

/-- Continuity of `t ↦ Unitization.inl (f t) + g t` into `Unitization ℂ A`. -/
lemma continuous_unitization_mk {T : Type*} [TopologicalSpace T]
    {f : T → ℂ} {g : T → A} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ Unitization.inl (f t) + (g t : Unitization ℂ A)) := by
  have heq : (fun t ↦ Unitization.inl (f t) + (g t : Unitization ℂ A)) =
      fun t ↦ f t • (1 : Unitization ℂ A) + (g t : Unitization ℂ A) := by
    funext t
    rw [← Unitization.algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
  rw [heq]
  exact (hf.smul continuous_const).add (Unitization.continuous_inr.comp hg)

/-- Pointwise continuity of a family of non-unital $*$-algebra homomorphisms lifts to their
unitizations. -/
lemma continuous_starMap_apply {T B : Type*} [TopologicalSpace T] [NonUnitalCStarAlgebra B]
    {H : T → (A →⋆ₙₐ[ℂ] B)} (hcont : ∀ a : A, Continuous fun t ↦ H t a)
    (x : Unitization ℂ A) :
    Continuous fun t ↦ Unitization.starMap (H t) x := by
  have heq : (fun t ↦ Unitization.starMap (H t) x) =
      fun t ↦ Unitization.inl x.fst + ((H t x.snd : B) : Unitization ℂ B) := by
    funext t
    conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
    simp [Unitization.algebraMap_eq_inl]
  rw [heq]
  exact continuous_unitization_mk B continuous_const (hcont x.snd)

/-- Underlying non-unital $*$-algebra homomorphism of a `StarAlgEquiv`. -/
def starAlgEquivToNonUnital {X Y : Type*} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
    (e : X ≃⋆ₐ[ℂ] Y) : X →⋆ₙₐ[ℂ] Y where
  toFun := e
  map_mul' := map_mul e
  map_zero' := map_zero e
  map_add' := map_add e
  map_smul' := map_smul e
  map_star' := map_star e

/-- Evaluation of `starAlgEquivToNonUnital e` coincides with applying `e`. -/
@[simp] lemma starAlgEquivToNonUnital_apply {X Y : Type*} [NonUnitalCStarAlgebra X]
    [NonUnitalCStarAlgebra Y] (e : X ≃⋆ₐ[ℂ] Y) (x : X) :
    starAlgEquivToNonUnital e x = e x := rfl

/-- Canonical unital $*$-algebra isomorphism $\tilde{D} \simeq_{\star a} \mathbb{C} \times D$ when
$D$ is unital. -/
def unitizationEquivProd (D : Type*) [CStarAlgebra D] : Unitization ℂ D ≃⋆ₐ[ℂ] ℂ × D where
  toFun x := (x.fst, algebraMap ℂ D x.fst + x.snd)
  invFun p := Unitization.inl p.1 + ((p.2 - algebraMap ℂ D p.1 : D) : Unitization ℂ D)
  left_inv x := by
    apply Unitization.ext <;> simp
  right_inv p := by
    ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [Unitization.fst_mul, Unitization.snd_mul, map_mul, Prod.snd_mul,
        Algebra.algebraMap_eq_smul_one]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_smul]
      rw [mul_comm y.fst x.fst]
      abel
  map_add' x y := by
    ext
    · simp
    · simp only [Unitization.fst_add, Unitization.snd_add, map_add, Prod.snd_add]
      abel
  map_smul' z x := by
    ext
    · simp
    · simp [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  map_star' x := by
    ext
    · simp
    · simp [Algebra.algebraMap_eq_smul_one]

/-- The first coordinate of `unitizationEquivProd D x` is the scalar part `x.fst`. -/
@[simp, grind =] lemma unitizationEquivProd_fst {D : Type*} [CStarAlgebra D]
    (x : Unitization ℂ D) : (unitizationEquivProd D x).1 = x.fst := rfl

/-- `unitizationEquivProd D` sends an embedded element `a : D` to `(0, a)`. -/
@[simp, grind =] lemma unitizationEquivProd_inr {D : Type*} [CStarAlgebra D] (a : D) :
    unitizationEquivProd D (a : Unitization ℂ D) = (0, a) := by
  ext <;> simp [unitizationEquivProd]

/-- `unitizationEquivProd D` sends `Unitization.inl z` to `(z, algebraMap ℂ D z)`. -/
@[simp, grind =] lemma unitizationEquivProd_inl {D : Type*} [CStarAlgebra D] (z : ℂ) :
    unitizationEquivProd D (Unitization.inl z) = (z, algebraMap ℂ D z) := by
  ext <;> simp [unitizationEquivProd]

/-- Canonical unital splitting $\tilde{D} \to^{\star}_1 D$ sending `(z, d) ↦ z·1 + d` for unital
$D$. -/
def unitizationSndEquivHom (D : Type*) [CStarAlgebra D] : Unitization ℂ D →⋆ₐ[ℂ] D :=
  Unitization.starLift (NonUnitalStarAlgHom.id ℂ D)

/-- Evaluation formula for the unital splitting homomorphism `unitizationSndEquivHom D`. -/
@[simp, grind =] lemma unitizationSndEquivHom_apply {D : Type*} [CStarAlgebra D]
    (x : Unitization ℂ D) :
    unitizationSndEquivHom D x = algebraMap ℂ D x.fst + x.snd := by
  conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
  simp [unitizationSndEquivHom, Unitization.starLift, NonUnitalAlgHom.toAlgHom]

/-- `unitizationSndEquivHom D` acts as the identity on embedded elements `d : D`. -/
@[grind =] lemma unitizationSndEquivHom_inr {D : Type*} [CStarAlgebra D] (d : D) :
    unitizationSndEquivHom D (d : Unitization ℂ D) = d := by
  simp

/-- Naturality of the unital splitting `unitizationSndEquivHom` under unital $*$-homomorphisms. -/
@[simp, grind =] lemma unitizationSndEquivHom_comp_starMap {D₁ D₂ : Type*}
    [CStarAlgebra D₁] [CStarAlgebra D₂] (φ : D₁ →⋆ₐ[ℂ] D₂) :
    (unitizationSndEquivHom D₂).comp (Unitization.starMap φ.toNonUnitalStarAlgHom) =
      φ.comp (unitizationSndEquivHom D₁) := by
  refine Unitization.starAlgHom_ext ?_
  ext a
  simp

end UnitizationHelpers

/-! ### Helper for Composing `OrderedK0.map` Across Generic Star-Hom Classes -/

section OrderedK0MapHelper

/-- Composition of `StarProjection.OrderedK0.map` across non-unital $*$-ring hom classes. -/
lemma orderedK0_map_comp_eq {A B C F G H : Type*}
    [NonUnitalRing A] [StarRing A] [NonUnitalRing B] [StarRing B] [NonUnitalRing C] [StarRing C]
    [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    [FunLike G B C] [NonUnitalRingHomClass G B C] [StarHomClass G B C]
    [FunLike H A C] [NonUnitalRingHomClass H A C] [StarHomClass H A C]
    (g : G) (f : F) (h : H) (hcomp : ∀ x : A, g (f x) = h x) :
    (StarProjection.OrderedK0.map g).comp (StarProjection.OrderedK0.map f) =
      StarProjection.OrderedK0.map h := by
  let f' : A →⋆ₙ+* B :=
    { toFun := f, map_zero' := map_zero f, map_add' := map_add f, map_mul' := map_mul f,
      map_star' := map_star f }
  let g' : B →⋆ₙ+* C :=
    { toFun := g, map_zero' := map_zero g, map_add' := map_add g, map_mul' := map_mul g,
      map_star' := map_star g }
  have hg : StarProjection.OrderedK0.map g = StarProjection.OrderedK0.map g' :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  have hf : StarProjection.OrderedK0.map f = StarProjection.OrderedK0.map f' :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  rw [hg, hf, ← StarProjection.OrderedK0.map_comp]
  exact StarProjection.OrderedK0.map_congr hcomp

/-- Composition of `StarProjection.OrderedK0.map` equal to the identity homomorphism. -/
lemma orderedK0_map_comp_eq_id {A B F G : Type*}
    [NonUnitalRing A] [StarRing A] [NonUnitalRing B] [StarRing B]
    [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    [FunLike G B A] [NonUnitalRingHomClass G B A] [StarHomClass G B A]
    (g : G) (f : F) (hcomp : ∀ x : A, g (f x) = x) :
    (StarProjection.OrderedK0.map g).comp (StarProjection.OrderedK0.map f) =
      AddMonoidHom.id (StarProjection.OrderedK0 A) :=
  (orderedK0_map_comp_eq g f (NonUnitalStarRingHom.id A) hcomp).trans
    StarProjection.OrderedK0.map_id

/-- `StarProjection.OrderedK0.map` of an identity-acting homomorphism is the identity. -/
lemma orderedK0_map_eq_id {A F : Type*}
    [NonUnitalRing A] [StarRing A]
    [FunLike F A A] [NonUnitalRingHomClass F A A] [StarHomClass F A A]
    (f : F) (hf : ∀ x : A, f x = x) :
    StarProjection.OrderedK0.map f = AddMonoidHom.id (StarProjection.OrderedK0 A) :=
  (StarProjection.OrderedK0.map_congr (ψ := NonUnitalStarRingHom.id A) hf).trans
    StarProjection.OrderedK0.map_id

end OrderedK0MapHelper

/-! ### Non-Unital $K_0$ and $K_1$ Definitions and Functoriality -/

section NonUnitalKDefs

/-- Non-unital $K_0$-group $K_0(A) \coloneqq \ker(K_0(\tilde{A}) \to K_0(\mathbb{C}))$. -/
def NonUnitalK0 (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  AddMonoidHom.ker (StarProjection.OrderedK0.map (unitizationFst A))

namespace NonUnitalK0

/-- Additive commutative group structure on `NonUnitalK0 A`. -/
instance instAddCommGroup (A : Type*) [NonUnitalCStarAlgebra A] :
    AddCommGroup (NonUnitalK0 A) :=
  inferInstanceAs
    (AddCommGroup (AddMonoidHom.ker (StarProjection.OrderedK0.map (unitizationFst A))))

end NonUnitalK0

/-- Non-unital $K_1$-group $K_1(A) \coloneqq K_1(\tilde{A})$. -/
def NonUnitalK1 (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  K1Group (Unitization ℂ A)

namespace NonUnitalK1

/-- Additive commutative group structure on `NonUnitalK1 A`. -/
instance instAddCommGroup (A : Type*) [NonUnitalCStarAlgebra A] :
    AddCommGroup (NonUnitalK1 A) :=
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  K1Group.instAddCommGroup

end NonUnitalK1

namespace NonUnitalK0

section ExplicitA

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- Canonical inclusion `NonUnitalK0 A →+ OrderedK0 (Unitization ℂ A)`. -/
def incl : NonUnitalK0 A →+ StarProjection.OrderedK0 (Unitization ℂ A) :=
  (AddMonoidHom.ker (StarProjection.OrderedK0.map (unitizationFst A))).subtype

/-- Injectivity of the canonical inclusion `NonUnitalK0.incl A`. -/
lemma incl_injective : Function.Injective (incl A) := Subtype.val_injective

/-- Canonical retraction $K_0(\tilde{A}) \to_+ K_0(A)$ sending
$x \mapsto x - \mathrm{inl}_*(\mathrm{fst}_*(x))$. -/
def retract : StarProjection.OrderedK0 (Unitization ℂ A) →+ NonUnitalK0 A where
  toFun x :=
    ⟨x - StarProjection.OrderedK0.map (unitizationInl A)
        (StarProjection.OrderedK0.map (unitizationFst A) x), by
      change StarProjection.OrderedK0.map (unitizationFst A) _ = 0
      rw [map_sub]
      have hcomp := orderedK0_map_comp_eq_id (unitizationFst A) (unitizationInl A) (fun _ ↦ rfl)
      have hid := DFunLike.congr_fun hcomp (StarProjection.OrderedK0.map (unitizationFst A) x)
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hid
      rw [hid, sub_self]⟩
  map_zero' := Subtype.ext (by
    change (0 - StarProjection.OrderedK0.map (unitizationInl A)
      (StarProjection.OrderedK0.map (unitizationFst A) 0)) = 0
    simp)
  map_add' x y := Subtype.ext (by
    change x + y - StarProjection.OrderedK0.map (unitizationInl A)
        (StarProjection.OrderedK0.map (unitizationFst A) (x + y)) =
      (x - StarProjection.OrderedK0.map (unitizationInl A)
        (StarProjection.OrderedK0.map (unitizationFst A) x)) +
      (y - StarProjection.OrderedK0.map (unitizationInl A)
        (StarProjection.OrderedK0.map (unitizationFst A) y))
    rw [map_add, map_add]
    abel)

end ExplicitA

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Underlying element of `StarProjection.OrderedK0 (Unitization ℂ A)`. -/
def val (x : NonUnitalK0 A) : StarProjection.OrderedK0 (Unitization ℂ A) := x.1

/-- Every element of `NonUnitalK0 A` lies in the kernel of `OrderedK0.map (unitizationFst A)`. -/
lemma val_mem (x : NonUnitalK0 A) :
    StarProjection.OrderedK0.map (unitizationFst A) x.val = 0 := x.2

/-- Extensionality for `NonUnitalK0 A` via the underlying element in
`OrderedK0 (Unitization ℂ A)`. -/
@[ext] lemma ext {x y : NonUnitalK0 A} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The underlying element of `0 : NonUnitalK0 A` is `0`. -/
@[simp] lemma val_zero : (0 : NonUnitalK0 A).val = 0 := rfl

/-- The underlying element of a sum in `NonUnitalK0 A` is the sum of underlying elements. -/
@[simp] lemma val_add (x y : NonUnitalK0 A) : (x + y).val = x.val + y.val := rfl

/-- The underlying element of a difference in `NonUnitalK0 A` is the difference of underlying
elements. -/
@[simp] lemma val_sub (x y : NonUnitalK0 A) : (x - y).val = x.val - y.val := rfl

/-- The underlying element of `-x` in `NonUnitalK0 A` is `-x.val`. -/
@[simp] lemma val_neg (x : NonUnitalK0 A) : (-x).val = -x.val := rfl

/-- Evaluation of `NonUnitalK0.incl A` returns the underlying element `x.val`. -/
@[simp] lemma incl_apply (x : NonUnitalK0 A) : incl A x = x.val := rfl

/-- `NonUnitalK0.retract A` is a left inverse to `NonUnitalK0.val`. -/
@[simp] lemma retract_val (x : NonUnitalK0 A) : retract A x.val = x := by
  ext
  change x.val - StarProjection.OrderedK0.map (unitizationInl A)
      (StarProjection.OrderedK0.map (unitizationFst A) x.val) = x.val
  rw [x.val_mem, map_zero, sub_zero]

/-- Functorial group homomorphism $K_0(\varphi) : K_0(A) \to_+ K_0(B)$ for non-unital
$\varphi : A \to^{\star} B$. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : NonUnitalK0 A →+ NonUnitalK0 B where
  toFun x :=
    ⟨StarProjection.OrderedK0.map (Unitization.starMap φ) x.val, by
      change StarProjection.OrderedK0.map (unitizationFst B)
          (StarProjection.OrderedK0.map (Unitization.starMap φ) x.val) = 0
      have hcomp := orderedK0_map_comp_eq (unitizationFst B) (Unitization.starMap φ)
        (unitizationFst A) (fun y ↦ DFunLike.congr_fun (unitizationFst_comp_starMap A φ) y)
      exact (DFunLike.congr_fun hcomp x.val).trans x.2⟩
  map_zero' := ext (map_zero _)
  map_add' x y := ext (map_add _ x.val y.val)

/-- Underlying value of `NonUnitalK0.map φ x` in `OrderedK0 (Unitization ℂ B)`. -/
@[simp, grind =] lemma val_map (φ : A →⋆ₙₐ[ℂ] B) (x : NonUnitalK0 A) :
    (map φ x).val = StarProjection.OrderedK0.map (Unitization.starMap φ) x.val := rfl

/-- Pointwise equal non-unital $*$-algebra homomorphisms induce equal maps on `NonUnitalK0 A`. -/
lemma map_congr {φ ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a : A, φ a = ψ a) : map φ = map ψ := by
  have heq : φ = ψ := NonUnitalStarAlgHom.ext h
  rw [heq]

/-- Identity functoriality $K_0(\mathrm{id}_A) = \mathrm{id}_{K_0(A)}$ for `NonUnitalK0`. -/
@[simp] lemma map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (NonUnitalK0 A) := by
  ext x
  rw [AddMonoidHom.id_apply, val_map, Unitization.starMap_id]
  exact DFunLike.congr_fun (orderedK0_map_eq_id (StarAlgHom.id ℂ (Unitization ℂ A)) fun _ ↦ rfl)
    x.val

/-- Composition functoriality $K_0(\psi \circ \varphi) = K_0(\psi) \circ K_0(\varphi)$ for
`NonUnitalK0`. -/
@[simp] lemma map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext x
  simp only [AddMonoidHom.comp_apply, val_map, Unitization.starMap_comp]
  have hcomp := orderedK0_map_comp_eq (Unitization.starMap ψ) (Unitization.starMap φ)
    ((Unitization.starMap ψ).comp (Unitization.starMap φ)) (fun _ ↦ rfl)
  exact (DFunLike.congr_fun hcomp x.val).symm

/-- Additive group isomorphism $K_0(A) \simeq_+ K_0(B)$ induced by a non-unital $*$-isomorphism. -/
def congr (e : A ≃⋆ₐ[ℂ] B) : NonUnitalK0 A ≃+ NonUnitalK0 B where
  toFun := map (starAlgEquivToNonUnital e)
  invFun := map (starAlgEquivToNonUnital e.symm)
  left_inv x := by
    rw [← AddMonoidHom.comp_apply, ← map_comp,
      show (starAlgEquivToNonUnital e.symm).comp (starAlgEquivToNonUnital e) =
        NonUnitalStarAlgHom.id ℂ A by ext a; exact e.symm_apply_apply a,
      map_id, AddMonoidHom.id_apply]
  right_inv y := by
    rw [← AddMonoidHom.comp_apply, ← map_comp,
      show (starAlgEquivToNonUnital e).comp (starAlgEquivToNonUnital e.symm) =
        NonUnitalStarAlgHom.id ℂ B by ext b; exact e.apply_symm_apply b,
      map_id, AddMonoidHom.id_apply]
  map_add' := map_add _

/-- Evaluation of `NonUnitalK0.congr e` coincides with `NonUnitalK0.map` on the underlying
non-unital $*$-algebra homomorphism. -/
@[simp] lemma congr_apply (e : A ≃⋆ₐ[ℂ] B) (x : NonUnitalK0 A) :
    congr e x = map (starAlgEquivToNonUnital e) x := rfl

/-- Level-$1$ $K_0$-class $[p]_0 \in K_0(A)$ of a projection $p \in A$. -/
def ofLevelOne (p : A) (hp : IsStarProjection p) : NonUnitalK0 A :=
  ⟨StarProjection.k0OfLevelOne ((Unitization.inrNonUnitalStarAlgHom ℂ A) p)
      (hp.map (Unitization.inrNonUnitalStarAlgHom ℂ A)),
    by
      change StarProjection.OrderedK0.map (unitizationFst A) _ = 0
      rw [StarProjection.OrderedK0.map_k0OfLevelOne]
      simp⟩

/-- Matrix projection class $[n, p]_0 \in K_0(A)$ of $p \in M_n(A)$. -/
def ofProj {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) : NonUnitalK0 A :=
  ⟨StarProjection.k0OfProj (p.map (Unitization.inrNonUnitalStarAlgHom ℂ A))
      (StarProjection.MatrixProjection.isStarProjection_map_matrix
        (Unitization.inrNonUnitalStarAlgHom ℂ A) hp),
    by
      change StarProjection.OrderedK0.map (unitizationFst A) _ = 0
      rw [StarProjection.OrderedK0.map_k0OfProj]
      have hz : (p.map (Unitization.inrNonUnitalStarAlgHom ℂ A)).map (unitizationFst A) = 0 := by
        ext i j; simp
      simp [hz]⟩

/-- Non-unital homotopy invariance of $K_0$. -/
theorem map_eq_of_homotopy {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) :
    map (H 0) = map (H 1) := by
  ext x
  exact DFunLike.congr_fun
    (StarProjection.OrderedK0.map_eq_of_homotopy (φ := fun t ↦ Unitization.starMap (H t))
      (continuous_starMap_apply A hcont)) x.val

/-- Homotopic non-unital $*$-algebra homomorphisms induce equal homomorphisms on
`NonUnitalK0`. -/
theorem map_eq_of_homotopic {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) : map φ₀ = map φ₁ := by
  rcases h with ⟨_, hcont, rfl, rfl⟩
  exact map_eq_of_homotopy hcont

/-- Natural comparison isomorphism $K_0^{\mathrm{unital}}(D) \simeq_+ K_0(D)$ for unital $D$. -/
def unitalEquiv (D : Type*) [CStarAlgebra D] : StarProjection.OrderedK0 D ≃+ NonUnitalK0 D :=
  let fwd : StarProjection.OrderedK0 D →+ NonUnitalK0 D :=
    { toFun := fun x ↦
        ⟨StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ D) x, by
          change StarProjection.OrderedK0.map (unitizationFst D)
              (StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ D) x) = 0
          have hcomp : (StarProjection.OrderedK0.map (unitizationFst D)).comp
              (StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ D)) = 0 := by
            rw [orderedK0_map_comp_eq (unitizationFst D) (Unitization.inrNonUnitalStarAlgHom ℂ D)
              (0 : D →⋆ₙₐ[ℂ] ℂ) (fun _ ↦ rfl)]
            refine StarProjection.OrderedK0.hom_ext fun y ↦ ?_
            refine StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) y
            rw [StarProjection.OrderedK0.map_toOrderedK0, StarProjection.ProjectionMonoid.map_mk]
            change StarProjection.k0OfProj (P.proj.map (0 : D →⋆ₙₐ[ℂ] ℂ)) _ = 0
            have hz : P.proj.map (0 : D →⋆ₙₐ[ℂ] ℂ) = 0 := Matrix.ext fun _ _ ↦ rfl
            have h0 : StarProjection.k0OfProj (P.proj.map (0 : D →⋆ₙₐ[ℂ] ℂ))
                (StarProjection.MatrixProjection.isStarProjection_map_matrix _
                  P.isStarProjection) =
                StarProjection.k0OfProj (0 : Matrix (Fin P.size) (Fin P.size) ℂ) (.zero _) := by
              simp only [hz]
            exact h0.trans (StarProjection.k0OfProj_zero (A := ℂ) P.size)
          exact DFunLike.congr_fun hcomp x⟩
      map_zero' := ext (map_zero _)
      map_add' := fun x y ↦ ext (map_add _ x y) }
  let bwd : NonUnitalK0 D →+ StarProjection.OrderedK0 D :=
    (StarProjection.OrderedK0.map (unitizationSndEquivHom D)).comp (incl D)
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      have hcomp := orderedK0_map_comp_eq_id (unitizationSndEquivHom D)
        (Unitization.inrNonUnitalStarAlgHom ℂ D) (fun a ↦ by simp)
      exact DFunLike.congr_fun hcomp x
    right_inv := fun x ↦ by
      ext
      let e := unitizationEquivProd D
      let prodEq := (StarProjection.OrderedK0.congrStarAlgEquiv e).trans
        StarProjection.OrderedK0.prodAddEquiv
      apply prodEq.injective
      ext
      · change StarProjection.OrderedK0.map StarProjection.ProjectionMonoid.fstStarRingHom
            (StarProjection.OrderedK0.map e (fwd (bwd x)).val) =
          StarProjection.OrderedK0.map StarProjection.ProjectionMonoid.fstStarRingHom
            (StarProjection.OrderedK0.map e x.val)
        have hf := orderedK0_map_comp_eq StarProjection.ProjectionMonoid.fstStarRingHom
          e (unitizationFst D) (fun _ ↦ rfl)
        have hfx := DFunLike.congr_fun hf (fwd (bwd x)).val
        have hfy := DFunLike.congr_fun hf x.val
        simp only [AddMonoidHom.comp_apply] at hfx hfy
        rw [hfx, hfy, (fwd (bwd x)).val_mem, x.val_mem]
      · change StarProjection.OrderedK0.map StarProjection.ProjectionMonoid.sndStarRingHom
            (StarProjection.OrderedK0.map e (fwd (bwd x)).val) =
          StarProjection.OrderedK0.map StarProjection.ProjectionMonoid.sndStarRingHom
            (StarProjection.OrderedK0.map e x.val)
        have hs := orderedK0_map_comp_eq StarProjection.ProjectionMonoid.sndStarRingHom
          e (unitizationSndEquivHom D) (fun z ↦ by
            simp [e, unitizationEquivProd, unitizationSndEquivHom_apply])
        have hsx := DFunLike.congr_fun hs (fwd (bwd x)).val
        have hsy := DFunLike.congr_fun hs x.val
        simp only [AddMonoidHom.comp_apply] at hsx hsy
        rw [hsx, hsy]
        have hcomp := orderedK0_map_comp_eq_id (unitizationSndEquivHom D)
          (Unitization.inrNonUnitalStarAlgHom ℂ D) (fun a ↦ by simp)
        exact DFunLike.congr_fun hcomp (bwd x)
    map_add' := map_add fwd }

/-- Naturality of the unital comparison isomorphism `NonUnitalK0.unitalEquiv`. -/
lemma unitalEquiv_natural {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) (x : StarProjection.OrderedK0 D₁) :
    map φ (unitalEquiv D₁ x) = unitalEquiv D₂ (StarProjection.OrderedK0.map φ x) := by
  ext
  change StarProjection.OrderedK0.map (Unitization.starMap φ)
      (StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ D₁) x) =
    StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ D₂)
      (StarProjection.OrderedK0.map φ x)
  have h1 := orderedK0_map_comp_eq (Unitization.starMap φ)
    (Unitization.inrNonUnitalStarAlgHom ℂ D₁)
    ((Unitization.inrNonUnitalStarAlgHom ℂ D₂).comp φ) (fun a ↦ by simp)
  have h2 := orderedK0_map_comp_eq (Unitization.inrNonUnitalStarAlgHom ℂ D₂) φ
    ((Unitization.inrNonUnitalStarAlgHom ℂ D₂).comp φ) (fun _ ↦ rfl)
  exact (DFunLike.congr_fun (h1.trans h2.symm) x)

/-- For unital $C^*$-algebras, `NonUnitalK0.map φ` is bijective iff `OrderedK0.map φ` is
bijective. -/
lemma map_bijective_iff_orderedK0 {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) :
    Function.Bijective (map φ) ↔ Function.Bijective (StarProjection.OrderedK0.map φ) := by
  have heq : (map φ : NonUnitalK0 D₁ → NonUnitalK0 D₂) ∘ unitalEquiv D₁ =
      unitalEquiv D₂ ∘ StarProjection.OrderedK0.map φ :=
    funext (unitalEquiv_natural φ)
  constructor
  · intro h
    have hcomp : Function.Bijective (unitalEquiv D₂ ∘ StarProjection.OrderedK0.map φ) := by
      rw [← heq]; exact h.comp (unitalEquiv D₁).bijective
    exact (Function.Bijective.of_comp_iff' (unitalEquiv D₂).bijective _).mp hcomp
  · intro h
    have hcomp : Function.Bijective
        ((map φ : NonUnitalK0 D₁ → NonUnitalK0 D₂) ∘ unitalEquiv D₁) := by
      rw [heq]; exact (unitalEquiv D₂).bijective.comp h
    exact (Function.Bijective.of_comp_iff _ (unitalEquiv D₁).bijective).mp hcomp

end NonUnitalK0

namespace NonUnitalK1

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Functorial group homomorphism $K_1(\varphi) : K_1(A) \to_+ K_1(B)$ for non-unital
$\varphi : A \to^{\star} B$. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : NonUnitalK1 A →+ NonUnitalK1 B :=
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder (Unitization ℂ B)
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  K1Group.map (Unitization.starMap φ)

/-- Pointwise equal non-unital $*$-algebra homomorphisms induce equal maps on `NonUnitalK1 A`. -/
lemma map_congr {φ ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a : A, φ a = ψ a) : map φ = map ψ := by
  have heq : φ = ψ := NonUnitalStarAlgHom.ext h
  rw [heq]

/-- Identity functoriality $K_1(\mathrm{id}_A) = \mathrm{id}_{K_1(A)}$ for `NonUnitalK1`. -/
@[simp] lemma map_id : map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (NonUnitalK1 A) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  change K1Group.map (Unitization.starMap (NonUnitalStarAlgHom.id ℂ A)) = AddMonoidHom.id _
  rw [Unitization.starMap_id, K1Group.map_id]

/-- Composition functoriality $K_1(\psi \circ \varphi) = K_1(\psi) \circ K_1(\varphi)$ for
`NonUnitalK1`. -/
@[simp] lemma map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder (Unitization ℂ B)
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  let _ : PartialOrder (Unitization ℂ C) := CStarAlgebra.spectralOrder (Unitization ℂ C)
  let _ : StarOrderedRing (Unitization ℂ C) := CStarAlgebra.spectralOrderedRing (Unitization ℂ C)
  change K1Group.map (Unitization.starMap (ψ.comp φ)) =
    (K1Group.map (Unitization.starMap ψ)).comp (K1Group.map (Unitization.starMap φ))
  rw [Unitization.starMap_comp, K1Group.map_comp]

/-- Additive group isomorphism $K_1(A) \simeq_+ K_1(B)$ induced by a non-unital $*$-isomorphism. -/
def congr (e : A ≃⋆ₐ[ℂ] B) : NonUnitalK1 A ≃+ NonUnitalK1 B where
  toFun := map (starAlgEquivToNonUnital e)
  invFun := map (starAlgEquivToNonUnital e.symm)
  left_inv x := by
    rw [← AddMonoidHom.comp_apply, ← map_comp,
      show (starAlgEquivToNonUnital e.symm).comp (starAlgEquivToNonUnital e) =
        NonUnitalStarAlgHom.id ℂ A by ext a; exact e.symm_apply_apply a,
      map_id, AddMonoidHom.id_apply]
  right_inv y := by
    rw [← AddMonoidHom.comp_apply, ← map_comp,
      show (starAlgEquivToNonUnital e).comp (starAlgEquivToNonUnital e.symm) =
        NonUnitalStarAlgHom.id ℂ B by ext b; exact e.apply_symm_apply b,
      map_id, AddMonoidHom.id_apply]
  map_add' := map_add _

/-- Evaluation of `NonUnitalK1.congr e` coincides with `NonUnitalK1.map` on the underlying
non-unital $*$-algebra homomorphism. -/
@[simp] lemma congr_apply (e : A ≃⋆ₐ[ℂ] B) (x : NonUnitalK1 A) :
    congr e x = map (starAlgEquivToNonUnital e) x := rfl

/-- Non-unital homotopy invariance of $K_1$. -/
theorem map_eq_of_homotopy {H : unitInterval → (A →⋆ₙₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ H t a) :
    map (H 0) = map (H 1) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder (Unitization ℂ B)
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  exact K1Group.map_eq_of_homotopy (φ := fun t ↦ Unitization.starMap (H t))
    (continuous_starMap_apply A hcont)

/-- Homotopic non-unital $*$-algebra homomorphisms induce equal homomorphisms on
`NonUnitalK1`. -/
theorem map_eq_of_homotopic {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) : map φ₀ = map φ₁ := by
  rcases h with ⟨_, hcont, rfl, rfl⟩
  exact map_eq_of_homotopy hcont

/-- Standard representative in `NonUnitalK1 A`: every element is represented by a unitary
matrix $u \in \mathcal{U}(M_n(\tilde{A}))$ with scalar part `unitizationFst A` equal to $1$. -/
theorem exists_unitary_fst_eq_one (x : NonUnitalK1 A) :
    ∃ (n : ℕ) (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A))),
      mapMatrixUnitary n (unitizationFst A) u = 1 ∧
      x = k1OfUnitary u := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  refine K1Group.ind (fun {n} u ↦ ?_) x
  let c : unitary (CStarMatrix (Fin n) (Fin n) ℂ) := mapMatrixUnitary n (unitizationFst A) u
  let cinl : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A)) :=
    mapMatrixUnitary n (unitizationInl A) c
  refine ⟨n, u * cinl⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv]
    have hc : mapMatrixUnitary n (unitizationFst A) cinl = c :=
      Subtype.ext <| CStarMatrix.ext fun i j ↦ by
        simp [cinl, coe_mapMatrixUnitary_apply]
    rw [hc, mul_inv_cancel]
  · have hmem : cinl ∈
        Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A))) :=
      mapMatrixUnitary_mem_pathComponentOne n (unitizationInl A)
        (unitary_mem_pathComponentOne_cstarMatrix_complex n c)
    rw [k1OfUnitary_mul, k1OfUnitary_inv, k1OfUnitary_eq_zero_of_mem_pathComponentOne hmem,
      neg_zero, add_zero]

/-- $K_1(\mathbb{C}) = 0$. -/
lemma k1Group_complex_eq_zero (a : K1Group ℂ) : a = 0 :=
  K1Group.ind (fun {n} u ↦
    k1OfUnitary_eq_zero_of_mem_pathComponentOne
      (unitary_mem_pathComponentOne_cstarMatrix_complex n u)) a

/-- Natural comparison isomorphism $K_1(D) \simeq_+ K_1^{\mathrm{unital}}(D)$ for unital $D$. -/
def unitalEquiv (D : Type*) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] :
    NonUnitalK1 D ≃+ K1Group D :=
  let _ : PartialOrder (Unitization ℂ D) := CStarAlgebra.spectralOrder (Unitization ℂ D)
  let _ : StarOrderedRing (Unitization ℂ D) := CStarAlgebra.spectralOrderedRing (Unitization ℂ D)
  let e1 : NonUnitalK1 D ≃+ K1Group (ℂ × D) := K1Group.congr (unitizationEquivProd D)
  let e2 : K1Group (ℂ × D) ≃+ K1Group ℂ × K1Group D := K1Group.prodAddEquiv
  let e3 : K1Group ℂ × K1Group D ≃+ K1Group D :=
    { toFun := Prod.snd
      invFun := fun y ↦ (0, y)
      left_inv := fun ⟨a, _⟩ ↦ Prod.ext (k1Group_complex_eq_zero a).symm rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  (e1.trans e2).trans e3

/-- Evaluation of `NonUnitalK1.unitalEquiv D` coincides with `K1Group.map` along the unital
splitting `unitizationSndEquivHom D`. -/
lemma unitalEquiv_apply (D : Type*) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (x : NonUnitalK1 D) :
    unitalEquiv D x =
      (let _ : PartialOrder (Unitization ℂ D) := CStarAlgebra.spectralOrder (Unitization ℂ D)
       let _ : StarOrderedRing (Unitization ℂ D) :=
         CStarAlgebra.spectralOrderedRing (Unitization ℂ D)
       K1Group.map (unitizationSndEquivHom D) x) := by
  let _ : PartialOrder (Unitization ℂ D) := CStarAlgebra.spectralOrder (Unitization ℂ D)
  let _ : StarOrderedRing (Unitization ℂ D) := CStarAlgebra.spectralOrderedRing (Unitization ℂ D)
  let y : K1Group (Unitization ℂ D) := x
  change (K1Group.prodAddEquiv (K1Group.map (unitizationEquivProd D).toStarAlgHom y)).2 =
    K1Group.map (unitizationSndEquivHom D) y
  rw [K1Group.prodAddEquiv_apply]
  change ((K1Group.map (StarAlgHom.snd ℂ ℂ D)).comp
      (K1Group.map (unitizationEquivProd D).toStarAlgHom)) y =
    K1Group.map (unitizationSndEquivHom D) y
  rw [← K1Group.map_comp]
  have heq : (StarAlgHom.snd ℂ ℂ D).comp (unitizationEquivProd D).toStarAlgHom =
      unitizationSndEquivHom D := by
    refine Unitization.starAlgHom_ext ?_
    ext a
    simp [unitizationEquivProd]
  rw [heq]

/-- Naturality of the unital comparison isomorphism `NonUnitalK1.unitalEquiv`. -/
lemma unitalEquiv_natural {D₁ D₂ : Type*} [CStarAlgebra D₁] [PartialOrder D₁] [StarOrderedRing D₁]
    [CStarAlgebra D₂] [PartialOrder D₂] [StarOrderedRing D₂] (φ : D₁ →⋆ₐ[ℂ] D₂)
    (x : NonUnitalK1 D₁) :
    unitalEquiv D₂ (map φ.toNonUnitalStarAlgHom x) = K1Group.map φ (unitalEquiv D₁ x) := by
  let _ : PartialOrder (Unitization ℂ D₁) := CStarAlgebra.spectralOrder (Unitization ℂ D₁)
  let _ : StarOrderedRing (Unitization ℂ D₁) := CStarAlgebra.spectralOrderedRing (Unitization ℂ D₁)
  let _ : PartialOrder (Unitization ℂ D₂) := CStarAlgebra.spectralOrder (Unitization ℂ D₂)
  let _ : StarOrderedRing (Unitization ℂ D₂) := CStarAlgebra.spectralOrderedRing (Unitization ℂ D₂)
  let y : K1Group (Unitization ℂ D₁) := x
  rw [unitalEquiv_apply, unitalEquiv_apply]
  change ((K1Group.map (unitizationSndEquivHom D₂)).comp
      (K1Group.map (Unitization.starMap φ.toNonUnitalStarAlgHom))) y =
    ((K1Group.map φ).comp (K1Group.map (unitizationSndEquivHom D₁))) y
  rw [← K1Group.map_comp, ← K1Group.map_comp, unitizationSndEquivHom_comp_starMap]

/-- For unital $C^*$-algebras, `NonUnitalK1.map` along a unital $*$-homomorphism $\varphi$ is
bijective iff `K1Group.map φ` is bijective. -/
lemma map_bijective_iff_k1Group {D₁ D₂ : Type*} [CStarAlgebra D₁] [PartialOrder D₁]
    [StarOrderedRing D₁] [CStarAlgebra D₂] [PartialOrder D₂] [StarOrderedRing D₂]
    (φ : D₁ →⋆ₐ[ℂ] D₂) :
    Function.Bijective (map φ.toNonUnitalStarAlgHom) ↔ Function.Bijective (K1Group.map φ) := by
  have heq : (unitalEquiv D₂ : NonUnitalK1 D₂ → K1Group D₂) ∘ map φ.toNonUnitalStarAlgHom =
      K1Group.map φ ∘ unitalEquiv D₁ := funext (unitalEquiv_natural φ)
  constructor
  · intro h
    have hcomp : Function.Bijective (K1Group.map φ ∘ unitalEquiv D₁) := by
      rw [← heq]; exact (unitalEquiv D₂).bijective.comp h
    exact (Function.Bijective.of_comp_iff _ (unitalEquiv D₁).bijective).mp hcomp
  · intro h
    have hcomp : Function.Bijective ((unitalEquiv D₂ : NonUnitalK1 D₂ → K1Group D₂) ∘
        map φ.toNonUnitalStarAlgHom) := by
      rw [heq]; exact h.comp (unitalEquiv D₁).bijective
    exact (Function.Bijective.of_comp_iff' (unitalEquiv D₂).bijective _).mp hcomp

end NonUnitalK1

end NonUnitalKDefs

/-! ### Standard Representation of `NonUnitalK0` -/

section StandardK0

/-- Scalar diagonal projection $\mathrm{diag}(1_r, 0_{N-r}) \in M_N(\mathbb{C})$. -/
def scalarProjComplex (N r : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i : Fin N ↦ if i.1 < r then (1 : ℂ) else 0

/-- Every scalar diagonal matrix `scalarProjComplex N r` is a $*$-projection. -/
lemma isStarProjection_scalarProjComplex (N r : ℕ) :
    IsStarProjection (scalarProjComplex N r) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [scalarProjComplex, Matrix.mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij]
  · ext i j
    simp only [scalarProjComplex, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]

/-- The trace of `scalarProjComplex N r` equals $r$ whenever $r \le N$. -/
lemma scalarProjComplex_trace {N r : ℕ} (hr : r ≤ N) :
    (scalarProjComplex N r).trace = (r : ℂ) := by
  rw [scalarProjComplex, Matrix.trace_diagonal]
  have hcard : (Finset.univ.filter fun i : Fin N ↦ i.1 < r).card = r := by
    let f : Fin r ↪ Fin N := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
    have hset : Finset.univ.filter (fun i : Fin N ↦ i.1 < r) = Finset.univ.map f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, f]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hset, Finset.card_map, Finset.card_fin]
  simp [hcard]

/-- Complex unitary conjugation bringing any rank-$r$ projection $M \in M_N(\mathbb{C})$ to
`scalarProjComplex N r`. -/
lemma exists_unitary_conj_eq_scalarProjComplex {N r : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : IsStarProjection M) (htr : M.trace = (r : ℂ)) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * M * U = scalarProjComplex N r := by
  obtain ⟨r₁, W₁, hr₁_le, hW₁_left, hW₁_right, htr₁⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex M hM
  obtain ⟨r₂, W₂, hr₂_le, hW₂_left, hW₂_right, htr₂⟩ :=
    StarProjection.exists_isometry_decomp_of_isStarProjection_complex (1 - M) hM.one_sub
  have hr1 : r₁ = r := Nat.cast_injective (R := ℂ) (htr₁.symm.trans htr)
  have hr12 : r₁ + r₂ = N := by
    apply Nat.cast_injective (R := ℂ)
    push_cast
    rw [← htr₁, ← htr₂, ← Matrix.trace_add, add_sub_cancel, Matrix.trace_one, Fintype.card_fin]
  have hr_le : r ≤ N := by omega
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
    if hj : j.1 < r₁ then W₁ i ⟨j.1, hj⟩
    else W₂ i ⟨j.1 - r₁, by omega⟩
  have hW12 : W₁ᴴ * W₂ = 0 := by
    have hmul : M * (1 - M) = 0 := by rw [mul_sub, mul_one, hM.isIdempotentElem.eq, sub_self]
    calc W₁ᴴ * W₂ = (1 : Matrix (Fin r₁) (Fin r₁) ℂ) * W₁ᴴ *
            (W₂ * (1 : Matrix (Fin r₂) (Fin r₂) ℂ)) := by simp
      _ = (W₁ᴴ * W₁) * W₁ᴴ * (W₂ * (W₂ᴴ * W₂)) := by rw [hW₁_left, hW₂_left]
      _ = W₁ᴴ * ((W₁ * W₁ᴴ) * (W₂ * W₂ᴴ)) * W₂ := by simp only [Matrix.mul_assoc]
      _ = W₁ᴴ * (M * (1 - M)) * W₂ := by rw [hW₁_right, hW₂_right]
      _ = 0 := by rw [hmul, Matrix.mul_zero, Matrix.zero_mul]
  have hW21 : W₂ᴴ * W₁ = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hW12
  have hUU1 : Uᴴ * U = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hj : j.1 < r₁ <;> by_cases hk : k.1 < r₁
    · have h := congrFun (congrFun hW₁_left ⟨j.1, hj⟩) ⟨k.1, hk⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at h
      simpa [U, hj, hk, Fin.ext_iff] using h
    · have h := congrFun (congrFun hW12 ⟨j.1, hj⟩) ⟨k.1 - r₁, by omega⟩
      have hne : j ≠ k := fun heq ↦ hk (heq ▸ hj)
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h
      simpa [U, hj, hk, hne] using h
    · have h := congrFun (congrFun hW21 ⟨j.1 - r₁, by omega⟩) ⟨k.1, hk⟩
      have hne : j ≠ k := fun heq ↦ hj (heq ▸ hk)
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h
      simpa [U, hj, hk, hne] using h
    · have h := congrFun (congrFun hW₂_left ⟨j.1 - r₁, by omega⟩) ⟨k.1 - r₁, by omega⟩
      have hiff : j.1 - r₁ = k.1 - r₁ ↔ j = k := by
        rw [Fin.ext_iff]; omega
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at h
      have h' : (∑ x, (starRingEnd ℂ) (W₂ x ⟨j.1 - r₁, by omega⟩) *
          W₂ x ⟨k.1 - r₁, by omega⟩) = if j = k then 1 else 0 := by
        simpa [hiff] using h
      simpa [U, hj, hk] using h'
  have hsum_split : ∀ (f : Fin N → ℂ),
      ∑ x : Fin N, f x =
        (∑ k : Fin r₁, f (Fin.castLE (hr1 ▸ hr_le) k)) +
        (∑ k : Fin r₂, f ⟨r₁ + k.1, by omega⟩) := fun f ↦ by
    let e : Fin r₁ ⊕ Fin r₂ ≃ Fin N :=
      finSumFinEquiv.trans (finCongr hr12)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ rfl
    · refine Finset.sum_congr rfl fun k _ ↦ rfl
  have hUU2 : U * Uᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, hsum_split]
    have h1 : (∑ k : Fin r₁, U i (Fin.castLE (hr1 ▸ hr_le) k) *
        Uᴴ (Fin.castLE (hr1 ▸ hr_le) k) j) = M i j := by
      have hW := congrFun (congrFun hW₁_right i) j
      rw [Matrix.mul_apply] at hW
      rw [← hW]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [U, k.2, Matrix.conjTranspose_apply]
    have h2 : (∑ k : Fin r₂, U i ⟨r₁ + k.1, by omega⟩ *
        Uᴴ ⟨r₁ + k.1, by omega⟩ j) = (1 - M) i j := by
      have hW := congrFun (congrFun hW₂_right i) j
      rw [Matrix.mul_apply] at hW
      rw [← hW]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnot : ¬ r₁ + k.1 < r₁ := by omega
      simp [U, hnot, Matrix.conjTranspose_apply]
    rw [h1, h2]
    simp
  have hconj : U * scalarProjComplex N r * Uᴴ = M := by
    ext i j
    rw [Matrix.mul_apply, hsum_split]
    have h1 : (∑ k : Fin r₁, (U * scalarProjComplex N r) i (Fin.castLE (hr1 ▸ hr_le) k) *
        Uᴴ (Fin.castLE (hr1 ▸ hr_le) k) j) = M i j := by
      have hW := congrFun (congrFun hW₁_right i) j
      rw [Matrix.mul_apply] at hW
      rw [← hW]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkr : k.1 < r := hr1 ▸ k.2
      simp [U, scalarProjComplex, Matrix.mul_diagonal, k.2, hkr, Matrix.conjTranspose_apply]
    have h2 : (∑ k : Fin r₂, (U * scalarProjComplex N r) i ⟨r₁ + k.1, by omega⟩ *
        Uᴴ ⟨r₁ + k.1, by omega⟩ j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ r₁ + k.1 < r := by omega
      simp [scalarProjComplex, Matrix.mul_diagonal, hnot]
    rw [h1, h2, add_zero]
  refine ⟨U, hUU1, hUU2, ?_⟩
  calc Uᴴ * M * U = Uᴴ * (U * scalarProjComplex N r * Uᴴ) * U := by rw [hconj]
    _ = (Uᴴ * U) * scalarProjComplex N r * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = scalarProjComplex N r := by rw [hUU1, Matrix.one_mul, Matrix.mul_one]

/-- Standard representative in `NonUnitalK0 A`: every element $g \in K_0(A)$ is equal to
$[p]_0 - [s_r]_0$ where $p \in \mathcal{P}(M_N(\tilde{A}))$ has scalar part equal to
`scalarProjComplex N r`. -/
theorem NonUnitalK0.exists_standard_rep {A : Type*} [NonUnitalCStarAlgebra A]
    (g : NonUnitalK0 A) :
    ∃ (N r : ℕ) (_ : r ≤ N) (p : Matrix (Fin N) (Fin N) (Unitization ℂ A))
      (hp : IsStarProjection p),
      p.map (unitizationFst A) = scalarProjComplex N r ∧
      g.val = StarProjection.k0OfProj p hp -
        StarProjection.k0OfProj ((scalarProjComplex N r).map (unitizationInl A))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix
            (unitizationInl A) (isStarProjection_scalarProjComplex N r)) := by
  obtain ⟨n, p₀, q₀, hp₀, hq₀, hgx⟩ := StarProjection.exists_eq_k0OfProj_sub_k0OfProj g.val
  let p₁ : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A) :=
    Matrix.finBlockDiag p₀ (1 - q₀)
  have hp₁ : IsStarProjection p₁ :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp₀ hq₀.one_sub
  have hp₁_ct : p₁ᴴ = p₁ := by rw [← Matrix.star_eq_conjTranspose, hp₁.isSelfAdjoint.star_eq]
  let s : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A) :=
    (scalarProjComplex (n + n) n).map (unitizationInl A)
  have hs : IsStarProjection s :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (unitizationInl A) (isStarProjection_scalarProjComplex (n + n) n)
  have hs_block : s = Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A))
      (0 : Matrix (Fin n) (Fin n) (Unitization ℂ A)) := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [s, Matrix.map_apply, scalarProjComplex, Matrix.diagonal_apply, Fin.val_castAdd,
        i₁.2, ↓reduceIte, Matrix.finBlockDiag_castAdd_castAdd, Matrix.one_apply, Fin.castAdd_inj]
      split_ifs <;> simp
    · rw [Matrix.finBlockDiag_castAdd_natAdd]
      have hne : Fin.castAdd n i₁ ≠ Fin.natAdd n j₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [s, Matrix.map_apply, scalarProjComplex, Matrix.diagonal_apply, hne, ↓reduceIte,
        map_zero]
    · rw [Matrix.finBlockDiag_natAdd_castAdd]
      have hne : Fin.natAdd n i₂ ≠ Fin.castAdd n j₁ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [s, Matrix.map_apply, scalarProjComplex, Matrix.diagonal_apply, hne, ↓reduceIte,
        map_zero]
    · simp only [s, Matrix.map_apply, scalarProjComplex, Matrix.diagonal_apply, Fin.val_natAdd,
        Nat.not_lt_of_ge (Nat.le_add_right n i₂.1), ↓reduceIte,
        Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply]
      split_ifs <;> simp
  have hp1_k0 : StarProjection.k0OfProj p₁ hp₁ =
      StarProjection.k0OfProj p₀ hp₀ + StarProjection.k0OfProj (1 - q₀) hq₀.one_sub := by
    change StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
        ((StarProjection.MatrixProjection.mk p₀ hp₀).blockSum
          (StarProjection.MatrixProjection.mk (1 - q₀) hq₀.one_sub))) = _
    rw [StarProjection.ProjectionMonoid.mk_blockSum, map_add]; rfl
  have hs_k0 : StarProjection.k0OfProj s hs =
      StarProjection.k0OfProj q₀ hq₀ + StarProjection.k0OfProj (1 - q₀) hq₀.one_sub := by
    have hq1 : StarProjection.k0OfProj (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A)) (.one _) =
        StarProjection.k0OfProj q₀ hq₀ + StarProjection.k0OfProj (1 - q₀) hq₀.one_sub := by
      have hmul : q₀ * (1 - q₀) = 0 := by
        rw [mul_sub, mul_one, hq₀.isIdempotentElem.eq, sub_self]
      have hadd := StarProjection.k0OfProj_add_of_mul_eq_zero hq₀ hq₀.one_sub hmul
      have h1 : q₀ + (1 - q₀) = 1 := add_sub_cancel q₀ 1
      rw [← hadd]
      refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
      rw [h1]
      exact StarProjection.murrayVonNeumannEquiv_refl (.one _)
    rw [← hq1]
    have hpad : StarProjection.k0OfProj s hs =
        StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
          ((StarProjection.MatrixProjection.mk (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A))
            (.one _)).pad n)) := by
      congr 1
    rw [hpad, StarProjection.ProjectionMonoid.mk_pad]; rfl
  have hgx1 : g.val = StarProjection.k0OfProj p₁ hp₁ - StarProjection.k0OfProj s hs := by
    rw [hgx, hp1_k0, hs_k0]; abel
  let M : Matrix (Fin (n + n)) (Fin (n + n)) ℂ := p₁.map (unitizationFst A)
  have hM : IsStarProjection M :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationFst A) hp₁
  have hM_tr : M.trace = (n : ℂ) := by
    have hfst0 : StarProjection.OrderedK0.map (unitizationFst A) g.val = 0 := g.2
    rw [hgx1, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj, sub_eq_zero] at hfst0
    have hs_fst : s.map (unitizationFst A) = scalarProjComplex (n + n) n := by
      ext i j; simp [s]
    have htr_eq : StarProjection.orderedK0EquivIntOfEquivNat
        StarProjection.projectionMonoidComplexEquivNat
        (StarProjection.k0OfProj M hM) =
      StarProjection.orderedK0EquivIntOfEquivNat
        StarProjection.projectionMonoidComplexEquivNat
        (StarProjection.k0OfProj (s.map (unitizationFst A))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationFst A) hs)) :=
      congrArg _ hfst0
    rw [StarProjection.k0OfProj_def, StarProjection.k0OfProj_def,
      StarProjection.orderedK0EquivIntOfEquivNat_toOrderedK0,
      StarProjection.orderedK0EquivIntOfEquivNat_toOrderedK0] at htr_eq
    have hnat : StarProjection.projectionMonoidComplexEquivNat
        (StarProjection.ProjectionMonoid.ofProj M hM) =
      StarProjection.projectionMonoidComplexEquivNat
        (StarProjection.ProjectionMonoid.ofProj (s.map (unitizationFst A))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationFst A) hs)) :=
      Int.ofNat.inj htr_eq
    have htr_c := congrArg (Nat.cast (R := ℂ)) hnat
    rw [StarProjection.natCast_projectionMonoidComplexEquivNat,
      StarProjection.natCast_projectionMonoidComplexEquivNat,
      StarProjection.ProjectionMonoid.traceHom_ofProj,
      StarProjection.ProjectionMonoid.traceHom_ofProj, hs_fst,
      scalarProjComplex_trace (Nat.le_add_right n n)] at htr_c
    exact htr_c
  obtain ⟨U, hUU1, hUU2, hUconj⟩ := exists_unitary_conj_eq_scalarProjComplex M hM hM_tr
  let Utilde : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A) := U.map (unitizationInl A)
  have hUtilde_star : Utildeᴴ = Uᴴ.map (unitizationInl A) :=
    Matrix.ext fun i j ↦ by
      simp [Utilde, Matrix.conjTranspose_apply, ← Unitization.inl_star]
  have hUt1 : Utildeᴴ * Utilde = 1 := by
    rw [hUtilde_star, ← Matrix.map_mul, hUU1]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hUt2 : Utilde * Utildeᴴ = 1 := by
    rw [hUtilde_star, ← Matrix.map_mul, hUU2]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  let p : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A) := Utildeᴴ * p₁ * Utilde
  have hp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · calc p * p = Utildeᴴ * p₁ * (Utilde * Utildeᴴ) * p₁ * Utilde := by
            simp only [p, Matrix.mul_assoc]
        _ = Utildeᴴ * (p₁ * p₁) * Utilde := by
            rw [hUt2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = p := by rw [hp₁.isIdempotentElem.eq]
    · simp only [p, IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hp₁_ct]
  have hpmvn : StarProjection.MurrayVonNeumannEquiv p p₁ := by
    refine ⟨p₁ * Utilde, ?_, ?_⟩
    · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, hp₁_ct]
      rw [← Matrix.mul_assoc p₁ p₁ Utilde, hp₁.isIdempotentElem.eq]
      simp [p, Matrix.mul_assoc]
    · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, hp₁_ct]
      rw [← Matrix.mul_assoc Utilde Utildeᴴ p₁, hUt2, Matrix.one_mul, hp₁.isIdempotentElem.eq]
  refine ⟨n + n, n, Nat.le_add_right n n, p, hp, ?_, ?_⟩
  · have hmap_mul (X Y : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)) :
        (X * Y).map (unitizationFst A) = X.map (unitizationFst A) * Y.map (unitizationFst A) :=
      (RingHom.mapMatrix (unitizationFst A).toRingHom).map_mul X Y
    have hUt_fst : Utilde.map (unitizationFst A) = U :=
      Matrix.ext fun i j ↦ by simp [Utilde]
    have hUts_fst : Utildeᴴ.map (unitizationFst A) = Uᴴ := by
      rw [hUtilde_star]; exact Matrix.ext fun i j ↦ by simp
    rw [show p = Utildeᴴ * p₁ * Utilde from rfl, hmap_mul, hmap_mul, hUts_fst, hUt_fst]
    exact hUconj
  · rw [hgx1, StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv hpmvn]

end StandardK0

/-- Positive `[Nontrivial]` non-vacuity witness on `NonUnitalK0 ℂ`, induced by the unital
comparison isomorphism `NonUnitalK0.unitalEquiv ℂ` and `StarProjection.isStablyFinite_complex`. -/
theorem nontrivial_nonUnitalK0_complex : Nontrivial (NonUnitalK0 ℂ) :=
  ⟨NonUnitalK0.unitalEquiv ℂ (StarProjection.k0Unit ℂ), 0, fun h ↦
    StarProjection.k0Unit_ne_zero_of_isStablyFinite StarProjection.isStablyFinite_complex
      ((NonUnitalK0.unitalEquiv ℂ).injective (h.trans (map_zero _).symm))⟩

end CStarAlgebra
