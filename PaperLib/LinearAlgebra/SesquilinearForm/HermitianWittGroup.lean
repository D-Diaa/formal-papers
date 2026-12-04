module

public import PaperLib.LinearAlgebra.SesquilinearForm.HermitianModule
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Pi

/-!
# Hermitian Monoid $SGW^\varepsilon$, Grothendieck–Witt Group $GW^\varepsilon$, and Witt Group

This file constructs the commutative monoid $SGW^\varepsilon(A, \sigma)$ of isometry classes of
finite-dimensional nondegenerate $\varepsilon$-hermitian modules over a $K$-algebra with
involution $(A, \sigma)$, its Grothendieck group completion $GW^\varepsilon(A, \sigma)$, and the
hermitian Witt group $W^\varepsilon(A, \sigma) = GW^\varepsilon(A, \sigma) / H$, following Knus
(*Quadratic and Hermitian Forms over Rings*, Ch. I) and Scharlau (*Quadratic and Hermitian
Forms*, Ch. 7).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `HermitianForm.HermitianPresentation`: presentation of a finite-dimensional nondegenerate
  $\varepsilon$-hermitian right $A$-module on `Fin dim → K`.
* `HermitianForm.HermitianFormClass`: the commutative monoid $SGW^\varepsilon(A, \sigma)$ of
  isometry classes of finite-dimensional nondegenerate $\varepsilon$-hermitian modules, with
  $K$-dimension homomorphism `HermitianForm.dimK`.
* `HermitianForm.HermitianGrothendieckWitt`: the hermitian Grothendieck–Witt group
  $GW^\varepsilon(A, \sigma)$.
* `HermitianForm.hyperbolicSubgroup` and `HermitianForm.HermitianWittGroup`: the subgroup of
  hyperbolic classes and the quotient hermitian Witt group $W^\varepsilon(A, \sigma)$.
-/

public section

open scoped Quaternion

namespace HermitianForm

universe u v w

section WittGroup

variable (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A] (ε : ℤˣ)

/-- A presentation of a finite-dimensional nondegenerate $\varepsilon$-hermitian right
$A$-module on the standard $K$-vector space `Fin dim → K`, with $K$-compatible right $A$-action
(`IsScalarTower K Aᵐᵒᵖ (Fin dim → K)`). -/
structure HermitianPresentation : Type u where
  /-- The $K$-dimension of the underlying vector space. -/
  dim : ℕ
  /-- The right $A$-module structure on `Fin dim → K`. -/
  modInst : Module Aᵐᵒᵖ (Fin dim → K)
  /-- Compatibility of the $K$-vector space and right $A$-module actions. -/
  towerInst : @IsScalarTower K Aᵐᵒᵖ (Fin dim → K) _ modInst.toSMul _
  /-- The $\varepsilon$-hermitian form on `Fin dim → K`. -/
  form : @EpsilonHermitianForm A (Fin dim → K) _ _ _ modInst ε
  /-- Nondegeneracy of the form. -/
  nondeg : form.IsNondegenerate

variable {K A ε}

/-- Transport a right $A$-module structure along a $K$-linear equivalence. -/
@[expose, instance_reducible]
def transportModule {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module Aᵐᵒᵖ V] (e : V ≃ₗ[K] W) : Module Aᵐᵒᵖ W where
  smul a w := e (a • e.symm w)
  one_smul w := by
    change e ((1 : Aᵐᵒᵖ) • e.symm w) = w
    rw [one_smul, e.apply_symm_apply]
  mul_smul a b w := by
    change e ((a * b) • e.symm w) = e (a • e.symm (e (b • e.symm w)))
    rw [e.symm_apply_apply, mul_smul]
  smul_zero a := by
    change e (a • e.symm 0) = 0
    simp
  smul_add a w₁ w₂ := by
    change e (a • e.symm (w₁ + w₂)) = e (a • e.symm w₁) + e (a • e.symm w₂)
    simp
  add_smul a b w := by
    change e ((a + b) • e.symm w) = e (a • e.symm w) + e (b • e.symm w)
    simp [add_smul]
  zero_smul w := by
    change e ((0 : Aᵐᵒᵖ) • e.symm w) = 0
    simp

omit [Algebra K A] [StarRing A] in
@[simp]
theorem transportModule_smul {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module Aᵐᵒᵖ V] (e : V ≃ₗ[K] W) (a : Aᵐᵒᵖ) (w : W) :
    @HSMul.hSMul Aᵐᵒᵖ W W (@instHSMul _ _ (transportModule (A := A) e).toSMul) a w =
      e (a • e.symm w) :=
  rfl

omit [StarRing A] in
theorem transportTower {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V] (e : V ≃ₗ[K] W) :
    @IsScalarTower K Aᵐᵒᵖ W _ (transportModule (A := A) e).toSMul _ := by
  let _ := transportModule (A := A) e
  exact ⟨fun c a w ↦ by
    change e ((c • a) • e.symm w) = c • e (a • e.symm w)
    rw [smul_assoc, map_smul]⟩

/-- Transport an $\varepsilon$-hermitian form along a $K$-linear equivalence. -/
@[expose]
def transportForm {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module Aᵐᵒᵖ V] (e : V ≃ₗ[K] W)
    (h : EpsilonHermitianForm A V ε) :
    @EpsilonHermitianForm A W _ _ _ (transportModule (A := A) e) ε :=
  let _ := transportModule (A := A) e
  { toFun := fun u v ↦ h (e.symm u) (e.symm v)
    map_add_right' := fun u v₁ v₂ ↦ by rw [map_add, h.add_right]
    map_smul_right' := fun u v a ↦ by
      change h (e.symm u) (e.symm (e (MulOpposite.op a • e.symm v))) = h (e.symm u) (e.symm v) * a
      rw [e.symm_apply_apply, h.op_smul_right]
    hermitian' := fun u v ↦ h.star_apply (e.symm u) (e.symm v) }

omit [Algebra K A] in
@[simp]
theorem transportForm_apply {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module Aᵐᵒᵖ V] (e : V ≃ₗ[K] W)
    (h : EpsilonHermitianForm A V ε) (u v : W) :
    transportForm e h u v = h (e.symm u) (e.symm v) :=
  rfl

/-- The canonical isometry between `h` and its transport along a $K$-linear equivalence. -/
@[expose]
def transportIsometry {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module Aᵐᵒᵖ V] (e : V ≃ₗ[K] W)
    (h : EpsilonHermitianForm A V ε) :
    @IsometryEquiv A _ _ ε V W _ _ _ (transportModule (A := A) e) h (transportForm e h) :=
  let _ := transportModule (A := A) e
  { toLinearEquiv :=
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := e.map_add
        map_smul' := fun a v ↦ by
          change e (a • v) = e (a • e.symm (e v))
          rw [e.symm_apply_apply] }
    map_form' := fun u v ↦ by
      change h (e.symm (e u)) (e.symm (e v)) = h u v
      rw [e.symm_apply_apply, e.symm_apply_apply] }

omit [Algebra K A] in
@[simp]
theorem transportIsometry_apply {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module Aᵐᵒᵖ V] (e : V ≃ₗ[K] W)
    (h : EpsilonHermitianForm A V ε) (u : V) :
    transportIsometry e h u = e u :=
  rfl

/-- Explicit $K$-linear equivalence `(Fin m → K) × (Fin n → K) ≃ₗ[K] (Fin (m + n) → K)`. -/
@[expose]
def prodFinEquiv (m n : ℕ) :
    ((Fin m → K) × (Fin n → K)) ≃ₗ[K] (Fin (m + n) → K) where
  toFun p := Fin.addCases p.1 p.2
  invFun f := (fun i ↦ f (Fin.castAdd n i), fun j ↦ f (Fin.natAdd m j))
  left_inv := fun ⟨f, g⟩ ↦
    Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)
  right_inv f := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact Fin.addCases_left i
    · exact Fin.addCases_right j
  map_add' := fun ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ ↦ by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Prod.fst_add, Pi.add_apply, Fin.addCases_left]
    · simp only [Prod.snd_add, Pi.add_apply, Fin.addCases_right]
  map_smul' c := fun ⟨f, g⟩ ↦ by
    funext k
    simp only [RingHom.id_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Prod.smul_fst, Pi.smul_apply, Fin.addCases_left]
    · simp only [Prod.smul_snd, Pi.smul_apply, Fin.addCases_right]

omit [Ring A] [Algebra K A] [StarRing A] in
@[simp]
theorem prodFinEquiv_apply (m n : ℕ) (p : (Fin m → K) × (Fin n → K)) :
    prodFinEquiv (K := K) m n p = Fin.addCases p.1 p.2 :=
  rfl

omit [Ring A] [Algebra K A] [StarRing A] in
@[simp]
theorem prodFinEquiv_symm_apply (m n : ℕ) (f : Fin (m + n) → K) :
    (prodFinEquiv (K := K) m n).symm f =
      (fun i ↦ f (Fin.castAdd n i), fun j ↦ f (Fin.natAdd m j)) :=
  rfl

end WittGroup

namespace HermitianPresentation

/-- Present any finite-dimensional nondegenerate $\varepsilon$-hermitian module on
`Fin (finrank K V) → K`. -/
@[expose]
noncomputable def ofFiniteDimensional (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    [StarRing A] {V : Type v} {ε : ℤˣ} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) :
    HermitianPresentation K A ε :=
  let e : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
  let _ := transportModule (A := A) e
  { dim := Module.finrank K V
    modInst := transportModule (A := A) e
    towerInst := transportTower (A := A) e
    form := transportForm e h
    nondeg := (transportIsometry e h).isNondegenerate_of_isometryEquiv hh }

@[simp]
theorem ofFiniteDimensional_dim (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    [StarRing A] {V : Type v} {ε : ℤˣ} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) :
    (ofFiniteDimensional K h hh).dim = Module.finrank K V :=
  rfl

/-- The canonical isometry from `h` to its standard presentation `ofFiniteDimensional`. -/
@[expose]
noncomputable def equivOfFiniteDimensional (K : Type u) {A : Type u} [Field K] [Ring A]
    [Algebra K A] [StarRing A] {V : Type v} {ε : ℤˣ} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) :
    @IsometryEquiv A _ _ ε V (Fin (ofFiniteDimensional K h hh).dim → K)
      _ _ _ (ofFiniteDimensional K h hh).modInst h (ofFiniteDimensional K h hh).form :=
  transportIsometry ((Module.finBasis K V).equivFun) h

theorem equivOfFiniteDimensional_apply (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    [StarRing A] {V : Type v} {ε : ℤˣ} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) (v : V) :
    equivOfFiniteDimensional K h hh v = (Module.finBasis K V).equivFun v :=
  rfl

/-- The zero presentation of $K$-dimension $0$. -/
@[expose]
def zero (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A] (ε : ℤˣ) :
    HermitianPresentation K A ε :=
  let m : Module Aᵐᵒᵖ (Fin 0 → K) :=
    { smul := fun _ _ ↦ 0
      one_smul := fun _ ↦ Subsingleton.elim _ _
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ (add_zero 0).symm
      add_smul := fun _ _ _ ↦ (add_zero 0).symm
      zero_smul := fun _ ↦ rfl }
  { dim := 0
    modInst := m
    towerInst := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
    form :=
      @EpsilonHermitianForm.mk A (Fin 0 → K) _ _ _ m ε (fun _ _ ↦ 0)
        (fun _ _ _ ↦ (add_zero 0).symm)
        (fun _ _ _ ↦ (zero_mul _).symm)
        (fun _ _ ↦ by simp)
    nondeg := by
      let _ := m
      constructor
      · intro _ _ _; exact Subsingleton.elim _ _
      · intro φ
        refine ⟨0, ?_⟩
        ext u
        change (0 : A) = φ u
        have hu : u = 0 := Subsingleton.elim _ _
        rw [hu, map_zero] }

@[simp]
theorem zero_dim (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A] (ε : ℤˣ) :
    (zero K A ε).dim = 0 :=
  rfl

/-- The isometry between `zeroForm A ε` and `(zero K A ε).form`. -/
@[expose]
def zeroEquivZeroForm (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A] (ε : ℤˣ) :
    @IsometryEquiv A _ _ ε PUnit.{v + 1} (Fin (zero K A ε).dim → K)
      _ _ _ (zero K A ε).modInst (zeroForm.{u, v} A ε) (zero K A ε).form :=
  let _ := (zero K A ε).modInst
  have _ : Subsingleton (Fin (zero K A ε).dim → K) := inferInstanceAs (Subsingleton (Fin 0 → K))
  { toLinearEquiv :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
    map_form' := fun _ _ ↦ rfl }

theorem zeroEquivZeroForm_apply (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A]
    (ε : ℤˣ) (u : PUnit.{v + 1}) :
    zeroEquivZeroForm K A ε u = 0 :=
  rfl

section Operations

variable {K A : Type u} [Field K] [Ring A] [Algebra K A] [StarRing A] {ε : ℤˣ}

/-- Orthogonal sum of two presentations. -/
@[expose]
def orthSum (p q : HermitianPresentation K A ε) : HermitianPresentation K A ε :=
  let _ := p.modInst
  let _ := q.modInst
  let _ := p.towerInst
  let _ := q.towerInst
  let _ : IsScalarTower K Aᵐᵒᵖ ((Fin p.dim → K) × (Fin q.dim → K)) :=
    ⟨fun c a x ↦ Prod.ext (smul_assoc c a x.1) (smul_assoc c a x.2)⟩
  let e := prodFinEquiv (K := K) p.dim q.dim
  let _ := transportModule (A := A) e
  { dim := p.dim + q.dim
    modInst := transportModule (A := A) e
    towerInst := transportTower (A := A) e
    form := transportForm e (p.form.orthSum q.form)
    nondeg :=
      (transportIsometry e (p.form.orthSum q.form)).isNondegenerate_of_isometryEquiv
        (p.nondeg.orthSum q.nondeg) }

@[simp]
theorem orthSum_dim (p q : HermitianPresentation K A ε) :
    (p.orthSum q).dim = p.dim + q.dim :=
  rfl

/-- The canonical isometry `(p.form ⊥ q.form) ≃ (p.orthSum q).form`. -/
@[expose]
def orthSumEquiv (p q : HermitianPresentation K A ε) :
    @IsometryEquiv A _ _ ε ((Fin p.dim → K) × (Fin q.dim → K))
      (Fin (p.orthSum q).dim → K)
      _ (@Prod.instModule Aᵐᵒᵖ _ _ _ _ _ p.modInst q.modInst) _ (p.orthSum q).modInst
      (@EpsilonHermitianForm.orthSum A _ _ ε _ _ _ p.modInst _ q.modInst p.form q.form)
      (p.orthSum q).form :=
  let _ := p.modInst
  let _ := q.modInst
  transportIsometry (prodFinEquiv (K := K) p.dim q.dim) (p.form.orthSum q.form)

theorem orthSumEquiv_apply (p q : HermitianPresentation K A ε)
    (u : (Fin p.dim → K) × (Fin q.dim → K)) :
    p.orthSumEquiv q u = prodFinEquiv (K := K) p.dim q.dim u :=
  rfl

/-- Negation of a presentation (negating the form on the same module). -/
@[expose]
def neg (p : HermitianPresentation K A ε) : HermitianPresentation K A ε :=
  let _ := p.modInst
  { dim := p.dim
    modInst := p.modInst
    towerInst := p.towerInst
    form := -p.form
    nondeg := p.nondeg.neg }

@[simp]
theorem neg_dim (p : HermitianPresentation K A ε) : p.neg.dim = p.dim :=
  rfl

@[simp]
theorem neg_form (p : HermitianPresentation K A ε) : p.neg.form = -p.form :=
  rfl

end Operations

end HermitianPresentation

section WittGroup

variable (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A] (ε : ℤˣ)

/-- The isometry equivalence relation on `HermitianPresentation K A ε`. -/
@[expose]
def hermitianSetoid : Setoid (HermitianPresentation K A ε) where
  r p q :=
    Nonempty (@IsometryEquiv A _ _ ε (Fin p.dim → K) (Fin q.dim → K)
      _ p.modInst _ q.modInst p.form q.form)
  iseqv :=
    ⟨fun p ↦ let _ := p.modInst; ⟨@IsometryEquiv.refl A _ _ ε _ _ p.modInst p.form⟩,
     fun {p q} ⟨e⟩ ↦
       let _ := p.modInst
       let _ := q.modInst
       ⟨e.symm⟩,
     fun {p q r} ⟨e₁⟩ ⟨e₂⟩ ↦
       let _ := p.modInst
       let _ := q.modInst
       let _ := r.modInst
       ⟨e₁.trans e₂⟩⟩

theorem hermitianSetoid_r_iff (p q : HermitianPresentation K A ε) :
    (hermitianSetoid K A ε).r p q ↔
      Nonempty (@IsometryEquiv A _ _ ε (Fin p.dim → K) (Fin q.dim → K)
        _ p.modInst _ q.modInst p.form q.form) :=
  Iff.rfl

/-- Unfolding characterization of `hermitianSetoid`. -/
theorem hermitianSetoid_def :
    (hermitianSetoid K A ε).r = fun p q ↦
      Nonempty (@IsometryEquiv A _ _ ε (Fin p.dim → K) (Fin q.dim → K)
        _ p.modInst _ q.modInst p.form q.form) :=
  rfl

/-- Simp characterization of equivalence in `hermitianSetoid`. -/
@[simp]
theorem hermitianSetoid_iff (p q : HermitianPresentation K A ε) :
    (hermitianSetoid K A ε).r p q ↔
      Nonempty (@IsometryEquiv A _ _ ε (Fin p.dim → K) (Fin q.dim → K)
        _ p.modInst _ q.modInst p.form q.form) :=
  Iff.rfl

/-- The commutative monoid $SGW^\varepsilon(A, \sigma)$ of isometry classes of
finite-dimensional nondegenerate $\varepsilon$-hermitian right $A$-modules. -/
@[expose]
def HermitianFormClass : Type u :=
  Quotient (hermitianSetoid K A ε)

theorem hermitianFormClass_def :
    HermitianFormClass K A ε = Quotient (hermitianSetoid K A ε) :=
  rfl

namespace HermitianFormClass

variable {K A ε}

/-- The isometry class of a presentation. -/
@[expose]
def mk (p : HermitianPresentation K A ε) : HermitianFormClass K A ε :=
  Quotient.mk (hermitianSetoid K A ε) p

theorem mk_def (p : HermitianPresentation K A ε) :
    mk p = Quotient.mk (hermitianSetoid K A ε) p :=
  rfl

theorem sound {p q : HermitianPresentation K A ε}
    (e : @IsometryEquiv A _ _ ε (Fin p.dim → K) (Fin q.dim → K)
      _ p.modInst _ q.modInst p.form q.form) :
    mk p = mk q :=
  Quotient.sound ⟨e⟩

theorem exact {p q : HermitianPresentation K A ε} (h : mk p = mk q) :
    Nonempty (@IsometryEquiv A _ _ ε (Fin p.dim → K) (Fin q.dim → K)
      _ p.modInst _ q.modInst p.form q.form) :=
  Quotient.exact h

@[elab_as_elim]
private theorem ind {motive : HermitianFormClass K A ε → Prop}
    (h : ∀ p, motive (mk p)) (x : HermitianFormClass K A ε) : motive x :=
  Quotient.ind h x

/-- Lift a function invariant under isometry to `HermitianFormClass K A ε`. -/
@[expose]
def lift {β : Type*} (f : HermitianPresentation K A ε → β)
    (hf : ∀ p q,
      Nonempty (@IsometryEquiv A _ _ ε (Fin p.dim → K) (Fin q.dim → K)
        _ p.modInst _ q.modInst p.form q.form) → f p = f q) :
    HermitianFormClass K A ε → β :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {β : Type*} (f : HermitianPresentation K A ε → β) (hf)
    (p : HermitianPresentation K A ε) : lift f hf (mk p) = f p :=
  rfl

/-- Orthogonal sum operation on `HermitianFormClass K A ε`. -/
@[expose]
def addAux :
    HermitianFormClass K A ε → HermitianFormClass K A ε → HermitianFormClass K A ε :=
  Quotient.lift₂ (fun p q ↦ mk (p.orthSum q)) fun p₁ q₁ p₂ q₂ ⟨ep⟩ ⟨eq⟩ ↦ by
    apply sound
    let _ := p₁.modInst
    let _ := q₁.modInst
    let _ := p₂.modInst
    let _ := q₂.modInst
    let _ := (p₁.orthSum q₁).modInst
    let _ := (p₂.orthSum q₂).modInst
    exact ((p₁.orthSumEquiv q₁).symm.trans (orthSumCongr ep eq)).trans (p₂.orthSumEquiv q₂)

theorem addAux_def :
    (addAux : HermitianFormClass K A ε → HermitianFormClass K A ε →
        HermitianFormClass K A ε) =
      Quotient.lift₂ (s₁ := hermitianSetoid K A ε) (s₂ := hermitianSetoid K A ε)
        (fun p q ↦ mk (p.orthSum q)) (fun p₁ q₁ p₂ q₂ ⟨ep⟩ ⟨eq⟩ ↦ by
          apply sound
          let _ := p₁.modInst
          let _ := q₁.modInst
          let _ := p₂.modInst
          let _ := q₂.modInst
          let _ := (p₁.orthSum q₁).modInst
          let _ := (p₂.orthSum q₂).modInst
          exact ((p₁.orthSumEquiv q₁).symm.trans (orthSumCongr ep eq)).trans
            (p₂.orthSumEquiv q₂)) :=
  rfl

instance : Zero (HermitianFormClass K A ε) where
  zero := mk (HermitianPresentation.zero K A ε)

instance : Add (HermitianFormClass K A ε) where
  add := addAux

instance : AddCommMonoid (HermitianFormClass K A ε) where
  nsmul := nsmulRec
  add_assoc x y z := by
    refine ind (fun p ↦ ind (fun q ↦ ind (fun r ↦ ?_) z) y) x
    apply sound
    let _ := p.modInst
    let _ := q.modInst
    let _ := r.modInst
    let _ := (p.orthSum q).modInst
    let _ := (q.orthSum r).modInst
    let _ := ((p.orthSum q).orthSum r).modInst
    let _ := (p.orthSum (q.orthSum r)).modInst
    let e1 := ((p.orthSum q).orthSumEquiv r).symm
    let e2 := orthSumCongr (p.orthSumEquiv q).symm (IsometryEquiv.refl r.form)
    let e3 := orthSumAssoc p.form q.form r.form
    let e4 := orthSumCongr (IsometryEquiv.refl p.form) (q.orthSumEquiv r)
    let e5 := p.orthSumEquiv (q.orthSum r)
    exact (((e1.trans e2).trans e3).trans e4).trans e5
  zero_add x := by
    refine ind (fun p ↦ ?_) x
    apply sound
    let _ := p.modInst
    let _ := (HermitianPresentation.zero K A ε).modInst
    let _ := ((HermitianPresentation.zero K A ε).orthSum p).modInst
    let e1 := ((HermitianPresentation.zero K A ε).orthSumEquiv p).symm
    let e2 := orthSumComm (HermitianPresentation.zero K A ε).form p.form
    let e3 := orthSumCongr (IsometryEquiv.refl p.form)
      (HermitianPresentation.zeroEquivZeroForm.{u, u} K A ε).symm
    let e4 := orthSumZero p.form
    exact ((e1.trans e2).trans e3).trans e4
  add_zero x := by
    refine ind (fun p ↦ ?_) x
    apply sound
    let _ := p.modInst
    let _ := (HermitianPresentation.zero K A ε).modInst
    let _ := (p.orthSum (HermitianPresentation.zero K A ε)).modInst
    let e1 := (p.orthSumEquiv (HermitianPresentation.zero K A ε)).symm
    let e2 := orthSumCongr (IsometryEquiv.refl p.form)
      (HermitianPresentation.zeroEquivZeroForm.{u, u} K A ε).symm
    let e3 := orthSumZero p.form
    exact (e1.trans e2).trans e3
  add_comm x y := by
    refine ind (fun p ↦ ind (fun q ↦ ?_) y) x
    apply sound
    let _ := p.modInst
    let _ := q.modInst
    let _ := (p.orthSum q).modInst
    let _ := (q.orthSum p).modInst
    exact ((p.orthSumEquiv q).symm.trans (orthSumComm p.form q.form)).trans (q.orthSumEquiv p)

theorem zero_eq_mk : (0 : HermitianFormClass K A ε) = mk (HermitianPresentation.zero K A ε) :=
  rfl

@[simp]
theorem mk_add_mk (p q : HermitianPresentation K A ε) :
    mk p + mk q = mk (p.orthSum q) :=
  rfl

end HermitianFormClass

/-- The $K$-dimension homomorphism `SGW^ε(A, σ) →+ ℕ`. -/
@[expose]
def dimK : HermitianFormClass K A ε →+ ℕ where
  toFun := HermitianFormClass.lift (fun p ↦ p.dim) fun p q ⟨e⟩ ↦ by
    let _ := p.modInst
    let _ := q.modInst
    let _ := p.towerInst
    let _ := q.towerInst
    let eK : (Fin p.dim → K) ≃ₗ[K] (Fin q.dim → K) :=
      { toFun := e.toLinearEquiv
        invFun := e.toLinearEquiv.symm
        left_inv := e.toLinearEquiv.left_inv
        right_inv := e.toLinearEquiv.right_inv
        map_add' := e.toLinearEquiv.map_add
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply]
          have hx : c • x = (c • (1 : Aᵐᵒᵖ)) • x := by rw [smul_assoc, one_smul]
          rw [hx, e.toLinearEquiv.map_smul, smul_assoc, one_smul] }
    have hfr := eK.finrank_eq
    rw [Module.finrank_eq_card_basis (Pi.basisFun K (Fin p.dim)),
      Module.finrank_eq_card_basis (Pi.basisFun K (Fin q.dim)),
      Fintype.card_fin, Fintype.card_fin] at hfr
    exact hfr
  map_zero' := rfl
  map_add' x y := by
    refine HermitianFormClass.ind (fun p ↦ HermitianFormClass.ind (fun q ↦ rfl) y) x

@[simp]
theorem dimK_mk (p : HermitianPresentation K A ε) :
    dimK K A ε (HermitianFormClass.mk p) = p.dim :=
  rfl

end WittGroup

section HermitianClassOps

/-- The canonical class `[V, h] ∈ SGW^ε(A, σ)` of any finite-dimensional nondegenerate
$\varepsilon$-hermitian right $A$-module. -/
@[expose]
noncomputable def hermitianClass (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    [StarRing A] {V : Type v} {ε : ℤˣ}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) :
    HermitianFormClass K A ε :=
  HermitianFormClass.mk (HermitianPresentation.ofFiniteDimensional K h hh)

theorem hermitianClass_def (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A] [StarRing A]
    {V : Type v} {ε : ℤˣ}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) :
    hermitianClass K h hh =
      HermitianFormClass.mk (HermitianPresentation.ofFiniteDimensional K h hh) :=
  rfl

theorem hermitianClass_eq_of_isometryEquiv (K : Type u) {A : Type u} [Field K] [Ring A]
    [Algebra K A] [StarRing A] {V₁ : Type v} {V₂ : Type w} {ε : ℤˣ}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module Aᵐᵒᵖ V₁] [IsScalarTower K Aᵐᵒᵖ V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module Aᵐᵒᵖ V₂] [IsScalarTower K Aᵐᵒᵖ V₂]
    {h₁ : EpsilonHermitianForm A V₁ ε} {h₂ : EpsilonHermitianForm A V₂ ε}
    (hh₁ : h₁.IsNondegenerate) (hh₂ : h₂.IsNondegenerate)
    (e : IsometryEquiv h₁ h₂) :
    hermitianClass K h₁ hh₁ = hermitianClass K h₂ hh₂ := by
  apply HermitianFormClass.sound
  let _ := (HermitianPresentation.ofFiniteDimensional K h₁ hh₁).modInst
  let _ := (HermitianPresentation.ofFiniteDimensional K h₂ hh₂).modInst
  exact ((HermitianPresentation.equivOfFiniteDimensional K h₁ hh₁).symm.trans e).trans
    (HermitianPresentation.equivOfFiniteDimensional K h₂ hh₂)

theorem hermitianClass_orthSum (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    [StarRing A] {V₁ : Type v} {V₂ : Type w} {ε : ℤˣ}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module Aᵐᵒᵖ V₁] [IsScalarTower K Aᵐᵒᵖ V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module Aᵐᵒᵖ V₂] [IsScalarTower K Aᵐᵒᵖ V₂]
    (h₁ : EpsilonHermitianForm A V₁ ε) (h₂ : EpsilonHermitianForm A V₂ ε)
    (hh₁ : h₁.IsNondegenerate) (hh₂ : h₂.IsNondegenerate) :
    hermitianClass K (h₁.orthSum h₂) (hh₁.orthSum hh₂) =
      hermitianClass K h₁ hh₁ + hermitianClass K h₂ hh₂ := by
  rw [hermitianClass_def, hermitianClass_def, hermitianClass_def, HermitianFormClass.mk_add_mk]
  apply HermitianFormClass.sound
  let p₁ := HermitianPresentation.ofFiniteDimensional K h₁ hh₁
  let p₂ := HermitianPresentation.ofFiniteDimensional K h₂ hh₂
  let _ := p₁.modInst
  let _ := p₂.modInst
  let _ := (p₁.orthSum p₂).modInst
  let _ := (HermitianPresentation.ofFiniteDimensional K (h₁.orthSum h₂)
    (hh₁.orthSum hh₂)).modInst
  let e1 := (HermitianPresentation.equivOfFiniteDimensional K (h₁.orthSum h₂)
    (hh₁.orthSum hh₂)).symm
  let e2 := orthSumCongr (HermitianPresentation.equivOfFiniteDimensional K h₁ hh₁)
    (HermitianPresentation.equivOfFiniteDimensional K h₂ hh₂)
  exact (e1.trans e2).trans (p₁.orthSumEquiv p₂)

@[simp]
theorem dimK_hermitianClass (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    [StarRing A] {V : Type v} {ε : ℤˣ}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) :
    dimK K A ε (hermitianClass K h hh) = Module.finrank K V :=
  rfl

end HermitianClassOps

section WittGroup2

variable (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A] (ε : ℤˣ)

/-- The hermitian Grothendieck–Witt group $GW^\varepsilon(A, \sigma)$, defined as the
Grothendieck group completion of `HermitianFormClass K A ε`. -/
abbrev HermitianGrothendieckWitt : Type u :=
  Algebra.GrothendieckAddGroup (HermitianFormClass K A ε)

/-- The canonical monoid homomorphism $SGW^\varepsilon(A, \sigma) \to GW^\varepsilon(A, \sigma)$. -/
@[expose]
noncomputable def toHermitianGW : HermitianFormClass K A ε →+ HermitianGrothendieckWitt K A ε :=
  Algebra.GrothendieckAddGroup.of

theorem toHermitianGW_def :
    toHermitianGW K A ε = Algebra.GrothendieckAddGroup.of :=
  rfl

@[simp]
theorem toHermitianGW_apply (x : HermitianFormClass K A ε) :
    toHermitianGW K A ε x = Algebra.GrothendieckAddGroup.of x :=
  rfl

/-- The subgroup of $GW^\varepsilon(A, \sigma)$ generated by classes of metabolic
$\varepsilon$-hermitian modules. -/
@[expose]
def hyperbolicSubgroup : AddSubgroup (HermitianGrothendieckWitt K A ε) :=
  AddSubgroup.closure
    {x | ∃ p : HermitianPresentation K A ε,
      (@EpsilonHermitianForm.IsMetabolic A _ _ ε _ _ p.modInst p.form) ∧
        x = toHermitianGW K A ε (HermitianFormClass.mk p)}

theorem hyperbolicSubgroup_def :
    hyperbolicSubgroup K A ε =
      AddSubgroup.closure
        {x | ∃ p : HermitianPresentation K A ε,
          (@EpsilonHermitianForm.IsMetabolic A _ _ ε _ _ p.modInst p.form) ∧
            x = toHermitianGW K A ε (HermitianFormClass.mk p)} :=
  rfl

theorem toHermitianGW_mem_hyperbolicSubgroup {p : HermitianPresentation K A ε}
    (hp : @EpsilonHermitianForm.IsMetabolic A _ _ ε _ _ p.modInst p.form) :
    toHermitianGW K A ε (HermitianFormClass.mk p) ∈ hyperbolicSubgroup K A ε :=
  AddSubgroup.subset_closure ⟨p, hp, rfl⟩

/-- The hermitian Witt group $W^\varepsilon(A, \sigma) = GW^\varepsilon(A, \sigma) / H$,
quotienting out metabolic forms (which coincide with hyperbolic forms when $2 \in A^\times$). -/
abbrev HermitianWittGroup : Type u :=
  HermitianGrothendieckWitt K A ε ⧸ hyperbolicSubgroup K A ε

/-- The canonical monoid homomorphism $SGW^\varepsilon(A, \sigma) \to W^\varepsilon(A, \sigma)$. -/
@[expose]
noncomputable def toHermitianWitt : HermitianFormClass K A ε →+ HermitianWittGroup K A ε :=
  (QuotientAddGroup.mk' (hyperbolicSubgroup K A ε)).comp (toHermitianGW K A ε)

theorem toHermitianWitt_def :
    toHermitianWitt K A ε =
      (QuotientAddGroup.mk' (hyperbolicSubgroup K A ε)).comp (toHermitianGW K A ε) :=
  rfl

@[simp]
theorem toHermitianWitt_apply (x : HermitianFormClass K A ε) :
    toHermitianWitt K A ε x =
      QuotientAddGroup.mk' (hyperbolicSubgroup K A ε) (toHermitianGW K A ε x) :=
  rfl

theorem toHermitianWitt_of_isMetabolic {p : HermitianPresentation K A ε}
    (hp : @EpsilonHermitianForm.IsMetabolic A _ _ ε _ _ p.modInst p.form) :
    toHermitianWitt K A ε (HermitianFormClass.mk p) = 0 := by
  rw [toHermitianWitt_apply]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (toHermitianGW_mem_hyperbolicSubgroup K A ε hp)

theorem toHermitianWitt_of_isHyperbolic {p : HermitianPresentation K A ε}
    (hp : @EpsilonHermitianForm.IsHyperbolic A _ _ ε _ _ p.modInst p.form) :
    toHermitianWitt K A ε (HermitianFormClass.mk p) = 0 :=
  toHermitianWitt_of_isMetabolic K A ε
    (@EpsilonHermitianForm.IsHyperbolic.isMetabolic A _ _ ε _ _ p.modInst p.form hp)

theorem toHermitianWitt_neg_eq_neg (p : HermitianPresentation K A ε) :
    toHermitianWitt K A ε (HermitianFormClass.mk p.neg) =
      -toHermitianWitt K A ε (HermitianFormClass.mk p) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, HermitianFormClass.mk_add_mk]
  apply toHermitianWitt_of_isMetabolic
  let _ := p.modInst
  let _ := p.neg.modInst
  let _ := (p.neg.orthSum p).modInst
  let e : @IsometryEquiv A _ _ ε ((Fin p.dim → K) × (Fin p.dim → K))
      (Fin (p.neg.orthSum p).dim → K)
      _ (@Prod.instModule Aᵐᵒᵖ _ _ _ _ _ p.neg.modInst p.modInst) _ (p.neg.orthSum p).modInst
      (p.form.orthSum (-p.form)) (p.neg.orthSum p).form :=
    (orthSumComm p.form (-p.form)).trans (p.neg.orthSumEquiv p)
  exact EpsilonHermitianForm.IsMetabolic.of_isometryEquiv e (p.nondeg.isMetabolic_orthSum_neg)

end WittGroup2

theorem toHermitianWitt_hermitianClass_of_isMetabolic (K : Type u) {A : Type u} [Field K]
    [Ring A] [Algebra K A] [StarRing A] {V : Type v} {ε : ℤˣ}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    {h : EpsilonHermitianForm A V ε} (hh : h.IsNondegenerate) (hmet : h.IsMetabolic) :
    toHermitianWitt K A ε (hermitianClass K h hh) = 0 := by
  rw [hermitianClass_def]
  apply toHermitianWitt_of_isMetabolic
  let _ := (HermitianPresentation.ofFiniteDimensional K h hh).modInst
  exact EpsilonHermitianForm.IsMetabolic.of_isometryEquiv
    (HermitianPresentation.equivOfFiniteDimensional K h hh) hmet

theorem toHermitianWitt_hermitianClass_of_isHyperbolic (K : Type u) {A : Type u} [Field K]
    [Ring A] [Algebra K A] [StarRing A] {V : Type v} {ε : ℤˣ}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    {h : EpsilonHermitianForm A V ε} (hh : h.IsNondegenerate) (hhyp : h.IsHyperbolic) :
    toHermitianWitt K A ε (hermitianClass K h hh) = 0 :=
  toHermitianWitt_hermitianClass_of_isMetabolic K hh hhyp.isMetabolic

theorem toHermitianWitt_hermitianClass_neg (K : Type u) {A : Type u} [Field K] [Ring A]
    [Algebra K A] [StarRing A] {V : Type v} {ε : ℤˣ}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module Aᵐᵒᵖ V] [IsScalarTower K Aᵐᵒᵖ V]
    (h : EpsilonHermitianForm A V ε) (hh : h.IsNondegenerate) :
    toHermitianWitt K A ε (hermitianClass K (-h) hh.neg) =
      -toHermitianWitt K A ε (hermitianClass K h hh) := by
  have heq : hermitianClass K (-h) hh.neg =
      HermitianFormClass.mk (HermitianPresentation.ofFiniteDimensional K h hh).neg := by
    apply HermitianFormClass.sound
    let _ := (HermitianPresentation.ofFiniteDimensional K (-h) hh.neg).modInst
    let _ := (HermitianPresentation.ofFiniteDimensional K h hh).modInst
    let _ := (HermitianPresentation.ofFiniteDimensional K h hh).neg.modInst
    exact (HermitianPresentation.equivOfFiniteDimensional K (-h) hh.neg).symm.trans
      (HermitianPresentation.equivOfFiniteDimensional K h hh).neg
  rw [heq, toHermitianWitt_neg_eq_neg, ← hermitianClass_def]

/-! ### Non-trivial witnesses over the Hamilton quaternions $\mathbb{H}$ -/

section QuaternionWitness

theorem isNondegenerate_unitForm_quaternion : (unitForm ℍ[ℝ]).IsNondegenerate :=
  isNondegenerate_unitForm ℍ[ℝ]

theorem unitForm_quaternion_one_one : unitForm ℍ[ℝ] 1 1 = 1 := by
  simp

theorem unitForm_quaternion_one_one_ne_zero : unitForm ℍ[ℝ] 1 1 ≠ 0 := by
  simp

theorem not_isHyperbolic_unitForm_quaternion : ¬ (unitForm ℍ[ℝ]).IsHyperbolic := by
  intro hhyp
  rcases hhyp.isMetabolic with ⟨L, _, hLiso, hLmax⟩
  have hLzero : ∀ u ∈ L, u = 0 := by
    intro u hu
    have h0 : star u * u = 0 := by simpa only [unitForm_apply] using hLiso u hu u hu
    have hre : (star u * u).re = 0 := by rw [h0]; rfl
    have hsq : u.re * u.re + u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK = 0 := by
      have : (star u * u).re =
          u.re * u.re + u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK := by
        simp
      linarith
    have hre0 : u.re = 0 := by nlinarith
    have hi0 : u.imI = 0 := by nlinarith
    have hj0 : u.imJ = 0 := by nlinarith
    have hk0 : u.imK = 0 := by nlinarith
    ext <;> simp [hre0, hi0, hj0, hk0]
  have h1mem : (1 : ℍ[ℝ]) ∈ L := by
    apply hLmax
    intro u hu
    rw [hLzero u hu, EpsilonHermitianForm.zero_left]
  exact one_ne_zero (hLzero 1 h1mem)

theorem isNondegenerate_hyperbolicPlane_quaternion_neg_one :
    (hyperbolicPlane ℍ[ℝ] (-1)).IsNondegenerate :=
  isNondegenerate_hyperbolicPlane ℍ[ℝ] (-1)

theorem isHyperbolic_hyperbolicPlane_quaternion_neg_one :
    (hyperbolicPlane ℍ[ℝ] (-1)).IsHyperbolic :=
  isHyperbolic_hyperbolicPlane ℍ[ℝ] (-1)

end QuaternionWitness

end HermitianForm
