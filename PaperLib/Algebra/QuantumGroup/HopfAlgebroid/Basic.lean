/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.DirectSum.Module

/-!
# Etingof–Varchenko $\mathcal{H}$-Algebras and Morphisms

This module develops the foundational definitions and basic properties of Etingof–Varchenko
$\mathcal{H}$-algebras over a commutative base algebra $M$ equipped with an additive group $W$
acting by $R$-algebra automorphisms $T \colon \mathrm{Multiplicative}\,W \to^*
(M \simeq_{\mathrm{Alg}_R} M)$.

## Main declarations

* `HopfAlgebroid.shift`: the shift automorphism $T_\alpha \in \mathrm{Aut}_R(M)$ for $\alpha \in W$.
* `HopfAlgebroid.HAlgebra`: an associative unital $R$-algebra $A$ with an internal
  $W \times W$-bigrading $A = \bigoplus_{\alpha, \beta \in W} A_{\alpha, \beta}$ and injective
  left/right moment maps $\mu_l, \mu_r \colon M \to_{\mathrm{Alg}_R} A_{0, 0}$ satisfying the
  Etingof–Varchenko shift laws $\mu_l(f) a = a \mu_l(T_\alpha f)$ and
  $\mu_r(f) a = a \mu_r(T_\beta f)$ for $a \in A_{\alpha, \beta}$.
* `HopfAlgebroid.HAlgebra.μL_mul_μR_comm`, `HopfAlgebroid.HAlgebra.mul_μL_eq`,
  `HopfAlgebroid.HAlgebra.mul_μR_eq`, `HopfAlgebroid.HAlgebra.decompose`,
  `HopfAlgebroid.HAlgebra.induction_on`: moment-map commutation, right-to-left shift laws,
  internal direct-sum decomposition, and homogeneous induction.
* `HopfAlgebroid.HAlgebraHom`, `HopfAlgebroid.HAlgebraEquiv`: morphisms and isomorphisms of
  $\mathcal{H}$-algebras.
-/

@[expose] public section

open scoped DirectSum

namespace HopfAlgebroid

/-! ### Shift Actions -/

section Shift

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
  {M : Type*} [CommRing M] [Algebra R M]

/-- The shift `R`-algebra automorphism `T_α : M ≃ₐ[R] M` associated with a weight `α : W`. -/
def shift (T : Multiplicative W →* (M ≃ₐ[R] M)) (α : W) : M ≃ₐ[R] M :=
  T (Multiplicative.ofAdd α)

theorem shift_def (T : Multiplicative W →* (M ≃ₐ[R] M)) (α : W) :
    shift T α = T (Multiplicative.ofAdd α) := rfl

@[simp, grind =]
theorem shift_zero (T : Multiplicative W →* (M ≃ₐ[R] M)) : shift T (0 : W) = 1 := by
  rw [shift_def, ofAdd_zero, map_one]

theorem shift_add (T : Multiplicative W →* (M ≃ₐ[R] M)) (α β : W) :
    shift T (α + β) = shift T α * shift T β := by
  rw [shift_def, shift_def, shift_def, ofAdd_add, map_mul]

@[simp, grind =]
theorem shift_add_apply (T : Multiplicative W →* (M ≃ₐ[R] M)) (α β : W) (f : M) :
    shift T (α + β) f = shift T α (shift T β f) := by
  rw [shift_add, AlgEquiv.mul_apply]

theorem shift_neg (T : Multiplicative W →* (M ≃ₐ[R] M)) (α : W) :
    shift T (-α) = (shift T α).symm := by
  rw [shift_def, shift_def, ofAdd_neg, map_inv]
  rfl

@[simp, grind =]
theorem shift_symm (T : Multiplicative W →* (M ≃ₐ[R] M)) (α : W) :
    (shift T α).symm = shift T (-α) :=
  (shift_neg T α).symm

@[simp, grind =]
theorem shift_neg_apply (T : Multiplicative W →* (M ≃ₐ[R] M)) (α : W) (f : M) :
    shift T (-α) (shift T α f) = f := by
  rw [← shift_add_apply, neg_add_cancel, shift_zero, AlgEquiv.one_apply]

@[simp, grind =]
theorem shift_apply_neg (T : Multiplicative W →* (M ≃ₐ[R] M)) (α : W) (f : M) :
    shift T α (shift T (-α) f) = f := by
  rw [← shift_add_apply, add_neg_cancel, shift_zero, AlgEquiv.one_apply]

theorem shift_comm_apply (T : Multiplicative W →* (M ≃ₐ[R] M)) (α β : W) (f : M) :
    shift T α (shift T β f) = shift T β (shift T α f) := by
  rw [← shift_add_apply, add_comm, shift_add_apply]

end Shift

/-! ### $\mathcal{H}$-Algebras -/

/-- An Etingof–Varchenko `H`-algebra over `(R, W, M, T)`: an associative unital `R`-algebra `A`
with an internal multiplicative `W × W`-bigrading `A = ⨁_{α, β} A_{α, β}` and injective
left and right moment maps `μL, μR : M →ₐ[R] A` landing in `A_{0, 0}` and satisfying the
shift laws `μL f * a = a * μL (shift T α f)` and `μR f * a = a * μR (shift T β f)` for all
`a ∈ A_{α, β}`. -/
class HAlgebra (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] where
  /-- The `(α, β)`-graded `R`-submodule `A_{α, β} ≤ A`. -/
  grade : W → W → Submodule R A
  /-- Internal direct sum decomposition `A = ⨁_{α, β} A_{α, β}`. -/
  isInternal : DirectSum.IsInternal (Function.uncurry grade)
  /-- The unit `1 : A` lies in degree `(0, 0)`. -/
  one_mem_grade : (1 : A) ∈ grade 0 0
  /-- Multiplication respects the `W × W`-bigrading. -/
  mul_mem_grade : ∀ {α₁ β₁ α₂ β₂ : W} {a b : A},
    a ∈ grade α₁ β₁ → b ∈ grade α₂ β₂ → a * b ∈ grade (α₁ + α₂) (β₁ + β₂)
  /-- The left moment map `μ_l : M →ₐ[R] A`. -/
  μL : M →ₐ[R] A
  /-- The right moment map `μ_r : M →ₐ[R] A`. -/
  μR : M →ₐ[R] A
  /-- The left moment map is injective. -/
  μL_injective : Function.Injective μL
  /-- The right moment map is injective. -/
  μR_injective : Function.Injective μR
  /-- The left moment map lands in degree `(0, 0)`. -/
  μL_mem_grade : ∀ f : M, μL f ∈ grade 0 0
  /-- The right moment map lands in degree `(0, 0)`. -/
  μR_mem_grade : ∀ f : M, μR f ∈ grade 0 0
  /-- Left shift law: `μ_l(f) a = a μ_l(T_α f)` for `a ∈ A_{α, β}`. -/
  μL_mul_eq : ∀ {α β : W} {a : A}, a ∈ grade α β → ∀ f : M, μL f * a = a * μL (shift T α f)
  /-- Right shift law: `μ_r(f) a = a μ_r(T_β f)` for `a ∈ A_{α, β}`. -/
  μR_mul_eq : ∀ {α β : W} {a : A}, a ∈ grade α β → ∀ f : M, μR f * a = a * μR (shift T β f)

namespace HAlgebra

section Basic

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]

/-- The left and right moment maps of an `H`-algebra have commuting images. -/
theorem μL_mul_μR_comm (f g : M) :
    μL (R := R) (W := W) (M := M) (T := T) (A := A) f *
      μR (R := R) (W := W) (M := M) (T := T) (A := A) g =
    μR (R := R) (W := W) (M := M) (T := T) (A := A) g *
      μL (R := R) (W := W) (M := M) (T := T) (A := A) f := by
  rw [μL_mul_eq (R := R) (W := W) (M := M) (T := T) (μR_mem_grade g),
    shift_zero, AlgEquiv.one_apply]

/-- Right-to-left form of the left shift law: `a * μ_l(f) = μ_l(T_{-α} f) * a`. -/
theorem mul_μL_eq {α β : W} {a : A}
    (ha : a ∈ grade (R := R) (W := W) (M := M) (T := T) α β) (f : M) :
    a * μL (R := R) (W := W) (M := M) (T := T) f =
      μL (R := R) (W := W) (M := M) (T := T) (shift T (-α) f) * a := by
  rw [μL_mul_eq (R := R) (W := W) (M := M) (T := T) ha, shift_apply_neg]

/-- Right-to-left form of the right shift law: `a * μ_r(f) = μ_r(T_{-β} f) * a`. -/
theorem mul_μR_eq {α β : W} {a : A}
    (ha : a ∈ grade (R := R) (W := W) (M := M) (T := T) α β) (f : M) :
    a * μR (R := R) (W := W) (M := M) (T := T) f =
      μR (R := R) (W := W) (M := M) (T := T) (shift T (-β) f) * a := by
  rw [μR_mul_eq (R := R) (W := W) (M := M) (T := T) ha, shift_apply_neg]

/-- Left multiplication by `μ_l(f)` preserves each homogeneous component `A_{α, β}`. -/
theorem μL_mul_mem {α β : W} {a : A}
    (ha : a ∈ grade (R := R) (W := W) (M := M) (T := T) α β) (f : M) :
    μL (R := R) (W := W) (M := M) (T := T) f * a ∈
      grade (R := R) (W := W) (M := M) (T := T) α β := by
  simpa using mul_mem_grade (R := R) (W := W) (M := M) (T := T) (μL_mem_grade f) ha

/-- Left multiplication by `μ_r(f)` preserves each homogeneous component `A_{α, β}`. -/
theorem μR_mul_mem {α β : W} {a : A}
    (ha : a ∈ grade (R := R) (W := W) (M := M) (T := T) α β) (f : M) :
    μR (R := R) (W := W) (M := M) (T := T) f * a ∈
      grade (R := R) (W := W) (M := M) (T := T) α β := by
  simpa using mul_mem_grade (R := R) (W := W) (M := M) (T := T) (μR_mem_grade f) ha

/-- Right multiplication by `μ_l(f)` preserves each homogeneous component `A_{α, β}`. -/
theorem mul_μL_mem {α β : W} {a : A}
    (ha : a ∈ grade (R := R) (W := W) (M := M) (T := T) α β) (f : M) :
    a * μL (R := R) (W := W) (M := M) (T := T) f ∈
      grade (R := R) (W := W) (M := M) (T := T) α β := by
  simpa using mul_mem_grade (R := R) (W := W) (M := M) (T := T) ha (μL_mem_grade f)

/-- Right multiplication by `μ_r(f)` preserves each homogeneous component `A_{α, β}`. -/
theorem mul_μR_mem {α β : W} {a : A}
    (ha : a ∈ grade (R := R) (W := W) (M := M) (T := T) α β) (f : M) :
    a * μR (R := R) (W := W) (M := M) (T := T) f ∈
      grade (R := R) (W := W) (M := M) (T := T) α β := by
  simpa using mul_mem_grade (R := R) (W := W) (M := M) (T := T) ha (μR_mem_grade f)

end Basic

section Decompose

/-- The canonical direct-sum decomposition equivalence `A ≃ₗ[R] ⨁ (α, β), A_{α, β}`. -/
noncomputable def decompose (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A] :
    A ≃ₗ[R] ⨁ p : W × W,
      ↥(Function.uncurry (grade (R := R) (W := W) (M := M) (T := T) (A := A)) p) :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap
      (Function.uncurry (grade (R := R) (W := W) (M := M) (T := T) (A := A))))
    (isInternal (R := R) (W := W) (M := M) (T := T) (A := A))).symm

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]

theorem decompose_def :
    decompose R W M T A =
      (LinearEquiv.ofBijective
        (DirectSum.coeLinearMap
          (Function.uncurry (grade (R := R) (W := W) (M := M) (T := T) (A := A))))
        (isInternal (R := R) (W := W) (M := M) (T := T) (A := A))).symm := rfl

@[simp, grind =]
theorem decompose_symm_lof (p : W × W)
    (a : ↥(Function.uncurry (grade (R := R) (W := W) (M := M) (T := T) (A := A)) p)) :
    (decompose R W M T A).symm
      (DirectSum.lof R (W × W)
        (fun q : W × W ↦
          ↥(Function.uncurry (grade (R := R) (W := W) (M := M) (T := T) (A := A)) q))
        p a) = (a : A) := by
  change DirectSum.coeLinearMap _ _ = _
  exact DirectSum.coeLinearMap_lof _ p a

theorem decompose_of_mem {α β : W} {a : A}
    (ha : a ∈ grade (R := R) (W := W) (M := M) (T := T) α β) :
    decompose R W M T A a =
      DirectSum.lof R (W × W)
        (fun p : W × W ↦
          ↥(Function.uncurry (grade (R := R) (W := W) (M := M) (T := T) (A := A)) p))
        (α, β) ⟨a, ha⟩ := by
  apply (decompose R W M T A).symm.injective
  rw [LinearEquiv.symm_apply_apply, decompose_symm_lof]

end Decompose

/-- Induction principle for elements of an `H`-algebra by homogeneous components. -/
theorem induction_on (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {P : A → Prop} (h0 : P 0)
    (hgrade : ∀ (α β : W) (a : A),
      a ∈ grade (R := R) (W := W) (M := M) (T := T) α β → P a)
    (hadd : ∀ a b : A, P a → P b → P (a + b)) (a : A) : P a := by
  have hmem : a = (decompose R W M T A).symm (decompose R W M T A a) :=
    ((decompose R W M T A).symm_apply_apply a).symm
  rw [hmem]
  induction decompose R W M T A a using DirectSum.induction_on with
  | zero => simpa using h0
  | of p x =>
    have hval : (decompose R W M T A).symm
        (DirectSum.of (fun q : W × W ↦
          ↥(Function.uncurry (grade (R := R) (W := W) (M := M) (T := T) (A := A)) q)) p x) =
        (x : A) :=
      DirectSum.coeLinearMap_of _ p x
    rw [hval]
    exact hgrade p.1 p.2 x.1 x.2
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

/-- Any `H`-algebra over a nontrivial base algebra `M` is nontrivial. -/
theorem nontrivial_of_nontrivial (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [CommRing M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) (A : Type*) [Ring A] [Algebra R A]
    [HAlgebra R W M T A] [Nontrivial M] : Nontrivial A :=
  (μL_injective (R := R) (W := W) (M := M) (T := T) (A := A)).nontrivial

end HAlgebra

/-! ### Morphisms and Isomorphisms of $\mathcal{H}$-Algebras -/

/-- A morphism of `H`-algebras: an `R`-algebra homomorphism preserving the `W × W`-bigrading
and intertwining the left and right moment maps. -/
structure HAlgebraHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B] where
  /-- The underlying `R`-algebra homomorphism `A →ₐ[R] B`. -/
  toAlgHom : A →ₐ[R] B
  /-- Preservation of homogeneous components. -/
  map_grade' : ∀ {α β : W} {a : A},
    a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β →
    toAlgHom a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β
  /-- Preservation of the left moment map. -/
  map_μL' : ∀ f : M,
    toAlgHom (HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f) =
      HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f
  /-- Preservation of the right moment map. -/
  map_μR' : ∀ f : M,
    toAlgHom (HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f) =
      HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f

namespace HAlgebraHom

/-- The identity `H`-algebra morphism `id : A →_H A`. -/
def id (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A] :
    HAlgebraHom R W M T A A where
  toAlgHom := AlgHom.id R A
  map_grade' ha := ha
  map_μL' _ := rfl
  map_μR' _ := rfl

section

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
  {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
  {D : Type*} [Ring D] [Algebra R D] [HAlgebra R W M T D]

instance : FunLike (HAlgebraHom R W M T A B) A B where
  coe φ := φ.toAlgHom
  coe_injective φ ψ h := by
    cases φ; cases ψ; congr; exact DFunLike.coe_injective h

instance : AlgHomClass (HAlgebraHom R W M T A B) R A B where
  map_mul φ := φ.toAlgHom.map_mul
  map_one φ := φ.toAlgHom.map_one
  map_add φ := φ.toAlgHom.map_add
  map_zero φ := φ.toAlgHom.map_zero
  commutes φ := φ.toAlgHom.commutes

@[ext]
theorem ext {φ ψ : HAlgebraHom R W M T A B} (h : ∀ a : A, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem ext_grade {φ ψ : HAlgebraHom R W M T A B}
    (h : ∀ (α β : W) (a : A),
      a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β → φ a = ψ a) :
    φ = ψ := by
  ext a
  exact HAlgebra.induction_on R W M T (P := fun x ↦ φ x = ψ x)
    (by simp) (fun α β x hx ↦ h α β x hx) (fun x y hx hy ↦ by simp [hx, hy]) a

@[simp, grind =]
theorem coe_toAlgHom (φ : HAlgebraHom R W M T A B) (a : A) : φ.toAlgHom a = φ a := rfl

theorem map_grade (φ : HAlgebraHom R W M T A B) {α β : W} {a : A}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β) :
    φ a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β :=
  φ.map_grade' ha

@[simp, grind =]
theorem map_μL (φ : HAlgebraHom R W M T A B) (f : M) :
    φ (HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f) =
      HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f :=
  φ.map_μL' f

@[simp, grind =]
theorem map_μR (φ : HAlgebraHom R W M T A B) (f : M) :
    φ (HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f) =
      HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f :=
  φ.map_μR' f

theorem id_def : (id R W M T A).toAlgHom = AlgHom.id R A := rfl

@[simp, grind =]
theorem id_apply (a : A) : id R W M T A a = a := rfl

/-- Composition of `H`-algebra morphisms. -/
def comp (ψ : HAlgebraHom R W M T B C) (φ : HAlgebraHom R W M T A B) :
    HAlgebraHom R W M T A C where
  toAlgHom := ψ.toAlgHom.comp φ.toAlgHom
  map_grade' ha := ψ.map_grade (φ.map_grade ha)
  map_μL' f := by simp
  map_μR' f := by simp

theorem comp_def (ψ : HAlgebraHom R W M T B C) (φ : HAlgebraHom R W M T A B) :
    (ψ.comp φ).toAlgHom = ψ.toAlgHom.comp φ.toAlgHom := rfl

@[simp, grind =]
theorem comp_apply (ψ : HAlgebraHom R W M T B C) (φ : HAlgebraHom R W M T A B) (a : A) :
    ψ.comp φ a = ψ (φ a) := rfl

@[simp, grind =]
theorem comp_id (φ : HAlgebraHom R W M T A B) : φ.comp (id R W M T A) = φ := by
  ext a; rfl

@[simp, grind =]
theorem id_comp (φ : HAlgebraHom R W M T A B) : (id R W M T B).comp φ = φ := by
  ext a; rfl

theorem comp_assoc (χ : HAlgebraHom R W M T C D) (ψ : HAlgebraHom R W M T B C)
    (φ : HAlgebraHom R W M T A B) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext a; rfl

end

end HAlgebraHom

/-- An isomorphism of `H`-algebras: an `R`-algebra equivalence whose forward and inverse maps
preserve the `W × W`-bigrading and moment maps. -/
structure HAlgebraEquiv (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B] where
  /-- The underlying `R`-algebra equivalence `A ≃ₐ[R] B`. -/
  toAlgEquiv : A ≃ₐ[R] B
  /-- Forward bigrading preservation. -/
  map_grade' : ∀ {α β : W} {a : A},
    a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β →
    toAlgEquiv a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β
  /-- Inverse bigrading preservation. -/
  symm_map_grade' : ∀ {α β : W} {b : B},
    b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β →
    toAlgEquiv.symm b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β
  /-- Preservation of the left moment map. -/
  map_μL' : ∀ f : M,
    toAlgEquiv (HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f) =
      HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f
  /-- Preservation of the right moment map. -/
  map_μR' : ∀ f : M,
    toAlgEquiv (HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f) =
      HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f

namespace HAlgebraEquiv

/-- The identity `H`-algebra equivalence. -/
def refl (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A] :
    HAlgebraEquiv R W M T A A where
  toAlgEquiv := AlgEquiv.refl
  map_grade' ha := ha
  symm_map_grade' ha := ha
  map_μL' _ := rfl
  map_μR' _ := rfl

section

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
  {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]

instance : EquivLike (HAlgebraEquiv R W M T A B) A B where
  coe e := e.toAlgEquiv
  inv e := e.toAlgEquiv.symm
  left_inv e := e.toAlgEquiv.left_inv
  right_inv e := e.toAlgEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

instance : AlgEquivClass (HAlgebraEquiv R W M T A B) R A B where
  map_mul e := e.toAlgEquiv.map_mul
  map_add e := e.toAlgEquiv.map_add
  commutes e := e.toAlgEquiv.commutes

@[ext]
theorem ext {e₁ e₂ : HAlgebraEquiv R W M T A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- View an `H`-algebra equivalence as an `H`-algebra morphism. -/
def toHAlgebraHom (e : HAlgebraEquiv R W M T A B) : HAlgebraHom R W M T A B where
  toAlgHom := e.toAlgEquiv.toAlgHom
  map_grade' := e.map_grade'
  map_μL' := e.map_μL'
  map_μR' := e.map_μR'

theorem toHAlgebraHom_def (e : HAlgebraEquiv R W M T A B) :
    e.toHAlgebraHom.toAlgHom = e.toAlgEquiv.toAlgHom := rfl

@[simp, grind =]
theorem toHAlgebraHom_apply (e : HAlgebraEquiv R W M T A B) (a : A) :
    e.toHAlgebraHom a = e a := rfl

/-- The inverse of an `H`-algebra equivalence. -/
def symm (e : HAlgebraEquiv R W M T A B) : HAlgebraEquiv R W M T B A where
  toAlgEquiv := e.toAlgEquiv.symm
  map_grade' := e.symm_map_grade'
  symm_map_grade' := e.map_grade'
  map_μL' f := by apply e.toAlgEquiv.injective; simp [e.map_μL']
  map_μR' f := by apply e.toAlgEquiv.injective; simp [e.map_μR']

theorem symm_def (e : HAlgebraEquiv R W M T A B) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm := rfl

@[simp, grind =]
theorem symm_apply_apply (e : HAlgebraEquiv R W M T A B) (a : A) : e.symm (e a) = a :=
  e.toAlgEquiv.symm_apply_apply a

@[simp, grind =]
theorem apply_symm_apply (e : HAlgebraEquiv R W M T A B) (b : B) : e (e.symm b) = b :=
  e.toAlgEquiv.apply_symm_apply b

/-- Construct an `H`-algebra equivalence from a pair of mutually inverse `H`-algebra morphisms. -/
def ofHAlgebraHom (φ : HAlgebraHom R W M T A B) (ψ : HAlgebraHom R W M T B A)
    (hleft : ψ.comp φ = HAlgebraHom.id R W M T A)
    (hright : φ.comp ψ = HAlgebraHom.id R W M T B) :
    HAlgebraEquiv R W M T A B where
  toAlgEquiv := AlgEquiv.ofAlgHom φ.toAlgHom ψ.toAlgHom
    (AlgHom.ext fun b ↦ DFunLike.congr_fun hright b)
    (AlgHom.ext fun a ↦ DFunLike.congr_fun hleft a)
  map_grade' := φ.map_grade'
  symm_map_grade' := ψ.map_grade'
  map_μL' := φ.map_μL'
  map_μR' := φ.map_μR'

@[simp, grind =]
theorem ofHAlgebraHom_apply (φ : HAlgebraHom R W M T A B) (ψ : HAlgebraHom R W M T B A)
    (hleft : ψ.comp φ = HAlgebraHom.id R W M T A)
    (hright : φ.comp ψ = HAlgebraHom.id R W M T B) (a : A) :
    ofHAlgebraHom φ ψ hleft hright a = φ a := rfl

@[simp, grind =]
theorem ofHAlgebraHom_symm_apply (φ : HAlgebraHom R W M T A B) (ψ : HAlgebraHom R W M T B A)
    (hleft : ψ.comp φ = HAlgebraHom.id R W M T A)
    (hright : φ.comp ψ = HAlgebraHom.id R W M T B) (b : B) :
    (ofHAlgebraHom φ ψ hleft hright).symm b = ψ b := rfl

@[simp, grind =]
theorem refl_apply (a : A) : refl R W M T A a = a := rfl

/-- Composition of `H`-algebra equivalences. -/
def trans (e₁ : HAlgebraEquiv R W M T A B) (e₂ : HAlgebraEquiv R W M T B C) :
    HAlgebraEquiv R W M T A C where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  map_grade' ha := e₂.map_grade' (e₁.map_grade' ha)
  symm_map_grade' hc := e₁.symm_map_grade' (e₂.symm_map_grade' hc)
  map_μL' f := by simp [e₁.map_μL', e₂.map_μL']
  map_μR' f := by simp [e₁.map_μR', e₂.map_μR']

@[simp, grind =]
theorem trans_apply (e₁ : HAlgebraEquiv R W M T A B) (e₂ : HAlgebraEquiv R W M T B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

end

end HAlgebraEquiv

end HopfAlgebroid
