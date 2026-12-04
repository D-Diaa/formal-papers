module

public import PaperLib.Algebra.Group.SymmetricMultilinear

import TauCeti.Data.Fin.Basic

/-!
# Metrized Intersection Pairings and Mixed Nonarchimedean Monge–Ampère Operators

In arbitrary dimension `n : ℕ`, Zhang's arithmetic intersection pairing and Chambert-Loir's
nonarchimedean pluripotential calculus package `(n + 1)`-fold intersections of metrized line
bundles into a symmetric `(n + 1)`-multilinear form `B : E^(n + 1) → R` together with a linear
embedding `ι : F →ₗ[R] E` of vertical model or continuous potentials. Fixing `n` metrized classes
`L : Fin n → E` and pairing the remaining slot against `ι f` produces the mixed nonarchimedean
Monge–Ampère linear functional `mixedMongeAmpere B ι L : F →ₗ[R] R`.

This module develops the algebraic and order-theoretic theory of mixed and pure Monge–Ampère
operators, Stokes vertical flatness, Boolean-cube subset-sum polarization, and the Hodge-index
Cauchy–Schwarz inequality:

1. *Symmetric slot-exchange lemmas for `(n + 1)`-multilinear pairings*:
   Tail-permutation invariance (`AlgebraicGeometry.cons_comp_perm_of_isSymmetric`), symmetry of
   left-curried `n`-multilinear maps (`AlgebraicGeometry.isSymmetric_curryLeft`), coordinate-update
   extraction into slot `0` (`AlgebraicGeometry.apply_update_eq_cons_of_isSymmetric`,
   `AlgebraicGeometry.apply_update_eq_cons_swap_of_isSymmetric`), and head-tail slot swaps
   (`AlgebraicGeometry.cons_update_eq_cons_of_isSymmetric`,
   `AlgebraicGeometry.cons_cons_swap_of_isSymmetric`,
   `AlgebraicGeometry.cons_update_eq_cons_cons_of_isSymmetric`).
2. *Mixed and pure Monge–Ampère functionals and Stokes vertical flatness*:
   Mixed Monge–Ampère operators (`AlgebraicGeometry.mixedMongeAmpere`,
   `AlgebraicGeometry.mixedMongeAmpereMultilinear`), vertical potential twists
   (`AlgebraicGeometry.twistedClass`), pure Monge–Ampère operators
   (`AlgebraicGeometry.pureMongeAmpere`), and Stokes vertical flatness
   (`AlgebraicGeometry.IsStokesFlat`).
3. *Symmetry, integration by parts, Stokes total-mass invariance, and polarization*:
   Permutation invariance (`AlgebraicGeometry.mixedMongeAmpere_comp_perm`), symmetric integration
   by parts (`AlgebraicGeometry.mixedMongeAmpere_cons_swap`), single-slot Stokes reduction
   (`AlgebraicGeometry.isStokesFlat_iff_slot_zero`), telescoping total-mass invariance under
   independent vertical twists (`AlgebraicGeometry.IsStokesFlat.mixedMongeAmpere_twistedClass_eq`,
   `AlgebraicGeometry.IsStokesFlat.pureMongeAmpere_eq`), Boolean-cube polarization
   (`AlgebraicGeometry.factorial_mul_mixedMongeAmpere_apply`), and diagonal uniqueness over
   `ℚ`-algebras (`AlgebraicGeometry.mixedMongeAmpere_eq_of_diag_eq`).
4. *Vertical Dirichlet bilinear forms, Hodge-index Cauchy–Schwarz, and nontrivial witnesses*:
   The vertical Dirichlet form (`AlgebraicGeometry.verticalDirichletForm`) and its isotropic
   radical (`AlgebraicGeometry.verticalDirichletRadical`), the Cauchy–Schwarz inequality and
   quadratic-null characterization over linearly ordered fields
   (`AlgebraicGeometry.verticalDirichletForm_sq_le`,
   `AlgebraicGeometry.verticalDirichletForm_self_eq_zero_iff`), and domain-authentic `[Nontrivial]`
   rational witnesses (`AlgebraicGeometry.stokesFlatWitnessPairing`,
   `AlgebraicGeometry.nonStokesFlatWitnessPairing`, `AlgebraicGeometry.dirichletWitnessPairing`).

## Main declarations

* `AlgebraicGeometry.mixedMongeAmpere`, `AlgebraicGeometry.mixedMongeAmpereMultilinear`: mixed
  Monge–Ampère linear functional `f ↦ B (Fin.cons (ι f) L)` and its `n`-multilinear bundling in `L`.
* `AlgebraicGeometry.twistedClass`, `AlgebraicGeometry.pureMongeAmpere`: potential-twisted class
  `L₀ + ι φ` and pure Monge–Ampère functional `mixedMongeAmpere B ι (fun _ ↦ twistedClass ι L₀ φ)`.
* `AlgebraicGeometry.IsStokesFlat`: Stokes vertical flatness of `(B, ι, one)`.
* `AlgebraicGeometry.cons_update_eq_cons_of_isSymmetric`,
  `AlgebraicGeometry.apply_update_eq_cons_of_isSymmetric`: symmetric slot-exchange lemmas.
* `AlgebraicGeometry.factorial_mul_mixedMongeAmpere_apply`,
  `AlgebraicGeometry.mixedMongeAmpere_eq_of_diag_eq`: Boolean-cube polarization and diagonal
  uniqueness over `ℚ`-algebras.
* `AlgebraicGeometry.verticalDirichletForm`, `AlgebraicGeometry.verticalDirichletRadical`,
  `AlgebraicGeometry.verticalDirichletForm_sq_le`: vertical Dirichlet bilinear form, isotropic
  radical submodule, and Hodge-index Cauchy–Schwarz inequality.
* `AlgebraicGeometry.stokesFlatWitnessPairing`, `AlgebraicGeometry.nonStokesFlatWitnessPairing`,
  `AlgebraicGeometry.dirichletWitnessPairing`: concrete `[Nontrivial]` witnesses on `ℚ × ℚ`.
-/

@[expose] public section

open Finset

namespace AlgebraicGeometry

/-! ### 1. Symmetric Slot-Exchange Lemmas for `(n + 1)`-Multilinear Maps -/

section SymmetricSwap

variable {R E N : Type*} [Semiring R] [AddCommMonoid E] [AddCommMonoid N]
  [Module R E] [Module R N]

private noncomputable def finSuccAbovePerm {n : ℕ} (j : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) := by
  let f : Fin (n + 1) → Fin (n + 1) := Fin.cases j fun i ↦ j.succAbove i
  have hinj : Function.Injective f := by
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun k ↦ ?_) b
    · exact fun _ ↦ rfl
    · exact fun h ↦ False.elim (Fin.succAbove_ne j k h.symm)
    · exact fun h ↦ False.elim (Fin.succAbove_ne j i h)
    · exact fun h ↦ congrArg Fin.succ (Fin.succAbove_right_injective h)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma finSuccAbovePerm_zero {n : ℕ} (j : Fin (n + 1)) :
    finSuccAbovePerm j 0 = j := rfl

private lemma finSuccAbovePerm_succ {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    finSuccAbovePerm j i.succ = j.succAbove i := rfl

/-- Extending a permutation `σ` of `Fin n` by fixing slot `0` leaves a symmetric `(n + 1)`-ary
multilinear map `B` invariant on `Fin.cons x L`. -/
theorem cons_comp_perm_of_isSymmetric {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) N} (hB : B.IsSymmetric)
    (x : E) (L : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    B (Fin.cons x (L ∘ σ)) = B (Fin.cons x L) := by
  let σ' : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.cases 0 fun i ↦ (σ i).succ
      invFun := Fin.cases 0 fun i ↦ (σ.symm i).succ
      left_inv := fun j ↦ Fin.cases rfl (fun i ↦ by simp) j
      right_inv := fun j ↦ Fin.cases rfl (fun i ↦ by simp) j }
  have hcomp : Fin.cons x (L ∘ σ) = Fin.cons x L ∘ σ' := by
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [hcomp, hB.apply_comp]

/-- Evaluating a symmetric `(n + 1)`-multilinear map `B` at a coordinate update
`Function.update v j x` moves `x` to slot `0` and retains the remaining coordinates along the
order-preserving embedding `j.succAbove`. -/
theorem apply_update_eq_cons_of_isSymmetric {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) N} (hB : B.IsSymmetric)
    (v : Fin (n + 1) → E) (j : Fin (n + 1)) (x : E) :
    B (Function.update v j x) = B (Fin.cons x (fun i : Fin n ↦ v (j.succAbove i))) := by
  have hcomp : Fin.cons x (fun i : Fin n ↦ v (j.succAbove i)) =
      Function.update v j x ∘ finSuccAbovePerm j := by
    ext k
    exact Fin.cases (by simp [finSuccAbovePerm_zero])
      (fun i ↦ by simp [finSuccAbovePerm_succ, Fin.succAbove_ne j i]) k
  rw [hcomp, hB.apply_comp]

/-- Transposition variant of `apply_update_eq_cons_of_isSymmetric`: evaluating a symmetric
`(n + 1)`-multilinear map `B` at `Function.update v j x` moves `x` to slot `0` via
`Equiv.swap 0 j`. -/
theorem apply_update_eq_cons_swap_of_isSymmetric {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) N} (hB : B.IsSymmetric)
    (v : Fin (n + 1) → E) (j : Fin (n + 1)) (x : E) :
    B (Function.update v j x) = B (Fin.cons x (fun i : Fin n ↦ v (Equiv.swap 0 j i.succ))) := by
  have hcomp : Fin.cons x (fun i : Fin n ↦ v (Equiv.swap 0 j i.succ)) =
      Function.update v j x ∘ Equiv.swap 0 j := by
    ext k
    refine Fin.cases (by simp) (fun i ↦ ?_) k
    have hne : Equiv.swap 0 j i.succ ≠ j := fun h ↦
      Fin.succ_ne_zero i ((Equiv.swap 0 j).injective (h.trans (Equiv.swap_apply_left 0 j).symm))
    simp [hne]
  rw [hcomp, hB.apply_comp]

/-- Swapping slot `0` with updated tail slot `k` in a symmetric `(n + 1)`-multilinear map `B`. -/
theorem cons_update_eq_cons_of_isSymmetric {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) N} (hB : B.IsSymmetric)
    (x y : E) (D : Fin n → E) (k : Fin n) :
    B (Fin.cons x (Function.update D k y)) = B (Fin.cons y (Function.update D k x)) := by
  have hcomp : Fin.cons x (Function.update D k y) =
      Fin.cons y (Function.update D k x) ∘ Equiv.swap 0 k.succ := by
    ext j
    refine Fin.cases (by simp) (fun i ↦ ?_) j
    by_cases hik : i = k
    · subst hik
      simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · have hne : i.succ ≠ k.succ := (Fin.succ_injective n).ne hik
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) hne]
      simp [hik]
  rw [hcomp, hB.apply_comp]

/-- Swapping the first two arguments of a symmetric `(m + 2)`-multilinear map `B`. -/
theorem cons_cons_swap_of_isSymmetric {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) N} (hB : B.IsSymmetric)
    (x y : E) (D : Fin m → E) :
    B (Fin.cons x (Fin.cons y D)) = B (Fin.cons y (Fin.cons x D)) := by
  simpa using cons_update_eq_cons_of_isSymmetric hB x y (Fin.cons y D) 0

/-- Moving an updated entry at tail coordinate `k` to the front of the tail (slot `1` overall) in a
symmetric `(m + 2)`-multilinear map `B`. -/
theorem cons_update_eq_cons_cons_of_isSymmetric {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) N} (hB : B.IsSymmetric)
    (x y : E) (D : Fin (m + 1) → E) (k : Fin (m + 1)) :
    B (Fin.cons x (Function.update D k y)) =
      B (Fin.cons x (Fin.cons y (fun i : Fin m ↦ D (k.succAbove i)))) := by
  have hcomp : Fin.cons y (fun i : Fin m ↦ D (k.succAbove i)) =
      Function.update D k y ∘ finSuccAbovePerm k := by
    ext j
    exact Fin.cases (by simp [finSuccAbovePerm_zero])
      (fun i ↦ by simp [finSuccAbovePerm_succ, Fin.succAbove_ne k i]) j
  rw [hcomp, cons_comp_perm_of_isSymmetric hB]

end SymmetricSwap

section SymmetricCurryLeft

variable {R E N : Type*} [CommSemiring R] [AddCommMonoid E] [AddCommMonoid N]
  [Module R E] [Module R N]

/-- Fixing slot `0` of a symmetric `(n + 1)`-multilinear map `B` via `MultilinearMap.curryLeft`
produces a symmetric `n`-multilinear map. -/
theorem isSymmetric_curryLeft {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) N} (hB : B.IsSymmetric) (x : E) :
    (B.curryLeft x).IsSymmetric :=
  MultilinearMap.isSymmetric_iff.mpr fun σ L ↦ cons_comp_perm_of_isSymmetric hB x L σ

end SymmetricCurryLeft

/-! ### 2. Mixed and Pure Monge–Ampère Operators and Stokes Vertical Flatness -/

section SemiringDefs

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

/-- The **mixed nonarchimedean Monge–Ampère functional** `MA_{B, ι}(L₁, …, Lₙ) : F →ₗ[R] R`
associated to an `(n + 1)`-multilinear intersection pairing `B : E^(n + 1) → R`, a linear vertical
potential embedding `ι : F →ₗ[R] E`, and an `n`-tuple of classes `L : Fin n → E`, sending `f : F`
to `B (Fin.cons (ι f) L)`. -/
def mixedMongeAmpere {n : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) : F →ₗ[R] R where
  toFun f := B (Fin.cons (ι f) L)
  map_add' f g := by rw [map_add, B.cons_add]
  map_smul' c f := by rw [map_smul, B.cons_smul, RingHom.id_apply]

/-- Explicit `LinearMap` definition of `AlgebraicGeometry.mixedMongeAmpere`. -/
theorem mixedMongeAmpere_def {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) :
    mixedMongeAmpere B ι L =
      { toFun := fun f ↦ B (Fin.cons (ι f) L)
        map_add' := fun f g ↦ by rw [map_add, B.cons_add]
        map_smul' := fun c f ↦ by rw [map_smul, B.cons_smul, RingHom.id_apply] } := rfl

/-- Pointwise evaluation of `mixedMongeAmpere B ι L` at a potential `f : F`. -/
@[simp, grind =]
theorem mixedMongeAmpere_apply {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) (f : F) :
    mixedMongeAmpere B ι L f = B (Fin.cons (ι f) L) := rfl

/-- The mixed Monge–Ampère functional of the zero pairing vanishes identically. -/
@[simp, grind =]
theorem mixedMongeAmpere_zero_left {n : ℕ} (ι : F →ₗ[R] E) (L : Fin n → E) :
    mixedMongeAmpere (0 : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R) ι L = 0 := by
  ext; simp

/-- The mixed Monge–Ampère functional vanishes when the vertical embedding `ι` is zero. -/
@[simp, grind =]
theorem mixedMongeAmpere_zero_map {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R) (L : Fin n → E) :
    mixedMongeAmpere B (0 : F →ₗ[R] E) L = 0 := by
  ext f; exact B.map_coord_zero 0 (by simp)

/-- Additivity of `mixedMongeAmpere` in the `(n + 1)`-multilinear pairing argument. -/
theorem mixedMongeAmpere_add_left {n : ℕ}
    (B₁ B₂ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) :
    mixedMongeAmpere (B₁ + B₂) ι L = mixedMongeAmpere B₁ ι L + mixedMongeAmpere B₂ ι L := by
  ext; simp

/-- Coordinatewise additivity of `mixedMongeAmpere` in the `k`-th class slot. -/
theorem mixedMongeAmpere_update_add {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) (k : Fin n) (x y : E) :
    mixedMongeAmpere B ι (Function.update L k (x + y)) =
      mixedMongeAmpere B ι (Function.update L k x) +
        mixedMongeAmpere B ι (Function.update L k y) := by
  ext f
  simp only [mixedMongeAmpere_apply, LinearMap.add_apply, Fin.cons_update]
  exact B.map_update_add (Fin.cons (ι f) L) k.succ x y

/-- Vanishing of `mixedMongeAmpere` when the `k`-th class slot is updated to `0`. -/
@[simp, grind =]
theorem mixedMongeAmpere_update_zero {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) (k : Fin n) :
    mixedMongeAmpere B ι (Function.update L k 0) = 0 := by
  ext f
  simp only [mixedMongeAmpere_apply, LinearMap.zero_apply, Fin.cons_update]
  exact B.map_update_zero (Fin.cons (ι f) L) k.succ

/-- Vanishing of `mixedMongeAmpere` when some entry `L k` of the class tuple equals `0`. -/
theorem mixedMongeAmpere_coord_zero {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) (k : Fin n) (hk : L k = 0) :
    mixedMongeAmpere B ι L = 0 := by
  ext f; exact B.map_coord_zero k.succ (by simp [hk])

/-- The **twisted class** `L₀ + ι φ` obtained by shifting a reference class `L₀ : E` along the
vertical potential `φ : F`. -/
def twistedClass (ι : F →ₗ[R] E) (L₀ : E) (φ : F) : E := L₀ + ι φ

/-- Explicit definition of `AlgebraicGeometry.twistedClass` (untagged so `@[simp]` lemmas on
`twistedClass` remain in `simp` normal form). -/
theorem twistedClass_def (ι : F →ₗ[R] E) (L₀ : E) (φ : F) :
    twistedClass ι L₀ φ = L₀ + ι φ := rfl

/-- Twisting a class `L₀` by the zero potential leaves `L₀` unchanged. -/
@[simp, grind =]
theorem twistedClass_zero (ι : F →ₗ[R] E) (L₀ : E) : twistedClass ι L₀ 0 = L₀ := by
  simp [twistedClass_def]

/-- Twisting a class `L₀` along the zero vertical embedding leaves `L₀` unchanged. -/
@[simp, grind =]
theorem twistedClass_zero_map (L₀ : E) (φ : F) : twistedClass (0 : F →ₗ[R] E) L₀ φ = L₀ := by
  simp [twistedClass_def]

/-- Successively twisting a class `L₀` by `ψ` and then by `φ` equals twisting by `ψ + φ`. -/
@[simp, grind =]
theorem twistedClass_add (ι : F →ₗ[R] E) (L₀ : E) (ψ φ : F) :
    twistedClass ι (twistedClass ι L₀ ψ) φ = twistedClass ι L₀ (ψ + φ) := by
  simp [twistedClass_def, add_assoc]

/-- Shifting the potential argument of `twistedClass` by `ψ` adds `ι ψ` in `E`. -/
theorem twistedClass_add_right (ι : F →ₗ[R] E) (L₀ : E) (φ ψ : F) :
    twistedClass ι L₀ (φ + ψ) = twistedClass ι L₀ φ + ι ψ := by
  rw [← twistedClass_add, twistedClass_def]

/-- The **pure nonarchimedean Monge–Ampère functional** `MA_{B, ι, L₀}(φ) : F →ₗ[R] R` of a
potential `φ : F` relative to a baseline class `L₀ : E`, defined by evaluating `mixedMongeAmpere`
on `n` copies of the twisted class `twistedClass ι L₀ φ`. -/
def pureMongeAmpere {n : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L₀ : E) (φ : F) : F →ₗ[R] R :=
  mixedMongeAmpere B ι (fun _ ↦ twistedClass ι L₀ φ)

/-- Explicit definition of `AlgebraicGeometry.pureMongeAmpere`. -/
theorem pureMongeAmpere_def {n : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L₀ : E) (φ : F) :
    pureMongeAmpere B ι L₀ φ = mixedMongeAmpere B ι (fun _ ↦ twistedClass ι L₀ φ) := rfl

/-- Pointwise evaluation of `pureMongeAmpere B ι L₀ φ` at a potential `f : F`. -/
@[simp, grind =]
theorem pureMongeAmpere_apply {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L₀ : E) (φ f : F) :
    pureMongeAmpere B ι L₀ φ f = B (Fin.cons (ι f) (fun _ ↦ twistedClass ι L₀ φ)) := rfl

/-- At `φ = 0`, the pure Monge–Ampère functional coincides with the diagonal mixed Monge–Ampère
functional at `L₀`. -/
theorem pureMongeAmpere_zero {n : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L₀ : E) :
    pureMongeAmpere B ι L₀ 0 = mixedMongeAmpere B ι (fun _ ↦ L₀) := by
  ext f; simp

/-- Re-anchoring the reference class of `pureMongeAmpere` at `twistedClass ι L₀ ψ` translates the
potential by `ψ`. -/
@[simp, grind =]
theorem pureMongeAmpere_twistedClass {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L₀ : E) (ψ φ : F) :
    pureMongeAmpere B ι (twistedClass ι L₀ ψ) φ = pureMongeAmpere B ι L₀ (ψ + φ) := by
  ext f; simp

/-- In dimension `n = 0`, the pure Monge–Ampère functional is independent of the potential `φ`. -/
theorem pureMongeAmpere_fin_zero (B : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ E) R)
    (ι : F →ₗ[R] E) (L₀ : E) (φ : F) :
    pureMongeAmpere B ι L₀ φ = pureMongeAmpere B ι L₀ 0 := by
  ext f; simp only [pureMongeAmpere_apply]; congr 1; ext i; exact Fin.cases rfl (fun k ↦ k.elim0) i

/-- **Stokes vertical flatness**: a distinguished constant-one potential `one : F` satisfies Stokes
vertical flatness for `(B, ι)` if pairing `ι one` in slot `0` against any tuple `D : Fin n → E`
containing a vertical class `ι ψ` in some slot `k : Fin n` vanishes. -/
def IsStokesFlat {n : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (one : F) : Prop :=
  ∀ (k : Fin n) (ψ : F) (D : Fin n → E), B (Fin.cons (ι one) (Function.update D k (ι ψ))) = 0

/-- Explicit definition of `AlgebraicGeometry.IsStokesFlat`. -/
theorem isStokesFlat_def {n : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (one : F) :
    IsStokesFlat B ι one =
      ∀ (k : Fin n) (ψ : F) (D : Fin n → E),
        B (Fin.cons (ι one) (Function.update D k (ι ψ))) = 0 := rfl

/-- Characterization of `IsStokesFlat B ι one` by vanishing of `B` on `Fin.cons (ι one)` paired
with any class tuple updated by a vertical class `ι ψ` in some slot `k : Fin n`. -/
@[grind =]
theorem isStokesFlat_iff {n : ℕ} {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R}
    {ι : F →ₗ[R] E} {one : F} :
    IsStokesFlat B ι one ↔
      ∀ (k : Fin n) (ψ : F) (D : Fin n → E),
        B (Fin.cons (ι one) (Function.update D k (ι ψ))) = 0 := Iff.rfl

/-- Applying `IsStokesFlat` directly when the `k`-th entry of `D` equals `ι ψ`. -/
theorem IsStokesFlat.apply_cons_of_eq {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R}
    {ι : F →ₗ[R] E} {one : F} (hS : IsStokesFlat B ι one)
    (k : Fin n) (ψ : F) (D : Fin n → E) (hD : D k = ι ψ) :
    B (Fin.cons (ι one) D) = 0 := by
  have hupd : Function.update D k (ι ψ) = D := Function.update_eq_self_iff.mpr hD.symm
  rw [← hupd]; exact hS k ψ D

/-- Under `IsStokesFlat B ι one`, updating any coordinate of `D` to `ι ψ` annihilates
`mixedMongeAmpere` at `one`. -/
theorem IsStokesFlat.mixedMongeAmpere_update_apply {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} {ι : F →ₗ[R] E} {one : F}
    (hS : IsStokesFlat B ι one) (k : Fin n) (ψ : F) (D : Fin n → E) :
    mixedMongeAmpere B ι (Function.update D k (ι ψ)) one = 0 :=
  hS k ψ D

/-- **Permutation symmetry of mixed Monge–Ampère operators**: when `B` is symmetric, permuting the
`n` class arguments leaves `mixedMongeAmpere B ι` unchanged. -/
theorem mixedMongeAmpere_comp_perm {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} (hB : B.IsSymmetric)
    (ι : F →ₗ[R] E) (L : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    mixedMongeAmpere B ι (L ∘ σ) = mixedMongeAmpere B ι L := by
  ext f; exact cons_comp_perm_of_isSymmetric hB (ι f) L σ

/-- **Integration by parts for mixed Monge–Ampère operators**: when `n = m + 1` and `B` is
symmetric, `MA_{B, ι}(ι g, D)(f) = MA_{B, ι}(ι f, D)(g)` for all `f, g : F` and `D : Fin m → E`. -/
theorem mixedMongeAmpere_cons_swap {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R} (hB : B.IsSymmetric)
    (ι : F →ₗ[R] E) (D : Fin m → E) (f g : F) :
    mixedMongeAmpere B ι (Fin.cons (ι g) D) f = mixedMongeAmpere B ι (Fin.cons (ι f) D) g :=
  cons_cons_swap_of_isSymmetric hB (ι f) (ι g) D

/-- In dimension `n = 0`, Stokes vertical flatness holds unconditionally because `Fin 0` is
empty. -/
theorem isStokesFlat_zero (B : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ E) R)
    (ι : F →ₗ[R] E) (one : F) :
    IsStokesFlat B ι one :=
  fun k ↦ k.elim0

/-- For a symmetric `(m + 2)`-multilinear pairing `B`, Stokes vertical flatness across all
`m + 1` class slots is equivalent to vanishing when the vertical potential `ι ψ` occupies the
initial class slot. -/
theorem isStokesFlat_iff_slot_zero {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R} (hB : B.IsSymmetric)
    (ι : F →ₗ[R] E) (one : F) :
    IsStokesFlat B ι one ↔
      ∀ (ψ : F) (D : Fin m → E), B (Fin.cons (ι one) (Fin.cons (ι ψ) D)) = 0 :=
  ⟨fun hS ψ D ↦ by simpa using hS 0 ψ (Fin.cons (ι ψ) D),
    fun h0 k ψ D ↦ by rw [cons_update_eq_cons_cons_of_isSymmetric hB]; exact h0 ψ _⟩

/-- **Stokes total-mass invariance** (twisted-class form): if `IsStokesFlat B ι one` holds, then
twisting each class `L i` independently by `ι (φ i)` leaves the total mass
`mixedMongeAmpere B ι · one` invariant. -/
theorem IsStokesFlat.mixedMongeAmpere_twistedClass_eq {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} {ι : F →ₗ[R] E} {one : F}
    (hS : IsStokesFlat B ι one) (L : Fin n → E) (φ : Fin n → F) :
    mixedMongeAmpere B ι (fun i ↦ twistedClass ι (L i) (φ i)) one =
      mixedMongeAmpere B ι L one := by
  let T : ℕ → Fin n → E := fun m i ↦ if i.val < m then twistedClass ι (L i) (φ i) else L i
  have hstep : ∀ m : ℕ, m ≤ n → mixedMongeAmpere B ι (T m) one = mixedMongeAmpere B ι L one := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      let k : Fin n := ⟨m, hmn⟩
      have hsucc : T (m + 1) = Function.update (T m) k (L k + ι (φ k)) := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [T, k, twistedClass_def]
        · have hval : i.val ≠ m := fun hv ↦ hik (Fin.ext hv)
          have hiff : i.val < m + 1 ↔ i.val < m := by omega
          simp [T, hik, hiff]
      have hcur : Function.update (T m) k (L k) = T m :=
        Function.update_eq_self_iff.mpr (by simp [T, k])
      rw [hsucc, mixedMongeAmpere_update_add, LinearMap.add_apply, hcur,
        hS.mixedMongeAmpere_update_apply, add_zero]
      exact ih (Nat.le_of_lt hmn)
  have hTn : T n = fun i ↦ twistedClass ι (L i) (φ i) := funext fun i ↦ by simp [T, i.isLt]
  rw [← hTn]; exact hstep n le_rfl

/-- **Stokes total-mass invariance** (explicit sum form): under `IsStokesFlat B ι one`, adding
arbitrary vertical classes `ι (φ i)` to `L i` preserves `mixedMongeAmpere B ι · one`. -/
theorem IsStokesFlat.mixedMongeAmpere_add_eq {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} {ι : F →ₗ[R] E} {one : F}
    (hS : IsStokesFlat B ι one) (L : Fin n → E) (φ : Fin n → F) :
    mixedMongeAmpere B ι (fun i ↦ L i + ι (φ i)) one = mixedMongeAmpere B ι L one :=
  hS.mixedMongeAmpere_twistedClass_eq L φ

/-- **Stokes total-mass invariance for pure Monge–Ampère operators**: under `IsStokesFlat B ι one`,
`pureMongeAmpere B ι L₀ φ one` is independent of the potential `φ`. -/
theorem IsStokesFlat.pureMongeAmpere_eq {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} {ι : F →ₗ[R] E} {one : F}
    (hS : IsStokesFlat B ι one) (L₀ : E) (φ : F) :
    pureMongeAmpere B ι L₀ φ one = pureMongeAmpere B ι L₀ 0 one := by
  rw [pureMongeAmpere_def, hS.mixedMongeAmpere_twistedClass_eq, pureMongeAmpere_zero]

/-- Evaluating `B` at a scalar multiple `c • one` in slot `0` against twisted classes reduces under
`IsStokesFlat B ι one` to `c * mixedMongeAmpere B ι L one`. -/
theorem IsStokesFlat.cons_smul_twistedClass_eq {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} {ι : F →ₗ[R] E} {one : F}
    (hS : IsStokesFlat B ι one) (c : R) (L : Fin n → E) (φ : Fin n → F) :
    B (Fin.cons (ι (c • one)) (fun i ↦ twistedClass ι (L i) (φ i))) =
      c * mixedMongeAmpere B ι L one := by
  rw [map_smul, B.cons_smul, RingHom.id_apply, smul_eq_mul, ← mixedMongeAmpere_apply,
    hS.mixedMongeAmpere_twistedClass_eq]

end SemiringDefs

/-! ### 3. Multilinear Bundling, Group Twists, and Boolean-Cube Polarization -/

section CommSemiringMultilinear

variable {R E F : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

/-- Coordinatewise scalar homogeneity of `mixedMongeAmpere` in the `k`-th class slot over a
commutative semiring `R`. -/
theorem mixedMongeAmpere_update_smul {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) (k : Fin n) (c : R) (x : E) :
    mixedMongeAmpere B ι (Function.update L k (c • x)) =
      c • mixedMongeAmpere B ι (Function.update L k x) := by
  ext f
  simp only [mixedMongeAmpere_apply, LinearMap.smul_apply, Fin.cons_update]
  exact B.map_update_smul (Fin.cons (ι f) L) k.succ c x

/-- The mixed Monge–Ampère operator bundled as an `R`-multilinear map `E^n →ₘₗ[R] (F →ₗ[R] R)` in
the `n` class variables. -/
def mixedMongeAmpereMultilinear {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ E) (F →ₗ[R] R) where
  toFun := mixedMongeAmpere B ι
  map_update_add' {dec} L k x y := by
    have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _; subst hdec
    exact mixedMongeAmpere_update_add B ι L k x y
  map_update_smul' {dec} L k c x := by
    have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _; subst hdec
    exact mixedMongeAmpere_update_smul B ι L k c x

/-- Explicit `MultilinearMap` definition of `AlgebraicGeometry.mixedMongeAmpereMultilinear`. -/
theorem mixedMongeAmpereMultilinear_def {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R) (ι : F →ₗ[R] E) :
    mixedMongeAmpereMultilinear B ι =
      { toFun := mixedMongeAmpere B ι
        map_update_add' := fun {dec} L k x y ↦ by
          have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _; subst hdec
          exact mixedMongeAmpere_update_add B ι L k x y
        map_update_smul' := fun {dec} L k c x ↦ by
          have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _; subst hdec
          exact mixedMongeAmpere_update_smul B ι L k c x } := rfl

/-- Evaluation of the bundled multilinear map `mixedMongeAmpereMultilinear B ι` on a class tuple
`L : Fin n → E`. -/
@[simp, grind =]
theorem mixedMongeAmpereMultilinear_apply {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) :
    mixedMongeAmpereMultilinear B ι L = mixedMongeAmpere B ι L := rfl

/-- When `B` is symmetric, the bundled `n`-multilinear mixed Monge–Ampère operator
`mixedMongeAmpereMultilinear B ι` is symmetric. -/
theorem isSymmetric_mixedMongeAmpereMultilinear {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R}
    (hB : B.IsSymmetric) (ι : F →ₗ[R] E) :
    (mixedMongeAmpereMultilinear B ι).IsSymmetric :=
  MultilinearMap.isSymmetric_iff.mpr fun σ L ↦ mixedMongeAmpere_comp_perm hB ι L σ

end CommSemiringMultilinear

section GroupTwists

variable {R E F : Type*} [Semiring R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Twisting `twistedClass ι L₀ ψ` by `-ψ` recovers `L₀`. -/
@[grind =]
theorem twistedClass_neg_cancel (ι : F →ₗ[R] E) (L₀ : E) (ψ : F) :
    twistedClass ι (twistedClass ι L₀ ψ) (-ψ) = L₀ := by
  rw [twistedClass_add, add_neg_cancel, twistedClass_zero]

/-- Re-twisting `twistedClass ι L₀ ψ` by `φ - ψ` yields `twistedClass ι L₀ φ`. -/
@[grind =]
theorem twistedClass_sub_cancel (ι : F →ₗ[R] E) (L₀ : E) (ψ φ : F) :
    twistedClass ι (twistedClass ι L₀ ψ) (φ - ψ) = twistedClass ι L₀ φ := by
  rw [twistedClass_add, add_sub_cancel]

/-- Twisting `twistedClass ι L₀ (φ - ψ)` by `ψ` yields `twistedClass ι L₀ φ`. -/
@[grind =]
theorem twistedClass_sub_cancel_right (ι : F →ₗ[R] E) (L₀ : E) (φ ψ : F) :
    twistedClass ι (twistedClass ι L₀ (φ - ψ)) ψ = twistedClass ι L₀ φ := by
  rw [twistedClass_add, sub_add_cancel]

/-- Subtracting two potential-twisted classes of the same baseline `L₀` leaves the vertical
difference `ι (φ - ψ)`. -/
@[simp, grind =]
theorem twistedClass_sub_twistedClass (ι : F →ₗ[R] E) (L₀ : E) (φ ψ : F) :
    twistedClass ι L₀ φ - twistedClass ι L₀ ψ = ι (φ - ψ) := by
  rw [twistedClass_def, twistedClass_def, map_sub, add_sub_add_left_eq_sub]

/-- Subtracting the baseline class `L₀` from `twistedClass ι L₀ φ` recovers `ι φ`. -/
@[simp, grind =]
theorem twistedClass_sub_self_left (ι : F →ₗ[R] E) (L₀ : E) (φ : F) :
    twistedClass ι L₀ φ - L₀ = ι φ := by
  simpa using twistedClass_sub_twistedClass ι L₀ φ 0

/-- Subtracting `ψ` inside the potential of `twistedClass` subtracts `ι ψ` in `E`. -/
theorem twistedClass_sub_right (ι : F →ₗ[R] E) (L₀ : E) (φ ψ : F) :
    twistedClass ι L₀ (φ - ψ) = twistedClass ι L₀ φ - ι ψ := by
  rw [sub_eq_add_neg, twistedClass_add_right, map_neg, ← sub_eq_add_neg]

end GroupTwists

section RingUpdates

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Negating the `k`-th class slot negates `mixedMongeAmpere`. -/
theorem mixedMongeAmpere_update_neg {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) (k : Fin n) (x : E) :
    mixedMongeAmpere B ι (Function.update L k (-x)) =
      -mixedMongeAmpere B ι (Function.update L k x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mixedMongeAmpere_update_add, neg_add_cancel, mixedMongeAmpere_update_zero]

/-- Coordinatewise subtraction in the `k`-th class slot of `mixedMongeAmpere`. -/
theorem mixedMongeAmpere_update_sub {n : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R)
    (ι : F →ₗ[R] E) (L : Fin n → E) (k : Fin n) (x y : E) :
    mixedMongeAmpere B ι (Function.update L k (x - y)) =
      mixedMongeAmpere B ι (Function.update L k x) -
        mixedMongeAmpere B ι (Function.update L k y) := by
  rw [sub_eq_add_neg, mixedMongeAmpere_update_add, mixedMongeAmpere_update_neg, sub_eq_add_neg]

end RingUpdates

section Polarization

variable {R E F : Type*} [CommRing R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

/-- **Boolean-cube polarization of mixed Monge–Ampère operators**: for any symmetric
`(n + 1)`-multilinear pairing `B`, tuple `L : Fin n → E`, and test potential `f : F`,
`n! * MA_{B, ι}(L₁, …, Lₙ)(f)` expands as the signed subset-sum alternating sum of diagonal
evaluations `MA_{B, ι}(∑_{i ∈ S} Lᵢ, …, ∑_{i ∈ S} Lᵢ)(f)` over `Finset (Fin n)`. -/
theorem factorial_mul_mixedMongeAmpere_apply {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} (hB : B.IsSymmetric)
    (ι : F →ₗ[R] E) (L : Fin n → E) (f : F) :
    (n.factorial : R) * mixedMongeAmpere B ι L f =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * mixedMongeAmpere B ι (fun _ ↦ ∑ i ∈ S, L i) f := by
  have hpol := (isSymmetric_curryLeft hB (ι f)).fwdDiffList_ofFn_evalDiag L 0
  rw [TauCeti.fwdDiffList_ofFn_eq_sum_finset] at hpol
  rw [← nsmul_eq_mul]
  calc
    n.factorial • mixedMongeAmpere B ι L f = n.factorial • (B.curryLeft (ι f)) L := rfl
    _ = ∑ S : Finset (Fin n),
          (-1 : ℤ) ^ (n - S.card) • (B.curryLeft (ι f)).evalDiag (0 + ∑ i ∈ S, L i) := hpol.symm
    _ = ∑ S : Finset (Fin n),
          (-1 : R) ^ (n - S.card) * mixedMongeAmpere B ι (fun _ ↦ ∑ i ∈ S, L i) f := by
      refine sum_congr rfl fun S _ ↦ ?_
      rw [zero_add, MultilinearMap.evalDiag_apply, MultilinearMap.curryLeft_apply,
        ← mixedMongeAmpere_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Functional-level Boolean-cube polarization identity in `F →ₗ[R] R`. -/
theorem factorial_smul_mixedMongeAmpere {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R} (hB : B.IsSymmetric)
    (ι : F →ₗ[R] E) (L : Fin n → E) :
    (n.factorial : R) • mixedMongeAmpere B ι L =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) • mixedMongeAmpere B ι (fun _ ↦ ∑ i ∈ S, L i) := by
  ext f
  rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact factorial_mul_mixedMongeAmpere_apply hB ι L f

/-- **Diagonal uniqueness of mixed Monge–Ampère operators over `ℚ`-algebras**: when `R` is a
`ℚ`-algebra and `B₁, B₂` are symmetric `(n + 1)`-multilinear pairings whose diagonal Monge–Ampère
operators agree on every class `x : E`, their mixed Monge–Ampère operators coincide on all
`L : Fin n → E`. -/
theorem mixedMongeAmpere_eq_of_diag_eq [Algebra ℚ R] {n : ℕ}
    {B₁ B₂ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ E) R}
    (hB₁ : B₁.IsSymmetric) (hB₂ : B₂.IsSymmetric) {ι₁ ι₂ : F →ₗ[R] E}
    (hdiag : ∀ x : E, mixedMongeAmpere B₁ ι₁ (fun _ ↦ x) = mixedMongeAmpere B₂ ι₂ (fun _ ↦ x))
    (L : Fin n → E) :
    mixedMongeAmpere B₁ ι₁ L = mixedMongeAmpere B₂ ι₂ L := by
  have hk_rat : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_unit : IsUnit (n.factorial : R) := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial]
    exact (isUnit_iff_ne_zero.mpr hk_rat).map (algebraMap ℚ R)
  ext f
  apply hk_unit.mul_left_cancel
  rw [factorial_mul_mixedMongeAmpere_apply hB₁ ι₁ L f,
    factorial_mul_mixedMongeAmpere_apply hB₂ ι₂ L f]
  exact sum_congr rfl fun S _ ↦ by rw [hdiag (∑ i ∈ S, L i)]

end Polarization

/-! ### 4. Vertical Dirichlet Form and Hodge-Index Cauchy–Schwarz Inequality -/

section VerticalDirichletRing

variable {R E F : Type*} [CommRing R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

/-- The **vertical Dirichlet bilinear form** `ℰ(f, g) := -B (Fin.cons (ι f) (Fin.cons (ι g) D))`
obtained by pairing two vertical potentials `ι f, ι g` against `m` fixed background classes
`D : Fin m → E` with a minus sign. -/
def verticalDirichletForm {m : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R)
    (ι : F →ₗ[R] E) (D : Fin m → E) : F →ₗ[R] F →ₗ[R] R where
  toFun f := -mixedMongeAmpere (B.curryLeft (ι f)) ι D
  map_add' f₁ f₂ := by ext g; simp [add_comm]
  map_smul' c f := by ext g; simp

/-- Explicit bilinear `LinearMap` definition of `AlgebraicGeometry.verticalDirichletForm`. -/
theorem verticalDirichletForm_def {m : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R)
    (ι : F →ₗ[R] E) (D : Fin m → E) :
    verticalDirichletForm B ι D =
      { toFun := fun f ↦ -mixedMongeAmpere (B.curryLeft (ι f)) ι D
        map_add' := fun f₁ f₂ ↦ by ext g; simp [add_comm]
        map_smul' := fun c f ↦ by ext g; simp } := rfl

/-- Pointwise evaluation of `verticalDirichletForm B ι D` at potentials `f, g : F`. -/
@[simp, grind =]
theorem verticalDirichletForm_apply {m : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R)
    (ι : F →ₗ[R] E) (D : Fin m → E) (f g : F) :
    verticalDirichletForm B ι D f g = -B (Fin.cons (ι f) (Fin.cons (ι g) D)) := rfl

/-- Expression of `verticalDirichletForm` in terms of `mixedMongeAmpere`. -/
theorem verticalDirichletForm_eq_neg_mixedMongeAmpere_apply {m : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R)
    (ι : F →ₗ[R] E) (D : Fin m → E) (f g : F) :
    verticalDirichletForm B ι D f g = -mixedMongeAmpere B ι (Fin.cons (ι g) D) f := rfl

/-- Symmetry of the vertical Dirichlet bilinear form when `B` is symmetric. -/
theorem verticalDirichletForm_symm {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R} (hB : B.IsSymmetric)
    (ι : F →ₗ[R] E) (D : Fin m → E) (f g : F) :
    verticalDirichletForm B ι D f g = verticalDirichletForm B ι D g f := by
  simp only [verticalDirichletForm_apply, neg_inj]
  exact cons_cons_swap_of_isSymmetric hB (ι f) (ι g) D

/-- The **isotropic radical** `{f ∈ F | ∀ g, ℰ(f, g) = 0}` of the vertical Dirichlet form as an
`R`-submodule of `F`. -/
def verticalDirichletRadical {m : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R)
    (ι : F →ₗ[R] E) (D : Fin m → E) : Submodule R F :=
  LinearMap.ker (verticalDirichletForm B ι D)

/-- Explicit definition of `AlgebraicGeometry.verticalDirichletRadical`. -/
theorem verticalDirichletRadical_def {m : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R)
    (ι : F →ₗ[R] E) (D : Fin m → E) :
    verticalDirichletRadical B ι D = LinearMap.ker (verticalDirichletForm B ι D) := rfl

/-- Membership of `f : F` in `verticalDirichletRadical B ι D` is equivalent to orthogonality of `f`
to every `g : F` under `verticalDirichletForm B ι D`. -/
@[grind =]
theorem mem_verticalDirichletRadical_iff_forall {m : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ E) R)
    (ι : F →ₗ[R] E) (D : Fin m → E) (f : F) :
    f ∈ verticalDirichletRadical B ι D ↔ ∀ g : F, verticalDirichletForm B ι D f g = 0 := by
  rw [verticalDirichletRadical_def, LinearMap.mem_ker, LinearMap.ext_iff]; rfl

end VerticalDirichletRing

section HodgeIndexCauchySchwarz

variable {K E F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- **Hodge-index Cauchy–Schwarz inequality** for a symmetric semidefinite vertical Dirichlet form
over a linearly ordered field `K`: if `0 ≤ ℰ(h, h)` for all `h : F`, then
`ℰ(f, g) ^ 2 ≤ ℰ(f, f) * ℰ(g, g)` for all `f, g : F`. -/
theorem verticalDirichletForm_sq_le {m : ℕ}
    {B : MultilinearMap (RingHom.id K) (fun _ : Fin (m + 2) ↦ E) K} (hB : B.IsSymmetric)
    {ι : F →ₗ[K] E} {D : Fin m → E}
    (hnonneg : ∀ h : F, 0 ≤ verticalDirichletForm B ι D h h) (f g : F) :
    (verticalDirichletForm B ι D f g) ^ 2 ≤
      verticalDirichletForm B ι D f f * verticalDirichletForm B ι D g g := by
  set ℰ := verticalDirichletForm B ι D
  have hsymm : ℰ g f = ℰ f g := verticalDirichletForm_symm hB ι D g f
  have hquad : ∀ t : K, 0 ≤ ℰ f f + 2 * t * ℰ f g + t ^ 2 * ℰ g g := by
    intro t
    have hexp : ℰ (f + t • g) (f + t • g) = ℰ f f + 2 * t * ℰ f g + t ^ 2 * ℰ g g := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsymm]
      ring
    rw [← hexp]; exact hnonneg (f + t • g)
  rcases lt_or_eq_of_le (hnonneg g) with hg_pos | hg_zero
  · have hg_ne : ℰ g g ≠ 0 := hg_pos.ne'
    have h1 := mul_nonneg (hquad (-ℰ f g / ℰ g g)) hg_pos.le
    have hdiv : (-ℰ f g / ℰ g g) * ℰ g g = -ℰ f g := div_mul_cancel₀ (-ℰ f g) hg_ne
    have hsimpl :
        (ℰ f f + 2 * (-ℰ f g / ℰ g g) * ℰ f g + (-ℰ f g / ℰ g g) ^ 2 * ℰ g g) * ℰ g g =
          ℰ f f * ℰ g g - (ℰ f g) ^ 2 := by
      calc
        (ℰ f f + 2 * (-ℰ f g / ℰ g g) * ℰ f g + (-ℰ f g / ℰ g g) ^ 2 * ℰ g g) * ℰ g g
            = ℰ f f * ℰ g g + 2 * ((-ℰ f g / ℰ g g) * ℰ g g) * ℰ f g +
                ((-ℰ f g / ℰ g g) * ℰ g g) ^ 2 := by ring
        _ = ℰ f f * ℰ g g + 2 * (-ℰ f g) * ℰ f g + (-ℰ f g) ^ 2 := by rw [hdiv]
        _ = ℰ f f * ℰ g g - (ℰ f g) ^ 2 := by ring
    rw [hsimpl] at h1; exact sub_nonneg.mp h1
  · have hfg : ℰ f g = 0 := by
      by_contra hne
      have h2ne : (2 : K) * ℰ f g ≠ 0 := mul_ne_zero two_ne_zero hne
      have hq := hquad (-(ℰ f f + 1) / (2 * ℰ f g))
      have hmul : 2 * (-(ℰ f f + 1) / (2 * ℰ f g)) * ℰ f g = -(ℰ f f + 1) := by
        calc
          2 * (-(ℰ f f + 1) / (2 * ℰ f g)) * ℰ f g
              = (-(ℰ f f + 1) / (2 * ℰ f g)) * (2 * ℰ f g) := by ring
          _ = -(ℰ f f + 1) := div_mul_cancel₀ (-(ℰ f f + 1)) h2ne
      rw [← hg_zero, mul_zero, add_zero, hmul] at hq
      have hneg1 : (0 : K) ≤ -1 := by
        have hsum : ℰ f f + -(ℰ f f + 1) = -1 := by ring
        rwa [hsum] at hq
      exact not_lt_of_ge hneg1 neg_one_lt_zero
    rw [hfg, ← hg_zero]; simp

/-- Over a linearly ordered field `K`, a semidefinite symmetric vertical Dirichlet form vanishes on
the diagonal `(f, f)` if and only if `f` is orthogonal to every `g : F`. -/
theorem verticalDirichletForm_self_eq_zero_iff {m : ℕ}
    {B : MultilinearMap (RingHom.id K) (fun _ : Fin (m + 2) ↦ E) K} (hB : B.IsSymmetric)
    {ι : F →ₗ[K] E} {D : Fin m → E}
    (hnonneg : ∀ h : F, 0 ≤ verticalDirichletForm B ι D h h) (f : F) :
    verticalDirichletForm B ι D f f = 0 ↔ ∀ g : F, verticalDirichletForm B ι D f g = 0 :=
  ⟨fun hff g ↦ by
    have hcs := verticalDirichletForm_sq_le hB hnonneg f g
    rw [hff, zero_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)),
   fun hall ↦ hall f⟩

/-- Under symmetry and diagonal nonnegativity over a linearly ordered field `K`, membership in the
vertical Dirichlet radical `verticalDirichletRadical B ι D` is equivalent to vanishing of the
quadratic self-energy `ℰ(f, f) = 0`. -/
theorem mem_verticalDirichletRadical_iff_self_eq_zero {m : ℕ}
    {B : MultilinearMap (RingHom.id K) (fun _ : Fin (m + 2) ↦ E) K} (hB : B.IsSymmetric)
    {ι : F →ₗ[K] E} {D : Fin m → E}
    (hnonneg : ∀ h : F, 0 ≤ verticalDirichletForm B ι D h h) (f : F) :
    f ∈ verticalDirichletRadical B ι D ↔ verticalDirichletForm B ι D f f = 0 := by
  rw [mem_verticalDirichletRadical_iff_forall,
    ← verticalDirichletForm_self_eq_zero_iff hB hnonneg]

end HodgeIndexCauchySchwarz

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses on `ℚ × ℚ` -/

section NontrivialWitnesses

/-- Symmetric hyperbolic Deligne bilinear pairing on `E = ℚ × ℚ` (`n = 1`), sending
`((a₁, φ₁), (a₂, φ₂))` to `a₁ * φ₂ + a₂ * φ₁`. -/
def stokesFlatWitnessPairing : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ ℚ × ℚ) ℚ :=
  (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
      ![LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ] +
    (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
        ![LinearMap.snd ℚ ℚ ℚ, LinearMap.fst ℚ ℚ ℚ]

/-- Explicit definition of `AlgebraicGeometry.stokesFlatWitnessPairing`. -/
theorem stokesFlatWitnessPairing_def :
    stokesFlatWitnessPairing =
      (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
          ![LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ] +
        (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
          ![LinearMap.snd ℚ ℚ ℚ, LinearMap.fst ℚ ℚ ℚ] := rfl

/-- Explicit formula for `stokesFlatWitnessPairing` on `v : Fin 2 → ℚ × ℚ`. -/
@[simp, grind =]
theorem stokesFlatWitnessPairing_apply (v : Fin 2 → ℚ × ℚ) :
    stokesFlatWitnessPairing v = (v 0).1 * (v 1).2 + (v 1).1 * (v 0).2 := by
  simp [stokesFlatWitnessPairing_def, Fin.prod_univ_two, mul_comm]

/-- `stokesFlatWitnessPairing` is symmetric. -/
theorem isSymmetric_stokesFlatWitnessPairing : stokesFlatWitnessPairing.IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ v
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl <;>
    simp [stokesFlatWitnessPairing_apply, add_comm]

/-- `stokesFlatWitnessPairing` satisfies `IsStokesFlat` for the vertical embedding
`LinearMap.inr ℚ ℚ ℚ` and constant unit `1 : ℚ`. -/
theorem isStokesFlat_stokesFlatWitnessPairing :
    IsStokesFlat stokesFlatWitnessPairing (LinearMap.inr ℚ ℚ ℚ) (1 : ℚ) := by
  rw [isStokesFlat_iff_slot_zero isSymmetric_stokesFlatWitnessPairing]
  intro ψ D; simp

/-- Non-degeneracy witness: on the reference class `(1, 0) : ℚ × ℚ`, the pure Monge–Ampère total
mass of `stokesFlatWitnessPairing` equals `1 ≠ 0` for every potential `φ : ℚ`. -/
theorem pureMongeAmpere_stokesFlatWitnessPairing_apply_one (φ : ℚ) :
    pureMongeAmpere stokesFlatWitnessPairing (LinearMap.inr ℚ ℚ ℚ) (1, 0) φ (1 : ℚ) = 1 := by
  simp [twistedClass_def]

/-- Symmetric vertical-product bilinear pairing on `E = ℚ × ℚ` (`n = 1`), sending
`((a₁, φ₁), (a₂, φ₂))` to `φ₁ * φ₂`. -/
def nonStokesFlatWitnessPairing : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ ℚ × ℚ) ℚ :=
  (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    ![LinearMap.snd ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ]

/-- Explicit definition of `AlgebraicGeometry.nonStokesFlatWitnessPairing`. -/
theorem nonStokesFlatWitnessPairing_def :
    nonStokesFlatWitnessPairing =
      (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
        ![LinearMap.snd ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ] := rfl

/-- Explicit formula for `nonStokesFlatWitnessPairing` on `v : Fin 2 → ℚ × ℚ`. -/
@[simp, grind =]
theorem nonStokesFlatWitnessPairing_apply (v : Fin 2 → ℚ × ℚ) :
    nonStokesFlatWitnessPairing v = (v 0).2 * (v 1).2 := by
  simp [nonStokesFlatWitnessPairing_def, Fin.prod_univ_two]

/-- `nonStokesFlatWitnessPairing` is symmetric. -/
theorem isSymmetric_nonStokesFlatWitnessPairing : nonStokesFlatWitnessPairing.IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ v
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl <;>
    simp [nonStokesFlatWitnessPairing_apply, mul_comm]

/-- Non-tautology witness: `nonStokesFlatWitnessPairing` is symmetric yet fails `IsStokesFlat` for
`LinearMap.inr ℚ ℚ ℚ` and `1 : ℚ`. -/
theorem not_isStokesFlat_nonStokesFlatWitnessPairing :
    ¬ IsStokesFlat nonStokesFlatWitnessPairing (LinearMap.inr ℚ ℚ ℚ) (1 : ℚ) := by
  intro hS
  have hval := hS 0 1 0
  simp at hval

/-- Symmetric curve-type pairing `((a₁, φ₁), (a₂, φ₂)) ↦ a₁ * φ₂ + a₂ * φ₁ - φ₁ * φ₂` on `ℚ × ℚ`
exhibiting a strictly positive-definite vertical Dirichlet form on `F = ℚ`. -/
def dirichletWitnessPairing : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ ℚ × ℚ) ℚ :=
  stokesFlatWitnessPairing - nonStokesFlatWitnessPairing

/-- Explicit definition of `AlgebraicGeometry.dirichletWitnessPairing`. -/
theorem dirichletWitnessPairing_def :
    dirichletWitnessPairing = stokesFlatWitnessPairing - nonStokesFlatWitnessPairing := rfl

/-- Explicit formula for `dirichletWitnessPairing` on `v : Fin 2 → ℚ × ℚ`. -/
@[simp, grind =]
theorem dirichletWitnessPairing_apply (v : Fin 2 → ℚ × ℚ) :
    dirichletWitnessPairing v =
      (v 0).1 * (v 1).2 + (v 1).1 * (v 0).2 - (v 0).2 * (v 1).2 := by
  simp [dirichletWitnessPairing_def]

/-- `dirichletWitnessPairing` is symmetric. -/
theorem isSymmetric_dirichletWitnessPairing : dirichletWitnessPairing.IsSymmetric :=
  isSymmetric_stokesFlatWitnessPairing.sub isSymmetric_nonStokesFlatWitnessPairing

/-- The vertical Dirichlet form of `dirichletWitnessPairing` on `ℚ` is standard multiplication. -/
@[grind =]
theorem verticalDirichletForm_dirichletWitnessPairing_apply (f g : ℚ) :
    verticalDirichletForm dirichletWitnessPairing (LinearMap.inr ℚ ℚ ℚ) Fin.elim0 f g = f * g := by
  simp

/-- Diagonal nonnegativity of the vertical Dirichlet form of `dirichletWitnessPairing`, providing
an active `[Nontrivial]` witness for `verticalDirichletForm_sq_le`. -/
theorem verticalDirichletForm_dirichletWitnessPairing_self_nonneg (h : ℚ) :
    0 ≤ verticalDirichletForm dirichletWitnessPairing (LinearMap.inr ℚ ℚ ℚ) Fin.elim0 h h := by
  rw [verticalDirichletForm_dirichletWitnessPairing_apply]
  exact mul_self_nonneg h

/-- Strictly positive vertical Dirichlet energy witness: `ℰ(1, 1) = 1 > 0` for
`dirichletWitnessPairing`. -/
theorem verticalDirichletForm_dirichletWitnessPairing_one_pos :
    verticalDirichletForm dirichletWitnessPairing (LinearMap.inr ℚ ℚ ℚ) Fin.elim0 1 1 = 1 ∧
      0 < verticalDirichletForm dirichletWitnessPairing (LinearMap.inr ℚ ℚ ℚ) Fin.elim0 1 1 := by
  simp

end NontrivialWitnesses

end AlgebraicGeometry
