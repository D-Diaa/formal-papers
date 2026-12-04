module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Left Pre-Lie Adjoint Representation and Guin–Oudom Multi-Products

This module develops the left-multiplication Lie representation and the symmetric multilinear
Guin–Oudom multi-products on a left pre-Lie ring or algebra over an arbitrary commutative ring `R`,
without characteristic or invertibility restrictions.

## Main declarations

- `LeftPreLieAlgebra.mulLeft_lie`, `LeftPreLieAlgebra.mulLeftLieHom`,
  `LeftPreLieAlgebra.mulLeftLieHom_apply`, `LeftPreLieAlgebra.mulLeftLieHom_eq_mulLeft`:
  left multiplication on a left pre-Lie algebra as a Lie algebra homomorphism into
  `Module.End R A`.
- `LeftPreLieAlgebra.guinOudom`, `LeftPreLieAlgebra.guinOudom_zero`,
  `LeftPreLieAlgebra.guinOudom_succ`, `LeftPreLieAlgebra.guinOudom_one`,
  `LeftPreLieAlgebra.guinOudom_two`, `LeftPreLieAlgebra.guinOudom_comp_perm`:
  recursive Guin–Oudom multi-products and their full permutation symmetry.
- `LeftPreLieAlgebra.guinOudomMultilinear`, `LeftPreLieAlgebra.guinOudomMultilinear_apply`,
  `LeftPreLieAlgebra.guinOudomMultilinear_comp_perm`: bundled `R`-multilinear Guin–Oudom maps into
  `Module.End R A`.
-/

@[expose] public section

namespace LeftPreLieAlgebra

section Adjoint
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Left multiplication in a left pre-Lie algebra preserves `⁅x, y⁆ = x * y - y * x`. -/
theorem mulLeft_lie (x y : A) :
    LinearMap.mulLeft R ⁅x, y⁆ = ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆ := by
  ext z; have h := LeftPreLieRing.assoc_symm x y z; simp only [associator_apply] at h
  simp only [LinearMap.mulLeft_apply, LieRing.of_associative_ring_bracket, mul_apply_eq_comp,
    LinearMap.sub_apply, Ring.lie_def, sub_mul]; grind

variable (R A) in
/-- Left multiplication on a left pre-Lie `R`-algebra `A` as a Lie algebra homomorphism into
`Module.End R A`. -/
def mulLeftLieHom : A →ₗ⁅R⁆ Module.End R A :=
  { LinearMap.mul R A with map_lie' := fun {x y} ↦ mulLeft_lie x y }

/-- Applying `mulLeftLieHom R A x` to `y` computes the left pre-Lie product `x * y`. -/
@[simp, grind =] theorem mulLeftLieHom_apply (x y : A) : mulLeftLieHom R A x y = x * y := rfl

/-- The underlying endomorphism of `mulLeftLieHom R A x` is `LinearMap.mulLeft R x`. -/
theorem mulLeftLieHom_eq_mulLeft (x : A) : mulLeftLieHom R A x = LinearMap.mulLeft R x := rfl
end Adjoint

section GuinOudomRing
variable {A : Type*} [LeftPreLieRing A]

/-- Recursive Guin–Oudom multi-product `M_m(a_0, …, a_{m-1}; b)` on a left pre-Lie ring `A`. -/
def guinOudom : ∀ (m : ℕ), (Fin m → A) → A → A
  | 0, _, b => b
  | m + 1, a, b =>
    a 0 * guinOudom m (Fin.tail a) b -
      ∑ i : Fin m, guinOudom m (Function.update (Fin.tail a) i (a 0 * a i.succ)) b

/-- Base case of `guinOudom`: with zero tuple arguments, `guinOudom 0 a b = b`. -/
@[simp, grind =] theorem guinOudom_zero (a : Fin 0 → A) (b : A) : guinOudom 0 a b = b := rfl

/-- Defining recurrence for `guinOudom` at `m + 1` arguments. -/
theorem guinOudom_succ (m : ℕ) (a : Fin (m + 1) → A) (b : A) :
    guinOudom (m + 1) a b = a 0 * guinOudom m (Fin.tail a) b -
      ∑ i : Fin m, guinOudom m (Function.update (Fin.tail a) i (a 0 * a i.succ)) b := rfl

/-- Degree-`1` Guin–Oudom product: `guinOudom 1 a b = a 0 * b`. -/
@[simp, grind =] theorem guinOudom_one (a : Fin 1 → A) (b : A) :
    guinOudom 1 a b = a 0 * b := by simp [guinOudom]

/-- In degree `2`, `guinOudom 2 ![a₀, a₁] b` equals `-associator a₀ a₁ b`. -/
theorem guinOudom_two (a₀ a₁ b : A) : guinOudom 2 ![a₀, a₁] b = -associator a₀ a₁ b := by
  rw [guinOudom_succ, Fin.sum_univ_one, guinOudom_one, guinOudom_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.tail_def, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Function.update_self, associator_apply, neg_sub]

/-- `guinOudom m a` is additive in its final argument `b`. -/
theorem guinOudom_add_right (m : ℕ) (a : Fin m → A) (b₁ b₂ : A) :
    guinOudom m a (b₁ + b₂) = guinOudom m a b₁ + guinOudom m a b₂ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [guinOudom_succ, ih, mul_add, Finset.sum_add_distrib]; abel

/-- `guinOudom m` is additive in each of its `m` tuple arguments. -/
theorem guinOudom_update_add (m : ℕ) (a : Fin m → A) (i : Fin m) (x y b : A) :
    guinOudom m (Function.update a i (x + y)) b =
      guinOudom m (Function.update a i x) b + guinOudom m (Function.update a i y) b := by
  induction m generalizing x y b with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [guinOudom_succ, Function.update_self, Fin.tail_update_zero,
        Function.update_of_ne (Fin.succ_ne_zero _), add_mul, ih, Finset.sum_add_distrib]; abel
    | succ i =>
      simp only [guinOudom_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih, mul_add]
      have hsum : ∀ j : Fin m,
          guinOudom m (Function.update (Function.update (Fin.tail a) i (x + y)) j
            (a 0 * Function.update a i.succ (x + y) j.succ)) b =
          guinOudom m (Function.update (Function.update (Fin.tail a) i x) j
            (a 0 * Function.update a i.succ x j.succ)) b +
          guinOudom m (Function.update (Function.update (Fin.tail a) i y) j
            (a 0 * Function.update a i.succ y j.succ)) b := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [mul_add, ih]
        · have hs : j.succ ≠ i.succ := Fin.succ_injective m |>.ne hji
          rw [Function.update_of_ne hs, Function.update_of_ne hs, Function.update_of_ne hs,
            Function.update_comm (Ne.symm hji), Function.update_comm (Ne.symm hji),
            Function.update_comm (Ne.symm hji), ih]
      simp only [hsum, Finset.sum_add_distrib]; abel

private lemma guinOudom_cons_expand (m : ℕ) (c : Fin m → A) (b x y : A) :
    (let v : Fin (m + 1) → A := Fin.cons (α := fun _ ↦ A) y c
     x * guinOudom (m + 1) v b -
       ∑ i : Fin (m + 1), guinOudom (m + 1) (Function.update v i (x * v i)) b) =
    -associator x y (guinOudom m c b) -
      ∑ j : Fin m, (x * guinOudom m (Function.update c j (y * c j)) b +
        y * guinOudom m (Function.update c j (x * c j)) b) +
      ∑ j : Fin m, guinOudom m (Function.update c j ((x * y) * c j + y * (x * c j))) b +
      ∑ j : Fin m, ∑ r : Fin m, if r = j then 0 else
        guinOudom m (Function.update (Function.update c j (x * c j)) r (y * c r)) b := by
  dsimp only; rw [Fin.sum_univ_succ]
  simp only [guinOudom_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, Function.update_self,
    Fin.tail_update_zero, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero _),
    Function.update_of_ne (Fin.succ_ne_zero _).symm, associator_apply, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib, guinOudom_update_add, Finset.sum_add_distrib]
  have hinner : ∀ i r : Fin m,
      guinOudom m (Function.update (Function.update c i (x * c i)) r
        (y * Function.update (Fin.cons (α := fun _ ↦ A) y c) i.succ (x * c i) r.succ)) b =
      (if r = i then guinOudom m (Function.update c i (y * (x * c i))) b else 0) +
      (if r = i then 0 else
        guinOudom m (Function.update (Function.update c i (x * c i)) r (y * c r)) b) := fun i r ↦ by
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri, Fin.succ_injective _ |>.ne hri]
  simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; abel

private lemma guinOudom_swap_zero_one (m : ℕ) (a : Fin (m + 2) → A) (b : A) :
    guinOudom (m + 2) (a ∘ Equiv.swap 0 1) b = guinOudom (m + 2) a b := by
  let c : Fin m → A := Fin.tail (Fin.tail a)
  have htail_a : Fin.tail a = Fin.cons (α := fun _ ↦ A) (a 1) c := by
    ext j; cases j using Fin.cases <;> rfl
  have htail_s : Fin.tail (a ∘ Equiv.swap 0 1) = Fin.cons (α := fun _ ↦ A) (a 0) c := by
    ext j; cases j using Fin.cases with
    | zero => simp [Fin.tail]
    | succ j =>
      have h1 : j.succ.succ ≠ (1 : Fin (m + 2)) := by
        rw [← Fin.succ_zero_eq_one]; exact Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _)
      simp [Fin.tail, c, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]
  have hstep : ∀ g : Fin (m + 2) → A, ∀ x y : A, g 0 = x →
      Fin.tail g = Fin.cons (α := fun _ ↦ A) y c →
      guinOudom (m + 2) g b =
        (let v : Fin (m + 1) → A := Fin.cons (α := fun _ ↦ A) y c
         x * guinOudom (m + 1) v b -
          ∑ i : Fin (m + 1), guinOudom (m + 1) (Function.update v i (x * v i)) b) := by
    intro g x y hg0 hgt; dsimp only; rw [guinOudom_succ, hg0, hgt]; congr 2; ext i
    rw [show g i.succ = Fin.cons (α := fun _ ↦ A) y c i from congr_fun hgt i]
  rw [hstep _ (a 1) (a 0) (by simp) htail_s, hstep a (a 0) (a 1) rfl htail_a,
    guinOudom_cons_expand, guinOudom_cons_expand, LeftPreLieRing.assoc_symm (a 1) (a 0)]
  have h2 : (∑ j : Fin m, (a 1 * guinOudom m (Function.update c j (a 0 * c j)) b +
        a 0 * guinOudom m (Function.update c j (a 1 * c j)) b)) =
      ∑ j : Fin m, (a 0 * guinOudom m (Function.update c j (a 1 * c j)) b +
        a 1 * guinOudom m (Function.update c j (a 0 * c j)) b) :=
    Finset.sum_congr rfl fun j _ ↦ add_comm _ _
  have h3 : (∑ j : Fin m,
        guinOudom m (Function.update c j ((a 1 * a 0) * c j + a 0 * (a 1 * c j))) b) =
      ∑ j : Fin m,
        guinOudom m (Function.update c j ((a 0 * a 1) * c j + a 1 * (a 0 * c j))) b :=
    Finset.sum_congr rfl fun j _ ↦ by
      congr 2; have := LeftPreLieRing.assoc_symm (a 1) (a 0) (c j); grind [associator_apply]
  have h4 : (∑ j : Fin m, ∑ r : Fin m, if r = j then 0 else
        guinOudom m (Function.update (Function.update c j (a 1 * c j)) r (a 0 * c r)) b) =
      ∑ j : Fin m, ∑ r : Fin m, if r = j then 0 else
        guinOudom m (Function.update (Function.update c j (a 0 * c j)) r (a 1 * c r)) b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [hrj, Ne.symm hrj, Function.update_comm hrj]
  rw [h2, h3, h4]

private lemma guinOudom_tail_perm {b : A} (m : ℕ)
    (ih : ∀ (τ : Equiv.Perm (Fin m)) (c : Fin m → A), guinOudom m (c ∘ τ) b = guinOudom m c b)
    (τ : Equiv.Perm (Fin m)) (a : Fin (m + 1) → A) :
    guinOudom (m + 1) (a ∘ Equiv.Perm.decomposeFin.symm (0, τ)) b = guinOudom (m + 1) a b := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, τ)
  have hσ0 : σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 τ
  have hσs : ∀ i : Fin m, σ i.succ = (τ i).succ := fun i ↦ by
    simp [σ, Equiv.Perm.decomposeFin_symm_apply_succ]
  have htail : Fin.tail (a ∘ σ) = Fin.tail a ∘ τ := by ext i; simp [Fin.tail, hσs]
  change guinOudom (m + 1) (a ∘ σ) b = guinOudom (m + 1) a b
  rw [guinOudom_succ, guinOudom_succ, htail, ih τ]
  simp only [Function.comp_apply, hσ0]; congr 1; rw [← Equiv.sum_comp τ.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hupd : Function.update (Fin.tail a ∘ τ) (τ.symm j) (a 0 * a (σ (τ.symm j).succ)) =
      Function.update (Fin.tail a) j (a 0 * a j.succ) ∘ τ := by
    ext k; simp only [hσs, Equiv.apply_symm_apply, Function.comp_apply]
    by_cases hkj : τ k = j
    · rw [Function.update_apply, ite_eq_left ((Equiv.eq_symm_apply τ).mpr hkj),
        Function.update_apply, ite_eq_left hkj]
    · have hk : k ≠ τ.symm j := fun h ↦ hkj (by rw [h, Equiv.apply_symm_apply])
      rw [Function.update_apply, ite_eq_right hk, Function.update_apply, ite_eq_right hkj,
        Function.comp_apply]
  rw [hupd, ih τ]

/-- The Guin–Oudom multi-product `guinOudom m a b` is symmetric under every permutation
`σ : Equiv.Perm (Fin m)` of its `m` pre-Lie arguments. -/
theorem guinOudom_comp_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) (a : Fin m → A) (b : A) :
    guinOudom m (a ∘ σ) b = guinOudom m a b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      have ha : a ∘ σ = a := by ext i; rw [Fin.eq_zero i, Function.comp_apply, Fin.eq_zero (σ 0)]
      rw [ha]
    | succ m =>
      have hmem : σ ∈ Submonoid.closure
          (Set.range fun i : Fin (m + 1) ↦ Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hmem using Submonoid.closure_induction generalizing a with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg; cases i using Fin.cases with
        | zero => exact guinOudom_swap_zero_one m a b
        | succ i =>
          let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc i.succ
          have hseq : Equiv.swap i.succ.castSucc i.succ.succ =
              Equiv.Perm.decomposeFin.symm (0, τ) := by
            apply Equiv.ext; intro k; cases k using Fin.cases with
            | zero =>
              rw [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.castSucc_succ]
              exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
            | succ k =>
              rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
                Fin.castSucc_succ]
              exact ((Fin.succ_injective (m + 1)).map_swap i.castSucc i.succ k).symm
          change guinOudom (m + 2) (a ∘ Equiv.swap i.succ.castSucc i.succ.succ) b =
            guinOudom (m + 2) a b
          rw [hseq]; exact guinOudom_tail_perm (b := b) (m + 1) ih τ a
      | one => rfl
      | mul g₁ g₂ _ _ ih₁ ih₂ =>
        change guinOudom (m + 2) ((a ∘ g₁) ∘ g₂) b = guinOudom (m + 2) a b; rw [ih₂, ih₁]
end GuinOudomRing

section GuinOudomAlgebra
variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- `guinOudom m a` commutes with scalar multiplication in its final argument `b`. -/
theorem guinOudom_smul_right (m : ℕ) (a : Fin m → A) (r : R) (b : A) :
    guinOudom m a (r • b) = r • guinOudom m a b := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [guinOudom_succ, ih, mul_smul_comm, ← Finset.smul_sum, smul_sub]

/-- `guinOudom m` commutes with scalar multiplication in each of its `m` tuple arguments. -/
theorem guinOudom_update_smul (m : ℕ) (a : Fin m → A) (i : Fin m) (r : R) (x b : A) :
    guinOudom m (Function.update a i (r • x)) b =
      r • guinOudom m (Function.update a i x) b := by
  induction m generalizing r x b with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [guinOudom_succ, Function.update_self, Fin.tail_update_zero,
        Function.update_of_ne (Fin.succ_ne_zero _), smul_mul_assoc, ih, ← Finset.smul_sum, smul_sub]
    | succ i =>
      simp only [guinOudom_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih, mul_smul_comm]
      have hsum : ∀ j : Fin m,
          guinOudom m (Function.update (Function.update (Fin.tail a) i (r • x)) j
            (a 0 * Function.update a i.succ (r • x) j.succ)) b =
          r • guinOudom m (Function.update (Function.update (Fin.tail a) i x) j
            (a 0 * Function.update a i.succ x j.succ)) b := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [mul_smul_comm, ih]
        · have hs : j.succ ≠ i.succ := Fin.succ_injective m |>.ne hji
          rw [Function.update_of_ne hs, Function.update_of_ne hs,
            Function.update_comm (Ne.symm hji), Function.update_comm (Ne.symm hji), ih]
      simp only [hsum, ← Finset.smul_sum, smul_sub]

variable (R A) in
/-- The `m`-ary Guin–Oudom multi-product bundled as an `R`-multilinear map into `Module.End R A`. -/
def guinOudomMultilinear (m : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ A) (A →ₗ[R] A) :=
  MultilinearMap.mk'
    (fun a ↦ ⟨⟨guinOudom m a, guinOudom_add_right m a⟩, guinOudom_smul_right m a⟩)
    (fun a i x y ↦ LinearMap.ext fun b ↦ guinOudom_update_add m a i x y b)
    (fun a i r x ↦ LinearMap.ext fun b ↦ guinOudom_update_smul m a i r x b)

/-- Evaluating `guinOudomMultilinear R A m` at `a` and `b` yields `guinOudom m a b`. -/
@[simp, grind =] theorem guinOudomMultilinear_apply (m : ℕ) (a : Fin m → A) (b : A) :
    guinOudomMultilinear R A m a b = guinOudom m a b := rfl

/-- The multilinear Guin–Oudom map is invariant under every permutation of its `m` arguments. -/
@[simp, grind =] theorem guinOudomMultilinear_comp_perm (m : ℕ) (σ : Equiv.Perm (Fin m))
    (a : Fin m → A) : guinOudomMultilinear R A m (a ∘ σ) = guinOudomMultilinear R A m a :=
  LinearMap.ext fun b ↦ guinOudom_comp_perm m σ a b
end GuinOudomAlgebra

end LeftPreLieAlgebra
