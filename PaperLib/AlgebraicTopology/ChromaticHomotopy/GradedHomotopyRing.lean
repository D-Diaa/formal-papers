/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Basic

import Mathlib.Tactic.Ring

/-!
# $\mathbb{Z}$-Graded Commutative Homotopy Rings and Homogeneous Powers

This module develops $\mathbb{Z}$-graded commutative homotopy rings on families of abelian groups
`A : ℤ → Type u`, graded homotopy ring homomorphisms, the induced commutative ring structure on
degree-$0$, homogeneous powers (functoriality and preservation of one-sided graded inverses
$xy = 1$), and the $2$-periodic integral exterior algebra
$\Lambda^*_{\mathbb{Z}}(\mathbb{Z}^2)[t, t^{-1}]$.

## Main definitions

- `PaperLib.AlgebraicTopology.ChromaticHomotopy.piCast`: degree-transport map along an equality
  of integer gradings.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.GradedHomotopyRing`: $\mathbb{Z}$-graded
  commutative ring structure on `A : ℤ → Type u`.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.IsGradedHomotopyRingHom`: graded ring
  homomorphism predicate for degreewise additive maps.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.piZeroCommRing`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.piZeroRingEquiv`: commutative ring structure on
  degree-$0$ and ring isomorphisms out of it.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.piPow`: homogeneous powers $x^n \in A_{dn}$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.periodicExteriorGradedRing`: the $2$-periodic
  integral exterior algebra $\Lambda^*_{\mathbb{Z}}(\mathbb{Z}^2)[t, t^{-1}]$.

## Main results

- `PaperLib.AlgebraicTopology.ChromaticHomotopy.IsGradedHomotopyRingHom.id`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.IsGradedHomotopyRingHom.comp`: identity and
  composition laws for graded homotopy ring homomorphisms.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.piPow_one`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.piPow_add`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.piPow_map`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.piPow_mul_inv`: exponent laws, functoriality, and
  preservation of one-sided right graded inverses ($xy = 1 \implies x^n y^n = 1$) for homogeneous
  powers.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.periodicExteriorGradedRing_unit_mul`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.periodicExteriorGradedRing_odd_anticomm`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.periodicExteriorGradedRing_odd_mul_ne`:
  degree-$2$ periodicity and odd-degree Koszul anticommutativity in
  $\Lambda^*_{\mathbb{Z}}(\mathbb{Z}^2)[t, t^{-1}]$.

## References

- J. F. Adams, *Stable Homotopy and Generalised Homology*, Univ. Chicago Press, 1974.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea
  Publishing, 2003, doi:10.1090/chel/347.
- R. M. Switzer, *Algebraic Topology — Homotopy and Homology*, Springer-Verlag, 1975,
  doi:10.1007/978-3-642-61923-6.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.ChromaticHomotopy

universe u v w

/-! ### 1. Degree Transport and Graded Homotopy Rings -/

/-- Degree-transport map along an equality of integer homological gradings. -/
@[expose]
def piCast (A : ℤ → Type u) {a b : ℤ} (h : a = b) (x : A a) : A b :=
  cast (congrArg A h) x

@[simp]
theorem piCast_refl (A : ℤ → Type u) (a : ℤ) (x : A a) :
    piCast A (rfl : a = a) x = x := rfl

theorem piCast_trans (A : ℤ → Type u) {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (x : A a) :
    piCast A h₂ (piCast A h₁ x) = piCast A (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

@[simp]
theorem piCast_zero (A : ℤ → Type u) [∀ k, AddCommGroup (A k)] {a b : ℤ} (h : a = b) :
    piCast A h 0 = 0 := by
  subst h; rfl

@[simp]
theorem piCast_add (A : ℤ → Type u) [∀ k, AddCommGroup (A k)] {a b : ℤ} (h : a = b)
    (x y : A a) : piCast A h (x + y) = piCast A h x + piCast A h y := by
  subst h; rfl

@[simp]
theorem piCast_neg (A : ℤ → Type u) [∀ k, AddCommGroup (A k)] {a b : ℤ} (h : a = b)
    (x : A a) : piCast A h (-x) = -piCast A h x := by
  subst h; rfl

theorem piCast_map {A : ℤ → Type u} {B : ℤ → Type v} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] (f : ∀ k : ℤ, A k →+ B k) {a b : ℤ} (h : a = b) (x : A a) :
    f b (piCast A h x) = piCast B h (f a x) := by
  subst h; rfl

/-- $\mathbb{Z}$-graded commutative ring structure on a family of abelian groups `A : ℤ → Type u`
(e.g., graded homotopy groups of a commutative ring spectrum). -/
@[ext]
structure GradedHomotopyRing (A : ℤ → Type u) [∀ k, AddCommGroup (A k)] : Type u where
  /-- Graded multiplication $A_a \times A_b \to A_{a+b}$. -/
  mul : ∀ {a b : ℤ}, A a → A b → A (a + b)
  /-- Multiplicative unit $1 \in A_0$. -/
  one : A 0
  add_mul : ∀ {a b : ℤ} (x₁ x₂ : A a) (y : A b), mul (x₁ + x₂) y = mul x₁ y + mul x₂ y
  mul_add : ∀ {a b : ℤ} (x : A a) (y₁ y₂ : A b), mul x (y₁ + y₂) = mul x y₁ + mul x y₂
  one_mul : ∀ {k : ℤ} (x : A k), mul one x = piCast A (zero_add k).symm x
  mul_one : ∀ {k : ℤ} (x : A k), mul x one = piCast A (add_zero k).symm x
  mul_assoc : ∀ {a b c : ℤ} (x : A a) (y : A b) (z : A c),
    mul (mul x y) z = piCast A (add_assoc a b c).symm (mul x (mul y z))
  mul_comm_graded : ∀ {a b : ℤ} (x : A a) (y : A b),
    mul x y = if Even a ∨ Even b then piCast A (add_comm a b).symm (mul y x)
      else -piCast A (add_comm a b).symm (mul y x)

/-- Graded ring homomorphism predicate for degreewise additive maps between graded homotopy
rings. -/
structure IsGradedHomotopyRingHom {A : ℤ → Type u} {B : ℤ → Type v}
    [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    (R : GradedHomotopyRing A) (S : GradedHomotopyRing B) (f : ∀ k : ℤ, A k →+ B k) : Prop where
  map_one : f 0 R.one = S.one
  map_mul : ∀ {a b : ℤ} (x : A a) (y : A b), f (a + b) (R.mul x y) = S.mul (f a x) (f b y)

/-- The identity degreewise homomorphism on a graded homotopy ring is a graded homotopy ring
homomorphism. -/
theorem IsGradedHomotopyRingHom.id {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) :
    IsGradedHomotopyRingHom R R (fun _ ↦ AddMonoidHom.id _) where
  map_one := rfl
  map_mul _ _ := rfl

/-- Composition of graded homotopy ring homomorphisms is a graded homotopy ring homomorphism. -/
theorem IsGradedHomotopyRingHom.comp {A : ℤ → Type u} {B : ℤ → Type v} {C : ℤ → Type w}
    [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {R : GradedHomotopyRing A} {S : GradedHomotopyRing B} {T : GradedHomotopyRing C}
    {g : ∀ k : ℤ, B k →+ C k} {f : ∀ k : ℤ, A k →+ B k}
    (hg : IsGradedHomotopyRingHom S T g) (hf : IsGradedHomotopyRingHom R S f) :
    IsGradedHomotopyRingHom R T (fun k ↦ (g k).comp (f k)) where
  map_one := by simp [hf.map_one, hg.map_one]
  map_mul x y := by simp [hf.map_mul, hg.map_mul]

private theorem graded_mul_piCast_left {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {a a' b : ℤ} (h : a = a') (x : A a) (y : A b) :
    R.mul (piCast A h x) y = piCast A (congrArg (· + b) h) (R.mul x y) := by
  subst h; rfl

private theorem graded_mul_piCast_right {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {a b b' : ℤ} (h : b = b') (x : A a) (y : A b) :
    R.mul x (piCast A h y) = piCast A (congrArg (a + ·) h) (R.mul x y) := by
  subst h; rfl

/-! ### 2. Degree-$0$ Commutative Ring -/

/-- Explicit commutative ring structure on degree-$0$ homotopy `A 0`. Bring it into local
typeclass scope with `let _ := piZeroCommRing R` to apply standard `RingEquiv` lemmas (`map_zero`,
`map_add`, `map_one`, `map_mul`) to `piZeroRingEquiv R S`. -/
@[expose, instance_reducible]
def piZeroCommRing {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) : CommRing (A 0) :=
  { (inferInstance : AddCommGroup (A 0)) with
    mul := R.mul
    one := R.one
    left_distrib := fun x y z ↦ R.mul_add x y z
    right_distrib := fun x y z ↦ R.add_mul x y z
    zero_mul := fun x ↦ by
      change R.mul (0 : A 0) x = 0
      have h : R.mul ((0 : A 0) + (0 : A 0)) x = R.mul (0 : A 0) x + R.mul (0 : A 0) x :=
        R.add_mul (0 : A 0) (0 : A 0) x
      rw [add_zero (0 : A 0)] at h
      have hsub := congrArg (· - R.mul (0 : A 0) x) h
      simpa using hsub.symm
    mul_zero := fun x ↦ by
      change R.mul x (0 : A 0) = 0
      have h : R.mul x ((0 : A 0) + (0 : A 0)) = R.mul x (0 : A 0) + R.mul x (0 : A 0) :=
        R.mul_add x (0 : A 0) (0 : A 0)
      rw [add_zero (0 : A 0)] at h
      have hsub := congrArg (· - R.mul x (0 : A 0)) h
      simpa using hsub.symm
    one_mul := fun x ↦ R.one_mul x
    mul_one := fun x ↦ R.mul_one x
    mul_assoc := fun x y z ↦ R.mul_assoc x y z
    mul_comm := fun x y ↦ by
      change R.mul x y = R.mul y x
      have h := R.mul_comm_graded x y
      simpa [Even.zero] using h }

/-- Ring isomorphism from degree-$0$ of a graded homotopy ring `R` to a commutative ring `S`. -/
abbrev piZeroRingEquiv {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) (S : Type v) [CommRing S] : Type (max u v) :=
  @RingEquiv (A 0) S (piZeroCommRing R).toMul inferInstance
    (piZeroCommRing R).toAdd inferInstance

/-! ### 3. Homogeneous Powers -/

/-- Homogeneous power `x ^ n ∈ A (d * n)` in a graded homotopy ring. -/
def piPow {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {d : ℤ} (x : A d) : ∀ n : ℕ, A (d * (n : ℤ))
  | 0 => piCast A (by ring) R.one
  | n + 1 => piCast A (by push_cast; ring) (R.mul (piPow R x n) x)

/-- Base case $x^0 = 1$ for homogeneous powers. -/
theorem piPow_zero {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {d : ℤ} (x : A d) :
    piPow R x 0 = piCast A (by ring) R.one := by rfl

/-- Recursive step $x^{n+1} = x^n \cdot x$ for homogeneous powers. -/
theorem piPow_succ {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {d : ℤ} (x : A d) (n : ℕ) :
    piPow R x (n + 1) = piCast A (by push_cast; ring) (R.mul (piPow R x n) x) := by rfl

/-- First homogeneous power $x^1 = x$ (up to degree transport). -/
theorem piPow_one {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {d : ℤ} (x : A d) :
    piPow R x 1 = piCast A (mul_one d).symm x := by
  rw [piPow_succ, piPow_zero, graded_mul_piCast_left, R.one_mul]
  simp only [piCast_trans]

/-- Multiplicative exponent law $x^{m+n} = x^m \cdot x^n$ for homogeneous powers. -/
theorem piPow_add {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {d : ℤ} (x : A d) (m n : ℕ) :
    piPow R x (m + n) =
      piCast A (by push_cast; ring) (R.mul (piPow R x m) (piPow R x n)) := by
  induction n with
  | zero =>
    rw [piPow_zero, graded_mul_piCast_right, R.mul_one]
    simp only [piCast_trans, piCast_refl]
    rfl
  | succ n ih =>
    change piPow R x ((m + n) + 1) = _
    rw [piPow_succ, ih, piPow_succ, graded_mul_piCast_left,
      graded_mul_piCast_right, R.mul_assoc]
    simp only [piCast_trans]

/-- Graded homotopy ring homomorphisms preserve homogeneous powers: $f_{dn}(x^n) = (f_d(x))^n$. -/
theorem piPow_map {A : ℤ → Type u} {B : ℤ → Type v} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] {R : GradedHomotopyRing A} {S : GradedHomotopyRing B}
    {f : ∀ k : ℤ, A k →+ B k} (hf : IsGradedHomotopyRingHom R S f)
    {d : ℤ} (x : A d) (n : ℕ) :
    f (d * (n : ℤ)) (piPow R x n) = piPow S (f d x) n := by
  induction n with
  | zero => rw [piPow_zero, piPow_zero, piCast_map, hf.map_one]
  | succ n ih => rw [piPow_succ, piPow_succ, piCast_map, hf.map_mul, ih]

private theorem piPow_succ_eq_mul_left {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {d : ℤ} (x : A d) :
    ∀ n : ℕ, piPow R x (n + 1) = piCast A (by push_cast; ring) (R.mul x (piPow R x n))
  | 0 => by
    rw [piPow_succ, piPow_zero, graded_mul_piCast_left, graded_mul_piCast_right,
      R.one_mul, R.mul_one]
    simp only [piCast_trans]
  | n + 1 => by
    have ih := piPow_succ_eq_mul_left R x n
    conv_lhs => rw [piPow_succ R x (n + 1), ih]
    rw [graded_mul_piCast_left, R.mul_assoc]
    simp only [piCast_trans]
    conv_rhs => rw [piPow_succ R x n]
    rw [graded_mul_piCast_right]
    simp only [piCast_trans]

/-- Homogeneous powers preserve right graded inverses in every `GradedHomotopyRing`: only the
single-sided identity $xy = 1$ in degree $0$ is required (no two-sided invertibility assumption
$yx = 1$ is needed). -/
theorem piPow_mul_inv {A : ℤ → Type u} [∀ k, AddCommGroup (A k)]
    (R : GradedHomotopyRing A) {d : ℤ} (x : A d) (y : A (-d))
    (hxy : piCast A (by ring) (R.mul x y) = R.one) :
    ∀ n : ℕ, piCast A (by ring) (R.mul (piPow R x n) (piPow R y n)) = R.one
  | 0 => by
    rw [piPow_zero, piPow_zero, graded_mul_piCast_left, graded_mul_piCast_right,
      R.one_mul]
    simp only [piCast_trans, piCast_refl]
  | n + 1 => by
    have ih := piPow_mul_inv R x y hxy n
    rw [piPow_succ, piPow_succ_eq_mul_left R y n, graded_mul_piCast_left,
      graded_mul_piCast_right, R.mul_assoc]
    have hmid :
        R.mul x (R.mul y (piPow R y n)) =
          piCast A (by ring) (R.mul (R.mul x y) (piPow R y n)) := by
      rw [R.mul_assoc, piCast_trans, piCast_refl]
    rw [hmid, graded_mul_piCast_right]
    have hxy' : R.mul x y = piCast A (by ring) R.one := by
      have := congrArg (piCast A (by ring : (0 : ℤ) = d + -d)) hxy
      rw [piCast_trans, piCast_refl] at this
      exact this
    rw [hxy', graded_mul_piCast_left, R.one_mul]
    simp only [piCast_trans]
    rw [graded_mul_piCast_right]
    simp only [piCast_trans]
    exact ih

/-! ### 4. The $2$-Periodic Integral Exterior Algebra -/

private def periodicExteriorMul (a b : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  if Even a then
    if Even b then (x.1 * y.1, x.1 * y.2 + x.2 * y.1) else (x.1 * y.1, x.1 * y.2)
  else
    if Even b then (x.1 * y.1, x.2 * y.1) else (0, x.1 * y.2 - x.2 * y.1)

/-- The $2$-periodic integral exterior algebra $\Lambda^*_{\mathbb{Z}}(\mathbb{Z}^2)[t, t^{-1}]$
($|e_1| = |e_2| = 1$, $|t| = 2$), represented uniformly on $\mathbb{Z} \times \mathbb{Z}$ in
every degree: in even degree $(c_0, c_2)$ represents $c_0 t^m + c_2 (e_1 \wedge e_2) t^{m-1}$, and
in odd degree $(c_1, c_2)$ represents $(c_1 e_1 + c_2 e_2) t^m$. -/
def periodicExteriorGradedRing : GradedHomotopyRing (fun _ : ℤ ↦ ℤ × ℤ) where
  mul {a b} x y := periodicExteriorMul a b x y
  one := (1, 0)
  add_mul {a b} x₁ x₂ y := by
    simp only [periodicExteriorMul]
    split_ifs <;> ext <;> dsimp <;> ring
  mul_add {a b} x y₁ y₂ := by
    simp only [periodicExteriorMul]
    split_ifs <;> ext <;> dsimp <;> ring
  one_mul {a} x := by
    simp only [periodicExteriorMul, Even.zero, ↓reduceIte, piCast]
    split_ifs <;> ext <;> dsimp <;> ring
  mul_one {a} x := by
    simp only [periodicExteriorMul, Even.zero, ↓reduceIte, piCast]
    split_ifs <;> ext <;> dsimp <;> ring
  mul_assoc {a b c} x y z := by
    simp only [periodicExteriorMul, piCast]
    rcases Int.even_or_odd a with ha | ha <;>
      rcases Int.even_or_odd b with hb | hb <;>
      rcases Int.even_or_odd c with hc | hc
    · have hab : Even (a + b) := ha.add hb
      have hbc : Even (b + c) := hb.add hc
      simp only [ha, hb, hc, hab, hbc, ↓reduceIte]; ext <;> dsimp <;> ring
    · have hab : Even (a + b) := ha.add hb
      have hbc : ¬ Even (b + c) := Int.not_even_iff_odd.mpr (hb.add_odd hc)
      have hc' : ¬ Even c := Int.not_even_iff_odd.mpr hc
      simp only [ha, hb, hc', hab, hbc, ↓reduceIte]; ext <;> dsimp <;> ring
    · have hab : ¬ Even (a + b) := Int.not_even_iff_odd.mpr (ha.add_odd hb)
      have hbc : ¬ Even (b + c) := Int.not_even_iff_odd.mpr (hb.add_even hc)
      have hb' : ¬ Even b := Int.not_even_iff_odd.mpr hb
      simp only [ha, hb', hc, hab, hbc, ↓reduceIte]; ext <;> dsimp <;> ring
    · have hab : ¬ Even (a + b) := Int.not_even_iff_odd.mpr (ha.add_odd hb)
      have hbc : Even (b + c) := hb.add_odd hc
      have hb' : ¬ Even b := Int.not_even_iff_odd.mpr hb
      have hc' : ¬ Even c := Int.not_even_iff_odd.mpr hc
      simp only [ha, hb', hc', hab, hbc, ↓reduceIte]; ext <;> dsimp <;> ring
    · have hab : ¬ Even (a + b) := Int.not_even_iff_odd.mpr (ha.add_even hb)
      have hbc : Even (b + c) := hb.add hc
      have ha' : ¬ Even a := Int.not_even_iff_odd.mpr ha
      simp only [ha', hb, hc, hab, hbc, ↓reduceIte]; ext <;> dsimp <;> ring
    · have hab : ¬ Even (a + b) := Int.not_even_iff_odd.mpr (ha.add_even hb)
      have hbc : ¬ Even (b + c) := Int.not_even_iff_odd.mpr (hb.add_odd hc)
      have ha' : ¬ Even a := Int.not_even_iff_odd.mpr ha
      have hc' : ¬ Even c := Int.not_even_iff_odd.mpr hc
      simp only [ha', hb, hc', hab, hbc, ↓reduceIte]; ext <;> dsimp; ring
    · have hab : Even (a + b) := ha.add_odd hb
      have hbc : ¬ Even (b + c) := Int.not_even_iff_odd.mpr (hb.add_even hc)
      have ha' : ¬ Even a := Int.not_even_iff_odd.mpr ha
      have hb' : ¬ Even b := Int.not_even_iff_odd.mpr hb
      simp only [ha', hb', hc, hab, hbc, ↓reduceIte]; ext <;> dsimp <;> ring
    · have hab : Even (a + b) := ha.add_odd hb
      have hbc : Even (b + c) := hb.add_odd hc
      have ha' : ¬ Even a := Int.not_even_iff_odd.mpr ha
      have hb' : ¬ Even b := Int.not_even_iff_odd.mpr hb
      have hc' : ¬ Even c := Int.not_even_iff_odd.mpr hc
      simp only [ha', hb', hc', hab, hbc, ↓reduceIte]; ext <;> dsimp <;> ring
  mul_comm_graded {a b} x y := by
    simp only [periodicExteriorMul, piCast]
    rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
    · simp only [ha, hb, true_or, ↓reduceIte]; ext <;> dsimp <;> ring
    · have hb' : ¬ Even b := Int.not_even_iff_odd.mpr hb
      simp only [ha, hb', true_or, ↓reduceIte]; ext <;> dsimp <;> ring
    · have ha' : ¬ Even a := Int.not_even_iff_odd.mpr ha
      simp only [ha', hb, or_true, ↓reduceIte]; ext <;> dsimp <;> ring
    · have ha' : ¬ Even a := Int.not_even_iff_odd.mpr ha
      have hb' : ¬ Even b := Int.not_even_iff_odd.mpr hb
      simp only [ha', hb', or_self, ↓reduceIte]; ext <;> dsimp; ring

@[simp]
theorem periodicExteriorGradedRing_one : periodicExteriorGradedRing.one = (1, 0) := by
  unfold periodicExteriorGradedRing
  rfl

/-- Explicit multiplication formula in `periodicExteriorGradedRing`. -/
theorem periodicExteriorGradedRing_mul {a b : ℤ} (x y : ℤ × ℤ) :
    periodicExteriorGradedRing.mul (a := a) (b := b) x y =
      if Even a then
        if Even b then (x.1 * y.1, x.1 * y.2 + x.2 * y.1) else (x.1 * y.1, x.1 * y.2)
      else
        if Even b then (x.1 * y.1, x.2 * y.1) else (0, x.1 * y.2 - x.2 * y.1) := by
  unfold periodicExteriorGradedRing periodicExteriorMul
  rfl

/-- The periodicity element $t = (1, 0)$ in degree $2$ and $t^{-1} = (1, 0)$ in degree $-2$ are
inverse in `periodicExteriorGradedRing`. -/
theorem periodicExteriorGradedRing_unit_mul :
    piCast (fun _ : ℤ ↦ ℤ × ℤ) (by ring : (2 : ℤ) + (-2 : ℤ) = 0)
        (periodicExteriorGradedRing.mul (a := 2) (b := -2) (1, 0) (1, 0)) =
      periodicExteriorGradedRing.one := by
  have h2 : Even (2 : ℤ) := ⟨1, by omega⟩
  have hm2 : Even (-2 : ℤ) := ⟨-1, by omega⟩
  simp [periodicExteriorGradedRing_mul, h2, hm2, piCast]

/-- The degree-$1$ exterior generators $e_1 = (1, 0)$ and $e_2 = (0, 1)$ anticommute in
`periodicExteriorGradedRing`. -/
theorem periodicExteriorGradedRing_odd_anticomm :
    periodicExteriorGradedRing.mul (a := 1) (b := 1) (1, 0) (0, 1) =
      -(periodicExteriorGradedRing.mul (a := 1) (b := 1) (0, 1) (1, 0)) := by
  have h1 : ¬ Even (1 : ℤ) := by decide
  simp [periodicExteriorGradedRing_mul, h1]

/-- The degree-$1$ exterior product $e_1 \wedge e_2$ differs from $e_2 \wedge e_1$ in
`periodicExteriorGradedRing`, showing nontrivial odd-odd anticommutativity. -/
theorem periodicExteriorGradedRing_odd_mul_ne :
    periodicExteriorGradedRing.mul (a := 1) (b := 1) (1, 0) (0, 1) ≠
      periodicExteriorGradedRing.mul (a := 1) (b := 1) (0, 1) (1, 0) := by
  have h1 : ¬ Even (1 : ℤ) := by decide
  simp [periodicExteriorGradedRing_mul, h1]

end PaperLib.AlgebraicTopology.ChromaticHomotopy
