module

public import Mathlib.GroupTheory.FixedPointFree
public import TauCeti.GroupTheory.FixedSubgroup

import PaperLib.GroupTheory.FixedSubgroup.Basic

/-!
# Holomorph Affine Transformations and Shift Cocycles

For a group $G$, an automorphism $\alpha \in \mathrm{Aut}(G)$, and a translation element $g \in G$,
the right-affine transformation $\mathcal{A}_{\alpha, g}(x) = \alpha(x) \cdot g$ defines a
permutation in $\mathrm{Sym}(G)$ encoding the natural action of the group holomorph
$\mathrm{Hol}(G) = G \rtimes \mathrm{Aut}(G)$ on $G$. Its iterates are governed by the recursive
partial shift cocycles $\sigma_{\alpha, k} : G \to G$ and the full shift
$\sigma_\alpha(x) = \sigma_{\alpha, \mathrm{ord}(\alpha)}(x)$.

This module develops `MulAut.affineMap`, `MulAut.partialShift`, and `MulAut.shift`, proves the
exact affine element order formula
$\mathrm{ord}(\mathcal{A}_{\alpha, x}) = \mathrm{ord}(\alpha) \cdot \mathrm{ord}(\sigma_\alpha(x))$
and conjugation law $\alpha(\sigma_\alpha(x)) = x \cdot \sigma_\alpha(x) \cdot x^{-1}$, establishes
coboundary telescoping and triviality of full shifts for fixed-point-free automorphisms of finite
groups, derives exact least-common-multiple order formulas for inner automorphisms of centerless
groups, and proves compatibility of shifts and affine map orders under group isomorphisms,
invariant subgroup restrictions (`TauCeti.Subgroup.congrOfMapEq`), and normal quotients
(`QuotientGroup.congr`).

## Main declarations

- `MulAut.affineMap`: right-affine permutation $x \mapsto \alpha(x) \cdot g$ in `Equiv.Perm G`.
- `MulAut.partialShift`, `MulAut.shift`: $k$-th partial $\alpha$-shift cocycle
  $\sigma_{\alpha, k}(x)$ and full $\alpha$-shift $\sigma_\alpha(x) =
  \sigma_{\alpha, \mathrm{ord}(\alpha)}(x)$.
- `MulAut.orderOf_affineMap`, `MulAut.apply_shift_eq_conj`: exact affine element order formula and
  shift conjugation identity.
- `MulAut.shift_eq_one_of_fixedPointFree`, `MulAut.shift_eq_one_of_fixedSubgroup_eq_bot`,
  `MulAut.orderOf_affineMap_of_fixedPointFree`,
  `MulAut.orderOf_affineMap_of_fixedSubgroup_eq_bot`: vanishing of full shifts and exact affine
  orders for fixed-point-free automorphisms of finite groups (reusing
  `TauCeti.fixedSubgroup_eq_bot_iff_fixedPointFree` from `FixedSubgroup.Basic`).
- `MulAut.orderOf_affineMap_conj_inv_of_center_eq_bot`,
  `MulAut.orderOf_affineMap_conj_of_center_eq_bot`: affine element order formulas for inner
  automorphisms of centerless groups.
- `MulEquiv.affineMap_congr`, `MulEquiv.affineMap_congr_apply`,
  `MulEquiv.affineMap_congr_pow_apply`, `MulEquiv.partialShift_congr`, `MulEquiv.shift_congr`,
  `MulEquiv.orderOf_affineMap_congr`: intertwining of affine maps, shifts, and element orders along
  group isomorphisms.
- `TauCeti.Subgroup.coe_congrOfMapEq_pow_apply`, `MulAut.coe_partialShift_congrOfMapEq_pow`,
  `MulAut.coe_partialShift_congrOfMapEq`, `MulAut.coe_affineMap_congrOfMapEq_pow_apply`,
  `MulAut.quotientGroup_congr_pow_mk`, `MulAut.partialShift_quotientGroup_congr_mk`,
  `MulAut.affineMap_quotientGroup_congr_pow_mk`,
  `MulAut.orderOf_affineMap_quotientGroup_congr_dvd`: compatibility of powers, shifts, and affine
  map orders with invariant subgroup restrictions and quotient groups.

## Source correspondence

- Section (`sec:affine-shifts`): module overview.
- Definition (`def:holomorph-affine-shifts`): `MulAut.affineMap`, `MulAut.affineMap_def`,
  `MulAut.affineMap_apply`, `MulAut.affineMap_symm_apply`, `MulAut.affineMap_one_right`,
  `MulAut.affineMap_one_left`, `MulAut.affineMap_mul`, `MulAut.affineMap_inv`,
  `MulAut.affineMap_injective_right`, `MulAut.affineMap_eq_iff`, `MulAut.partialShift`,
  `MulAut.partialShift_zero`, `MulAut.partialShift_succ`, `MulAut.partialShift_one`,
  `MulAut.partialShift_one_right`, `MulAut.partialShift_one_left`, `MulAut.shift`,
  `MulAut.shift_def`, `MulAut.shift_one`, `MulAut.shift_one_left` (reusing
  `TauCeti.fixedSubgroup_eq_bot_iff_fixedPointFree` from
  `PaperLib.GroupTheory.FixedSubgroup.Basic`).
- Theorem (`thm:affine-shift-orders`): `MulAut.affineMap_pow_apply`,
  `MulAut.affineMap_pow_apply_one`, `MulAut.partialShift_add`, `MulAut.apply_partialShift_mul`,
  `MulAut.partialShift_mul_of_pow_eq_one`, `MulAut.partialShift_orderOf_mul`,
  `MulAut.affineMap_pow_eq_one_iff`, `MulAut.orderOf_affineMap`, `MulAut.apply_shift_eq_conj`,
  `MulAut.partialShift_apply_mul_inv`, `MulAut.shift_apply_mul_inv`,
  `MulAut.shift_eq_one_of_fixedPointFree`, `MulAut.shift_eq_one_of_fixedSubgroup_eq_bot`,
  `MulAut.orderOf_affineMap_of_fixedPointFree`,
  `MulAut.orderOf_affineMap_of_fixedSubgroup_eq_bot`, `MulAut.affineMap_conj_inv_pow_apply`,
  `MulAut.orderOf_affineMap_conj_inv_of_center_eq_bot`,
  `MulAut.orderOf_affineMap_conj_of_center_eq_bot`.
- Lemma (`lem:bors-shift-congr-and-quotient`): `MulEquiv.affineMap_congr`,
  `MulEquiv.affineMap_congr_apply`, `MulEquiv.affineMap_congr_pow_apply`,
  `MulEquiv.partialShift_congr`, `MulEquiv.shift_congr`, `MulEquiv.orderOf_affineMap_congr`,
  `MulAut.partialShift_mul_eq`, `TauCeti.Subgroup.coe_congrOfMapEq_pow_apply`,
  `MulAut.coe_partialShift_congrOfMapEq_pow`, `MulAut.coe_partialShift_congrOfMapEq`,
  `MulAut.coe_affineMap_congrOfMapEq_pow_apply`, `MulAut.quotientGroup_congr_pow_mk`,
  `MulAut.partialShift_quotientGroup_congr_mk`, `MulAut.affineMap_quotientGroup_congr_pow_mk`,
  `MulAut.orderOf_affineMap_quotientGroup_congr_dvd`.
- Remark (`rem:shift-cocycle-structure`): contextual remarks on the twisted cocycle identity
  `MulAut.partialShift_add`, coboundary vanishing `MulAut.shift_apply_mul_inv`, and
  `MulAut.shift_eq_one_of_fixedPointFree`.
-/

public section

namespace TauCeti

section FixedSubgroup

variable {G : Type*} [Group G]

/-- Iterating the restricted automorphism `TauCeti.Subgroup.congrOfMapEq α hN` on an
$\alpha$-invariant subgroup $N \le G$ agrees with iterating $\alpha$ upon coercion to $G$. -/
@[simp, grind =]
theorem Subgroup.coe_congrOfMapEq_pow_apply {N : Subgroup G} (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (k : ℕ) (n : N) :
    (((Subgroup.congrOfMapEq α hN : MulAut N) ^ k) n : G) = (α ^ k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, Subgroup.coe_congrOfMapEq_apply, ih, pow_succ',
      MulAut.mul_apply]

end FixedSubgroup

end TauCeti

namespace MulAut

section AffineMapAndShifts

variable {G : Type*} [Group G]

/-- For a group $G$, an automorphism $\alpha \in \mathrm{Aut}(G)$, and $g \in G$, the right-affine
permutation $\mathcal{A}_{\alpha, g} \in \mathrm{Sym}(G)$ sends $x \mapsto \alpha(x) \cdot g$ with
inverse $x \mapsto \alpha^{-1}(x \cdot g^{-1})$. -/
def affineMap (α : MulAut G) (g : G) : Equiv.Perm G where
  toFun x := α x * g
  invFun x := α.symm (x * g⁻¹)
  left_inv x := by simp
  right_inv x := by simp

/-- Decomposition of `MulAut.affineMap` into right translation composed with the permutation
induced by $\alpha$. -/
lemma affineMap_def (α : MulAut G) (g : G) :
    α.affineMap g = Equiv.mulRight g * MulAut.toPerm G α := by
  rfl

/-- Evaluation of `MulAut.affineMap` at $x \in G$. -/
@[simp, grind =]
lemma affineMap_apply (α : MulAut G) (g x : G) :
    α.affineMap g x = α x * g := by
  rfl

/-- Evaluation of the inverse permutation `(α.affineMap g).symm` at $x \in G$. -/
@[simp, grind =]
lemma affineMap_symm_apply (α : MulAut G) (g x : G) :
    (α.affineMap g).symm x = α.symm (x * g⁻¹) := by
  rfl

/-- At trivial translation $g = 1$, `α.affineMap 1` is the permutation `MulAut.toPerm G α`. -/
@[simp, grind =]
lemma affineMap_one_right (α : MulAut G) :
    α.affineMap 1 = MulAut.toPerm G α := by
  ext x
  exact mul_one (α x)

/-- For the identity automorphism, `(1 : MulAut G).affineMap g` is right multiplication by $g$. -/
@[simp, grind =]
lemma affineMap_one_left (g : G) :
    (1 : MulAut G).affineMap g = Equiv.mulRight g := by
  ext x
  simp

/-- Semidirect composition law for right-affine permutations in $\mathrm{Sym}(G)$:
$\mathcal{A}_{\alpha, g} \circ \mathcal{A}_{\beta, h} =
\mathcal{A}_{\alpha \beta, \alpha(h) \cdot g}$. -/
@[simp, grind =]
lemma affineMap_mul (α β : MulAut G) (g h : G) :
    α.affineMap g * β.affineMap h = (α * β).affineMap (α h * g) := by
  ext x
  simp [mul_assoc]

/-- The inverse of a right-affine permutation in $\mathrm{Sym}(G)$ satisfies
$\mathcal{A}_{\alpha, g}^{-1} = \mathcal{A}_{\alpha^{-1}, \alpha^{-1}(g^{-1})}$. -/
@[simp, grind =]
lemma affineMap_inv (α : MulAut G) (g : G) :
    (α.affineMap g)⁻¹ = α⁻¹.affineMap (α⁻¹ g⁻¹) := by
  ext x
  simp [Equiv.Perm.inv_def, MulAut.inv_apply]

/-- Two right-affine permutations $\mathcal{A}_{\alpha, g}$ and $\mathcal{A}_{\beta, h}$ are equal
if and only if $\alpha = \beta$ and $g = h$. -/
@[simp, grind =]
lemma affineMap_eq_iff {α β : MulAut G} {g h : G} :
    α.affineMap g = β.affineMap h ↔ α = β ∧ g = h := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hg : g = h := by
      simpa using Equiv.Perm.ext_iff.mp heq 1
    refine ⟨?_, hg⟩
    ext x
    have hx := Equiv.Perm.ext_iff.mp heq x
    rw [affineMap_apply, affineMap_apply, hg] at hx
    exact mul_right_cancel hx
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For fixed $\alpha \in \mathrm{Aut}(G)$, the map $g \mapsto \mathcal{A}_{\alpha, g}$ is
injective. -/
lemma affineMap_injective_right (α : MulAut G) : Function.Injective α.affineMap :=
  fun _ _ h ↦ (affineMap_eq_iff.mp h).2

/-- The $k$-th partial $\alpha$-shift $\sigma_{\alpha, k}(x)$ of $x \in G$, defined recursively by
$\sigma_{\alpha, 0}(x) = 1$ and $\sigma_{\alpha, k + 1}(x) = \alpha^k(x) \cdot
\sigma_{\alpha, k}(x)$. -/
def partialShift (α : MulAut G) : ℕ → G → G
  | 0, _ => 1
  | k + 1, x => (α ^ k) x * α.partialShift k x

/-- The $0$-th partial shift $\sigma_{\alpha, 0}(x)$ equals $1$. -/
@[simp, grind =]
lemma partialShift_zero (α : MulAut G) (x : G) :
    α.partialShift 0 x = 1 := by
  rfl

/-- Recursive step for the partial shift:
$\sigma_{\alpha, k + 1}(x) = \alpha^k(x) \cdot \sigma_{\alpha, k}(x)$. -/
@[simp, grind =]
lemma partialShift_succ (α : MulAut G) (k : ℕ) (x : G) :
    α.partialShift (k + 1) x = (α ^ k) x * α.partialShift k x := by
  rfl

/-- The first partial shift $\sigma_{\alpha, 1}(x)$ equals $x$. -/
lemma partialShift_one (α : MulAut G) (x : G) :
    α.partialShift 1 x = x := by
  simp

/-- The $k$-th partial shift of $1 \in G$ equals $1$. -/
@[simp, grind =]
lemma partialShift_one_right (α : MulAut G) (k : ℕ) :
    α.partialShift k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- For the identity automorphism, the $k$-th partial shift of $x \in G$ is $x^k$. -/
@[simp, grind =]
lemma partialShift_one_left (k : ℕ) (x : G) :
    (1 : MulAut G).partialShift k x = x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [partialShift_succ, one_pow, one_apply, ih, pow_succ']

/-- Explicit formula for iterates of an affine permutation:
$\mathcal{A}_{\alpha, x}^k(y) = \alpha^k(y) \cdot \sigma_{\alpha, k}(x)$. -/
lemma affineMap_pow_apply (α : MulAut G) (x : G) (k : ℕ) (y : G) :
    (α.affineMap x ^ k) y = (α ^ k) y * α.partialShift k x := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, affineMap_apply, ih, map_mul, mul_assoc, ← mul_apply,
      ← pow_succ, partialShift_succ]

/-- Evaluating $\mathcal{A}_{\alpha, x}^k$ at $1 \in G$ recovers the $k$-th partial shift
$\sigma_{\alpha, k}(x)$. -/
@[simp, grind =]
lemma affineMap_pow_apply_one (α : MulAut G) (x : G) (k : ℕ) :
    (α.affineMap x ^ k) 1 = α.partialShift k x := by
  rw [affineMap_pow_apply, map_one, one_mul]

/-- Cocycle addition identity for partial shifts:
$\sigma_{\alpha, m + n}(x) = \alpha^n(\sigma_{\alpha, m}(x)) \cdot \sigma_{\alpha, n}(x)$. -/
lemma partialShift_add (α : MulAut G) (m n : ℕ) (x : G) :
    α.partialShift (m + n) x = (α ^ n) (α.partialShift m x) * α.partialShift n x := by
  rw [← affineMap_pow_apply_one, add_comm, pow_add, Equiv.Perm.mul_apply, affineMap_pow_apply_one,
    affineMap_pow_apply]

/-- Twisted commutation identity $\alpha(\sigma_{\alpha, k}(x)) \cdot x =
\alpha^k(x) \cdot \sigma_{\alpha, k}(x)$ for all $k \in \mathbb{N}$ and $x \in G$. -/
lemma apply_partialShift_mul (α : MulAut G) (k : ℕ) (x : G) :
    α (α.partialShift k x) * x = (α ^ k) x * α.partialShift k x := by
  simpa [partialShift_succ] using (α.partialShift_add k 1 x).symm

/-- If $\alpha^d = 1$, then $\sigma_{\alpha, d m}(x) = \sigma_{\alpha, d}(x)^m$ for all
$m \in \mathbb{N}$ and $x \in G$. -/
lemma partialShift_mul_of_pow_eq_one {α : MulAut G} {d : ℕ} (hd : α ^ d = 1) (m : ℕ) (x : G) :
    α.partialShift (d * m) x = (α.partialShift d x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, partialShift_add, hd, one_apply, ih, pow_succ]

/-- Multiplicative composition law for partial shifts:
$\sigma_{\alpha, m k}(x) = \sigma_{\alpha^m, k}(\sigma_{\alpha, m}(x))$. -/
lemma partialShift_mul_eq (α : MulAut G) (m k : ℕ) (x : G) :
    α.partialShift (m * k) x = (α ^ m).partialShift k (α.partialShift m x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, partialShift_add, ih, pow_mul, partialShift_succ]

/-- The full $\alpha$-shift $\sigma_\alpha(x) = \sigma_{\alpha, \mathrm{ord}(\alpha)}(x)$ of an
element $x \in G$ (equal to $1$ when $\alpha$ has infinite order, where $\mathrm{ord}(\alpha) =
0$). -/
noncomputable def shift (α : MulAut G) (x : G) : G :=
  α.partialShift (orderOf α) x

/-- Defining equation for `MulAut.shift` in terms of `MulAut.partialShift` and `orderOf α`. -/
lemma shift_def (α : MulAut G) (x : G) :
    α.shift x = α.partialShift (orderOf α) x := by
  rfl

/-- The full $\alpha$-shift of $1 \in G$ equals $1$. -/
@[simp, grind =]
lemma shift_one (α : MulAut G) :
    α.shift 1 = 1 := by
  simp [shift]

/-- For the identity automorphism, the full shift of $x \in G$ is $x$. -/
@[simp, grind =]
lemma shift_one_left (x : G) :
    (1 : MulAut G).shift x = x := by
  simp [shift]

/-- At multiples of $\mathrm{ord}(\alpha)$, the partial shift satisfies
$\sigma_{\alpha, \mathrm{ord}(\alpha) \cdot m}(x) = \sigma_\alpha(x)^m$. -/
lemma partialShift_orderOf_mul (α : MulAut G) (m : ℕ) (x : G) :
    α.partialShift (orderOf α * m) x = (α.shift x) ^ m :=
  partialShift_mul_of_pow_eq_one (pow_orderOf_eq_one α) m x

/-- The $k$-th power $\mathcal{A}_{\alpha, x}^k$ is the identity permutation if and only if
$\alpha^k = 1$ and $\sigma_{\alpha, k}(x) = 1$. -/
lemma affineMap_pow_eq_one_iff (α : MulAut G) (x : G) (k : ℕ) :
    α.affineMap x ^ k = 1 ↔ α ^ k = 1 ∧ α.partialShift k x = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : α.partialShift k x = 1 := by
      simpa [affineMap_pow_apply] using Equiv.Perm.ext_iff.mp h 1
    refine ⟨?_, h1⟩
    ext y
    have hy := Equiv.Perm.ext_iff.mp h y
    rwa [affineMap_pow_apply, h1, mul_one, Equiv.Perm.one_apply] at hy
  · rintro ⟨hα, hx⟩
    ext y
    rw [affineMap_pow_apply, hα, hx, one_apply, mul_one, Equiv.Perm.one_apply]

/-- For any group $G$, automorphism $\alpha \in \mathrm{Aut}(G)$, and $x \in G$, the order of the
affine permutation $\mathcal{A}_{\alpha, x}$ equals
$\mathrm{ord}(\alpha) \cdot \mathrm{ord}(\sigma_\alpha(x))$. -/
theorem orderOf_affineMap (α : MulAut G) (x : G) :
    orderOf (α.affineMap x) = orderOf α * orderOf (α.shift x) := by
  have hdvd : ∀ k : ℕ,
      orderOf (α.affineMap x) ∣ k ↔ orderOf α * orderOf (α.shift x) ∣ k := by
    intro k
    rw [orderOf_dvd_iff_pow_eq_one, affineMap_pow_eq_one_iff, ← orderOf_dvd_iff_pow_eq_one]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl⟩, hx⟩
      rw [partialShift_orderOf_mul, ← orderOf_dvd_iff_pow_eq_one] at hx
      exact mul_dvd_mul_left (orderOf α) hx
    · rintro ⟨m, rfl⟩
      refine ⟨⟨orderOf (α.shift x) * m, mul_assoc _ _ _⟩, ?_⟩
      rw [mul_assoc, partialShift_orderOf_mul, pow_mul, pow_orderOf_eq_one, one_pow]
  exact Nat.dvd_antisymm ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl)

/-- For any group $G$, automorphism $\alpha \in \mathrm{Aut}(G)$, and $x \in G$, the full shift
satisfies $\alpha(\sigma_\alpha(x)) = x \cdot \sigma_\alpha(x) \cdot x^{-1}$. -/
theorem apply_shift_eq_conj (α : MulAut G) (x : G) :
    α (α.shift x) = x * α.shift x * x⁻¹ := by
  have h := α.apply_partialShift_mul (orderOf α) x
  rw [pow_orderOf_eq_one, one_apply, ← shift_def] at h
  exact eq_mul_inv_of_mul_eq h

/-- Coboundary telescoping identity for partial shifts:
$\sigma_{\alpha, k}(\alpha(y) \cdot y^{-1}) = \alpha^k(y) \cdot y^{-1}$. -/
lemma partialShift_apply_mul_inv (α : MulAut G) (k : ℕ) (y : G) :
    α.partialShift k (α y * y⁻¹) = (α ^ k) y * y⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialShift_succ, map_mul, map_inv, ih, ← mul_apply, ← pow_succ, mul_assoc,
      inv_mul_cancel_left]

/-- The full $\alpha$-shift of any coboundary $\alpha(y) \cdot y^{-1}$ equals $1$. -/
@[simp, grind =]
lemma shift_apply_mul_inv (α : MulAut G) (y : G) :
    α.shift (α y * y⁻¹) = 1 := by
  rw [shift_def, partialShift_apply_mul_inv, pow_orderOf_eq_one, one_apply, mul_inv_cancel]

/-- If $G$ is a finite group and $\alpha \in \mathrm{Aut}(G)$ is fixed-point-free
(`MonoidHom.FixedPointFree α`), then $\sigma_\alpha(x) = 1$ for every $x \in G$. -/
theorem shift_eq_one_of_fixedPointFree [Finite G] {α : MulAut G}
    (hα : MonoidHom.FixedPointFree α) (x : G) : α.shift x = 1 := by
  have hinj : Function.Injective (fun y : G ↦ α y * y⁻¹) := fun y₁ y₂ h ↦ by
    symm
    rw [← inv_mul_eq_one]
    refine hα (y₂⁻¹ * y₁) ?_
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul.mp h, mul_assoc, inv_mul_cancel_left]
  obtain ⟨y, rfl⟩ := Finite.surjective_of_injective hinj x
  exact α.shift_apply_mul_inv y

/-- If $G$ is a finite group and `TauCeti.fixedSubgroup (α : G →* G) = ⊥`, then
$\sigma_\alpha(x) = 1$ for every $x \in G$. -/
theorem shift_eq_one_of_fixedSubgroup_eq_bot [Finite G] {α : MulAut G}
    (hfix : TauCeti.fixedSubgroup (α : G →* G) = ⊥) (x : G) : α.shift x = 1 :=
  shift_eq_one_of_fixedPointFree (TauCeti.fixedSubgroup_eq_bot_iff_fixedPointFree.mp hfix) x

/-- If $G$ is a finite group and $\alpha \in \mathrm{Aut}(G)$ is fixed-point-free, then
$\mathrm{ord}(\mathcal{A}_{\alpha, x}) = \mathrm{ord}(\alpha)$ for every $x \in G$. -/
theorem orderOf_affineMap_of_fixedPointFree [Finite G] {α : MulAut G}
    (hα : MonoidHom.FixedPointFree α) (x : G) : orderOf (α.affineMap x) = orderOf α := by
  rw [orderOf_affineMap, shift_eq_one_of_fixedPointFree hα x, orderOf_one, mul_one]

/-- If $G$ is a finite group and `TauCeti.fixedSubgroup (α : G →* G) = ⊥`, then
$\mathrm{ord}(\mathcal{A}_{\alpha, x}) = \mathrm{ord}(\alpha)$ for every $x \in G$. -/
theorem orderOf_affineMap_of_fixedSubgroup_eq_bot [Finite G] {α : MulAut G}
    (hfix : TauCeti.fixedSubgroup (α : G →* G) = ⊥) (x : G) :
    orderOf (α.affineMap x) = orderOf α :=
  orderOf_affineMap_of_fixedPointFree (TauCeti.fixedSubgroup_eq_bot_iff_fixedPointFree.mp hfix) x

/-- Iterates of the affine permutation associated with right conjugation `MulAut.conj r⁻¹`:
$\mathcal{A}_{\mathrm{conj}(r^{-1}), x}^k(y) = (r^k)^{-1} \cdot y \cdot (r \cdot x)^k$. -/
lemma affineMap_conj_inv_pow_apply (r x : G) (k : ℕ) (y : G) :
    ((conj r⁻¹).affineMap x ^ k) y = (r ^ k)⁻¹ * y * (r * x) ^ k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, affineMap_apply, conj_apply, inv_inv, ih, pow_succ' r,
      mul_inv_rev, pow_succ' (r * x)]
    simp only [mul_assoc]

private lemma orderOf_mul_comm (a b : G) : orderOf (a * b) = orderOf (b * a) := by
  simpa [conj_apply, mul_assoc] using (conj a).orderOf_eq (b * a)

/-- In a centerless group ($Z(G) = \bot$), for every $r, x \in G$, the affine permutation
$\mathcal{A}_{\mathrm{conj}(r^{-1}), x}$ associated with right conjugation $y \mapsto r^{-1} y r$
has order $\mathrm{lcm}(\mathrm{ord}(r), \mathrm{ord}(x \cdot r))$. -/
theorem orderOf_affineMap_conj_inv_of_center_eq_bot (hZ : Subgroup.center G = ⊥) (r x : G) :
    orderOf ((conj r⁻¹).affineMap x) = Nat.lcm (orderOf r) (orderOf (x * r)) := by
  have hdvd : ∀ k : ℕ,
      orderOf ((conj r⁻¹).affineMap x) ∣ k ↔ Nat.lcm (orderOf r) (orderOf (x * r)) ∣ k := by
    intro k
    rw [orderOf_dvd_iff_pow_eq_one, Nat.lcm_dvd_iff, ← orderOf_mul_comm r x,
      orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hrx : (r * x) ^ k = r ^ k := by
        have h1 := Equiv.Perm.ext_iff.mp h 1
        rw [affineMap_conj_inv_pow_apply, mul_one, Equiv.Perm.one_apply, inv_mul_eq_one] at h1
        exact h1.symm
      have hmem : r ^ k ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro y
        have hy := Equiv.Perm.ext_iff.mp h y
        rw [affineMap_conj_inv_pow_apply, hrx, Equiv.Perm.one_apply, mul_assoc] at hy
        exact eq_mul_of_inv_mul_eq hy
      rw [hZ, Subgroup.mem_bot] at hmem
      exact ⟨hmem, hrx.trans hmem⟩
    · rintro ⟨hr, hrx⟩
      ext y
      rw [affineMap_conj_inv_pow_apply, hr, hrx, inv_one, one_mul, mul_one, Equiv.Perm.one_apply]
  exact Nat.dvd_antisymm ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl)

/-- In a centerless group ($Z(G) = \bot$), for every $r, x \in G$, the affine permutation
$\mathcal{A}_{\mathrm{conj}(r), x}$ associated with left conjugation $y \mapsto r y r^{-1}$ has
order $\mathrm{lcm}(\mathrm{ord}(r), \mathrm{ord}(x \cdot r^{-1}))$. -/
theorem orderOf_affineMap_conj_of_center_eq_bot (hZ : Subgroup.center G = ⊥) (r x : G) :
    orderOf ((conj r).affineMap x) = Nat.lcm (orderOf r) (orderOf (x * r⁻¹)) := by
  simpa [inv_inv, orderOf_inv] using orderOf_affineMap_conj_inv_of_center_eq_bot hZ r⁻¹ x

end AffineMapAndShifts

end MulAut

namespace MulEquiv

section Congr

variable {G H : Type*} [Group G] [Group H]

/-- Group isomorphisms intertwine right-affine permutations via `Equiv.permCongr`. -/
lemma affineMap_congr (e : G ≃* H) (α : MulAut G) (x : G) :
    MulAut.affineMap (MulAut.congr e α) (e x) = Equiv.permCongr e.toEquiv (α.affineMap x) := by
  ext y
  simp [MulAut.congr_apply]

/-- Group isomorphisms intertwine right-affine permutations pointwise:
$\mathcal{A}_{e_*(\alpha), e(x)}(e(y)) = e(\mathcal{A}_{\alpha, x}(y))$. -/
lemma affineMap_congr_apply (e : G ≃* H) (α : MulAut G) (x y : G) :
    MulAut.affineMap (MulAut.congr e α) (e x) (e y) = e (α.affineMap x y) := by
  simp [MulAut.congr_apply]

/-- Group isomorphisms intertwine iterates of right-affine permutations pointwise:
$\mathcal{A}_{e_*(\alpha), e(x)}^k(e(y)) = e(\mathcal{A}_{\alpha, x}^k(y))$. -/
lemma affineMap_congr_pow_apply (e : G ≃* H) (α : MulAut G) (x : G) (k : ℕ) (y : G) :
    (MulAut.affineMap (MulAut.congr e α) (e x) ^ k) (e y) = e ((α.affineMap x ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, affineMap_congr_apply, ← Equiv.Perm.mul_apply,
      ← pow_succ']

/-- Group isomorphisms intertwine partial shifts:
$\sigma_{e_*(\alpha), k}(e(x)) = e(\sigma_{\alpha, k}(x))$. -/
lemma partialShift_congr (e : G ≃* H) (α : MulAut G) (k : ℕ) (x : G) :
    MulAut.partialShift (MulAut.congr e α) k (e x) = e (α.partialShift k x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [MulAut.partialShift_succ, ← map_pow (MulAut.congr e) α k, MulAut.congr_apply,
      MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, ih, ← map_mul,
      MulAut.partialShift_succ]

/-- Group isomorphisms intertwine full shifts:
$\sigma_{e_*(\alpha)}(e(x)) = e(\sigma_\alpha(x))$. -/
lemma shift_congr (e : G ≃* H) (α : MulAut G) (x : G) :
    MulAut.shift (MulAut.congr e α) (e x) = e (α.shift x) := by
  rw [MulAut.shift_def, MulEquiv.orderOf_eq (MulAut.congr e) α, e.partialShift_congr,
    MulAut.shift_def]

/-- Group isomorphisms preserve the element order of right-affine permutations:
$\mathrm{ord}(\mathcal{A}_{e_*(\alpha), e(x)}) = \mathrm{ord}(\mathcal{A}_{\alpha, x})$. -/
lemma orderOf_affineMap_congr (e : G ≃* H) (α : MulAut G) (x : G) :
    orderOf (MulAut.affineMap (MulAut.congr e α) (e x)) = orderOf (α.affineMap x) := by
  rw [MulAut.orderOf_affineMap, MulAut.orderOf_affineMap, MulEquiv.orderOf_eq (MulAut.congr e) α,
    e.shift_congr, e.orderOf_eq]

end Congr

end MulEquiv

namespace MulAut

section SubgroupAndQuotient

variable {G : Type*} [Group G]

/-- Partial shifts of powers of the restricted automorphism `TauCeti.Subgroup.congrOfMapEq α hN`
agree with partial shifts of $\alpha^m$ upon coercion to $G$. -/
@[simp, grind =]
lemma coe_partialShift_congrOfMapEq_pow {N : Subgroup G} (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (m k : ℕ) (n : N) :
    ((MulAut.partialShift ((TauCeti.Subgroup.congrOfMapEq α hN : MulAut N) ^ m) k n : N) : G) =
      (α ^ m).partialShift k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialShift_succ, Subgroup.coe_mul, ← pow_mul, TauCeti.Subgroup.coe_congrOfMapEq_pow_apply,
      pow_mul, ih, partialShift_succ]

/-- Partial shifts of the restricted automorphism `TauCeti.Subgroup.congrOfMapEq α hN` agree with
partial shifts of $\alpha$ upon coercion to $G$. -/
@[simp, grind =]
lemma coe_partialShift_congrOfMapEq {N : Subgroup G} (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (k : ℕ) (n : N) :
    ((MulAut.partialShift (TauCeti.Subgroup.congrOfMapEq α hN : MulAut N) k n : N) : G) =
      α.partialShift k n := by
  simpa using coe_partialShift_congrOfMapEq_pow α hN 1 k n

/-- Iterates of the restricted right-affine permutation on an $\alpha$-invariant subgroup
$N \le G$ agree with iterates on $G$ upon coercion to $G$:
$\mathcal{A}_{\alpha\rvert_N, n}^k(y) = \mathcal{A}_{\alpha, n}^k(y)$. -/
@[simp, grind =]
lemma coe_affineMap_congrOfMapEq_pow_apply {N : Subgroup G} (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (n : N) (k : ℕ) (y : N) :
    (((MulAut.affineMap (TauCeti.Subgroup.congrOfMapEq α hN : MulAut N) n ^ k) y : N) : G) =
      (α.affineMap n ^ k) y := by
  rw [affineMap_pow_apply, Subgroup.coe_mul, TauCeti.Subgroup.coe_congrOfMapEq_pow_apply,
    coe_partialShift_congrOfMapEq, ← affineMap_pow_apply]

/-- Iterates of the induced quotient automorphism `QuotientGroup.congr N N α hN` commute with the
quotient projection `QuotientGroup.mk`. -/
@[simp, grind =]
lemma quotientGroup_congr_pow_mk {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (k : ℕ) (x : G) :
    ((QuotientGroup.congr N N α hN : MulAut (G ⧸ N)) ^ k) (QuotientGroup.mk x) =
      QuotientGroup.mk ((α ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply, ih, QuotientGroup.congr_mk, pow_succ', mul_apply]

/-- Partial shifts of the induced quotient automorphism `QuotientGroup.congr N N α hN` coincide with
the quotient projection of partial shifts on $G$. -/
@[simp, grind =]
lemma partialShift_quotientGroup_congr_mk {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (k : ℕ) (x : G) :
    MulAut.partialShift (QuotientGroup.congr N N α hN : MulAut (G ⧸ N)) k (QuotientGroup.mk x) =
      QuotientGroup.mk (α.partialShift k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialShift_succ, quotientGroup_congr_pow_mk, ih, ← QuotientGroup.mk_mul,
      partialShift_succ]

/-- Iterates of the quotient affine permutation commute with the quotient projection
`QuotientGroup.mk`. -/
lemma affineMap_quotientGroup_congr_pow_mk {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (x : G) (k : ℕ) (y : G) :
    (MulAut.affineMap (QuotientGroup.congr N N α hN : MulAut (G ⧸ N)) (QuotientGroup.mk x) ^ k)
        (QuotientGroup.mk y) =
      QuotientGroup.mk ((α.affineMap x ^ k) y) := by
  rw [affineMap_pow_apply, quotientGroup_congr_pow_mk, partialShift_quotientGroup_congr_mk,
    ← QuotientGroup.mk_mul, ← affineMap_pow_apply]

/-- For an $\alpha$-invariant normal subgroup $N \trianglelefteq G$ and every $x \in G$, the order
of the induced quotient affine permutation divides $\mathrm{ord}(\mathcal{A}_{\alpha, x})$. -/
lemma orderOf_affineMap_quotientGroup_congr_dvd {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (x : G) :
    orderOf (MulAut.affineMap (QuotientGroup.congr N N α hN : MulAut (G ⧸ N))
        (QuotientGroup.mk x)) ∣
      orderOf (α.affineMap x) := by
  rw [orderOf_dvd_iff_pow_eq_one]
  ext q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [affineMap_quotientGroup_congr_pow_mk, pow_orderOf_eq_one, Equiv.Perm.one_apply,
    Equiv.Perm.one_apply]

end SubgroupAndQuotient

section Witnesses

/-- Non-vacuity witness on the nontrivial finite group `Multiplicative (ZMod 3)`: the inversion
automorphism `MulEquiv.inv (Multiplicative (ZMod 3))` satisfies `MonoidHom.FixedPointFree` and has
trivial full shift at every element. -/
theorem fixedPointFree_inv_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      MonoidHom.FixedPointFree (MulEquiv.inv (Multiplicative (ZMod 3))) ∧
      ∀ x : Multiplicative (ZMod 3),
        MulAut.shift (MulEquiv.inv (Multiplicative (ZMod 3))) x = 1 := by
  have hnt : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hfpf : MonoidHom.FixedPointFree (MulEquiv.inv (Multiplicative (ZMod 3))) := by
    change ∀ g : Multiplicative (ZMod 3),
      (MulEquiv.inv (Multiplicative (ZMod 3))) g = g → g = 1
    decide
  exact ⟨hnt, hfpf, shift_eq_one_of_fixedPointFree hfpf⟩

/-- Non-tautology witness on the nontrivial finite group `Multiplicative (ZMod 3)`: the identity
automorphism fails `MonoidHom.FixedPointFree` and admits an element with nontrivial full shift. -/
theorem not_fixedPointFree_one_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      ¬ MonoidHom.FixedPointFree (1 : MulAut (Multiplicative (ZMod 3))) ∧
      ∃ x : Multiplicative (ZMod 3), (1 : MulAut (Multiplicative (ZMod 3))).shift x ≠ 1 := by
  have h1 : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := by decide
  refine ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    fun h ↦ h1 (h (Multiplicative.ofAdd 1) rfl), ⟨Multiplicative.ofAdd 1, ?_⟩⟩
  rwa [shift_one_left]

end Witnesses

end MulAut
