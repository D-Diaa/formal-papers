module

public import PaperLib.GroupTheory.Holomorph.AffineShift
public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.Exponent

import PaperLib.GroupTheory.FixedSubgroup.Basic

/-!
# Holomorph Element Orders and Bors Invariants

For any group $G$, conjugating the Cayley-affine permutation representation
`Holomorph.toPerm : Holomorph G →* Equiv.Perm G` by group inversion $\iota(x) = x^{-1}$ intertwines
left-translation Cayley-affine maps with the right-affine permutations
$\mathcal{A}_{\alpha, g}(x) = \alpha(x) \cdot g$ of `MulAut.affineMap`: specifically,
$\iota \circ \Phi(g, \alpha) \circ \iota = \mathcal{A}_{\alpha, g^{-1}}$. Consequently, powers in
$\mathrm{Hol}(G)$ are governed by the partial shift cocycles `MulAut.partialShift`, and element
orders satisfy
$\mathrm{ord}_{\mathrm{Hol}(G)}(g, \alpha) = \mathrm{ord}(\mathcal{A}_{\alpha, g^{-1}}) =
\mathrm{ord}(\alpha) \cdot \mathrm{ord}(\sigma_\alpha(g^{-1}))$ without any finiteness assumption.

When $G$ is finite, Bors introduced the automorphism invariants
$\mathfrak{F}(\alpha) = \mathrm{lcm}_{x \in G}\,\mathrm{ord}(\mathcal{A}_{\alpha, x})$ and
$\mathfrak{f}(\alpha) = \mathfrak{F}(\alpha) / \lvert G\rvert$, their group-level maxima
$\mathfrak{F}(G)$ and $\mathfrak{f}(G)$ over $\mathrm{Aut}(G)$, and the maximum affine order
$\mathrm{maffo}(G)$. Through inversion conjugacy, $\mathfrak{F}(\alpha)$ is the simultaneous
exponent of the coset $G \times \{\alpha\}$ in $\mathrm{Hol}(G)$ and $\mathrm{maffo}(G)$ is the
maximum element order in $\mathrm{Hol}(G)$. We establish exact evaluations for the identity,
fixed-point-free automorphisms, and inner automorphisms of centerless groups, prove invariance
under group isomorphisms, derive mutual divisibility bounds across $\alpha$-invariant normal
quotients, deduce submultiplicativity across characteristic subgroups, and compute all invariants
explicitly on the nontrivial cyclic group `Multiplicative (ZMod 3)`.

## Main declarations

* `Holomorph.conj_inv_toPerm_mk_inv`, `Holomorph.conj_inv_toPerm_mk`, `Holomorph.conj_inv_toPerm`:
  conjugacy in `Equiv.Perm G` between `Holomorph.toPerm` and `MulAut.affineMap` via `Equiv.inv G`.
* `Holomorph.pow_left`, `Holomorph.pow_right`, `Holomorph.mk_pow`,
  `Holomorph.orderOf_eq_orderOf_affineMap`, `Holomorph.orderOf_eq_mul_orderOf_shift`,
  `Holomorph.orderOf_mk`: exact power and element order formulas in `Holomorph G`.
* `MulAut.borsF`, `MulAut.borsLittleF`, `Group.borsF`, `Group.borsLittleF`, `Group.maxAffineOrder`:
  automorphism and group Bors invariants $\mathfrak{F}$, $\mathfrak{f}$, and maximum affine order
  $\mathrm{maffo}(G)$ for finite groups.
* `Holomorph.orderOf_dvd_borsF_right`, `Holomorph.pow_borsF_right`,
  `Holomorph.borsF_eq_finset_lcm_orderOf`, `Group.maxAffineOrder_eq_sSup_holomorph`,
  `Group.maxAffineOrder_eq_sup_holomorph`: coset exponent and maximum holomorph element order
  characterizations.
* `MulAut.borsF_one`, `Group.exponent_le_borsF`, `MulAut.borsF_eq_orderOf_of_fixedPointFree`,
  `MulAut.borsF_eq_orderOf_of_fixedSubgroup_eq_bot`, `MulAut.borsF_conj_inv_of_center_eq_bot`,
  `MulAut.borsF_conj_of_center_eq_bot`: exact evaluations of $\mathfrak{F}(\alpha)$.
* `MulEquiv.borsF_congr`, `MulEquiv.borsLittleF_congr`, `MulEquiv.groupBorsF_eq`,
  `MulEquiv.groupBorsLittleF_eq`, `MulEquiv.maxAffineOrder_eq`: invariance under group
  isomorphisms.
* `MulAut.borsF_quotientGroup_congr_dvd_borsF`,
  `MulAut.borsF_dvd_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow`,
  `Group.borsF_le_mul_of_characteristic`, `Group.borsLittleF_le_mul_of_characteristic`,
  `Group.borsLittleF_le_min_of_characteristic_of_le_one`,
  `Group.borsF_le_natCard_of_characteristic`, `Group.borsF_le_card_of_characteristic`: quotient
  divisibility across $\alpha$-invariant normal subgroups and characteristic subgroup bounds.
* `MulAut.borsF_one_multiplicative_zmod_three`, `MulAut.borsF_inv_multiplicative_zmod_three`,
  `Group.borsF_multiplicative_zmod_three`, `Group.borsLittleF_multiplicative_zmod_three`,
  `Group.maxAffineOrder_multiplicative_zmod_three`: concrete evaluations on
  `Multiplicative (ZMod 3)`.

## Source correspondence

* `sec:bors-invariant` — Holomorph element orders, inversion conjugacy to right-affine maps, and
  automorphism and group Bors invariants.
* `prop:holomorph-affine-order-bridge` — `Holomorph.conj_inv_toPerm_mk_inv`,
  `Holomorph.conj_inv_toPerm_mk`, `Holomorph.conj_inv_toPerm`, `Holomorph.pow_left`,
  `Holomorph.pow_right`, `Holomorph.mk_pow`, `Holomorph.orderOf_eq_orderOf_affineMap`,
  `Holomorph.orderOf_eq_mul_orderOf_shift`, `Holomorph.orderOf_mk`.
* `def:bors-invariants` — `MulAut.borsF`, `MulAut.borsLittleF`, `Group.borsF`,
  `Group.borsLittleF`, `Group.maxAffineOrder`.
* `cor:holomorph-coset-and-max-order` — `Holomorph.orderOf_dvd_borsF_right`,
  `Holomorph.pow_borsF_right`, `Holomorph.mk_pow_borsF`, `Holomorph.borsF_eq_finset_lcm_orderOf`,
  `Holomorph.orderOf_le_maxAffineOrder`, `Holomorph.exists_orderOf_eq_maxAffineOrder`,
  `Group.maxAffineOrder_eq_sSup_holomorph`, `Group.maxAffineOrder_eq_sup_holomorph`.
* `thm:bors-quotient-and-characteristic` — `MulAut.orderOf_dvd_borsF`, `MulAut.orderOf_le_borsF`,
  `Group.orderOf_affineMap_le_maxAffineOrder`, `Group.maxAffineOrder_le_borsF`,
  `MulAut.borsF_one`, `Group.exponent_le_borsF`, `Group.borsLittleF_eq_sSup`,
  `Group.borsLittleF_eq_sup'_borsLittleF`, `MulAut.borsF_eq_orderOf_of_fixedPointFree`,
  `MulAut.borsF_eq_orderOf_of_fixedSubgroup_eq_bot`, `MulAut.borsF_conj_inv_of_center_eq_bot`,
  `MulAut.borsF_conj_of_center_eq_bot`, `MulEquiv.borsF_congr`,
  `MulEquiv.borsF_symm_trans_trans`, `MulEquiv.borsLittleF_congr`,
  `MulEquiv.borsLittleF_symm_trans_trans`,
  `MulEquiv.groupBorsF_eq`, `MulEquiv.groupBorsLittleF_eq`, `MulEquiv.maxAffineOrder_eq`,
  `MulAut.borsF_quotientGroup_congr_dvd_borsF`,
  `MulAut.borsF_dvd_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow`,
  `MulAut.borsF_le_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow`,
  `MulAut.borsLittleF_le_borsLittleF_quotientGroup_congr_mul_borsLittleF_congrOfMapEq_pow`,
  `Group.borsF_le_mul_of_characteristic`, `Group.borsLittleF_le_mul_of_characteristic`,
  `Group.borsLittleF_le_min_of_characteristic_of_le_one`,
  `Group.borsF_le_natCard_of_characteristic`, `Group.borsF_le_card_of_characteristic`.
* `ex:bors-cyclic-three` — `MulAut.borsF_one_multiplicative_zmod_three`,
  `MulAut.borsLittleF_one_multiplicative_zmod_three`,
  `MulAut.borsF_inv_multiplicative_zmod_three`,
  `MulAut.borsLittleF_inv_multiplicative_zmod_three`, `Group.borsF_multiplicative_zmod_three`,
  `Group.borsLittleF_multiplicative_zmod_three`,
  `Group.maxAffineOrder_multiplicative_zmod_three`.
-/

public section

/-! ### Holomorph element orders and inversion conjugacy to right-affine maps -/

namespace Holomorph

section OrderBridge

variable {G : Type*} [Group G]

/-- Conjugating `toPerm ⟨g⁻¹, α⟩` by group inversion `Equiv.inv G` in `Equiv.Perm G` yields the
right-affine permutation `α.affineMap g`. -/
theorem conj_inv_toPerm_mk_inv (g : G) (α : MulAut G) :
    MulAut.conj (Equiv.inv G) (toPerm (⟨g⁻¹, α⟩ : Holomorph G)) = α.affineMap g := by
  ext x
  rw [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.inv_symm, Equiv.inv_apply, toPerm_apply, mul_inv_rev, map_inv, inv_inv, inv_inv,
    MulAut.affineMap_apply]

/-- Conjugating `toPerm ⟨g, α⟩` by group inversion `Equiv.inv G` in `Equiv.Perm G` yields the
right-affine permutation `α.affineMap g⁻¹`. -/
theorem conj_inv_toPerm_mk (g : G) (α : MulAut G) :
    MulAut.conj (Equiv.inv G) (toPerm (⟨g, α⟩ : Holomorph G)) = α.affineMap g⁻¹ := by
  simpa only [inv_inv] using conj_inv_toPerm_mk_inv g⁻¹ α

/-- For any `w : Holomorph G`, conjugating `toPerm w` by `Equiv.inv G` in `Equiv.Perm G` yields
`w.right.affineMap w.left⁻¹`. -/
theorem conj_inv_toPerm (w : Holomorph G) :
    MulAut.conj (Equiv.inv G) (toPerm w) = w.right.affineMap w.left⁻¹ :=
  conj_inv_toPerm_mk w.left w.right

/-- The automorphism coordinate of `w ^ k` in `Holomorph G` is `w.right ^ k`. -/
@[simp, grind =]
theorem pow_right (w : Holomorph G) (k : ℕ) : (w ^ k).right = w.right ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, SemidirectProduct.mul_right, ih, pow_succ]

/-- The translation coordinate of `w ^ k` in `Holomorph G` is `(w.right.partialShift k w.left⁻¹)⁻¹`.
-/
theorem pow_left (w : Holomorph G) (k : ℕ) :
    (w ^ k).left = (w.right.partialShift k w.left⁻¹)⁻¹ := by
  induction k with
  | zero => rw [pow_zero, SemidirectProduct.one_left, MulAut.partialShift_zero, inv_one]
  | succ k ih =>
    rw [pow_succ, mul_left, ih, pow_right, MulAut.partialShift_succ, mul_inv_rev, map_inv, inv_inv]

/-- Explicit formula for natural powers in `Holomorph G`:
`⟨g, α⟩ ^ k = ⟨(α.partialShift k g⁻¹)⁻¹, α ^ k⟩`. -/
theorem mk_pow (g : G) (α : MulAut G) (k : ℕ) :
    (⟨g, α⟩ : Holomorph G) ^ k = ⟨(α.partialShift k g⁻¹)⁻¹, α ^ k⟩ :=
  SemidirectProduct.ext (pow_left ⟨g, α⟩ k) (pow_right ⟨g, α⟩ k)

/-- The order of an element `w` in `Holomorph G` equals the order of the right-affine permutation
`w.right.affineMap w.left⁻¹` in `Equiv.Perm G`. -/
theorem orderOf_eq_orderOf_affineMap (w : Holomorph G) :
    orderOf w = orderOf (w.right.affineMap w.left⁻¹) := by
  rw [← orderOf_toPerm w, ← (MulAut.conj (Equiv.inv G)).orderOf_eq (toPerm w), conj_inv_toPerm]

/-- The order of `w` in `Holomorph G` equals `orderOf w.right * orderOf (w.right.shift w.left⁻¹)`.
-/
theorem orderOf_eq_mul_orderOf_shift (w : Holomorph G) :
    orderOf w = orderOf w.right * orderOf (w.right.shift w.left⁻¹) := by
  rw [orderOf_eq_orderOf_affineMap, MulAut.orderOf_affineMap]

/-- The order of `⟨g, α⟩` in `Holomorph G` equals `orderOf (α.affineMap g⁻¹)`. -/
theorem orderOf_mk (g : G) (α : MulAut G) :
    orderOf (⟨g, α⟩ : Holomorph G) = orderOf (α.affineMap g⁻¹) :=
  orderOf_eq_orderOf_affineMap ⟨g, α⟩

end OrderBridge

end Holomorph

/-! ### Automorphism Bors invariants -/

namespace MulAut

section FiniteDefs

variable {G : Type*} [Group G] [Finite G]

/-- For an automorphism $\alpha \in \mathrm{Aut}(G)$ of a finite group $G$, the **automorphism Bors
invariant** $\mathfrak{F}(\alpha) = \mathrm{lcm}_{x \in G}\,\mathrm{ord}(\mathcal{A}_{\alpha, x})$
is the least common multiple of the element orders of all right-affine permutations with linear part
$\alpha$. -/
noncomputable def borsF (α : MulAut G) : ℕ := by
  classical exact (Fintype.ofFinite G).elems.lcm (fun x : G ↦ orderOf (α.affineMap x))

/-- For an automorphism $\alpha \in \mathrm{Aut}(G)$ of a finite group $G$, the **normalized
automorphism Bors invariant** is $\mathfrak{f}(\alpha) = \mathfrak{F}(\alpha) / \lvert G\rvert \in
\mathbb{R}$. -/
noncomputable def borsLittleF (α : MulAut G) : ℝ :=
  (α.borsF : ℝ) / (Nat.card G : ℝ)

/-- Defining equation for `MulAut.borsF` as the least common multiple of affine permutation orders
over `G`. -/
theorem borsF_def (α : MulAut G) :
    α.borsF = (Fintype.ofFinite G).elems.lcm (fun x : G ↦ orderOf (α.affineMap x)) := by
  rfl

/-- Defining equation for `MulAut.borsLittleF` as `(α.borsF : ℝ) / (Nat.card G : ℝ)`. -/
theorem borsLittleF_def (α : MulAut G) :
    α.borsLittleF = (α.borsF : ℝ) / (Nat.card G : ℝ) := by
  rfl

/-- The Bors invariant `α.borsF` divides `n` if and only if `orderOf (α.affineMap x) ∣ n` for every
`x : G`. -/
@[simp, grind =]
theorem borsF_dvd_iff {α : MulAut G} {n : ℕ} :
    α.borsF ∣ n ↔ ∀ x : G, orderOf (α.affineMap x) ∣ n := by
  rw [borsF_def, Finset.lcm_dvd_iff]
  exact ⟨fun h x ↦ h x ((Fintype.ofFinite G).complete x), fun h x _ ↦ h x⟩

/-- For every `x : G`, the affine permutation order `orderOf (α.affineMap x)` divides `α.borsF`. -/
theorem orderOf_affineMap_dvd_borsF (α : MulAut G) (x : G) :
    orderOf (α.affineMap x) ∣ α.borsF :=
  borsF_dvd_iff.mp dvd_rfl x

@[simp, grind =]
theorem affineMap_pow_borsF (α : MulAut G) (x : G) :
    α.affineMap x ^ α.borsF = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (α.orderOf_affineMap_dvd_borsF x)

@[simp, grind =]
theorem partialShift_borsF (α : MulAut G) (x : G) :
    α.partialShift α.borsF x = 1 :=
  ((α.affineMap_pow_eq_one_iff x α.borsF).mp (α.affineMap_pow_borsF x)).2

/-- For every automorphism `α` of a finite group `G`, `orderOf α` divides `α.borsF`. -/
theorem orderOf_dvd_borsF (α : MulAut G) : orderOf α ∣ α.borsF := by
  have h := α.orderOf_affineMap_dvd_borsF 1
  rwa [orderOf_affineMap, shift_one, orderOf_one, mul_one] at h

@[simp, grind =]
theorem pow_borsF (α : MulAut G) : α ^ α.borsF = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp α.orderOf_dvd_borsF

/-- For every automorphism `α` of a finite group `G`, `0 < α.borsF`. -/
theorem borsF_pos (α : MulAut G) : 0 < α.borsF := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [borsF_def, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, _, hx⟩
  exact (orderOf_pos (α.affineMap x)).ne' hx

/-- For every automorphism `α` of a finite group `G`, `0 < α.borsLittleF`. -/
theorem borsLittleF_pos (α : MulAut G) : 0 < α.borsLittleF :=
  div_pos (Nat.cast_pos.mpr α.borsF_pos) (Nat.cast_pos.mpr Nat.card_pos)

/-- For every `x : G` in a finite group `G`, `orderOf (α.affineMap x) ≤ α.borsF`. -/
theorem orderOf_affineMap_le_borsF (α : MulAut G) (x : G) :
    orderOf (α.affineMap x) ≤ α.borsF :=
  Nat.le_of_dvd α.borsF_pos (α.orderOf_affineMap_dvd_borsF x)

/-- For every automorphism `α` of a finite group `G`, `orderOf α ≤ α.borsF`. -/
theorem orderOf_le_borsF (α : MulAut G) : orderOf α ≤ α.borsF :=
  Nat.le_of_dvd α.borsF_pos α.orderOf_dvd_borsF

/-- For the identity automorphism `1 : MulAut G` of a finite group `G`, `(1 : MulAut G).borsF`
equals the group exponent `Monoid.exponent G`. -/
@[simp, grind =]
theorem borsF_one : (1 : MulAut G).borsF = Monoid.exponent G := by
  have hdvd : ∀ k : ℕ, (1 : MulAut G).borsF ∣ k ↔ Monoid.exponent G ∣ k := fun k ↦ by
    rw [borsF_dvd_iff, Monoid.exponent_dvd]
    exact forall_congr' fun x ↦ by
      rw [orderOf_affineMap, orderOf_one, one_mul, shift_one_left]
  exact Nat.dvd_antisymm ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl)

/-- If an automorphism `α` of a finite group `G` is fixed-point-free (`MonoidHom.FixedPointFree α`),
then `α.borsF = orderOf α`. -/
theorem borsF_eq_orderOf_of_fixedPointFree {α : MulAut G} (hα : MonoidHom.FixedPointFree α) :
    α.borsF = orderOf α := by
  apply Nat.dvd_antisymm
  · rw [borsF_dvd_iff]
    intro x
    rw [orderOf_affineMap_of_fixedPointFree hα x]
  · exact α.orderOf_dvd_borsF

/-- If an automorphism `α` of a finite group `G` has trivial fixed subgroup
(`TauCeti.fixedSubgroup (α : G →* G) = ⊥`), then `α.borsF = orderOf α`. -/
theorem borsF_eq_orderOf_of_fixedSubgroup_eq_bot {α : MulAut G}
    (hfix : TauCeti.fixedSubgroup (α : G →* G) = ⊥) : α.borsF = orderOf α :=
  borsF_eq_orderOf_of_fixedPointFree (TauCeti.fixedSubgroup_eq_bot_iff_fixedPointFree.mp hfix)

/-- In a centerless finite group (`Subgroup.center G = ⊥`), the right-conjugation inner automorphism
`MulAut.conj r⁻¹` ($y \mapsto r^{-1} y r$) satisfies `(MulAut.conj r⁻¹).borsF = Monoid.exponent G`.
-/
theorem borsF_conj_inv_of_center_eq_bot (hZ : Subgroup.center G = ⊥) (r : G) :
    (MulAut.conj r⁻¹).borsF = Monoid.exponent G := by
  have hdvd : ∀ k : ℕ, (MulAut.conj r⁻¹).borsF ∣ k ↔ Monoid.exponent G ∣ k := fun k ↦ by
    rw [borsF_dvd_iff, Monoid.exponent_dvd]
    refine ⟨fun h g ↦ ?_, fun h x ↦ ?_⟩
    · have hg := h (g * r⁻¹)
      rw [orderOf_affineMap_conj_inv_of_center_eq_bot hZ r (g * r⁻¹), inv_mul_cancel_right,
        Nat.lcm_dvd_iff] at hg
      exact hg.2
    · rw [orderOf_affineMap_conj_inv_of_center_eq_bot hZ r x, Nat.lcm_dvd_iff]
      exact ⟨h r, h (x * r)⟩
  exact Nat.dvd_antisymm ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl)

/-- In a centerless finite group (`Subgroup.center G = ⊥`), the left-conjugation inner automorphism
`MulAut.conj r` ($y \mapsto r y r^{-1}$) satisfies `(MulAut.conj r).borsF = Monoid.exponent G`. -/
theorem borsF_conj_of_center_eq_bot (hZ : Subgroup.center G = ⊥) (r : G) :
    (MulAut.conj r).borsF = Monoid.exponent G := by
  simpa only [inv_inv] using borsF_conj_inv_of_center_eq_bot hZ r⁻¹

end FiniteDefs

section FintypeBridges

variable {G : Type*} [Group G] [Fintype G]

/-- Over a `Fintype` group `G`, `α.borsF` equals
`Finset.univ.lcm (fun x ↦ orderOf (α.affineMap x))`. -/
theorem borsF_eq_finset_lcm (α : MulAut G) :
    α.borsF = Finset.univ.lcm (fun x : G ↦ orderOf (α.affineMap x)) := by
  apply Nat.dvd_antisymm
  · rw [borsF_dvd_iff]
    intro x
    exact Finset.dvd_lcm (Finset.mem_univ x)
  · rw [Finset.lcm_dvd_iff]
    intro x _
    exact α.orderOf_affineMap_dvd_borsF x

/-- Over a `Fintype` group `G`, `α.borsLittleF` equals `(α.borsF : ℝ) / (Fintype.card G : ℝ)`. -/
theorem borsLittleF_eq_div_fintypeCard (α : MulAut G) :
    α.borsLittleF = (α.borsF : ℝ) / (Fintype.card G : ℝ) := by
  rw [borsLittleF_def, Nat.card_eq_fintype_card]

end FintypeBridges

end MulAut

/-! ### Holomorph coset exponents -/

namespace Holomorph

section CosetExponentFinite

variable {G : Type*} [Group G] [Finite G]

/-- For every element `w` of `Holomorph G` over a finite group `G`, `orderOf w` divides
`w.right.borsF`. -/
theorem orderOf_dvd_borsF_right (w : Holomorph G) : orderOf w ∣ w.right.borsF := by
  rw [orderOf_eq_orderOf_affineMap]
  exact w.right.orderOf_affineMap_dvd_borsF w.left⁻¹

/-- Raising any `w : Holomorph G` to the Bors invariant `w.right.borsF` of its automorphism
component yields `1`. -/
@[simp, grind =]
theorem pow_borsF_right (w : Holomorph G) : w ^ w.right.borsF = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_borsF_right w)

/-- For all `g : G` and `α : MulAut G` in a finite group `G`, `⟨g, α⟩ ^ α.borsF = 1` in
`Holomorph G`. -/
theorem mk_pow_borsF (g : G) (α : MulAut G) : (⟨g, α⟩ : Holomorph G) ^ α.borsF = 1 :=
  pow_borsF_right ⟨g, α⟩

end CosetExponentFinite

section CosetExponentFintype

variable {G : Type*} [Group G] [Fintype G]

/-- Over a `Fintype` group `G`, the automorphism Bors invariant `α.borsF` equals the least common
multiple over `g : G` of `orderOf (⟨g, α⟩ : Holomorph G)`. -/
theorem borsF_eq_finset_lcm_orderOf (α : MulAut G) :
    α.borsF = Finset.univ.lcm (fun g : G ↦ orderOf (⟨g, α⟩ : Holomorph G)) := by
  apply Nat.dvd_antisymm
  · rw [MulAut.borsF_dvd_iff]
    intro x
    simpa only [orderOf_mk, inv_inv] using
      Finset.dvd_lcm (f := fun g : G ↦ orderOf (⟨g, α⟩ : Holomorph G)) (Finset.mem_univ x⁻¹)
  · rw [Finset.lcm_dvd_iff]
    intro g _
    rw [orderOf_mk]
    exact α.orderOf_affineMap_dvd_borsF g⁻¹

end CosetExponentFintype

end Holomorph

/-! ### Group Bors invariants and maximum affine order -/

namespace Group

section ExplicitDefs

variable (G : Type*) [Group G] [Finite G]

/-- For a finite group $G$, the **group Bors invariant**
$\mathfrak{F}(G) = \max_{\alpha \in \mathrm{Aut}(G)} \mathfrak{F}(\alpha)$ is the maximum of
`MulAut.borsF` across all automorphisms of $G$. -/
noncomputable def borsF : ℕ := by
  classical exact (Fintype.ofFinite (MulAut G)).elems.sup MulAut.borsF

/-- For a finite group $G$, the **normalized group Bors invariant** is
$\mathfrak{f}(G) = \mathfrak{F}(G) / \lvert G\rvert \in \mathbb{R}$. -/
noncomputable def borsLittleF : ℝ :=
  (Group.borsF G : ℝ) / (Nat.card G : ℝ)

/-- For a finite group $G$, the **maximum affine map order**
$\mathrm{maffo}(G) = \max_{(\alpha, x) \in \mathrm{Aut}(G) \times G}
\mathrm{ord}(\mathcal{A}_{\alpha, x})$ is the maximum element order among all right-affine
permutations of $G$. -/
noncomputable def maxAffineOrder : ℕ := by
  classical
  exact (Fintype.ofFinite (MulAut G × G)).elems.sup (fun p ↦ orderOf (p.1.affineMap p.2))

end ExplicitDefs

section FiniteAPI

variable {G : Type*} [Group G] [Finite G]

/-- Defining equation for `Group.borsF` as the supremum of `MulAut.borsF` over `MulAut G`. -/
theorem borsF_def : Group.borsF G = (Fintype.ofFinite (MulAut G)).elems.sup MulAut.borsF := by
  rfl

/-- Defining equation for `Group.borsLittleF` as `(Group.borsF G : ℝ) / (Nat.card G : ℝ)`. -/
theorem borsLittleF_def : Group.borsLittleF G = (Group.borsF G : ℝ) / (Nat.card G : ℝ) := by
  rfl

/-- Defining equation for `Group.maxAffineOrder` as the supremum of affine permutation orders over
`MulAut G × G`. -/
theorem maxAffineOrder_def :
    Group.maxAffineOrder G =
      (Fintype.ofFinite (MulAut G × G)).elems.sup (fun p ↦ orderOf (p.1.affineMap p.2)) := by
  rfl

/-- For every automorphism `α` of a finite group `G`, `α.borsF ≤ Group.borsF G`. -/
theorem _root_.MulAut.borsF_le_groupBorsF (α : MulAut G) : α.borsF ≤ Group.borsF G := by
  rw [borsF_def]
  exact Finset.le_sup ((Fintype.ofFinite (MulAut G)).complete α)

/-- The group Bors invariant `Group.borsF G` is at most `n` if and only if `α.borsF ≤ n` for all
`α : MulAut G`. -/
@[simp, grind =]
theorem borsF_le_iff {n : ℕ} : Group.borsF G ≤ n ↔ ∀ α : MulAut G, α.borsF ≤ n := by
  rw [borsF_def, Finset.sup_le_iff]
  exact ⟨fun h α ↦ h α ((Fintype.ofFinite (MulAut G)).complete α), fun h α _ ↦ h α⟩

/-- There exists an automorphism `α : MulAut G` attaining `α.borsF = Group.borsF G`. -/
theorem exists_borsF_eq : ∃ α : MulAut G, α.borsF = Group.borsF G := by
  have hs : (Fintype.ofFinite (MulAut G)).elems.Nonempty :=
    ⟨1, (Fintype.ofFinite (MulAut G)).complete 1⟩
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_sup' hs MulAut.borsF
  rw [Finset.sup'_eq_sup] at hα
  exact ⟨α, hα.symm⟩

/-- For any finite group `G`, `Group.borsF G` equals the supremum `sSup` of `MulAut.borsF` over
`MulAut G`. -/
theorem borsF_eq_sSup : Group.borsF G = sSup (Set.range (MulAut.borsF (G := G))) :=
  (IsGreatest.csSup_eq
    ⟨exists_borsF_eq, by rintro _ ⟨α, rfl⟩; exact α.borsF_le_groupBorsF⟩).symm

/-- For any finite group `G`, `Monoid.exponent G ≤ Group.borsF G`. -/
theorem exponent_le_borsF : Monoid.exponent G ≤ Group.borsF G := by
  rw [← MulAut.borsF_one]
  exact MulAut.borsF_le_groupBorsF (1 : MulAut G)

/-- For any finite group `G`, `0 < Group.borsF G`. -/
theorem borsF_pos : 0 < Group.borsF G :=
  (MulAut.borsF_pos (1 : MulAut G)).trans_le (MulAut.borsF_le_groupBorsF 1)

/-- For any finite group `G`, `0 < Group.borsLittleF G`. -/
theorem borsLittleF_pos : 0 < Group.borsLittleF G :=
  div_pos (Nat.cast_pos.mpr borsF_pos) (Nat.cast_pos.mpr Nat.card_pos)

/-- For every automorphism `α` of a finite group `G`, `α.borsLittleF ≤ Group.borsLittleF G`. -/
theorem _root_.MulAut.borsLittleF_le_groupBorsLittleF (α : MulAut G) :
    α.borsLittleF ≤ Group.borsLittleF G := by
  rw [MulAut.borsLittleF_def, borsLittleF_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr α.borsF_le_groupBorsF) (Nat.cast_nonneg _)

/-- There exists an automorphism `α : MulAut G` attaining `α.borsLittleF = Group.borsLittleF G`. -/
theorem exists_borsLittleF_eq : ∃ α : MulAut G, α.borsLittleF = Group.borsLittleF G := by
  obtain ⟨α, hα⟩ := exists_borsF_eq (G := G)
  exact ⟨α, by rw [MulAut.borsLittleF_def, borsLittleF_def, hα]⟩

/-- The normalized group Bors invariant `Group.borsLittleF G` is at most `c` if and only if
`α.borsLittleF ≤ c` for all `α : MulAut G`. -/
@[simp, grind =]
theorem borsLittleF_le_iff {c : ℝ} :
    Group.borsLittleF G ≤ c ↔ ∀ α : MulAut G, α.borsLittleF ≤ c := by
  refine ⟨fun h α ↦ α.borsLittleF_le_groupBorsLittleF.trans h, fun h ↦ ?_⟩
  obtain ⟨α, hα⟩ := exists_borsLittleF_eq (G := G)
  exact hα ▸ h α

/-- For any finite group `G`, `Group.borsLittleF G` equals the supremum `sSup` of
`MulAut.borsLittleF` over `MulAut G`. -/
theorem borsLittleF_eq_sSup :
    Group.borsLittleF G = sSup (Set.range (MulAut.borsLittleF (G := G))) :=
  (IsGreatest.csSup_eq
    ⟨exists_borsLittleF_eq, by rintro _ ⟨α, rfl⟩; exact α.borsLittleF_le_groupBorsLittleF⟩).symm

/-- The maximum affine order `Group.maxAffineOrder G` is at most `n` if and only if
`orderOf (α.affineMap x) ≤ n` for all `α : MulAut G` and `x : G`. -/
@[simp, grind =]
theorem maxAffineOrder_le_iff {n : ℕ} :
    Group.maxAffineOrder G ≤ n ↔ ∀ (α : MulAut G) (x : G), orderOf (α.affineMap x) ≤ n := by
  rw [maxAffineOrder_def, Finset.sup_le_iff]
  exact ⟨fun h α x ↦ h (α, x) ((Fintype.ofFinite (MulAut G × G)).complete (α, x)),
    fun h p _ ↦ h p.1 p.2⟩

/-- For all `α : MulAut G` and `x : G` in a finite group `G`,
`orderOf (α.affineMap x) ≤ Group.maxAffineOrder G`. -/
theorem orderOf_affineMap_le_maxAffineOrder (α : MulAut G) (x : G) :
    orderOf (α.affineMap x) ≤ Group.maxAffineOrder G :=
  maxAffineOrder_le_iff.mp le_rfl α x

/-- There exist `α : MulAut G` and `x : G` attaining
`orderOf (α.affineMap x) = Group.maxAffineOrder G`. -/
theorem exists_orderOf_affineMap_eq_maxAffineOrder :
    ∃ (α : MulAut G) (x : G), orderOf (α.affineMap x) = Group.maxAffineOrder G := by
  have hs : (Fintype.ofFinite (MulAut G × G)).elems.Nonempty :=
    ⟨(1, 1), (Fintype.ofFinite (MulAut G × G)).complete (1, 1)⟩
  obtain ⟨⟨α, x⟩, _, hαx⟩ :=
    Finset.exists_mem_eq_sup' hs (fun p : MulAut G × G ↦ orderOf (p.1.affineMap p.2))
  rw [Finset.sup'_eq_sup] at hαx
  exact ⟨α, x, hαx.symm⟩

/-- For any finite group `G`, `Group.maxAffineOrder G ≤ Group.borsF G`. -/
theorem maxAffineOrder_le_borsF : Group.maxAffineOrder G ≤ Group.borsF G :=
  maxAffineOrder_le_iff.mpr fun α x ↦ (α.orderOf_affineMap_le_borsF x).trans α.borsF_le_groupBorsF

/-- Every element `w : Holomorph G` of the holomorph of a finite group `G` has order at most
`Group.maxAffineOrder G`. -/
theorem _root_.Holomorph.orderOf_le_maxAffineOrder (w : Holomorph G) :
    orderOf w ≤ Group.maxAffineOrder G := by
  rw [Holomorph.orderOf_eq_orderOf_affineMap]
  exact orderOf_affineMap_le_maxAffineOrder w.right w.left⁻¹

/-- There exists an element `w : Holomorph G` attaining `orderOf w = Group.maxAffineOrder G`. -/
theorem _root_.Holomorph.exists_orderOf_eq_maxAffineOrder :
    ∃ w : Holomorph G, orderOf w = Group.maxAffineOrder G := by
  obtain ⟨α, x, hαx⟩ := exists_orderOf_affineMap_eq_maxAffineOrder (G := G)
  exact ⟨⟨x⁻¹, α⟩, by rw [Holomorph.orderOf_mk, inv_inv, hαx]⟩

/-- For any finite group `G`, the maximum affine order `Group.maxAffineOrder G` equals the supremum
of element orders in `Holomorph G`. -/
theorem maxAffineOrder_eq_sSup_holomorph :
    Group.maxAffineOrder G = sSup (Set.range (orderOf (G := Holomorph G))) :=
  (IsGreatest.csSup_eq
    ⟨Holomorph.exists_orderOf_eq_maxAffineOrder,
      by rintro _ ⟨w, rfl⟩; exact Holomorph.orderOf_le_maxAffineOrder w⟩).symm

end FiniteAPI

section FintypeCardBridge

variable {G : Type*} [Group G] [Fintype G]

/-- Over a `Fintype` group `G`, `Group.borsLittleF G = (Group.borsF G : ℝ) / (Fintype.card G : ℝ)`.
-/
theorem borsLittleF_eq_div_fintypeCard :
    Group.borsLittleF G = (Group.borsF G : ℝ) / (Fintype.card G : ℝ) := by
  rw [borsLittleF_def, Nat.card_eq_fintype_card]

end FintypeCardBridge

section FintypeSupBridges

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Over a `Fintype` group `G` with decidable equality, `Group.borsF G` equals
`Finset.univ.sup MulAut.borsF`. -/
theorem borsF_eq_sup : Group.borsF G = Finset.univ.sup (MulAut.borsF (G := G)) := by
  apply le_antisymm
  · exact borsF_le_iff.mpr fun α ↦ Finset.le_sup (f := MulAut.borsF) (Finset.mem_univ α)
  · exact Finset.sup_le fun α _ ↦ α.borsF_le_groupBorsF

/-- Over a `Fintype` group `G` with decidable equality, `Group.borsF G` equals the nonempty
supremum `Finset.univ.sup' Finset.univ_nonempty MulAut.borsF`. -/
theorem borsF_eq_sup' :
    Group.borsF G = Finset.univ.sup' Finset.univ_nonempty (MulAut.borsF (G := G)) := by
  rw [borsF_eq_sup, Finset.sup'_eq_sup]

/-- Over a `Fintype` group `G` with decidable equality, `Group.borsLittleF G` equals the nonempty
supremum `Finset.univ.sup' Finset.univ_nonempty MulAut.borsLittleF`. -/
theorem borsLittleF_eq_sup'_borsLittleF :
    Group.borsLittleF G = Finset.univ.sup' Finset.univ_nonempty (MulAut.borsLittleF (G := G)) := by
  apply le_antisymm
  · exact borsLittleF_le_iff.mpr fun α ↦
      Finset.le_sup' (MulAut.borsLittleF (G := G)) (Finset.mem_univ α)
  · exact Finset.sup'_le _ _ fun α _ ↦ α.borsLittleF_le_groupBorsLittleF

/-- Over a `Fintype` group `G` with decidable equality, `Group.maxAffineOrder G` equals
`Finset.univ.sup` of `orderOf (p.1.affineMap p.2)` over `MulAut G × G`. -/
theorem maxAffineOrder_eq_sup :
    Group.maxAffineOrder G =
      (Finset.univ : Finset (MulAut G × G)).sup (fun p ↦ orderOf (p.1.affineMap p.2)) := by
  apply le_antisymm
  · exact maxAffineOrder_le_iff.mpr fun α x ↦
      Finset.le_sup (f := fun p : MulAut G × G ↦ orderOf (p.1.affineMap p.2))
        (Finset.mem_univ (α, x))
  · exact Finset.sup_le fun p _ ↦ orderOf_affineMap_le_maxAffineOrder p.1 p.2

/-- Over a `Fintype` group `G` with decidable equality, `Group.maxAffineOrder G` equals the maximum
element order `Finset.univ.sup orderOf` across `Holomorph G`. -/
theorem maxAffineOrder_eq_sup_holomorph :
    Group.maxAffineOrder G = Finset.univ.sup (orderOf (G := Holomorph G)) := by
  apply le_antisymm
  · refine maxAffineOrder_le_iff.mpr fun α x ↦ ?_
    simpa only [Holomorph.orderOf_mk, inv_inv] using
      Finset.le_sup (f := orderOf (G := Holomorph G)) (Finset.mem_univ (⟨x⁻¹, α⟩ : Holomorph G))
  · exact Finset.sup_le fun w _ ↦ Holomorph.orderOf_le_maxAffineOrder w

end FintypeSupBridges

end Group

/-! ### Invariance under group isomorphisms -/

namespace MulEquiv

section Congr

variable {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]

/-- Group isomorphisms preserve the automorphism Bors invariant under `MulAut.congr`. -/
@[grind =]
theorem borsF_congr (e : G ≃* H) (α : MulAut G) :
    (MulAut.congr e α).borsF = α.borsF := by
  apply Nat.dvd_antisymm
  · rw [MulAut.borsF_dvd_iff]
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.orderOf_affineMap_congr]
    exact α.orderOf_affineMap_dvd_borsF x
  · rw [MulAut.borsF_dvd_iff]
    intro x
    rw [← e.orderOf_affineMap_congr α x]
    exact (MulAut.congr e α).orderOf_affineMap_dvd_borsF (e x)

/-- Conjugating `α : MulAut G` by a group isomorphism `e : G ≃* H` preserves `MulAut.borsF`. -/
@[simp, grind =]
theorem borsF_symm_trans_trans (e : G ≃* H) (α : MulAut G) :
    MulAut.borsF (e.symm.trans (α.trans e)) = α.borsF :=
  e.borsF_congr α

/-- Group isomorphisms preserve the normalized automorphism Bors invariant under `MulAut.congr`. -/
@[grind =]
theorem borsLittleF_congr (e : G ≃* H) (α : MulAut G) :
    (MulAut.congr e α).borsLittleF = α.borsLittleF := by
  rw [MulAut.borsLittleF_def, MulAut.borsLittleF_def, e.borsF_congr, Nat.card_congr e.toEquiv]

/-- Conjugating `α : MulAut G` by a group isomorphism `e : G ≃* H` preserves
`MulAut.borsLittleF`. -/
@[simp, grind =]
theorem borsLittleF_symm_trans_trans (e : G ≃* H) (α : MulAut G) :
    MulAut.borsLittleF (e.symm.trans (α.trans e)) = α.borsLittleF :=
  e.borsLittleF_congr α

/-- Isomorphic finite groups have equal group Bors invariants. -/
theorem groupBorsF_eq (e : G ≃* H) : Group.borsF G = Group.borsF H := by
  apply le_antisymm
  · rw [Group.borsF_le_iff]
    intro α
    rw [← e.borsF_congr α]
    exact (MulAut.congr e α).borsF_le_groupBorsF
  · rw [Group.borsF_le_iff]
    intro β
    obtain ⟨α, rfl⟩ := (MulAut.congr e).surjective β
    rw [e.borsF_congr α]
    exact α.borsF_le_groupBorsF

/-- Isomorphic finite groups have equal normalized group Bors invariants. -/
theorem groupBorsLittleF_eq (e : G ≃* H) : Group.borsLittleF G = Group.borsLittleF H := by
  rw [Group.borsLittleF_def, Group.borsLittleF_def, e.groupBorsF_eq, Nat.card_congr e.toEquiv]

/-- Isomorphic finite groups have equal maximum affine map orders. -/
theorem maxAffineOrder_eq (e : G ≃* H) : Group.maxAffineOrder G = Group.maxAffineOrder H := by
  apply le_antisymm
  · rw [Group.maxAffineOrder_le_iff]
    intro α x
    rw [← e.orderOf_affineMap_congr α x]
    exact Group.orderOf_affineMap_le_maxAffineOrder (MulAut.congr e α) (e x)
  · rw [Group.maxAffineOrder_le_iff]
    intro β y
    obtain ⟨α, rfl⟩ := (MulAut.congr e).surjective β
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.orderOf_affineMap_congr α x]
    exact Group.orderOf_affineMap_le_maxAffineOrder α x

end Congr

end MulEquiv

/-! ### Quotient divisibility across invariant normal subgroups and characteristic bounds -/

namespace MulAut

section InvariantNormalQuotient

variable {G : Type*} [Group G] [Finite G]

/-- For an $\alpha$-invariant normal subgroup $N \trianglelefteq G$ of a finite group $G$, the Bors
invariant of the induced quotient automorphism `QuotientGroup.congr N N α hN` divides `α.borsF`. -/
theorem borsF_quotientGroup_congr_dvd_borsF {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) :
    MulAut.borsF (QuotientGroup.congr N N α hN) ∣ α.borsF := by
  rw [borsF_dvd_iff]
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact (α.orderOf_affineMap_quotientGroup_congr_dvd hN x).trans (α.orderOf_affineMap_dvd_borsF x)

/-- For an $\alpha$-invariant normal subgroup $N \trianglelefteq G$ of a finite group $G$, `α.borsF`
divides the product of the quotient Bors invariant
`m = MulAut.borsF (QuotientGroup.congr N N α hN)` and the Bors invariant of the $m$-th power of the
restricted subgroup automorphism `TauCeti.Subgroup.congrOfMapEq α hN`. -/
theorem borsF_dvd_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow {N : Subgroup G}
    [N.Normal] (α : MulAut G) (hN : N.map (α : G →* G) = N) :
    α.borsF ∣
      MulAut.borsF (QuotientGroup.congr N N α hN) *
        MulAut.borsF
          ((TauCeti.Subgroup.congrOfMapEq α hN : MulAut N) ^
            MulAut.borsF (QuotientGroup.congr N N α hN)) := by
  let αQ : MulAut (G ⧸ N) := QuotientGroup.congr N N α hN
  let m := αQ.borsF
  let αN : MulAut N := TauCeti.Subgroup.congrOfMapEq α hN
  let r := (αN ^ m).borsF
  rw [borsF_dvd_iff]
  intro x
  rw [orderOf_dvd_iff_pow_eq_one, affineMap_pow_eq_one_iff]
  refine ⟨?_, ?_⟩
  · ext y
    have hy_quot : QuotientGroup.mk ((α ^ m) y) = (QuotientGroup.mk y : G ⧸ N) := by
      rw [← α.quotientGroup_congr_pow_mk hN m y, pow_borsF, one_apply]
    have huy_mem : (α ^ m) y * y⁻¹ ∈ N := by
      simpa only [mul_assoc, mul_inv_cancel_left] using
        (inferInstance : N.Normal).conj_mem (y⁻¹ * (α ^ m) y)
          (QuotientGroup.eq.mp hy_quot.symm) y
    have hG_shift : (α ^ m).partialShift r ((α ^ m) y * y⁻¹) = 1 := by
      rw [← α.coe_partialShift_congrOfMapEq_pow hN m r ⟨_, huy_mem⟩,
        partialShift_borsF (αN ^ m), Subgroup.coe_one]
    rwa [(α ^ m).partialShift_apply_mul_inv r y, ← pow_mul, mul_inv_eq_one] at hG_shift
  · have hnx_mem : α.partialShift m x ∈ N := by
      rw [← QuotientGroup.eq_one_iff, ← α.partialShift_quotientGroup_congr_mk hN m x]
      exact αQ.partialShift_borsF (QuotientGroup.mk x)
    rw [α.partialShift_mul_eq m r x,
      ← α.coe_partialShift_congrOfMapEq_pow hN m r ⟨_, hnx_mem⟩,
      partialShift_borsF (αN ^ m), Subgroup.coe_one]

/-- For an $\alpha$-invariant normal subgroup $N \trianglelefteq G$ of a finite group $G$,
$\mathfrak{F}(\alpha) \le \mathfrak{F}(\tilde{\alpha}) \cdot
\mathfrak{F}((\alpha\rvert_N)^{\mathfrak{F}(\tilde{\alpha})})$. -/
theorem borsF_le_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow {N : Subgroup G}
    [N.Normal] (α : MulAut G) (hN : N.map (α : G →* G) = N) :
    α.borsF ≤
      MulAut.borsF (QuotientGroup.congr N N α hN) *
        MulAut.borsF
          ((TauCeti.Subgroup.congrOfMapEq α hN : MulAut N) ^
            MulAut.borsF (QuotientGroup.congr N N α hN)) :=
  Nat.le_of_dvd (Nat.mul_pos (borsF_pos _) (borsF_pos _))
    (α.borsF_dvd_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow hN)

/-- Normalized Bors invariant submultiplicativity across an $\alpha$-invariant normal subgroup
$N \trianglelefteq G$: $\mathfrak{f}(\alpha) \le \mathfrak{f}(\tilde{\alpha}) \cdot
\mathfrak{f}((\alpha\rvert_N)^{\mathfrak{F}(\tilde{\alpha})})$. -/
theorem borsLittleF_le_borsLittleF_quotientGroup_congr_mul_borsLittleF_congrOfMapEq_pow
    {N : Subgroup G} [N.Normal] (α : MulAut G) (hN : N.map (α : G →* G) = N) :
    α.borsLittleF ≤
      MulAut.borsLittleF (QuotientGroup.congr N N α hN) *
        MulAut.borsLittleF
          ((TauCeti.Subgroup.congrOfMapEq α hN : MulAut N) ^
            MulAut.borsF (QuotientGroup.congr N N α hN)) := by
  rw [borsLittleF_def, borsLittleF_def, borsLittleF_def, div_mul_div_comm,
    Subgroup.card_eq_card_quotient_mul_card_subgroup N, Nat.cast_mul]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact_mod_cast α.borsF_le_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow hN

end InvariantNormalQuotient

end MulAut

namespace Group

section CharacteristicFinite

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Characteristic]

/-- For a characteristic subgroup $N$ of a finite group $G$,
$\mathfrak{F}(G) \le \mathfrak{F}(N) \cdot \mathfrak{F}(G / N)$. -/
theorem borsF_le_mul_of_characteristic : Group.borsF G ≤ Group.borsF N * Group.borsF (G ⧸ N) := by
  rw [borsF_le_iff]
  intro α
  have hN : N.map (α : G →* G) = N :=
    α.toMonoidHom_eq_coe ▸ Subgroup.characteristic_iff_map_eq.mp inferInstance α
  calc
    α.borsF ≤
        MulAut.borsF (QuotientGroup.congr N N α hN) *
          MulAut.borsF
            ((TauCeti.Subgroup.congrOfMapEq α hN : MulAut N) ^
              MulAut.borsF (QuotientGroup.congr N N α hN)) :=
      α.borsF_le_borsF_quotientGroup_congr_mul_borsF_congrOfMapEq_pow hN
    _ ≤ Group.borsF (G ⧸ N) * Group.borsF N :=
      Nat.mul_le_mul (MulAut.borsF_le_groupBorsF _) (MulAut.borsF_le_groupBorsF _)
    _ = Group.borsF N * Group.borsF (G ⧸ N) := mul_comm _ _

/-- For a characteristic subgroup $N$ of a finite group $G$,
$\mathfrak{f}(G) \le \mathfrak{f}(N) \cdot \mathfrak{f}(G / N)$. -/
theorem borsLittleF_le_mul_of_characteristic :
    Group.borsLittleF G ≤ Group.borsLittleF N * Group.borsLittleF (G ⧸ N) := by
  rw [borsLittleF_def, borsLittleF_def, borsLittleF_def, div_mul_div_comm,
    Subgroup.card_eq_card_quotient_mul_card_subgroup N, mul_comm (Nat.card (G ⧸ N)), Nat.cast_mul]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact_mod_cast borsF_le_mul_of_characteristic N

/-- If $N$ is a characteristic subgroup of a finite group $G$ with $\mathfrak{f}(N) \le 1$ and
$\mathfrak{f}(G / N) \le 1$, then
$\mathfrak{f}(G) \le \min\{\mathfrak{f}(N), \mathfrak{f}(G / N)\}$. -/
theorem borsLittleF_le_min_of_characteristic_of_le_one
    (hN1 : Group.borsLittleF N ≤ 1) (hQ1 : Group.borsLittleF (G ⧸ N) ≤ 1) :
    Group.borsLittleF G ≤ min (Group.borsLittleF N) (Group.borsLittleF (G ⧸ N)) := by
  refine (borsLittleF_le_mul_of_characteristic N).trans ?_
  rw [le_min_iff]
  exact ⟨mul_le_of_le_one_right (borsLittleF_pos (G := N)).le hQ1,
    mul_le_of_le_one_left (borsLittleF_pos (G := G ⧸ N)).le hN1⟩

/-- If $N$ is a characteristic subgroup of a finite group $G$ with
$\mathfrak{F}(N) \le \lvert N\rvert$ and $\mathfrak{F}(G / N) \le \lvert G / N\rvert$, then
$\mathfrak{F}(G) \le \lvert G\rvert$. -/
theorem borsF_le_natCard_of_characteristic
    (hN : Group.borsF N ≤ Nat.card N) (hQ : Group.borsF (G ⧸ N) ≤ Nat.card (G ⧸ N)) :
    Group.borsF G ≤ Nat.card G := by
  calc
    Group.borsF G ≤ Group.borsF N * Group.borsF (G ⧸ N) := borsF_le_mul_of_characteristic N
    _ ≤ Nat.card N * Nat.card (G ⧸ N) := Nat.mul_le_mul hN hQ
    _ = Nat.card G := by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, mul_comm]

end CharacteristicFinite

section CharacteristicFintype

variable {G : Type*} [Group G] [Fintype G] (N : Subgroup G) [N.Characteristic]

/-- `Fintype.card` form of `Group.borsF_le_natCard_of_characteristic`: if $N$ is characteristic in
$G$ with $\mathfrak{F}(N) \le \lvert N\rvert$ and $\mathfrak{F}(G / N) \le \lvert G / N\rvert$, then
$\mathfrak{F}(G) \le \lvert G\rvert$. -/
theorem borsF_le_card_of_characteristic [Fintype N] [Fintype (G ⧸ N)]
    (hN : Group.borsF N ≤ Fintype.card N) (hQ : Group.borsF (G ⧸ N) ≤ Fintype.card (G ⧸ N)) :
    Group.borsF G ≤ Fintype.card G := by
  simpa only [← Nat.card_eq_fintype_card] using
    borsF_le_natCard_of_characteristic N
      (by rwa [Nat.card_eq_fintype_card]) (by rwa [Nat.card_eq_fintype_card])

end CharacteristicFintype

end Group

/-! ### Concrete evaluations on `Multiplicative (ZMod 3)` -/

section ZModThreeWitnesses

private lemma natCard_multiplicative_zmod_three : Nat.card (Multiplicative (ZMod 3)) = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma orderOf_ofAdd_one_zmod_three :
    orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 :=
  orderOf_eq_prime (p := 3) (hp := ⟨by decide⟩) (by decide) (by decide)

private lemma mulAut_multiplicative_zmod_three_eq_one_or_inv
    (β : MulAut (Multiplicative (ZMod 3))) :
    β = 1 ∨ β = MulEquiv.inv (Multiplicative (ZMod 3)) := by
  have hcases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hne0 : (β (Multiplicative.ofAdd 1)).toAdd ≠ 0 := fun h0 ↦ by
    have h1 : β (Multiplicative.ofAdd 1) = 1 := Multiplicative.ext h0
    have heq : Multiplicative.ofAdd (1 : ZMod 3) = 1 :=
      β.injective (h1.trans (map_one β).symm)
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1) heq
  rcases hcases (β (Multiplicative.ofAdd 1)).toAdd with h0 | h1 | h2
  · exact absurd h0 hne0
  · left
    have hβ1 : β (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := Multiplicative.ext h1
    refine MulEquiv.ext fun x ↦ ?_
    rcases hcases x.toAdd with hx0 | hx1 | hx2
    · rw [show x = 1 from Multiplicative.ext hx0, map_one, MulAut.one_apply]
    · rw [show x = Multiplicative.ofAdd 1 from Multiplicative.ext hx1, hβ1, MulAut.one_apply]
    · have hx_sq : x = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :=
        Multiplicative.ext (hx2.trans (by decide : (2 : ZMod 3) = 1 + 1))
      rw [hx_sq, map_mul, hβ1, MulAut.one_apply]
  · right
    have hβ2 : β (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 := Multiplicative.ext h2
    refine MulEquiv.ext fun x ↦ ?_
    rcases hcases x.toAdd with hx0 | hx1 | hx2
    · rw [show x = 1 from Multiplicative.ext hx0, map_one, map_one]
    · rw [show x = Multiplicative.ofAdd 1 from Multiplicative.ext hx1, hβ2]
      decide
    · have hx_sq : x = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :=
        Multiplicative.ext (hx2.trans (by decide : (2 : ZMod 3) = 1 + 1))
      rw [hx_sq, map_mul, map_mul, hβ2]
      decide

/-- On the nontrivial cyclic group `Multiplicative (ZMod 3)` of order `3`, the identity
automorphism has Bors invariant `3`. -/
theorem MulAut.borsF_one_multiplicative_zmod_three :
    (1 : MulAut (Multiplicative (ZMod 3))).borsF = 3 := by
  rw [MulAut.borsF_one]
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    decide
  · calc
      3 = orderOf (Multiplicative.ofAdd (1 : ZMod 3)) := orderOf_ofAdd_one_zmod_three.symm
      _ ∣ Monoid.exponent (Multiplicative (ZMod 3)) :=
        Monoid.order_dvd_exponent (Multiplicative.ofAdd (1 : ZMod 3))

/-- On `Multiplicative (ZMod 3)`, the identity automorphism has normalized Bors invariant `1`. -/
theorem MulAut.borsLittleF_one_multiplicative_zmod_three :
    (1 : MulAut (Multiplicative (ZMod 3))).borsLittleF = 1 := by
  rw [MulAut.borsLittleF_def, MulAut.borsF_one_multiplicative_zmod_three,
    natCard_multiplicative_zmod_three]
  norm_num

/-- On `Multiplicative (ZMod 3)`, the fixed-point-free inversion automorphism
`MulEquiv.inv (Multiplicative (ZMod 3))` has Bors invariant `2`. -/
theorem MulAut.borsF_inv_multiplicative_zmod_three :
    MulAut.borsF (MulEquiv.inv (Multiplicative (ZMod 3))) = 2 := by
  rw [MulAut.borsF_eq_orderOf_of_fixedPointFree
    MulAut.fixedPointFree_inv_multiplicative_zmod_three.2.1]
  refine orderOf_eq_prime (p := 2) (hp := ⟨by decide⟩) ?_ ?_
  · refine MulEquiv.ext fun x ↦ ?_
    simp [sq]
  · intro h
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    revert h1
    decide

/-- On `Multiplicative (ZMod 3)`, the inversion automorphism has normalized Bors invariant `2 / 3`.
-/
theorem MulAut.borsLittleF_inv_multiplicative_zmod_three :
    MulAut.borsLittleF (MulEquiv.inv (Multiplicative (ZMod 3))) = 2 / 3 := by
  rw [MulAut.borsLittleF_def, MulAut.borsF_inv_multiplicative_zmod_three,
    natCard_multiplicative_zmod_three]
  norm_num

/-- For the cyclic group `Multiplicative (ZMod 3)` of order `3`, the group Bors invariant is `3`.
-/
theorem Group.borsF_multiplicative_zmod_three :
    Group.borsF (Multiplicative (ZMod 3)) = 3 := by
  apply le_antisymm
  · rw [Group.borsF_le_iff]
    intro β
    rcases mulAut_multiplicative_zmod_three_eq_one_or_inv β with rfl | rfl
    · exact MulAut.borsF_one_multiplicative_zmod_three.le
    · exact MulAut.borsF_inv_multiplicative_zmod_three.le.trans (by decide)
  · calc
      3 = (1 : MulAut (Multiplicative (ZMod 3))).borsF :=
        MulAut.borsF_one_multiplicative_zmod_three.symm
      _ ≤ Group.borsF (Multiplicative (ZMod 3)) := MulAut.borsF_le_groupBorsF 1

/-- For `Multiplicative (ZMod 3)`, the normalized group Bors invariant is `1`. -/
theorem Group.borsLittleF_multiplicative_zmod_three :
    Group.borsLittleF (Multiplicative (ZMod 3)) = 1 := by
  rw [Group.borsLittleF_def, Group.borsF_multiplicative_zmod_three,
    natCard_multiplicative_zmod_three]
  norm_num

/-- For `Multiplicative (ZMod 3)`, the maximum affine order (equivalently, the maximum element
order in `Holomorph (Multiplicative (ZMod 3))`) is `3`. -/
theorem Group.maxAffineOrder_multiplicative_zmod_three :
    Group.maxAffineOrder (Multiplicative (ZMod 3)) = 3 := by
  apply le_antisymm
  · exact Group.maxAffineOrder_le_borsF.trans Group.borsF_multiplicative_zmod_three.le
  · have h := Group.orderOf_affineMap_le_maxAffineOrder
      (1 : MulAut (Multiplicative (ZMod 3))) (Multiplicative.ofAdd 1)
    rwa [MulAut.orderOf_affineMap, orderOf_one, one_mul, MulAut.shift_one_left,
      orderOf_ofAdd_one_zmod_three] at h

end ZModThreeWitnesses

end
