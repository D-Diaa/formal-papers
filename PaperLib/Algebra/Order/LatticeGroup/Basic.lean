module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Order.Hom.Lattice

/-!
# Non-Commutative Lattice-Ordered Groups: Distributivity, Torsion, and Riesz Decomposition

This module develops the foundational theory of not-necessarily-commutative additive
lattice-ordered groups (`[AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]`):
conjugation order-group automorphisms (`OrderAddMonoidIso.conjNegAdd`), Birkhoff's translation
identities and distributivity theorem (`AddGroup.toDistribLattice`), orthogonality and unique
Jordan decomposition, natural and integer scalar-multiple identities, torsion-freeness
(`AddGroup.instIsAddTorsionFreeOfLattice`), unique divisibility of commutative $\ell$-groups
(`AddCommGroup.toHasUniqueDivOfLattice`), non-commutative finitary Riesz decomposition
(`rieszDecompList`), and additive center closure.

## Main declarations

- `OrderAddMonoidIso.conjNegAdd`, `AddGroup.toDistribLattice`: conjugation order-group
  automorphisms `-g + · + g` and Birkhoff's theorem that every non-commutative $\ell$-group is a
  distributive lattice.
- `add_eq_sup_of_inf_eq_zero`, `addCommute_of_inf_eq_zero`, `posPart_and_negPart_eq_iff`,
  `AddCommute.nsmul_inf`, `AddCommute.nsmul_sup`, `nsmul_posPart`, `nsmul_negPart`,
  `AddGroup.instIsAddTorsionFreeOfLattice`, `AddCommGroup.toHasUniqueDivOfLattice`: orthogonality,
  Jordan characterization, scalar multiples, torsion-freeness, and unique root extraction.
- `exists_add_of_nonneg_of_le_add`, `rieszDecompList`, `exists_list_sum_eq_of_le_nsmul`,
  `AddSubgroup.sup_mem_center`, `AddSubgroup.mem_center_of_nsmul_mem_center`: non-commutative
  Riesz decomposition and center closure.
-/

@[expose] public section

section ConjugationOrderIso

variable {H : Type*} [AddGroup H] [Preorder H] [AddLeftMono H] [AddRightMono H]

/-- Conjugation `x ↦ -g + x + g` as an ordered additive group automorphism `H ≃+o H`. -/
def OrderAddMonoidIso.conjNegAdd (g : H) : H ≃+o H where
  toFun x := -g + x + g
  invFun x := g + x - g
  left_inv x := by simp [sub_eq_add_neg, add_assoc]
  right_inv x := by simp [sub_eq_add_neg, add_assoc]
  map_add' x y := by simp [add_assoc]
  map_le_map_iff' := ⟨fun h ↦ by
      simpa [add_assoc] using add_le_add_left (add_le_add_right h g) (-g),
    fun h ↦ add_le_add_left (add_le_add_right h (-g)) g⟩

/-- Evaluation of `OrderAddMonoidIso.conjNegAdd g` on an element `x`. -/
@[simp, grind =] lemma OrderAddMonoidIso.conjNegAdd_apply (g x : H) :
    OrderAddMonoidIso.conjNegAdd g x = -g + x + g := rfl

/-- Evaluation of the inverse `(OrderAddMonoidIso.conjNegAdd g).symm` on an element `x`. -/
@[simp, grind =] lemma OrderAddMonoidIso.conjNegAdd_symm_apply (g x : H) :
    (OrderAddMonoidIso.conjNegAdd g).symm x = g + x - g := rfl

/-- Conjugation by `0` is the identity ordered additive group automorphism. -/
@[simp] lemma OrderAddMonoidIso.conjNegAdd_zero :
    OrderAddMonoidIso.conjNegAdd (0 : H) = OrderAddMonoidIso.refl H := by ext x; simp

end ConjugationOrderIso

section Birkhoff

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

/-- Bilateral translation distributes over binary suprema in an additive $\ell$-group. -/
theorem add_sup_add (a x y b : G) : a + (x ⊔ y) + b = (a + x + b) ⊔ (a + y + b) := by
  rw [add_sup, sup_add]

/-- Bilateral translation distributes over binary infima in an additive $\ell$-group. -/
theorem add_inf_add (a x y b : G) : a + (x ⊓ y) + b = (a + x + b) ⊓ (a + y + b) := by
  rw [add_inf, inf_add]

/-- Birkhoff's non-commutative join-meet identity `a - (a ⊓ b) + b = a ⊔ b`. -/
theorem sub_inf_add_eq_sup (a b : G) : a - (a ⊓ b) + b = a ⊔ b := by
  rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, sup_add, zero_add, ← sub_eq_add_neg,
    sub_add_cancel, sup_comm]

/-- Birkhoff's non-commutative meet-join identity `a - (a ⊔ b) + b = a ⊓ b`. -/
theorem sub_sup_add_eq_inf (a b : G) : a - (a ⊔ b) + b = a ⊓ b := by
  rw [sub_eq_add_neg, neg_sup, add_inf, add_neg_cancel, inf_add, zero_add, ← sub_eq_add_neg,
    sub_add_cancel, inf_comm]

/-- Reconstructing `a` from `a ⊔ b`, `b`, and `a ⊓ b` in a non-commutative $\ell$-group. -/
theorem sup_sub_add_inf (a b : G) : (a ⊔ b) - b + (a ⊓ b) = a := by
  rw [← sub_inf_add_eq_sup a b, add_sub_cancel_right, sub_add_cancel]

/-- Conjugation by `-g + · + g` preserves binary suprema in an additive $\ell$-group. -/
theorem conj_sup (g x y : G) : -g + (x ⊔ y) + g = (-g + x + g) ⊔ (-g + y + g) :=
  map_sup (OrderAddMonoidIso.conjNegAdd g) x y

/-- Conjugation by `-g + · + g` preserves binary infima in an additive $\ell$-group. -/
theorem conj_inf (g x y : G) : -g + (x ⊓ y) + g = (-g + x + g) ⊓ (-g + y + g) :=
  map_inf (OrderAddMonoidIso.conjNegAdd g) x y

/-- Conjugation by `-g + · + g` commutes with taking the positive part. -/
theorem conj_posPart (g x : G) : -g + x⁺ + g = (-g + x + g)⁺ := by
  simp [posPart_def, conj_sup]

/-- Conjugation by `-g + · + g` commutes with taking the negative part. -/
theorem conj_negPart (g x : G) : -g + x⁻ + g = (-g + x + g)⁻ := by
  have hneg : -(-g + x + g) = -g + (-x) + g := by rw [neg_add_rev, neg_add_rev, neg_neg, add_assoc]
  rw [negPart_def, negPart_def, hneg, conj_sup, add_zero, neg_add_cancel]

/-- Conjugation by `-g + · + g` commutes with taking the absolute value. -/
theorem conj_abs (g x : G) : -g + |x| + g = |-g + x + g| := by
  have hneg : -(-g + x + g) = -g + (-x) + g := by rw [neg_add_rev, neg_add_rev, neg_neg, add_assoc]
  rw [abs, abs, hneg, conj_sup]

variable (G) in
/-- **Birkhoff's Distributivity Theorem**: every (not necessarily commutative) additive
lattice-ordered group is a distributive lattice. -/
@[instance_reducible]
def AddGroup.toDistribLattice : DistribLattice G where
  le_sup_inf x y z := by
    have h0 : ∀ a b : G, (a ⊔ 0) ⊓ (b ⊔ 0) ≤ (a ⊓ b) ⊔ 0 := fun a b ↦ by
      set m := a ⊓ b; set u := a - m; set v := b - m; set w := (0 : G) ⊔ (-m)
      have hu : 0 ≤ u := sub_nonneg.mpr inf_le_left
      have hv : 0 ≤ v := sub_nonneg.mpr inf_le_right
      have huv : u ⊓ v = 0 := by rw [← inf_sub, sub_self]
      have huw : u ⊔ (-m) ≤ u + w := by
        rw [show u ⊔ (-m) = u ⊔ w by rw [← sup_assoc, sup_eq_left.mpr hu]]
        exact sup_le (le_add_of_nonneg_right le_sup_left) (le_add_of_nonneg_left hu)
      have hvw : v ⊔ (-m) ≤ v + w := by
        rw [show v ⊔ (-m) = v ⊔ w by rw [← sup_assoc, sup_eq_left.mpr hv]]
        exact sup_le (le_add_of_nonneg_right le_sup_left) (le_add_of_nonneg_left hv)
      have hle : (u ⊔ (-m)) ⊓ (v ⊔ (-m)) ≤ w :=
        (inf_le_inf huw hvw).trans (by rw [← inf_add, huv, zero_add])
      have hle' := add_le_add_left hle m
      rwa [inf_add, sup_add, sup_add, sup_add, sub_add_cancel, sub_add_cancel, neg_add_cancel,
        zero_add] at hle'
    have h := add_le_add_right (h0 (-x + y) (-x + z)) x
    rwa [add_inf, add_sup, add_sup, add_sup, ← add_inf, add_zero, add_neg_cancel_left,
      add_neg_cancel_left, add_neg_cancel_left, sup_comm y x, sup_comm z x,
      sup_comm (y ⊓ z) x] at h

/-- Left distributivity of `⊔` over `⊓` in an additive $\ell$-group. -/
theorem sup_inf_left_of_addGroup (x y z : G) : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := by
  let : DistribLattice G := AddGroup.toDistribLattice G
  exact sup_inf_left x y z

/-- Right distributivity of `⊔` over `⊓` in an additive $\ell$-group. -/
theorem sup_inf_right_of_addGroup (y z x : G) : (y ⊓ z) ⊔ x = (y ⊔ x) ⊓ (z ⊔ x) := by
  let : DistribLattice G := AddGroup.toDistribLattice G
  exact sup_inf_right y z x

/-- Left distributivity of `⊓` over `⊔` in an additive $\ell$-group. -/
theorem inf_sup_left_of_addGroup (x y z : G) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  let : DistribLattice G := AddGroup.toDistribLattice G
  exact inf_sup_left x y z

/-- Right distributivity of `⊓` over `⊔` in an additive $\ell$-group. -/
theorem inf_sup_right_of_addGroup (y z x : G) : (y ⊔ z) ⊓ x = (y ⊓ x) ⊔ (z ⊓ x) := by
  let : DistribLattice G := AddGroup.toDistribLattice G
  exact inf_sup_right y z x

end Birkhoff

section OrthogonalityAndTorsion

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

/-- The positive and negative parts of any element in an additive $\ell$-group commute. -/
theorem addCommute_posPart_negPart (g : G) : AddCommute g⁺ g⁻ :=
  (posPart_add_negPart g).trans (negPart_add_posPart g).symm

/-- Every element `g` of an additive $\ell$-group decomposes as `-g⁻ + g⁺ = g`. -/
theorem neg_negPart_add_posPart (g : G) : -g⁻ + g⁺ = g := by
  have h : -g⁻ + g⁺ + g⁻ = g⁺ := by
    rw [add_assoc, (addCommute_posPart_negPart g).eq, neg_add_cancel_left]
  calc -g⁻ + g⁺ = (-g⁻ + g⁺ + g⁻) - g⁻ := (add_sub_cancel_right _ _).symm
    _ = g⁺ - g⁻ := by rw [h]
    _ = g := posPart_sub_negPart g

/-- Orthogonal elements satisfy `a + b = a ⊔ b` in any additive $\ell$-group. -/
theorem add_eq_sup_of_inf_eq_zero {a b : G} (h : a ⊓ b = 0) : a + b = a ⊔ b := by
  have h' := sub_inf_add_eq_sup a b
  rwa [h, sub_zero] at h'

/-- Orthogonal elements commute additively in any additive $\ell$-group. -/
theorem addCommute_of_inf_eq_zero {a b : G} (h : a ⊓ b = 0) : AddCommute a b := by
  change a + b = b + a
  rw [add_eq_sup_of_inf_eq_zero h, add_eq_sup_of_inf_eq_zero (inf_comm a b ▸ h), sup_comm]

/-- If `a ⊓ b = 0` and `g = a - b`, then `a = g⁺`. -/
theorem eq_posPart_of_inf_eq_zero_of_eq_sub {g a b : G} (h_inf : a ⊓ b = 0) (hg : g = a - b) :
    a = g⁺ := by
  have hgb : g + b = a := by rw [hg, sub_add_cancel]
  have hpos : g⁺ + b = a + b := by
    rw [posPart_def, sup_add, hgb, zero_add, add_eq_sup_of_inf_eq_zero h_inf]
  exact add_right_cancel hpos.symm

/-- If `a ⊓ b = 0` and `g = a - b`, then `b = g⁻`. -/
theorem eq_negPart_of_inf_eq_zero_of_eq_sub {g a b : G} (h_inf : a ⊓ b = 0) (hg : g = a - b) :
    b = g⁻ := by
  have ha : a = g⁺ := eq_posPart_of_inf_eq_zero_of_eq_sub h_inf hg
  have hsub : g⁺ - b = g⁺ - g⁻ :=
    (congrArg (· - b) ha.symm).trans (hg.symm.trans (posPart_sub_negPart g).symm)
  exact neg_injective (add_left_cancel (a := g⁺) (by simpa [sub_eq_add_neg] using hsub))

/-- Characterization of `(g⁺, g⁻)` as the unique orthogonal pair whose difference is `g`. -/
theorem posPart_and_negPart_eq_iff {g a b : G} :
    a ⊓ b = 0 ∧ g = a - b ↔ a = g⁺ ∧ b = g⁻ :=
  ⟨fun ⟨hi, hg⟩ ↦ ⟨eq_posPart_of_inf_eq_zero_of_eq_sub hi hg,
    eq_negPart_of_inf_eq_zero_of_eq_sub hi hg⟩,
   by rintro ⟨rfl, rfl⟩; exact ⟨posPart_inf_negPart_eq_zero g, (posPart_sub_negPart g).symm⟩⟩

/-- Nonnegative elements satisfy `(a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c)` in any additive $\ell$-group. -/
theorem inf_add_le_add_inf {a b c : G} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c) := by
  have h1 : (a + b) ⊓ c ≤ (a + (b ⊓ c)) ⊓ c := by
    refine le_inf ?_ inf_le_right
    rw [add_inf]
    exact le_inf inf_le_left (inf_le_of_right_le (le_add_of_nonneg_left ha))
  have h2 : (a + (b ⊓ c)) ⊓ c ≤ (a ⊓ c) + (b ⊓ c) :=
    (inf_le_inf_left _ (le_add_of_nonneg_right (le_inf hb hc))).trans_eq (inf_add a c (b ⊓ c)).symm
  exact h1.trans h2

/-- Non-commutative triangle inequality `|a + b| ≤ |a| + |b| + |a|` in an additive $\ell$-group. -/
theorem abs_add_le_triple (a b : G) : |a + b| ≤ |a| + |b| + |a| := by
  refine sup_le ?_ ?_
  · exact (add_le_add (le_abs_self a) (le_abs_self b)).trans (le_add_of_nonneg_right (abs_nonneg a))
  · rw [neg_add_rev]
    calc -b + -a ≤ |b| + |a| := add_le_add (neg_le_abs b) (neg_le_abs a)
      _ = 0 + (|b| + |a|) := (zero_add _).symm
      _ ≤ |a| + (|b| + |a|) := add_le_add_left (abs_nonneg a) _
      _ = |a| + |b| + |a| := (add_assoc _ _ _).symm

/-- Orthogonality `a ⊓ b = 0` is preserved by natural scalar multiples `(m • a) ⊓ (n • b) = 0`. -/
theorem nsmul_inf_nsmul_eq_zero {a b : G} (h : a ⊓ b = 0) (m n : ℕ) :
    (m • a) ⊓ (n • b) = 0 := by
  have ha : 0 ≤ a := h ▸ inf_le_left
  have hb : 0 ≤ b := h ▸ inf_le_right
  have step : ∀ x y : G, 0 ≤ x → 0 ≤ y → x ⊓ y = 0 → ∀ k : ℕ, (k • x) ⊓ y = 0 := by
    intro x y hx hy hxy k
    induction k with
    | zero => simp [hy]
    | succ l ih =>
      rw [succ_nsmul]
      refine le_antisymm ?_ (le_inf (add_nonneg (nsmul_nonneg hx l) hx) hy)
      calc (l • x + x) ⊓ y ≤ ((l • x) ⊓ y) + (x ⊓ y) :=
            inf_add_le_add_inf (nsmul_nonneg hx l) hx hy
        _ = 0 := by rw [ih, hxy, add_zero]
  have h1 : (m • a) ⊓ b = 0 := step a b ha hb h m
  have h2 : (n • b) ⊓ (m • a) = 0 :=
    step b (m • a) hb (nsmul_nonneg ha m) (by rw [inf_comm, h1]) n
  rwa [inf_comm] at h2

/-- If `c` commutes additively with both `a` and `b`, then `c` commutes with `a ⊓ b`. -/
theorem AddCommute.inf_right {c a b : G} (hca : AddCommute c a) (hcb : AddCommute c b) :
    AddCommute c (a ⊓ b) := by
  change c + (a ⊓ b) = (a ⊓ b) + c; rw [add_inf, inf_add, hca.eq, hcb.eq]

/-- If `c` commutes additively with both `a` and `b`, then `c` commutes with `a ⊔ b`. -/
theorem AddCommute.sup_right {c a b : G} (hca : AddCommute c a) (hcb : AddCommute c b) :
    AddCommute c (a ⊔ b) := by
  change c + (a ⊔ b) = (a ⊔ b) + c; rw [add_sup, sup_add, hca.eq, hcb.eq]

/-- If `x` and `y` commute additively, natural scalar multiplication distributes over `x ⊓ y`. -/
theorem AddCommute.nsmul_inf {x y : G} (hxy : AddCommute x y) (n : ℕ) :
    n • (x ⊓ y) = (n • x) ⊓ (n • y) := by
  cases n with
  | zero => simp
  | succ k =>
    have hcomm_m : AddCommute x (x ⊓ y) := AddCommute.inf_right (AddCommute.refl x) hxy
    have hcomm_ym : AddCommute y (x ⊓ y) := AddCommute.inf_right hxy.symm (AddCommute.refl y)
    set u := x - (x ⊓ y); set v := y - (x ⊓ y)
    have huv : u ⊓ v = 0 := by rw [← inf_sub, sub_self]
    have hcu : AddCommute u (x ⊓ y) := by
      rw [show u = x + -(x ⊓ y) from sub_eq_add_neg x (x ⊓ y)]
      exact hcomm_m.add_left (AddCommute.neg_left rfl)
    have hcv : AddCommute v (x ⊓ y) := by
      rw [show v = y + -(x ⊓ y) from sub_eq_add_neg y (x ⊓ y)]
      exact hcomm_ym.add_left (AddCommute.neg_left rfl)
    have hnx : (k + 1) • x = (k + 1) • u + (k + 1) • (x ⊓ y) := by
      rw [← hcu.add_nsmul, sub_add_cancel]
    have hny : (k + 1) • y = (k + 1) • v + (k + 1) • (x ⊓ y) := by
      rw [← hcv.add_nsmul, sub_add_cancel]
    rw [hnx, hny, ← inf_add, nsmul_inf_nsmul_eq_zero huv (k + 1) (k + 1), zero_add]

/-- If `x` and `y` commute additively, natural scalar multiplication distributes over `x ⊔ y`. -/
theorem AddCommute.nsmul_sup {x y : G} (hxy : AddCommute x y) (n : ℕ) :
    n • (x ⊔ y) = (n • x) ⊔ (n • y) := by
  have h := hxy.neg_neg.nsmul_inf n
  rw [← neg_sup, neg_nsmul, neg_nsmul, neg_nsmul, ← neg_sup] at h
  exact neg_injective h

/-- Natural scalar multiplication commutes with taking positive parts in an $\ell$-group. -/
theorem nsmul_posPart (g : G) (n : ℕ) : (n • g)⁺ = n • g⁺ := by
  symm; rw [posPart_def, posPart_def]
  simpa only [nsmul_zero] using (AddCommute.zero_right g).nsmul_sup n

/-- Natural scalar multiplication commutes with taking negative parts in an $\ell$-group. -/
theorem nsmul_negPart (g : G) (n : ℕ) : (n • g)⁻ = n • g⁻ := by
  rw [negPart_def, negPart_def, ← neg_nsmul]; symm
  simpa only [nsmul_zero] using (AddCommute.zero_right (-g)).nsmul_sup n

/-- Natural scalar multiplication commutes with absolute values in an $\ell$-group. -/
theorem abs_nsmul_of_addGroup (n : ℕ) (g : G) : |n • g| = n • |g| := by
  rw [← posPart_add_negPart (n • g), nsmul_posPart, nsmul_negPart,
    ← (addCommute_posPart_negPart g).add_nsmul, posPart_add_negPart]

/-- Integer scalar multiplication satisfies `|z • g| = z.natAbs • |g|` in any $\ell$-group. -/
theorem abs_zsmul_of_addGroup (z : ℤ) (g : G) : |z • g| = z.natAbs • |g| := by
  cases z with
  | ofNat n => simpa using abs_nsmul_of_addGroup n g
  | negSucc n => rw [negSucc_zsmul, abs_neg, Int.natAbs_negSucc, abs_nsmul_of_addGroup]

/-- For `0 < n`, `0 ≤ n • g ↔ 0 ≤ g` in any additive $\ell$-group. -/
theorem nsmul_nonneg_iff_of_pos {n : ℕ} (hn : 0 < n) {g : G} : 0 ≤ n • g ↔ 0 ≤ g := by
  refine ⟨fun h ↦ ?_, fun h ↦ nsmul_nonneg h n⟩
  have hneg : (n • g)⁻ = 0 := negPart_eq_zero.mpr h
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  rw [nsmul_negPart, succ_nsmul] at hneg
  have hg_le : g⁻ ≤ 0 :=
    (le_add_of_nonneg_left (nsmul_nonneg (negPart_nonneg g) k)).trans hneg.le
  exact negPart_eq_zero.mp (le_antisymm hg_le (negPart_nonneg g))

/-- For `0 < n`, `n • g = 0 ↔ g = 0` in any additive $\ell$-group. -/
theorem nsmul_eq_zero_iff_of_pos {n : ℕ} (hn : 0 < n) {g : G} : n • g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ ((nsmul_nonneg_iff_of_pos hn).mp h.symm.le), fun h ↦ by simp [h]⟩
  have h' : 0 ≤ n • (-g) := by rw [neg_nsmul, h, neg_zero]
  exact neg_nonneg.mp ((nsmul_nonneg_iff_of_pos hn).mp h')

/-- For commuting elements in an $\ell$-group and `0 < n`, `n • x ≤ n • y ↔ x ≤ y`. -/
theorem AddCommute.nsmul_le_nsmul_iff {x y : G} (hxy : AddCommute x y) {n : ℕ} (hn : 0 < n) :
    n • x ≤ n • y ↔ x ≤ y := by
  have hc : AddCommute y (-x) := hxy.symm.neg_right
  have hsub : n • (y - x) = n • y - n • x := by
    rw [sub_eq_add_neg, hc.add_nsmul, neg_nsmul, ← sub_eq_add_neg]
  calc n • x ≤ n • y ↔ 0 ≤ n • y - n • x := sub_nonneg.symm
    _ ↔ 0 ≤ n • (y - x) := by rw [hsub]
    _ ↔ 0 ≤ y - x := nsmul_nonneg_iff_of_pos hn
    _ ↔ x ≤ y := sub_nonneg

/-- For commuting elements in an $\ell$-group and `0 < n`, `n • x = n • y ↔ x = y`. -/
theorem AddCommute.nsmul_eq_nsmul_iff {x y : G} (hxy : AddCommute x y) {n : ℕ} (hn : 0 < n) :
    n • x = n • y ↔ x = y :=
  ⟨fun h ↦ le_antisymm ((hxy.nsmul_le_nsmul_iff hn).mp h.le)
    ((hxy.symm.nsmul_le_nsmul_iff hn).mp h.ge), fun h ↦ congrArg (n • ·) h⟩

namespace AddGroup

/-- Every (not necessarily commutative) additive $\ell$-group is additive torsion-free. -/
instance instIsAddTorsionFreeOfLattice : IsAddTorsionFree G where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hn _ _ hab heq :=
    (hab.nsmul_eq_nsmul_iff (Nat.pos_of_ne_zero hn)).mp heq

end AddGroup

namespace AddCommGroup

/-- Every commutative additive $\ell$-group has unique scalar roots (`HasUniqueDiv`). -/
instance toHasUniqueDivOfLattice (A : Type*) [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] : HasUniqueDiv A where
  nsmul_right_injective _ hn a b hab :=
    ((AddCommute.all a b).nsmul_eq_nsmul_iff (Nat.pos_of_ne_zero hn)).mp hab

end AddCommGroup

end OrthogonalityAndTorsion

section RieszAndCenter

/-- Explicit finitary Riesz decomposition list of length `n` against uniform bound `u`. -/
def rieszDecompList {H : Type*} [AddGroup H] [Lattice H] (u : H) : ℕ → H → List H
  | 0, _ => []
  | n + 1, g => (g ⊓ u) :: rieszDecompList u n (-(g ⊓ u) + g)

/-- The length-zero finitary Riesz decomposition list is empty. -/
@[simp, grind =] lemma rieszDecompList_zero {H : Type*} [AddGroup H] [Lattice H] (u g : H) :
    rieszDecompList u 0 g = [] := rfl

/-- Recursive step for the finitary Riesz decomposition list of length `n + 1`. -/
@[simp, grind =] lemma rieszDecompList_succ {H : Type*} [AddGroup H] [Lattice H] (u : H) (n : ℕ)
    (g : H) : rieszDecompList u (n + 1) g = (g ⊓ u) :: rieszDecompList u n (-(g ⊓ u) + g) := rfl

/-- Definitional unfolding of `rieszDecompList u n g`. -/
lemma rieszDecompList_def {H : Type*} [AddGroup H] [Lattice H] (u : H) (n : ℕ) (g : H) :
    rieszDecompList u n g =
      match n with
      | 0 => []
      | k + 1 => (g ⊓ u) :: rieszDecompList u k (-(g ⊓ u) + g) := by cases n <;> rfl

/-- The length of `rieszDecompList u n g` is `n`. -/
@[simp, grind =]
theorem rieszDecompList_length {H : Type*} [AddGroup H] [Lattice H] (u : H) (n : ℕ) (g : H) :
    (rieszDecompList u n g).length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- Every entry of `rieszDecompList u n g` is bounded above by `u`. -/
theorem mem_rieszDecompList_le {H : Type*} [AddGroup H] [Lattice H] (u : H) :
    ∀ (n : ℕ) (g x : H), x ∈ rieszDecompList u n g → x ≤ u
  | 0, _, _, hx => by simp at hx
  | k + 1, g, x, hx => by
    simp only [rieszDecompList_succ, List.mem_cons] at hx
    exact hx.elim (fun h ↦ h ▸ inf_le_right) (mem_rieszDecompList_le u k (-(g ⊓ u) + g) x)

/-- Entries of `rieszDecompList u n g` are nonnegative when `0 ≤ u` and `0 ≤ g`. -/
theorem mem_rieszDecompList_nonneg {H : Type*} [AddGroup H] [Lattice H] [AddLeftMono H]
    {u : H} (hu : 0 ≤ u) :
    ∀ (n : ℕ) {g : H}, 0 ≤ g → ∀ x ∈ rieszDecompList u n g, 0 ≤ x
  | 0, _, _, _, hx => by simp at hx
  | k + 1, g, hg, x, hx => by
    simp only [rieszDecompList_succ, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact le_inf hg hu
    · have hg' : 0 ≤ -(g ⊓ u) + g := by
        simpa only [neg_add_cancel] using add_le_add_right (inf_le_left : g ⊓ u ≤ g) (-(g ⊓ u))
      exact mem_rieszDecompList_nonneg hu k hg' x hx'

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

/-- Binary Riesz decomposition in a non-commutative $\ell$-group: if `0 ≤ g ≤ x₁ + x₂` with
`0 ≤ x₁, x₂`, then `g = g₁ + g₂` for some `0 ≤ g₁ ≤ x₁` and `0 ≤ g₂ ≤ x₂`. -/
theorem exists_add_of_nonneg_of_le_add {g x₁ x₂ : G} (hg : 0 ≤ g) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hle : g ≤ x₁ + x₂) :
    ∃ g₁ g₂ : G, 0 ≤ g₁ ∧ g₁ ≤ x₁ ∧ 0 ≤ g₂ ∧ g₂ ≤ x₂ ∧ g = g₁ + g₂ := by
  refine ⟨g ⊓ x₁, -(g ⊓ x₁) + g, le_inf hg hx₁, inf_le_right, ?_, ?_,
    (add_neg_cancel_left (g ⊓ x₁) g).symm⟩
  · simpa only [neg_add_cancel] using add_le_add_right (inf_le_left : g ⊓ x₁ ≤ g) (-(g ⊓ x₁))
  · rw [show -(g ⊓ x₁) + g = 0 ⊔ (-x₁ + g) by rw [neg_inf, sup_add, neg_add_cancel]]
    refine sup_le hx₂ ?_
    simpa only [neg_add_cancel_left] using add_le_add_right hle (-x₁)

/-- `rieszDecompList u n g` sums to `g` whenever `0 ≤ u` and `0 ≤ g ≤ n • u`. -/
theorem rieszDecompList_sum {u : G} (hu : 0 ≤ u) :
    ∀ (n : ℕ) {g : G}, 0 ≤ g → g ≤ n • u → (rieszDecompList u n g).sum = g
  | 0, g, hg, hle => by
    simp only [rieszDecompList_zero, List.sum_nil, zero_nsmul] at hle ⊢
    exact (le_antisymm hle hg).symm
  | k + 1, g, hg, hle => by
    simp only [rieszDecompList_succ, List.sum_cons]
    have hg1 : 0 ≤ -(g ⊓ u) + g := by
      simpa only [neg_add_cancel] using add_le_add_right (inf_le_left : g ⊓ u ≤ g) (-(g ⊓ u))
    have hg2 : -(g ⊓ u) + g ≤ k • u := by
      rw [show -(g ⊓ u) + g = 0 ⊔ (-u + g) by rw [neg_inf, sup_add, neg_add_cancel]]
      refine sup_le (nsmul_nonneg hu k) ?_
      simpa only [neg_add_cancel_left] using add_le_add_right (hle.trans_eq (succ_nsmul' u k)) (-u)
    rw [rieszDecompList_sum hu k hg1 hg2, add_neg_cancel_left]

/-- Finitary Riesz decomposition for `0 ≤ g ≤ n • u` in a non-commutative $\ell$-group. -/
theorem exists_list_sum_eq_of_le_nsmul {u g : G} (hu : 0 ≤ u) (hg : 0 ≤ g) {n : ℕ}
    (hle : g ≤ n • u) :
    ∃ l : List G, l.length = n ∧ (∀ x ∈ l, 0 ≤ x ∧ x ≤ u) ∧ l.sum = g :=
  ⟨rieszDecompList u n g, rieszDecompList_length u n g,
    fun x hx ↦ ⟨mem_rieszDecompList_nonneg hu n hg x hx, mem_rieszDecompList_le u n g x hx⟩,
    rieszDecompList_sum hu n hg hle⟩

/-- The additive center of an $\ell$-group is closed under binary suprema. -/
theorem AddSubgroup.sup_mem_center {x y : G} (hx : x ∈ AddSubgroup.center G)
    (hy : y ∈ AddSubgroup.center G) : x ⊔ y ∈ AddSubgroup.center G := by
  rw [AddSubgroup.mem_center_iff] at hx hy ⊢; intro g; rw [add_sup, hx g, hy g, sup_add]

/-- The additive center of an $\ell$-group is closed under binary infima. -/
theorem AddSubgroup.inf_mem_center {x y : G} (hx : x ∈ AddSubgroup.center G)
    (hy : y ∈ AddSubgroup.center G) : x ⊓ y ∈ AddSubgroup.center G := by
  rw [AddSubgroup.mem_center_iff] at hx hy ⊢; intro g; rw [add_inf, hx g, hy g, inf_add]

/-- The additive center of an $\ell$-group is closed under positive parts. -/
theorem AddSubgroup.posPart_mem_center {x : G} (hx : x ∈ AddSubgroup.center G) :
    x⁺ ∈ AddSubgroup.center G :=
  AddSubgroup.sup_mem_center hx (AddSubgroup.zero_mem _)

/-- The additive center of an $\ell$-group is closed under negative parts. -/
theorem AddSubgroup.negPart_mem_center {x : G} (hx : x ∈ AddSubgroup.center G) :
    x⁻ ∈ AddSubgroup.center G :=
  AddSubgroup.sup_mem_center (AddSubgroup.neg_mem _ hx) (AddSubgroup.zero_mem _)

/-- The additive center of an $\ell$-group is closed under absolute values. -/
theorem AddSubgroup.abs_mem_center {x : G} (hx : x ∈ AddSubgroup.center G) :
    |x| ∈ AddSubgroup.center G :=
  AddSubgroup.sup_mem_center hx (AddSubgroup.neg_mem _ hx)

/-- In an additive group with unique scalar roots (`HasUniqueDiv`), if `n • x` lies in the center
for some `0 < n`, then `x` lies in the center. -/
theorem AddSubgroup.mem_center_of_nsmul_mem_center {H : Type*} [AddGroup H] [HasUniqueDiv H]
    {n : ℕ} (hn : 0 < n) {x : H} (hx : n • x ∈ AddSubgroup.center H) :
    x ∈ AddSubgroup.center H := by
  rw [AddSubgroup.mem_center_iff] at hx ⊢
  intro g
  have hconj : ∀ k : ℕ, k • (-g + x + g) = -g + k • x + g := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      calc (m + 1) • (-g + x + g) = (-g + m • x + g) + ((-g + x) + g) := by rw [succ_nsmul, ih]
        _ = -g + m • x + (g + (-g + x)) + g := by simp [add_assoc]
        _ = -g + (m + 1) • x + g := by rw [add_neg_cancel_left, succ_nsmul, add_assoc (-g)]
  have heq : n • (-g + x + g) = n • x := by rw [hconj n, hx (-g), neg_add_cancel_right]
  have hgx : -g + x + g = x := nsmul_right_injective hn.ne' heq
  calc g + x = g + (-g + x + g) := congrArg (g + ·) hgx.symm
    _ = (g + (-g + x)) + g := (add_assoc g (-g + x) g).symm
    _ = x + g := by rw [add_neg_cancel_left]

end RieszAndCenter
