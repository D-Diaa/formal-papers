module

public import PaperLib.Topology.BorsukUlam.LevelPosetSubdivision
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Equivariant Simplicial Chain Complex on Comparable Poset Tuples

Given a preordered or partially ordered set `P`, let `ComparableChain P k` denote the type of
pairwise comparable `(k + 1)`-tuples `Fin (k + 1) → P`. Working with `ZMod p`-valued chains
(`ComparableChain P k → ZMod p`), this module builds the standard equivariant simplicial boundary
complex, conical chain homotopies, barycentric subdivision chain map `ComparableChain.sd` into
`OrderChain P`, comparability-preserving pushforwards `mapChain`, alternating cochains `IsAlt`, and
the coboundary operator preserving strict alternation. All results are proved under standard Lean
axioms.

## Main declarations

* `SmithChain.ComparableChain`, `SmithChain.ComparableChain.face`,
  `SmithChain.ComparableChain.perm`, `SmithChain.ComparableChain.const`: pairwise comparable
  `(k + 1)`-tuples with face, permutation, and constant constructors.
* `SmithChain.cSmul`, `SmithChain.cUnit`, `SmithChain.chainLift`, `SmithChain.chainHom_ext`,
  `SmithChain.chainLift_cSmul`: equivariant `ZMod p`-linear extension from basis chains.
* `SmithChain.boundary`, `SmithChain.boundary_cSmul`, `SmithChain.boundary_boundary`,
  `SmithChain.aug_boundary_zero`: simplicial boundary operator and augmentation vanishing.
* `SmithChain.coneWithSign`, `SmithChain.coneWithSign_zero`, `SmithChain.coneWithSign_succ`:
  cone operator contracting cycles supported below a vertex.
* `SmithChain.barycenter`, `SmithChain.sd`, `SmithChain.sd_cSmul`, `SmithChain.boundary_sd`:
  equivariant barycentric subdivision chain map into `OrderChain P`.
* `SmithChain.mapChain`, `SmithChain.mapChain_cSmul`, `SmithChain.boundary_mapChain`: induced
  chain map for comparability-preserving poset maps.
* `SmithChain.IsAlt`, `SmithChain.coboundary`, `SmithChain.chainLift_coboundary`,
  `SmithChain.isAlt_coboundary`: alternating cochains and alternation-preserving coboundary.
-/

public section

universe u v

namespace SmithChain

private lemma addMonoidHom_zmod_smul' {p : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] [Module (ZMod p) A] [Module (ZMod p) B] (f : A →+ B) (r : ZMod p)
    (a : A) : f (r • a) = r • f a := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod p)]

/-! ### Pairwise comparable tuples and `ZMod p`-chain basis -/

/-- A pairwise comparable `(k + 1)`-tuple of elements in a preordered or ordered type `P`. -/
@[ext]
structure ComparableChain (P : Type u) [LE P] (k : ℕ) where
  /-- Underlying `(k + 1)`-tuple of vertices in `P`. -/
  toFun : Fin (k + 1) → P
  /-- Pairwise comparability of all vertices in the tuple. -/
  comp : ∀ i j, toFun i ≤ toFun j ∨ toFun j ≤ toFun i

/-- Decidable equality on `ComparableChain P k`. -/
instance instDecidableEqComparableChain (P : Type u) [LE P] [DecidableEq P] (k : ℕ) :
    DecidableEq (ComparableChain P k) :=
  fun a b ↦ decidable_of_iff (a.toFun = b.toFun)
    ⟨ComparableChain.ext, congrArg ComparableChain.toFun⟩

/-- Finiteness instance on `ComparableChain P k` for finite `P`. -/
noncomputable instance instFintypeComparableChain (P : Type u) [LE P] [Fintype P] (k : ℕ) :
    Fintype (ComparableChain P k) := by
  classical
  exact Fintype.ofEquiv
    { t : Fin (k + 1) → P // ∀ i j, t i ≤ t j ∨ t j ≤ t i }
    ⟨fun t ↦ ⟨t.1, t.2⟩, fun t ↦ ⟨t.toFun, t.comp⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Induced order-preserving `G`-action on `ComparableChain P k`. -/
instance instMulActionComparableChain (G : Type*) (P : Type u) [Monoid G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (k : ℕ) : MulAction G (ComparableChain P k) where
  smul g t := ⟨fun i ↦ g • t.toFun i, fun i j ↦
    (t.comp i j).imp (CovariantClass.elim g) (CovariantClass.elim g)⟩
  one_smul _ := ComparableChain.ext (by ext; exact one_smul _ _)
  mul_smul g₁ g₂ _ := ComparableChain.ext (by ext; exact mul_smul g₁ g₂ _)

/-- Group action evaluation on `ComparableChain`. -/
@[simp]
theorem ComparableChain.smul_toFun {G : Type*} {P : Type u} [Monoid G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {k : ℕ} (g : G) (t : ComparableChain P k)
    (i : Fin (k + 1)) : (g • t).toFun i = g • t.toFun i :=
  rfl

/-- The `j`-th codimension-one face of a comparable `(k + 2)`-tuple. -/
def ComparableChain.face {P : Type u} [LE P] {k : ℕ} (t : ComparableChain P (k + 1))
    (j : Fin (k + 2)) : ComparableChain P k :=
  ⟨t.toFun ∘ j.succAbove, fun _ _ ↦ t.comp _ _⟩

/-- Coordinate evaluation of `ComparableChain.face`. -/
@[simp]
theorem ComparableChain.face_toFun {P : Type u} [LE P] {k : ℕ} (t : ComparableChain P (k + 1))
    (j : Fin (k + 2)) (i : Fin (k + 1)) : (t.face j).toFun i = t.toFun (j.succAbove i) := by
  simp [ComparableChain.face]

/-- Reindexing a comparable `(k + 1)`-tuple along a permutation `ρ`. -/
def ComparableChain.perm {P : Type u} [LE P] {k : ℕ} (t : ComparableChain P k)
    (ρ : Equiv.Perm (Fin (k + 1))) : ComparableChain P k :=
  ⟨t.toFun ∘ ρ, fun _ _ ↦ t.comp _ _⟩

/-- Coordinate evaluation of `ComparableChain.perm`. -/
@[simp]
theorem ComparableChain.perm_toFun {P : Type u} [LE P] {k : ℕ} (t : ComparableChain P k)
    (ρ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) : (t.perm ρ).toFun i = t.toFun (ρ i) := by
  simp [ComparableChain.perm]

/-- Identity permutation acts trivially on `ComparableChain`. -/
@[simp]
theorem ComparableChain.perm_one {P : Type u} [LE P] {k : ℕ} (t : ComparableChain P k) :
    t.perm 1 = t := by
  ext i
  simp

/-- Equivariance of `ComparableChain.perm`. -/
@[simp]
theorem ComparableChain.smul_perm {G : Type*} {P : Type u} [Monoid G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {k : ℕ} (g : G) (t : ComparableChain P k)
    (ρ : Equiv.Perm (Fin (k + 1))) : (g • t).perm ρ = g • t.perm ρ := by
  ext i
  simp

/-- Constant comparable `(k + 1)`-tuple at a vertex `v : P`. -/
def ComparableChain.const {P : Type u} [Preorder P] (v : P) (k : ℕ) :
    ComparableChain P k :=
  ⟨fun _ ↦ v, fun _ _ ↦ Or.inl le_rfl⟩

/-- Coordinate evaluation of `ComparableChain.const`. -/
@[simp]
theorem ComparableChain.const_toFun {P : Type u} [Preorder P] (v : P) (k : ℕ)
    (i : Fin (k + 1)) : (ComparableChain.const v k).toFun i = v := by
  simp [ComparableChain.const]

/-- Equivariance of `ComparableChain.face`. -/
@[simp]
theorem ComparableChain.smul_face {G : Type*} {P : Type u} [Monoid G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {k : ℕ} (g : G) (t : ComparableChain P (k + 1))
    (j : Fin (k + 2)) : (g • t).face j = g • t.face j := by
  ext i
  simp

/-- Left `G`-action on `ZMod p`-valued chains `ComparableChain P k → ZMod p`. -/
def cSmul {G : Type*} {P : Type u} [Group G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {k p : ℕ} (g : G)
    (c : ComparableChain P k → ZMod p) : ComparableChain P k → ZMod p :=
  fun t ↦ c (g⁻¹ • t)

/-- Evaluation of `cSmul`. -/
@[simp]
theorem cSmul_apply {G : Type*} {P : Type u} [Group G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {k p : ℕ} (g : G)
    (c : ComparableChain P k → ZMod p) (t : ComparableChain P k) :
    cSmul g c t = c (g⁻¹ • t) := by
  simp [cSmul]

/-- Additive homomorphism induced by `cSmul g`. -/
def cSmulHom {G : Type*} {P : Type u} [Group G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {k p : ℕ} (g : G) :
    (ComparableChain P k → ZMod p) →+ (ComparableChain P k → ZMod p) :=
  ⟨⟨cSmul g, rfl⟩, fun _ _ ↦ rfl⟩

/-- Evaluation of `cSmulHom`. -/
@[simp]
theorem cSmulHom_apply {G : Type*} {P : Type u} [Group G] [LE P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {k p : ℕ} (g : G)
    (c : ComparableChain P k → ZMod p) : cSmulHom g c = cSmul g c := by
  dsimp only [cSmulHom]
  rfl

/-- Basis `ZMod p`-chain supported on a single tuple `t₀`. -/
def cUnit (p : ℕ) {P : Type u} [LE P] [DecidableEq P] {k : ℕ}
    (t₀ : ComparableChain P k) : ComparableChain P k → ZMod p :=
  fun t ↦ if t = t₀ then 1 else 0

/-- Evaluation of a basis chain `cUnit`. -/
@[simp]
theorem cUnit_apply (p : ℕ) {P : Type u} [LE P] [DecidableEq P] {k : ℕ}
    (t₀ t : ComparableChain P k) : cUnit p t₀ t = if t = t₀ then 1 else 0 := by
  simp [cUnit]

/-- Equivariance of basis chains `cUnit`. -/
@[simp]
theorem cSmul_cUnit {p : ℕ} {G : Type*} {P : Type u} [Group G] [LE P] [DecidableEq P]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] {k : ℕ} (g : G)
    (t₀ : ComparableChain P k) : cSmul g (cUnit p t₀) = cUnit p (g • t₀) := by
  ext t
  simp [show (g⁻¹ • t = t₀) ↔ (t = g • t₀) from
    ⟨fun h ↦ by rw [← h, smul_inv_smul], fun h ↦ by rw [h, inv_smul_smul]⟩]

/-- Canonical `ZMod p`-linear extension of a map on basis tuples `ComparableChain P k`. -/
noncomputable def chainLift (p : ℕ) {P : Type u} [LE P] [Fintype P] {k : ℕ}
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] (f : ComparableChain P k → M) :
    (ComparableChain P k → ZMod p) →+ M where
  toFun c := ∑ t : ComparableChain P k, c t • f t
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]

/-- Formula for `chainLift` on an arbitrary chain. -/
theorem chainLift_apply (p : ℕ) {P : Type u} [LE P] [Fintype P] {k : ℕ}
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] (f : ComparableChain P k → M)
    (c : ComparableChain P k → ZMod p) :
    chainLift p f c = ∑ t : ComparableChain P k, c t • f t := by
  dsimp only [chainLift]
  rfl

/-- Evaluation of `chainLift` on a basis chain `cUnit`. -/
@[simp]
theorem chainLift_cUnit (p : ℕ) {P : Type u} [LE P] [Fintype P] [DecidableEq P] {k : ℕ}
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] (f : ComparableChain P k → M)
    (t₀ : ComparableChain P k) : chainLift p f (cUnit p t₀) = f t₀ := by
  dsimp only [chainLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single t₀ (fun _ _ hne ↦ by simp [hne])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  simp

/-- Basis expansion of a chain as a finite sum over `cUnit`. -/
theorem chain_eq_sum_cUnit (p : ℕ) {P : Type u} [LE P] [Fintype P] [DecidableEq P] {k : ℕ}
    (c : ComparableChain P k → ZMod p) :
    c = ∑ t : ComparableChain P k, c t • cUnit p t := by
  ext
  simp [Finset.sum_apply, mul_ite]

/-- Extensionality for `ZMod p`-linear chain homomorphisms on `ComparableChain P k → ZMod p`. -/
theorem chainHom_ext (p : ℕ) [Fact p.Prime] {P : Type u} [LE P] [Finite P] [DecidableEq P]
    {k : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {f g : (ComparableChain P k → ZMod p) →+ M} (h : ∀ t, f (cUnit p t) = g (cUnit p t)) (c) :
    f c = g c := by
  let _ := Fintype.ofFinite P
  rw [chain_eq_sum_cUnit p c, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [addMonoidHom_zmod_smul', addMonoidHom_zmod_smul', h t]

/-- Equivariance criterion for `chainLift` valued in chains on another `G`-poset `Q`. -/
theorem chainLift_cSmul {p : ℕ} [Fact p.Prime] {G : Type*} {P : Type u} {Q : Type v} [Group G]
    [LE P] [Fintype P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    [LE Q] [MulAction G Q] [CovariantClass G Q (· • ·) (· ≤ ·)] {k l : ℕ}
    (f : ComparableChain P k → ComparableChain Q l → ZMod p)
    (hf : ∀ (g : G) t, f (g • t) = cSmul g (f t)) (g : G)
    (c : ComparableChain P k → ZMod p) :
    chainLift p f (cSmul g c) = cSmul g (chainLift p f c) := by
  let _ := Classical.decEq P
  exact chainHom_ext (f := (chainLift p f).comp (cSmulHom g))
    (g := (cSmulHom g).comp (chainLift p f)) p
    (fun t ↦ by simp [cSmulHom_apply, chainLift_cUnit, hf g t]) c

/-! ### Boundary operator, cones, barycentric subdivision, and pushforward -/

private lemma val_succAbove_eq {n : ℕ} (q : Fin (n + 1)) (i : Fin n) :
    (q.succAbove i).val = if i.val < q.val then i.val else i.val + 1 := by
  by_cases h : i.val < q.val
  · rw [Fin.succAbove_of_castSucc_lt q i h]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc q i (Fin.le_def.mpr (not_lt.mp h))]; simp [h]

private lemma val_predAbove_eq {n : ℕ} (q : Fin n) (i : Fin (n + 1)) :
    (q.predAbove i).val = if q.val < i.val then i.val - 1 else i.val := by
  by_cases h : q.val < i.val
  · rw [Fin.predAbove_of_castSucc_lt q i h]; simp [h]
  · rw [Fin.predAbove_of_le_castSucc q i (Fin.le_def.mpr (not_lt.mp h))]; simp [h]

/-- Alternating simplicial boundary operator on `ZMod p`-chains of comparable tuples. -/
noncomputable def boundary (p : ℕ) {P : Type u} [LE P] [Fintype P] [DecidableEq P]
    (k : ℕ) : (ComparableChain P (k + 1) → ZMod p) →+ (ComparableChain P k → ZMod p) :=
  chainLift p fun t ↦ ∑ j : Fin (k + 2), (-1 : ZMod p) ^ j.val • cUnit p (t.face j)

/-- Group equivariance of `boundary`. -/
theorem boundary_cSmul {p : ℕ} [Fact p.Prime] {G : Type*} {P : Type u} [Group G] [LE P]
    [Fintype P] [DecidableEq P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    (k : ℕ) (g : G) (c : ComparableChain P (k + 1) → ZMod p) :
    boundary p k (cSmul g c) = cSmul g (boundary p k c) :=
  chainLift_cSmul _ (fun g' t ↦ by
    change _ = cSmulHom g' (∑ j : Fin (k + 2), (-1 : ZMod p) ^ j.val • cUnit p (t.face j))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [addMonoidHom_zmod_smul', ComparableChain.smul_face, ← cSmul_cUnit]; rfl) g c

/-- Nilpotency `∂ ∘ ∂ = 0` of `ComparableChain` boundaries. -/
theorem boundary_boundary {p : ℕ} [Fact p.Prime] {P : Type u} [LE P] [Fintype P] [DecidableEq P]
    (k : ℕ) (c : ComparableChain P (k + 2) → ZMod p) :
    boundary p k (boundary p (k + 1) c) = 0 := by
  refine chainHom_ext (f := (boundary p k).comp (boundary p (k + 1))) (g := 0) p (fun t ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
  dsimp only [boundary]
  rw [chainLift_cUnit, map_sum]
  simp_rw [show ∀ j : Fin (k + 3), chainLift p
      (fun s ↦ ∑ i : Fin (k + 2), (-1 : ZMod p) ^ i.val • cUnit p (s.face i))
      ((-1 : ZMod p) ^ j.val • cUnit p (t.face j)) = ∑ i : Fin (k + 2),
        (-1 : ZMod p) ^ (j.val + i.val) • cUnit p ((t.face j).face i) from fun j ↦ by
    rw [addMonoidHom_zmod_smul', chainLift_cUnit, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← pow_add]]
  rw [← Fintype.sum_prod_type']
  let τ : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) :=
    fun q ↦ (q.1.succAbove q.2, q.2.predAbove q.1)
  let term : Fin (k + 3) × Fin (k + 2) → ComparableChain P k → ZMod p :=
    fun q ↦ (-1 : ZMod p) ^ (q.1.val + q.2.val) • cUnit p ((t.face q.1).face q.2)
  let A := Finset.univ.filter fun q : Fin (k + 3) × Fin (k + 2) ↦ q.2.val < q.1.val
  let B := Finset.univ.filter fun q : Fin (k + 3) × Fin (k + 2) ↦ q.1.val ≤ q.2.val
  rw [show (∑ q, term q) = (∑ q ∈ A, term q) + ∑ q ∈ B, term q by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (not_le_of_gt h1) h2)]
      congr 1; ext; simp [lt_or_ge],
    show ∑ q ∈ B, term q = ∑ q ∈ A, -term q from Finset.sum_nbij' τ τ
      (fun q hq ↦ by simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, τ,
        val_succAbove_eq, val_predAbove_eq] at hq ⊢; split_ifs <;> omega)
      (fun q hq ↦ by simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, τ,
        val_succAbove_eq, val_predAbove_eq] at hq ⊢; split_ifs <;> omega)
      (fun _ _ ↦ Prod.ext (Fin.succAbove_succAbove_predAbove _ _)
        (Fin.predAbove_predAbove_succAbove _ _))
      (fun _ _ ↦ Prod.ext (Fin.succAbove_succAbove_predAbove _ _)
        (Fin.predAbove_predAbove_succAbove _ _))
      fun q hq ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hface : ((t.face (τ q).1).face (τ q).2) = (t.face q.1).face q.2 :=
          ComparableChain.ext (funext fun m ↦
            congrArg t.toFun (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 m))
        have hdeg : (τ q).1.val + (τ q).2.val = q.1.val + q.2.val + 1 := by
          simp only [τ, val_succAbove_eq, val_predAbove_eq]; split_ifs <;> omega
        simp only [term, hface, hdeg, pow_succ, mul_neg_one, neg_smul, neg_neg],
    Finset.sum_neg_distrib, add_neg_cancel]

/-- Append a vertex `v₀` above a comparable `k`-tuple bounded above by `v₀`. -/
def coneTuple {P : Type u} [Preorder P] (v₀ : P) {k : ℕ} (t : ComparableChain P k)
    (ht : ∀ i, t.toFun i ≤ v₀) : ComparableChain P (k + 1) :=
  ⟨Fin.snoc t.toFun v₀, fun i j ↦ Fin.lastCases
    (Fin.lastCases (by simp [Fin.snoc_last]) (fun j' ↦ by simp [Fin.snoc_last, ht j']) j)
    (fun i' ↦ Fin.lastCases (by simp [Fin.snoc_last, ht i'])
      (fun j' ↦ by simp only [Fin.snoc_castSucc]; exact t.comp i' j') j) i⟩

/-- Coordinate of `coneTuple` at `Fin.last`. -/
@[simp]
theorem coneTuple_last {P : Type u} [Preorder P] (v₀ : P) {k : ℕ} (t : ComparableChain P k)
    (ht : ∀ i, t.toFun i ≤ v₀) : (coneTuple v₀ t ht).toFun (Fin.last (k + 1)) = v₀ := by
  simp [coneTuple]

/-- Coordinate of `coneTuple` at `j.castSucc`. -/
@[simp]
theorem coneTuple_castSucc {P : Type u} [Preorder P] (v₀ : P) {k : ℕ} (t : ComparableChain P k)
    (ht : ∀ i, t.toFun i ≤ v₀) (j : Fin (k + 1)) :
    (coneTuple v₀ t ht).toFun j.castSucc = t.toFun j := by
  simp [coneTuple]

/-- Signed cone operator adjoining an upper-bound vertex `v₀` to chains supported below `v₀`. -/
noncomputable def coneWithSign (p : ℕ) {P : Type u} [Preorder P] [Fintype P] [DecidableEq P]
    (k : ℕ) (v₀ : P) :
    (ComparableChain P k → ZMod p) →+ (ComparableChain P (k + 1) → ZMod p) :=
  chainLift p fun t ↦ by
    classical exact if ht : ∀ i, t.toFun i ≤ v₀ then
      (-1 : ZMod p) ^ (k + 1) • cUnit p (coneTuple v₀ t ht) else 0

/-- Evaluation of `coneWithSign` on a basis chain `cUnit`. -/
theorem coneWithSign_cUnit (p : ℕ) {P : Type u} [Preorder P] [Fintype P] [DecidableEq P]
    (k : ℕ) (v₀ : P) (t : ComparableChain P k) : coneWithSign p k v₀ (cUnit p t) = by
      classical exact if ht : ∀ i, t.toFun i ≤ v₀ then
        (-1 : ZMod p) ^ (k + 1) • cUnit p (coneTuple v₀ t ht) else 0 := by
  classical
  dsimp only [coneWithSign]
  rw [chainLift_cUnit]

/-- Support characterization for `coneWithSign`. -/
theorem coneWithSign_support (p : ℕ) {P : Type u} [Preorder P] [Fintype P] [DecidableEq P]
    (k : ℕ) (v₀ : P) (c : ComparableChain P k → ZMod p) {t : ComparableChain P (k + 1)}
    (ht : coneWithSign p k v₀ c t ≠ 0) :
    ∃ s, c s ≠ 0 ∧ ∃ (hs : ∀ j, s.toFun j ≤ v₀), t = coneTuple v₀ s hs := by
  classical
  dsimp only [coneWithSign, chainLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at ht
  rw [Finset.sum_apply] at ht
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  by_cases hlt : ∀ j, s.toFun j ≤ v₀
  · have hcs : c s ≠ 0 := fun h0 ↦ by simp [h0] at hs
    have hteq : t = coneTuple v₀ s hlt := by
      by_contra hne
      simp [hlt, hne] at hs
    exact ⟨s, hcs, hlt, hteq⟩
  · simp [hlt] at hs

/-- Contracting an augmented `0`-cycle supported below `v₀` along `coneWithSign`. -/
theorem coneWithSign_zero {p : ℕ} [Fact p.Prime] {P : Type u} [Preorder P] [Fintype P]
    [DecidableEq P] (v₀ : P) (c : ComparableChain P 0 → ZMod p)
    (hsupp : ∀ t, c t ≠ 0 → t.toFun 0 ≤ v₀) (haug : ∑ t, c t = 0) :
    boundary p 0 (coneWithSign p 0 v₀ c) = c := by
  have hterm : ∀ t, c t • boundary p 0 (coneWithSign p 0 v₀ (cUnit p t)) =
      c t • cUnit p t - c t • cUnit p (ComparableChain.const v₀ 0) := fun t ↦ by
    by_cases hct : c t = 0
    · simp [hct]
    · have ht : ∀ i : Fin 1, t.toFun i ≤ v₀ := fun i ↦ Fin.eq_zero i ▸ hsupp t hct
      rw [coneWithSign_cUnit, dite_eq_left ht, addMonoidHom_zmod_smul']
      dsimp only [boundary]
      rw [chainLift_cUnit, Fin.sum_univ_two,
        show (coneTuple v₀ t ht).face 0 = ComparableChain.const v₀ 0 from
          ComparableChain.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl),
        show (coneTuple v₀ t ht).face 1 = t from
          ComparableChain.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)]
      simp [pow_one, add_comm, sub_eq_add_neg]
  rw [chain_eq_sum_cUnit p c, map_sum, map_sum]
  simp_rw [addMonoidHom_zmod_smul', hterm, Finset.sum_sub_distrib,
    show (∑ t : ComparableChain P 0, c t • cUnit p (ComparableChain.const v₀ 0)) =
      (∑ t, c t) • cUnit p (ComparableChain.const v₀ 0) by
        ext; simp [Finset.sum_apply, smul_eq_mul],
    haug, zero_smul, sub_zero]

/-- Contracting a `(k + 1)`-cycle supported below `v₀` along `coneWithSign`. -/
theorem coneWithSign_succ {p : ℕ} [Fact p.Prime] {P : Type u} [Preorder P] [Fintype P]
    [DecidableEq P] (k : ℕ) (v₀ : P) (c : ComparableChain P (k + 1) → ZMod p)
    (hsupp : ∀ t, c t ≠ 0 → ∀ i, t.toFun i ≤ v₀) (hcyc : boundary p k c = 0) :
    boundary p (k + 1) (coneWithSign p (k + 1) v₀ c) = c := by
  have h1 : ∀ t, c t • boundary p (k + 1) (coneWithSign p (k + 1) v₀ (cUnit p t)) =
      c t • (-coneWithSign p k v₀ (boundary p k (cUnit p t)) + cUnit p t) := fun t ↦ by
    by_cases hct : c t = 0
    · simp [hct]
    · have ht : ∀ i, t.toFun i ≤ v₀ := hsupp t hct
      rw [coneWithSign_cUnit, dite_eq_left ht, addMonoidHom_zmod_smul']
      conv_lhs => dsimp only [boundary]; rw [chainLift_cUnit, Fin.sum_univ_castSucc]
      conv_rhs => dsimp only [boundary]; rw [chainLift_cUnit, map_sum]
      rw [show (coneTuple v₀ t ht).face (Fin.last (k + 2)) = t from
        ComparableChain.ext <| funext fun i ↦ by
          change Fin.snoc (α := fun _ ↦ P) t.toFun v₀ ((Fin.last (k + 2)).succAbove i) = _
          rw [Fin.succAbove_last_apply, Fin.snoc_castSucc]]
      simp_rw [show ∀ j : Fin (k + 2),
          (coneTuple v₀ t ht).face j.castSucc = coneTuple v₀ (t.face j) (fun i ↦ ht _) from
            fun j ↦ ComparableChain.ext <| funext fun i ↦ Fin.lastCases (by
              change Fin.snoc (α := fun _ ↦ P) t.toFun v₀ (j.castSucc.succAbove _) =
                Fin.snoc (α := fun _ ↦ P) (t.toFun ∘ j.succAbove) v₀ _
              rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j), Fin.snoc_last,
                Fin.snoc_last]) (fun i' ↦ by
              change Fin.snoc (α := fun _ ↦ P) t.toFun v₀ (j.castSucc.succAbove i'.castSucc) =
                Fin.snoc (α := fun _ ↦ P) (t.toFun ∘ j.succAbove) v₀ i'.castSucc
              rw [show j.castSucc.succAbove i'.castSucc = (j.succAbove i').castSucc by
                ext; simp [val_succAbove_eq], Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl) i,
        addMonoidHom_zmod_smul', coneWithSign_cUnit]
      refine congrArg (c t • ·) ?_
      rw [smul_add]
      refine congrArg₂ (· + ·) ?_ (by rw [smul_smul, Fin.val_last, ← pow_add, ← two_mul,
        show (-1 : ZMod p) ^ (2 * (k + 2)) = 1 by rw [pow_mul]; norm_num, one_smul])
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfj : ∀ i, (t.face j).toFun i ≤ v₀ := fun i ↦ ht _
      have hdif : (by classical exact if ht' : ∀ i, (t.face j).toFun i ≤ v₀ then
          (-1 : ZMod p) ^ (k + 1) • cUnit p (coneTuple v₀ (t.face j) ht') else 0) =
          (-1 : ZMod p) ^ (k + 1) • cUnit p (coneTuple v₀ (t.face j) hfj) :=
        by classical exact dite_eq_left hfj
      rw [hdif, smul_smul, smul_smul, Fin.val_castSucc, ← neg_smul, pow_succ _ (k + 1),
        mul_neg_one, neg_mul, mul_comm, neg_smul]
  rw [chain_eq_sum_cUnit p c, map_sum, map_sum]
  simp_rw [addMonoidHom_zmod_smul', h1, smul_add, Finset.sum_add_distrib]
  have hbc : ∑ t, c t • boundary p k (cUnit p t) = 0 := by
    simp_rw [← addMonoidHom_zmod_smul' (boundary p k), ← map_sum, ← chain_eq_sum_cUnit p c, hcyc]
  rw [show (∑ t, c t • -coneWithSign p k v₀ (boundary p k (cUnit p t))) = 0 by
    simp_rw [show ∀ t, c t • -coneWithSign p k v₀ (boundary p k (cUnit p t)) =
      -coneWithSign p k v₀ (c t • boundary p k (cUnit p t)) from
        fun t ↦ by rw [smul_neg, addMonoidHom_zmod_smul'],
      Finset.sum_neg_distrib, ← map_sum, hbc, map_zero, neg_zero], zero_add]

/-- Every `0`-boundary has vanishing augmentation sum. -/
theorem aug_boundary_zero {p : ℕ} [Fact p.Prime] {P : Type u} [LE P] [Fintype P] [DecidableEq P]
    (c : ComparableChain P 1 → ZMod p) : ∑ s, boundary p 0 c s = 0 := by
  have hsum_cUnit : ∀ u : ComparableChain P 0, ∑ s, cUnit p u s = 1 := fun u ↦ by
    rw [Finset.sum_eq_single u] <;> simp
  have h1 : ∀ t : ComparableChain P 1, ∑ s, boundary p 0 (cUnit p t) s = 0 := fun t ↦ by
    dsimp only [boundary]
    rw [chainLift_cUnit, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      hsum_cUnit, add_neg_cancel]
  rw [chain_eq_sum_cUnit p c, map_sum]
  simp_rw [addMonoidHom_zmod_smul', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h1, mul_zero, Finset.sum_const_zero]

/-- Barycenter of a comparable tuple `t : ComparableChain P k` as a vertex in `OrderChain P`. -/
def barycenter {P : Type u} [PartialOrder P] [DecidableEq P] {k : ℕ}
    (t : ComparableChain P k) : OrderChain P :=
  ⟨Finset.univ.image t.toFun, Finset.univ_nonempty.image _, fun _ hx _ hy _ ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
    exact t.comp i j⟩

/-- Recursive barycentric subdivision image of a basis tuple `t : ComparableChain P k`. -/
noncomputable def sdGen (p : ℕ) {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] :
    (k : ℕ) → ComparableChain P k → (ComparableChain (OrderChain P) k → ZMod p)
  | 0, t => cUnit p (ComparableChain.const (barycenter t) 0)
  | k + 1, t =>
      coneWithSign p k (barycenter t) (chainLift p (sdGen p k) (boundary p k (cUnit p t)))

/-- Barycentric subdivision chain map `ComparableChain P k → ComparableChain (OrderChain P) k`. -/
noncomputable def sd (p : ℕ) {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] (k : ℕ) :
    (ComparableChain P k → ZMod p) →+ (ComparableChain (OrderChain P) k → ZMod p) :=
  chainLift p (sdGen p k)

private lemma sdGen_supp {p : ℕ} {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] :
    ∀ (k : ℕ) (t : ComparableChain P k) (s : ComparableChain (OrderChain P) k),
      sdGen p k t s ≠ 0 → ∀ i, s.toFun i ≤ barycenter t
  | 0, t, s, hs, _ => by
      dsimp only [sdGen, cUnit] at hs
      split_ifs at hs with heq
      exacts [by subst heq; exact le_rfl, False.elim (hs rfl)]
  | k + 1, t, s, hs, i => by
      dsimp only [sdGen, coneWithSign, chainLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hs
      rw [Finset.sum_apply] at hs
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      by_cases hlt : ∀ j, u.toFun j ≤ barycenter t
      · have hu' : (chainLift p (sdGen p k) (boundary p k (cUnit p t)) u •
            ((-1 : ZMod p) ^ (k + 1) • cUnit p (coneTuple (barycenter t) u hlt))) s ≠ 0 := by
          change (∑ x, (boundary p k) (cUnit p t) x • sdGen p k x) u * _ ≠ 0
          simpa [hlt] using hu
        have hus : s = coneTuple (barycenter t) u hlt :=
          by_contra fun hne ↦ by simp [hne] at hu'
        subst hus
        refine Fin.lastCases (by simp [coneTuple]) (fun j ↦ ?_) i
        dsimp only [coneTuple]
        rw [Fin.snoc_castSucc]
        exact hlt j
      · rw [dite_eq_right hlt] at hu
        simp at hu

private lemma sdGen_smul {p : ℕ} [Fact p.Prime] {G : Type*} {P : Type u} [Group G] [PartialOrder P]
    [Fintype P] [DecidableEq P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] :
    ∀ (k : ℕ) (g : G) (t : ComparableChain P k), sdGen p k (g • t) = cSmul g (sdGen p k t)
  | 0, g, t => by
      dsimp only [sdGen]
      rw [cSmul_cUnit]
      refine congrArg (cUnit p) <| ComparableChain.ext <| funext fun _ ↦ OrderChain.ext ?_
      change Finset.univ.image (fun i ↦ g • t.toFun i) = (Finset.univ.image t.toFun).image (g • ·)
      rw [Finset.image_image]
      rfl
  | k + 1, g, t => by
      have hb : barycenter (g • t) = g • barycenter t := OrderChain.ext <| by
        change Finset.univ.image (fun i ↦ g • t.toFun i) =
          (Finset.univ.image t.toFun).image (g • ·)
        rw [Finset.image_image]
        rfl
      dsimp only [sdGen]
      rw [← cSmul_cUnit g t, boundary_cSmul, chainLift_cSmul (sdGen p k) (sdGen_smul k) g, hb]
      refine chainHom_ext (f := (coneWithSign p k (g • barycenter t)).comp (cSmulHom g))
        (g := (cSmulHom g).comp (coneWithSign p k (barycenter t))) p (fun u ↦ ?_) _
      simp only [AddMonoidHom.comp_apply, cSmulHom_apply, cSmul_cUnit]
      classical
      by_cases hu : ∀ i, u.toFun i ≤ barycenter t
      · have hgu : ∀ i, (g • u).toFun i ≤ g • barycenter t := fun i ↦ by
          have := @CovariantClass.elim G (OrderChain P) (· • ·) (· ≤ ·) _ g _ _ (hu i)
          exact this
        rw [coneWithSign_cUnit, coneWithSign_cUnit, dite_eq_left hgu, dite_eq_left hu,
          show cSmul g ((-1 : ZMod p) ^ (k + 1) • cUnit p (coneTuple (barycenter t) u hu)) =
            (-1 : ZMod p) ^ (k + 1) • cUnit p (g • coneTuple (barycenter t) u hu) by
              rw [show cSmul g ((-1 : ZMod p) ^ (k + 1) •
                  cUnit p (coneTuple (barycenter t) u hu)) =
                (-1 : ZMod p) ^ (k + 1) • cSmul g (cUnit p (coneTuple (barycenter t) u hu)) from
                funext fun _ ↦ rfl, cSmul_cUnit]]
        congr 2
        refine ComparableChain.ext <| funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
        · change Fin.snoc (α := fun _ ↦ OrderChain P) (g • u).toFun (g • barycenter t)
            (Fin.last _) = g • Fin.snoc (α := fun _ ↦ OrderChain P) u.toFun (barycenter t)
            (Fin.last _)
          simp only [Fin.snoc_last]
        · change Fin.snoc (α := fun _ ↦ OrderChain P) (g • u).toFun (g • barycenter t)
            j.castSucc = g • Fin.snoc (α := fun _ ↦ OrderChain P) u.toFun (barycenter t)
            j.castSucc
          simp only [Fin.snoc_castSucc]
          rfl
      · have hgu : ¬ ∀ i, (g • u).toFun i ≤ g • barycenter t := fun h ↦ hu fun i ↦ by
          have hsm := @CovariantClass.elim G (OrderChain P) (· • ·) (· ≤ ·) _ g⁻¹ _ _ (h i)
          change g⁻¹ • (g • u).toFun i ≤ g⁻¹ • (g • barycenter t) at hsm
          rw [ComparableChain.smul_toFun, inv_smul_smul, inv_smul_smul] at hsm
          exact hsm
        rw [coneWithSign_cUnit, coneWithSign_cUnit, dite_eq_right hgu, dite_eq_right hu]
        rfl

private lemma sdGen_boundary_supp {p : ℕ} {P : Type u} [PartialOrder P]
    [Fintype P] [DecidableEq P] (k : ℕ) (t : ComparableChain P (k + 1))
    (s : ComparableChain (OrderChain P) k)
    (hs : chainLift p (sdGen p k) (boundary p k (cUnit p t)) s ≠ 0) (i : Fin (k + 1)) :
    s.toFun i ≤ barycenter t := by
  dsimp only [chainLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hs
  rw [Finset.sum_apply] at hs
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hbu : boundary p k (cUnit p t) u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  dsimp only [boundary] at hbu
  rw [chainLift_cUnit, Finset.sum_apply] at hbu
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbu
  have hu_eq : u = t.face j := by_contra fun hne ↦ by simp [hne] at hj
  subst hu_eq
  have hsd_nz : sdGen p k (t.face j) s ≠ 0 := fun h0 ↦ by
    change (boundary p k (cUnit p t) (t.face j) * sdGen p k (t.face j) s) ≠ 0 at hu
    simp [h0] at hu
  refine (sdGen_supp k (t.face j) s hsd_nz i).trans fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  exact Finset.mem_image.mpr ⟨j.succAbove a, Finset.mem_univ _, rfl⟩

/-- Equivariance of the barycentric subdivision chain map `sd`. -/
theorem sd_cSmul {p : ℕ} [Fact p.Prime] {G : Type*} {P : Type u} [Group G] [PartialOrder P]
    [Fintype P] [DecidableEq P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    (k : ℕ) (g : G) (c : ComparableChain P k → ZMod p) :
    sd p k (cSmul g c) = cSmul g (sd p k c) :=
  chainLift_cSmul (sdGen p k) (sdGen_smul k) g c

/-- Evaluation of `sd p 0` on a basis `0`-chain `cUnit p t`. -/
@[simp]
theorem sd_zero_cUnit (p : ℕ) {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    (t : ComparableChain P 0) :
    sd p 0 (cUnit p t) = cUnit p (ComparableChain.const (barycenter t) 0) := by
  dsimp only [sd]
  rw [chainLift_cUnit]
  rfl

/-- Chain-map property `∂ ∘ sd = sd ∘ ∂`. -/
theorem boundary_sd {p : ℕ} [Fact p.Prime] {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] : ∀ (k : ℕ) (c : ComparableChain P (k + 1) → ZMod p),
      boundary p k (sd p (k + 1) c) = sd p k (boundary p k c)
  | 0, c => chainHom_ext (f := (boundary p 0).comp (sd p 1))
      (g := (sd p 0).comp (boundary p 0)) p (fun t ↦ by
        simp only [AddMonoidHom.comp_apply, sd, chainLift_cUnit]
        dsimp only [sdGen]
        refine coneWithSign_zero _ _ (fun s hs ↦ sdGen_boundary_supp 0 t s hs 0) ?_
        calc ∑ s, chainLift p (sdGen p 0) (boundary p 0 (cUnit p t)) s
            = ∑ u, boundary p 0 (cUnit p t) u * ∑ s, sdGen p 0 u s := by
              simp only [chainLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 0 := by
              simp_rw [show ∀ u : ComparableChain P 0, ∑ s, sdGen p 0 u s = 1 from
                  fun _ ↦ by simp [sdGen], mul_one]
              exact aug_boundary_zero (cUnit p t)) c
  | k + 1, c => chainHom_ext (f := (boundary p (k + 1)).comp (sd p (k + 2)))
      (g := (sd p (k + 1)).comp (boundary p (k + 1))) p (fun t ↦ by
        simp only [AddMonoidHom.comp_apply, sd, chainLift_cUnit]
        dsimp only [sdGen]
        refine coneWithSign_succ k _ _ (sdGen_boundary_supp (k + 1) t) ?_
        change boundary p k (sd p (k + 1) (boundary p (k + 1) (cUnit p t))) = 0
        rw [boundary_sd k, boundary_boundary, map_zero]) c

/-- Pushforward chain map induced by a comparability-preserving map `Φ : P → Q`. -/
noncomputable def mapChain (p : ℕ) {P : Type u} {Q : Type v} [LE P] [Fintype P]
    [LE Q] [DecidableEq Q] (Φ : P → Q)
    (hΦ : ∀ ⦃u v : P⦄, u ≤ v ∨ v ≤ u → Φ u ≤ Φ v ∨ Φ v ≤ Φ u) (k : ℕ) :
    (ComparableChain P k → ZMod p) →+ (ComparableChain Q k → ZMod p) :=
  chainLift p fun t ↦ cUnit p ⟨Φ ∘ t.toFun, fun i j ↦ hΦ (t.comp i j)⟩

/-- Evaluation of `mapChain` on a basis chain `cUnit`. -/
@[simp]
theorem mapChain_cUnit (p : ℕ) {P : Type u} {Q : Type v} [LE P] [Fintype P] [DecidableEq P]
    [LE Q] [DecidableEq Q] (Φ : P → Q)
    (hΦ : ∀ ⦃u v : P⦄, u ≤ v ∨ v ≤ u → Φ u ≤ Φ v ∨ Φ v ≤ Φ u) (k : ℕ)
    (t : ComparableChain P k) :
    mapChain p Φ hΦ k (cUnit p t) = cUnit p ⟨Φ ∘ t.toFun, fun i j ↦ hΦ (t.comp i j)⟩ := by
  dsimp only [mapChain]
  exact chainLift_cUnit p _ t

/-- Equivariance of `mapChain` for `G`-equivariant comparability-preserving maps. -/
theorem mapChain_cSmul {p : ℕ} [Fact p.Prime] {G : Type*} {P : Type u} {Q : Type v} [Group G]
    [LE P] [Fintype P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    [LE Q] [DecidableEq Q] [MulAction G Q] [CovariantClass G Q (· • ·) (· ≤ ·)]
    (Φ : P → Q) (hΦ_smul : ∀ (g : G) (u : P), Φ (g • u) = g • Φ u)
    (hΦ : ∀ ⦃u v : P⦄, u ≤ v ∨ v ≤ u → Φ u ≤ Φ v ∨ Φ v ≤ Φ u) (k : ℕ) (g : G)
    (c : ComparableChain P k → ZMod p) :
    mapChain p Φ hΦ k (cSmul g c) = cSmul g (mapChain p Φ hΦ k c) := by
  let _ := Classical.decEq P
  exact chainLift_cSmul _ (fun g' t ↦ by
    rw [cSmul_cUnit]
    exact congrArg _ (ComparableChain.ext <| funext fun i ↦
      show Φ (g' • t.toFun i) = g' • Φ (t.toFun i) from hΦ_smul g' (t.toFun i))) g c

/-- Chain-map property `∂ ∘ mapChain Φ = mapChain Φ ∘ ∂`. -/
theorem boundary_mapChain {p : ℕ} [Fact p.Prime] {P : Type u} {Q : Type v} [LE P] [Fintype P]
    [DecidableEq P] [LE Q] [Fintype Q] [DecidableEq Q] (Φ : P → Q)
    (hΦ : ∀ ⦃u v : P⦄, u ≤ v ∨ v ≤ u → Φ u ≤ Φ v ∨ Φ v ≤ Φ u) (k : ℕ)
    (c : ComparableChain P (k + 1) → ZMod p) :
    boundary p k (mapChain p Φ hΦ (k + 1) c) = mapChain p Φ hΦ k (boundary p k c) :=
  chainHom_ext (f := (boundary p k).comp (mapChain p Φ hΦ (k + 1)))
    (g := (mapChain p Φ hΦ k).comp (boundary p k)) p (fun t ↦ by
      simp only [AddMonoidHom.comp_apply, mapChain, boundary, chainLift_cUnit, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [addMonoidHom_zmod_smul', chainLift_cUnit]; rfl) c

/-! ### Alternating cochains and coboundary -/

/-- A cochain `f : ComparableChain P k → M` is strictly alternating if it vanishes on repeated
tuples and transforms by `Equiv.Perm.sign ρ` under vertex permutations. -/
def IsAlt {P : Type u} [LE P] {k : ℕ} {M : Type*} [AddCommGroup M]
    (f : ComparableChain P k → M) : Prop :=
  (∀ t, ¬ Function.Injective t.toFun → f t = 0) ∧
    (∀ t (ρ : Equiv.Perm (Fin (k + 1))), f (t.perm ρ) = (Equiv.Perm.sign ρ : ℤ) • f t)

/-- Unfolding characterization of `IsAlt`. -/
theorem isAlt_iff {P : Type u} [LE P] {k : ℕ} {M : Type*} [AddCommGroup M]
    (f : ComparableChain P k → M) :
    IsAlt f ↔ (∀ t, ¬ Function.Injective t.toFun → f t = 0) ∧
      (∀ t (ρ : Equiv.Perm (Fin (k + 1))), f (t.perm ρ) = (Equiv.Perm.sign ρ : ℤ) • f t) := by
  simp [IsAlt]

/-- Vanishing of an alternating cochain on non-injective tuples. -/
theorem IsAlt.map_not_injective {P : Type u} [LE P] {k : ℕ} {M : Type*} [AddCommGroup M]
    {f : ComparableChain P k → M} (hf : IsAlt f) (t : ComparableChain P k)
    (ht : ¬ Function.Injective t.toFun) : f t = 0 :=
  ((isAlt_iff f).mp hf).1 t ht

/-- Equivariance under vertex permutations for an alternating cochain. -/
theorem IsAlt.map_perm {P : Type u} [LE P] {k : ℕ} {M : Type*} [AddCommGroup M]
    {f : ComparableChain P k → M} (hf : IsAlt f) (t : ComparableChain P k)
    (ρ : Equiv.Perm (Fin (k + 1))) : f (t.perm ρ) = (Equiv.Perm.sign ρ : ℤ) • f t :=
  ((isAlt_iff f).mp hf).2 t ρ

/-- Simplicial coboundary operator on `ComparableChain` cochains. -/
def coboundary (p : ℕ) {P : Type u} [LE P] {k : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (f : ComparableChain P k → M) : ComparableChain P (k + 1) → M :=
  fun t ↦ ∑ j : Fin (k + 2), (-1 : ZMod p) ^ j.val • f (t.face j)

/-- Evaluation formula for `coboundary`. -/
theorem coboundary_apply (p : ℕ) {P : Type u} [LE P] {k : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (f : ComparableChain P k → M) (t : ComparableChain P (k + 1)) :
    coboundary p f t = ∑ j : Fin (k + 2), (-1 : ZMod p) ^ j.val • f (t.face j) := by
  simp [coboundary]

/-- Adjointness `chainLift p (coboundary p f) c = chainLift p f (boundary p k c)`. -/
theorem chainLift_coboundary (p : ℕ) [Fact p.Prime] {P : Type u} [LE P] [Fintype P] [DecidableEq P]
    {k : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (f : ComparableChain P k → M) (c : ComparableChain P (k + 1) → ZMod p) :
    chainLift p (coboundary p f) c = chainLift p f (boundary p k c) := by
  change chainLift p (coboundary p f) c = (chainLift p f).comp (boundary p k) c
  refine chainHom_ext p (fun t ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, chainLift_cUnit, coboundary, boundary, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [addMonoidHom_zmod_smul', chainLift_cUnit]

private lemma exists_succAbove_eq {n : ℕ} {j x : Fin (n + 1)} (h : x ≠ j) :
    ∃ i : Fin n, j.succAbove i = x := by
  by_cases hx : x.val < j.val
  · exact ⟨⟨x.val, by omega⟩, Fin.ext (by simp [val_succAbove_eq, hx])⟩
  · have hgt : j.val < x.val := lt_of_le_of_ne (not_lt.mp hx) (Fin.val_ne_iff.mpr h).symm
    refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
    have hn : ¬ x.val - 1 < j.val := by omega
    simp [val_succAbove_eq, hn]; omega

private def shiftPerm : ∀ {k : ℕ} (a b : Fin (k + 2)), a.val < b.val → Equiv.Perm (Fin (k + 1))
  | _, a, b, hab => if h : a.val + 1 = b.val then 1 else shiftPerm a ⟨b.val - 1, by omega⟩
      (by dsimp; omega) * Equiv.swap ⟨b.val - 2, by have := b.isLt; omega⟩
      ⟨b.val - 1, by have := b.isLt; omega⟩
termination_by _ a b _ => b.val - a.val

private lemma sign_shiftPerm {k : ℕ} (a b : Fin (k + 2)) (hab : a.val < b.val) :
    (Equiv.Perm.sign (shiftPerm a b hab) : ℤ) = (-1 : ℤ) ^ (b.val - a.val - 1) := by
  rw [shiftPerm]
  split_ifs with h
  · simp [show b.val - a.val - 1 = 0 by omega]
  · have ih := sign_shiftPerm a ⟨b.val - 1, by omega⟩ (by dsimp; omega)
    have hne : (⟨b.val - 2, by have := b.isLt; omega⟩ : Fin (k + 1)) ≠
        ⟨b.val - 1, by have := b.isLt; omega⟩ :=
      fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega
    rw [map_mul, Units.val_mul, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, ih,
      show b.val - a.val - 1 = (b.val - 1 - a.val - 1) + 1 by omega, pow_succ]
termination_by b.val - a.val

private lemma val_shiftPerm : ∀ {k : ℕ} (a b : Fin (k + 2)) (hab : a.val < b.val)
    (j : Fin (k + 1)), (shiftPerm a b hab j).val =
      if j.val < a.val then j.val else if b.val ≤ j.val then j.val
      else if j.val + 1 = b.val then a.val else j.val + 1
  | _, a, b, hab, j => by
      have ha := a.isLt
      have hb := b.isLt
      have hj := j.isLt
      by_cases h : a.val + 1 = b.val
      · have hs : shiftPerm a b hab = 1 := by
          conv_lhs => unfold shiftPerm
          exact dite_eq_left h
        rw [hs, Equiv.Perm.coe_one, id_eq]
        split_ifs <;> omega
      · have hs : shiftPerm a b hab = shiftPerm a ⟨b.val - 1, by omega⟩ (by dsimp; omega) *
            Equiv.swap ⟨b.val - 2, by omega⟩ ⟨b.val - 1, by omega⟩ := by
          conv_lhs => unfold shiftPerm
          exact dite_eq_right h
        rw [hs, Equiv.Perm.mul_apply, val_shiftPerm a ⟨b.val - 1, by omega⟩ (by dsimp; omega)]
        simp only [Equiv.swap_apply_def, Fin.ext_iff]
        split_ifs <;> (try dsimp at *) <;> omega
termination_by _ a b _ _ => b.val - a.val

private lemma succAbove_shiftPerm {k : ℕ} (a b : Fin (k + 2)) (hab : a.val < b.val)
    (i : Fin (k + 1)) : b.succAbove (shiftPerm a b hab i) = Equiv.swap a b (a.succAbove i) := by
  apply Fin.ext
  have hsa := val_succAbove_eq a i
  rw [val_succAbove_eq, val_shiftPerm a b hab i]
  have ha := a.isLt
  have hb := b.isLt
  have hi := i.isLt
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs at hsa ⊢ <;> omega

/-- The coboundary of an alternating cochain is alternating. -/
theorem isAlt_coboundary {p : ℕ} {P : Type u} [LE P] {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] {f : ComparableChain P k → M} (hf : IsAlt f) :
    IsAlt (coboundary p f) := by
  have hpow : ∀ {x y : ℕ}, x < y →
      (-1 : ZMod p) ^ (x + (y - x - 1)) = -(-1 : ZMod p) ^ y := fun {x y} hxy ↦ by
    rw [show x + (y - x - 1) = y - 1 by omega,
      show y = (y - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, pow_succ, mul_neg_one,
      Nat.add_sub_cancel, neg_neg]
  have hneg : ∀ (s : ComparableChain P (k + 1)) (a b : Fin (k + 2)), a.val < b.val →
      coboundary p f (s.perm (Equiv.swap a b)) = -coboundary p f s := fun s a b hab ↦ by
    dsimp only [coboundary]
    rw [(Equiv.sum_comp (Equiv.swap a b) _).symm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hja : j = a
    · subst hja
      rw [Equiv.swap_apply_left]
      have hface : (s.perm (Equiv.swap j b)).face b = (s.face j).perm (shiftPerm j b hab)⁻¹ :=
        ComparableChain.ext <| funext fun i ↦ by
          have hinv := congrArg (Equiv.swap j b)
            (succAbove_shiftPerm j b hab ((shiftPerm j b hab).symm i))
          rw [Equiv.apply_symm_apply, Equiv.swap_apply_self] at hinv
          exact congrArg s.toFun hinv
      rw [hface, hf.2, Equiv.Perm.sign_inv, sign_shiftPerm j b hab,
        ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_pow, Int.cast_neg, Int.cast_one, smul_smul,
        ← pow_add, show b.val + (b.val - j.val - 1) = j.val + 1 + 2 * (b.val - j.val - 1) by omega,
        pow_add, pow_mul, show (-1 : ZMod p) ^ 2 = 1 by norm_num, one_pow, mul_one, pow_succ,
        mul_neg_one, neg_smul]
    · by_cases hjb : j = b
      · subst hjb
        rw [Equiv.swap_apply_right, show (s.perm (Equiv.swap a j)).face a =
              (s.face j).perm (shiftPerm a j hab) from ComparableChain.ext <| funext fun i ↦
                congrArg s.toFun (succAbove_shiftPerm a j hab i).symm,
          hf.2, sign_shiftPerm a j hab, ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_pow,
          Int.cast_neg, Int.cast_one, smul_smul, ← pow_add, hpow hab, neg_smul]
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        obtain ⟨a', ha'⟩ := exists_succAbove_eq (Ne.symm hja)
        obtain ⟨b', hb'⟩ := exists_succAbove_eq (Ne.symm hjb)
        have hne' : a' ≠ b' := fun e ↦ Fin.val_ne_iff.mp hab.ne (by rw [← ha', ← hb', e])
        have hface : (s.perm (Equiv.swap a b)).face j = (s.face j).perm (Equiv.swap a' b') :=
          ComparableChain.ext <| funext fun i ↦ congrArg s.toFun (by
            change Equiv.swap a b (j.succAbove i) = j.succAbove (Equiv.swap a' b' i)
            by_cases hia : i = a'
            · subst hia; rw [ha', Equiv.swap_apply_left, Equiv.swap_apply_left, hb']
            · by_cases hib : i = b'
              · subst hib; rw [hb', Equiv.swap_apply_right, Equiv.swap_apply_right, ha']
              · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne
                  (fun e ↦ hia (j.succAbove_right_injective (e.trans ha'.symm)))
                  (fun e ↦ hib (j.succAbove_right_injective (e.trans hb'.symm)))])
        rw [hface, hf.2, Equiv.Perm.sign_swap hne', Units.val_neg, Units.val_one, neg_one_smul,
          smul_neg]
  have hni_lt : ∀ {t : ComparableChain P (k + 1)} {x y : Fin (k + 2)},
      x.val < y.val → t.toFun x = t.toFun y → coboundary p f t = 0 := fun {t x y} hlt hxy ↦ by
    have hne_xy : x ≠ y := fun e ↦ hlt.ne (congrArg Fin.val e)
    have ha0 : ∀ j : Fin (k + 2), j ≠ x → j ≠ y → f (t.face j) = 0 := fun j hjx hjy ↦ by
      obtain ⟨x', hx'⟩ := exists_succAbove_eq hjx.symm
      obtain ⟨y', hy'⟩ := exists_succAbove_eq hjy.symm
      exact hf.1 (t.face j) fun hinj ↦ hne_xy (hx'.symm.trans ((congrArg j.succAbove
        (hinj (by simp [ComparableChain.face, hx', hy', hxy]))).trans hy'))
    have hface : t.face x = (t.face y).perm (shiftPerm x y hlt) :=
      ComparableChain.ext <| funext fun i ↦ by
        change t.toFun (x.succAbove i) = t.toFun (y.succAbove (shiftPerm x y hlt i))
        rw [succAbove_shiftPerm x y hlt i]
        rcases eq_or_ne (x.succAbove i) y with heq | hne'
        exacts [by rw [heq, Equiv.swap_apply_right, hxy],
          by rw [Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne x i) hne']]
    have hsum : coboundary p f t = (-1 : ZMod p) ^ x.val • f (t.face x) +
        (-1 : ZMod p) ^ y.val • f (t.face y) := by
      dsimp only [coboundary]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_xy.symm, Finset.mem_univ y⟩),
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          rw [ha0 j hj.2.1 hj.1, smul_zero],
        add_zero]
    rw [hsum, hface, hf.2, sign_shiftPerm x y hlt, ← Int.cast_smul_eq_zsmul (ZMod p),
      Int.cast_pow, Int.cast_neg, Int.cast_one, smul_smul, ← pow_add, hpow hlt, neg_smul,
      neg_add_cancel]
  refine ⟨fun t hni ↦ ?_, fun t ρ ↦ ?_⟩
  · simp only [Function.Injective, not_forall] at hni
    obtain ⟨x, y, hxy, hne⟩ := hni
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hne) with hlt | hgt
    exacts [hni_lt hlt hxy, hni_lt hgt hxy.symm]
  · induction ρ using Equiv.Perm.swap_induction_on generalizing t with
    | one => simp [ComparableChain.perm]
    | swap_mul f' a b hab ih =>
        rw [show t.perm (Equiv.swap a b * f') = (t.perm (Equiv.swap a b)).perm f' from rfl,
          ih, map_mul, Units.val_mul, Equiv.Perm.sign_swap hab, Units.val_neg, Units.val_one,
          mul_smul, neg_one_smul]
        rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hab) with hlt | hgt
        exacts [by rw [hneg t a b hlt, smul_neg],
          by rw [Equiv.swap_comm, hneg t b a hgt, smul_neg]]

end SmithChain
