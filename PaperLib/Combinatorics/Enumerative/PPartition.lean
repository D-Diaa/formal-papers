module

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Extension.Linear
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Stanley's Theory of $P$-Partitions and Generating Functions

This module develops R. P. Stanley's enumerative theory of order-reversing $P$-partitions on a
finite partially ordered set $P$, bounded $P$-partition generating polynomials, Jordan–Hölder
relative permutations between linear extensions, and rational bivariate power series identities
over $\mathbb{Z}[X]\llbracket X \rrbracket$.

## Main declarations

- `Order.IsNaturalPPartition`, `Order.isNaturalPPartition_def`,
  `Order.isNaturalPPartition_iff_antitone`, `Order.PPartitionBounded`,
  `Order.PPartitionBounded.weight`, `Order.card_pPartitionBounded_zero`,
  `Order.card_pPartitionBounded_of_isEmpty`: order-reversing (natural) and $m$-bounded
  $P$-partitions.
- `Order.LinExt`, `Order.LinExt.relPerm`, `Order.pPartitionGenPoly`, `Order.linExtMajPoly`:
  linear extensions, relative permutations $\pi \circ \sigma^{-1}$, $U_{P; m}(q)$, and $W_i(q)$.
- `Order.pPartitionGenPoly_eq_sum_qBinom`, `Order.card_pPartitionBounded_eq_sum_choose`: Stanley's
  Gaussian $q$-binomial expansion of $U_{P; m}(q)$ (Proposition 8.2) and its $q = 1$ count.
- `Order.pPartitionQSeries`, `Order.isUnit_qPochhammer_X`,
  `Order.qPochhammer_mul_pPartitionQSeries`, `Order.pPartitionQSeries_eq`, `Order.linExtMajPoly_eq`,
  `Order.pPartitionCountSeries`, `Order.one_sub_X_pow_mul_pPartitionCountSeries`,
  `Order.pPartitionCountSeries_eq`: Stanley's rational generating series identity
  (Proposition 8.3), $\pi$-invariance of $W_i(q)$, and $q = 1$.
- `Order.exists_isNaturalPPartition_and_not_fin_two`, `Order.pPartitionGenPoly_fin`,
  `Order.linExtMajPoly_fin_two_prod_one`, `Order.pPartitionGenPoly_fin_two_prod_one`: witnesses on
  finite chains and the four-element diamond poset.
-/

public section

open scoped Polynomial

namespace Order

/-! ### Order-reversing $P$-partitions and bounded $P$-partitions -/

section PPartitionBounded

/-- A function `σ : P → ℕ` on a preordered set `P` is an order-reversing (natural)
*`P`-partition* if `x < y` implies `σ y ≤ σ x` for all `x, y : P`. -/
def IsNaturalPPartition {P : Type*} [Preorder P] (σ : P → ℕ) : Prop :=
  ∀ ⦃x y : P⦄, x < y → σ y ≤ σ x

/-- Explicit unfolding of `Order.IsNaturalPPartition`. -/
theorem isNaturalPPartition_def {P : Type*} [Preorder P] (σ : P → ℕ) :
    IsNaturalPPartition σ = ∀ ⦃x y : P⦄, x < y → σ y ≤ σ x := by
  unfold IsNaturalPPartition; rfl

/-- On a partially ordered set `P`, `Order.IsNaturalPPartition σ` holds if and only if `σ` is
antitone. -/
@[simp, grind =]
theorem isNaturalPPartition_iff_antitone {P : Type*} [PartialOrder P] {σ : P → ℕ} :
    IsNaturalPPartition σ ↔ Antitone σ := by
  rw [isNaturalPPartition_def]
  exact ⟨fun h _ _ hxy ↦ (eq_or_lt_of_le hxy).elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ h hlt,
    fun h _ _ hxy ↦ h hxy.le⟩

/-- A `P`-partition on `P` whose values are bounded above by `m : ℕ`. -/
@[ext]
structure PPartitionBounded (P : Type*) [Preorder P] (m : ℕ) where
  /-- Underlying function `P → ℕ` of a bounded `P`-partition. -/
  toFun : P → ℕ
  /-- Order-reversing `P`-partition property: `x < y → toFun y ≤ toFun x`. -/
  isNaturalPPartition' : IsNaturalPPartition toFun
  /-- Pointwise upper bound `toFun x ≤ m`. -/
  le_bound' : ∀ x : P, toFun x ≤ m

/-- Coercion of a bounded `P`-partition to its underlying function `P → ℕ`. -/
instance PPartitionBounded.instCoeFun {P : Type*} [Preorder P] {m : ℕ} :
    CoeFun (PPartitionBounded P m) (fun _ ↦ P → ℕ) := ⟨PPartitionBounded.toFun⟩

@[simp] theorem PPartitionBounded.coe_mk {P : Type*} [Preorder P] {m : ℕ} (f : P → ℕ)
    (hf : IsNaturalPPartition f) (hm : ∀ x, f x ≤ m) :
    ((⟨f, hf, hm⟩ : PPartitionBounded P m) : P → ℕ) = f := rfl

/-- Every `σ : PPartitionBounded P m` satisfies `IsNaturalPPartition σ`. -/
theorem PPartitionBounded.isNaturalPPartition {P : Type*} [Preorder P] {m : ℕ}
    (σ : PPartitionBounded P m) : IsNaturalPPartition σ := σ.isNaturalPPartition'

/-- Every part `σ x` of `σ : PPartitionBounded P m` is at most `m`. -/
theorem PPartitionBounded.le_bound {P : Type*} [Preorder P] {m : ℕ}
    (σ : PPartitionBounded P m) (x : P) : σ x ≤ m := σ.le_bound' x

/-- The identically zero bounded `P`-partition on `P`. -/
def PPartitionBounded.zero {P : Type*} [Preorder P] {m : ℕ} : PPartitionBounded P m :=
  ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ ↦ Nat.zero_le m⟩

/-- `PPartitionBounded P m` is inhabited by the zero `P`-partition. -/
instance PPartitionBounded.instInhabited {P : Type*} [Preorder P] {m : ℕ} :
    Inhabited (PPartitionBounded P m) := ⟨PPartitionBounded.zero⟩

/-- Computable decidable equality on `PPartitionBounded P m` for a `Fintype` `P`. -/
instance PPartitionBounded.instDecidableEq {P : Type*} [Preorder P] [Fintype P] {m : ℕ} :
    DecidableEq (PPartitionBounded P m) :=
  fun σ τ ↦ decidable_of_iff ((σ : P → ℕ) = τ) PPartitionBounded.ext_iff.symm

/-- Finite-type structure on `PPartitionBounded P m` for a finite preordered set `P`. -/
noncomputable instance PPartitionBounded.instFintype {P : Type*} [Preorder P] [Fintype P]
    (m : ℕ) : Fintype (PPartitionBounded P m) := by
  let e : PPartitionBounded P m ↪ (P → Fin (m + 1)) :=
    ⟨fun σ x ↦ ⟨σ x, Nat.lt_succ_of_le (σ.le_bound x)⟩, fun _ _ h ↦ by
      ext x; exact congrArg Fin.val (congrFun h x)⟩
  have : Finite (PPartitionBounded P m) := Finite.of_injective _ e.injective
  exact Fintype.ofFinite (PPartitionBounded P m)

/-- The total part sum $|\sigma| = \sum_{x \in P} \sigma(x)$ of a bounded `P`-partition. -/
def PPartitionBounded.weight {P : Type*} [Preorder P] [Fintype P] {m : ℕ}
    (σ : PPartitionBounded P m) : ℕ := ∑ x : P, σ x

/-- Explicit unfolding of `PPartitionBounded.weight`. -/
theorem PPartitionBounded.weight_def {P : Type*} [Preorder P] [Fintype P] {m : ℕ}
    (σ : PPartitionBounded P m) : σ.weight = ∑ x : P, σ x := by unfold PPartitionBounded.weight; rfl

@[simp, grind =] theorem PPartitionBounded.weight_mk {P : Type*} [Preorder P] [Fintype P] {m : ℕ}
    (f : P → ℕ) (hf : IsNaturalPPartition f) (hm : ∀ x, f x ≤ m) :
    (⟨f, hf, hm⟩ : PPartitionBounded P m).weight = ∑ x : P, f x := by
  rw [PPartitionBounded.weight_def]

@[simp, grind =] theorem PPartitionBounded.weight_zero {P : Type*} [Preorder P] [Fintype P]
    {m : ℕ} : (PPartitionBounded.zero : PPartitionBounded P m).weight = 0 := by
  simp [PPartitionBounded.zero, PPartitionBounded.weight_def]

/-- When `m = 0`, the zero function is the unique `0`-bounded `P`-partition. -/
@[simp, grind =]
theorem card_pPartitionBounded_zero (P : Type*) [Preorder P] [Fintype P] :
    Fintype.card (PPartitionBounded P 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨PPartitionBounded.zero, fun σ ↦ by
    ext x; simp [PPartitionBounded.zero, Nat.eq_zero_of_le_zero (σ.le_bound x)]⟩

/-- On an empty preorder `P`, there is a unique `m`-bounded `P`-partition for every `m`. -/
@[simp, grind =]
theorem card_pPartitionBounded_of_isEmpty (P : Type*) [Preorder P] [Fintype P] [IsEmpty P]
    (m : ℕ) : Fintype.card (PPartitionBounded P m) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨PPartitionBounded.zero, fun _ ↦ by ext x; exact isEmptyElim x⟩

end PPartitionBounded

/-! ### Linear extensions and Jordan–Hölder relative permutations -/

section LinExt

/-- A linear extension of a finite poset `P`, bundled as a bijection
`toEquiv : P ≃ Fin (Fintype.card P)` satisfying `x < y → toEquiv x < toEquiv y`. -/
@[ext]
structure LinExt (P : Type*) [PartialOrder P] [Fintype P] where
  /-- Underlying bijection `P ≃ Fin (Fintype.card P)`. -/
  toEquiv : P ≃ Fin (Fintype.card P)
  /-- Strict order preservation: `x < y` in `P` implies `toEquiv x < toEquiv y`. -/
  strictMono' : ∀ ⦃x y : P⦄, x < y → toEquiv x < toEquiv y

/-- Coercion of `LinExt P` to `P → Fin (Fintype.card P)`. -/
instance LinExt.instCoeFun {P : Type*} [PartialOrder P] [Fintype P] :
    CoeFun (LinExt P) (fun _ ↦ P → Fin (Fintype.card P)) := ⟨fun π ↦ π.toEquiv⟩

@[simp] theorem LinExt.coe_mk {P : Type*} [PartialOrder P] [Fintype P]
    (e : P ≃ Fin (Fintype.card P)) (he : ∀ ⦃x y : P⦄, x < y → e x < e y) :
    ((⟨e, he⟩ : LinExt P) : P → Fin (Fintype.card P)) = e := rfl

/-- Every `π : LinExt P` is strictly monotone from `P` to `Fin (Fintype.card P)`. -/
theorem LinExt.strictMono {P : Type*} [PartialOrder P] [Fintype P] (π : LinExt P) :
    StrictMono π := π.strictMono'

/-- Computable decidable equality on `LinExt P`. -/
instance LinExt.instDecidableEq {P : Type*} [PartialOrder P] [Fintype P] :
    DecidableEq (LinExt P) := fun π σ ↦ decidable_of_iff ((π : P → Fin (Fintype.card P)) = σ)
  ⟨fun h ↦ LinExt.ext (Equiv.ext (congrFun h)), fun h ↦ h ▸ rfl⟩

/-- Finite-type structure on `LinExt P` via injection into `P ≃ Fin (Fintype.card P)`. -/
noncomputable instance LinExt.instFintype {P : Type*} [PartialOrder P] [Fintype P] :
    Fintype (LinExt P) := by
  have : Finite (LinExt P) := Finite.of_injective LinExt.toEquiv fun _ _ h ↦ LinExt.ext h
  exact Fintype.ofFinite (LinExt P)

/-- Every finite partially ordered set admits at least one linear extension (Szpilrajn). -/
instance LinExt.instNonempty {P : Type*} [PartialOrder P] [Fintype P] : Nonempty (LinExt P) := by
  let _ : Fintype (LinearExtension P) := ‹Fintype P›
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension P) rfl).symm
  exact ⟨⟨(Equiv.refl P).trans e.toEquiv, fun _ _ hxy ↦
    e.strictMono (lt_of_le_of_ne ((toLinearExtension (α := P)).monotone hxy.le) hxy.ne)⟩⟩

/-- The Jordan–Hölder permutation of `σ : LinExt P` relative to `π : LinExt P`, sending
`i : Fin (Fintype.card P)` to `π (σ.toEquiv.symm i)`. -/
def LinExt.relPerm {P : Type*} [PartialOrder P] [Fintype P] (π σ : LinExt P) :
    Equiv.Perm (Fin (Fintype.card P)) := σ.toEquiv.symm.trans π.toEquiv

@[simp, grind =] theorem LinExt.relPerm_apply {P : Type*} [PartialOrder P] [Fintype P]
    (π σ : LinExt P) (i : Fin (Fintype.card P)) : π.relPerm σ i = π (σ.toEquiv.symm i) := by
  unfold LinExt.relPerm; rfl

@[simp, grind =] theorem LinExt.relPerm_symm_apply {P : Type*} [PartialOrder P] [Fintype P]
    (π σ : LinExt P) (i : Fin (Fintype.card P)) : (π.relPerm σ).symm i = σ (π.toEquiv.symm i) := by
  unfold LinExt.relPerm; rfl

/-- The relative permutation of `π` with respect to itself is the identity permutation. -/
@[simp, grind =] theorem LinExt.relPerm_self {P : Type*} [PartialOrder P] [Fintype P]
    (π : LinExt P) : π.relPerm π = 1 := by ext i; simp

/-- Passing to the relative permutation `π.relPerm` is injective on `LinExt P`. -/
theorem LinExt.relPerm_injective {P : Type*} [PartialOrder P] [Fintype P] (π : LinExt P) :
    Function.Injective π.relPerm := fun _ _ h ↦ LinExt.ext (Equiv.ext fun x ↦ by
  simpa using congrArg (fun w : Equiv.Perm (Fin (Fintype.card P)) ↦ w.symm (π x)) h)

end LinExt

/-! ### Bounded $P$-partition and linear-extension generating polynomials -/

section GeneratingPolys

/-- The $q$-generating polynomial $U_{P; m}(X) = \sum_{\sigma} X^{\mathrm{wt}(\sigma)} \in
\mathbb{Z}[X]$ of $m$-bounded $P$-partitions on `P`. -/
noncomputable def pPartitionGenPoly (P : Type*) [PartialOrder P] [Fintype P] (m : ℕ) :
    Polynomial ℤ := ∑ σ : PPartitionBounded P m, (Polynomial.X : Polynomial ℤ) ^ σ.weight

/-- Explicit unfolding of `Order.pPartitionGenPoly`. -/
theorem pPartitionGenPoly_def (P : Type*) [PartialOrder P] [Fintype P] (m : ℕ) :
    pPartitionGenPoly P m =
      ∑ σ : PPartitionBounded P m, (Polynomial.X : Polynomial ℤ) ^ σ.weight := by
  unfold pPartitionGenPoly; rfl

/-- Evaluating `pPartitionGenPoly P m` at `1` counts `PPartitionBounded P m`. -/
@[simp, grind =] theorem pPartitionGenPoly_eval_one (P : Type*) [PartialOrder P] [Fintype P]
    (m : ℕ) : (pPartitionGenPoly P m).eval 1 = Fintype.card (PPartitionBounded P m) := by
  rw [pPartitionGenPoly_def,
    show ∀ p : Polynomial ℤ, p.eval 1 = Polynomial.evalRingHom 1 p from fun _ ↦ rfl, map_sum]; simp

/-- At bound `m = 0`, `pPartitionGenPoly P 0 = 1`. -/
@[simp, grind =] theorem pPartitionGenPoly_zero (P : Type*) [PartialOrder P] [Fintype P] :
    pPartitionGenPoly P 0 = 1 := by
  rw [pPartitionGenPoly_def, Fintype.sum_eq_single PPartitionBounded.zero fun σ h ↦
    absurd (by ext x; simp [PPartitionBounded.zero, Nat.eq_zero_of_le_zero (σ.le_bound x)]) h]; simp

/-- On an empty poset `P`, `pPartitionGenPoly P m = 1` for every `m`. -/
@[simp, grind =] theorem pPartitionGenPoly_of_isEmpty (P : Type*) [PartialOrder P] [Fintype P]
    [IsEmpty P] (m : ℕ) : pPartitionGenPoly P m = 1 := by
  rw [pPartitionGenPoly_def, Fintype.sum_eq_single PPartitionBounded.zero fun _ h ↦
    absurd (by ext x; exact isEmptyElim x) h]; simp

/-- The descent-stratified major-index polynomial
$W_i(X) = \sum_{\mathrm{des}(\pi \circ \sigma^{-1}) = i} X^{\mathrm{maj}(\pi \circ \sigma^{-1})}
\in \mathbb{Z}[X]$ relative to `π : LinExt P`. -/
noncomputable def linExtMajPoly {P : Type*} [PartialOrder P] [Fintype P] (π : LinExt P)
    (i : ℕ) : Polynomial ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : LinExt P ↦ (π.relPerm σ).descentCount = i),
    (Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex

/-- Explicit unfolding of `Order.linExtMajPoly`. -/
theorem linExtMajPoly_def {P : Type*} [PartialOrder P] [Fintype P] (π : LinExt P) (i : ℕ) :
    linExtMajPoly π i =
      ∑ σ ∈ Finset.univ.filter (fun σ : LinExt P ↦ (π.relPerm σ).descentCount = i),
        (Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex := by unfold linExtMajPoly; rfl

/-- Evaluating `linExtMajPoly π i` at `1` counts linear extensions whose relative permutation
with respect to `π` has `i` descents. -/
@[simp, grind =] theorem linExtMajPoly_eval_one {P : Type*} [PartialOrder P] [Fintype P]
    (π : LinExt P) (i : ℕ) :
    (linExtMajPoly π i).eval 1 =
      ((Finset.univ.filter fun σ : LinExt P ↦ (π.relPerm σ).descentCount = i).card : ℤ) := by
  rw [linExtMajPoly_def,
    show ∀ p : Polynomial ℤ, p.eval 1 = Polynomial.evalRingHom 1 p from fun _ ↦ rfl, map_sum]; simp

end GeneratingPolys

/-! ### Stanley's Gaussian $q$-binomial expansion (Proposition 8.2) -/

section StanleyProp82

private def chainZeroEquiv (n k : ℕ) :
    {g : PPartitionBounded (Fin (n + 1)) k // g (Fin.last n) = 0} ≃
      PPartitionBounded (Fin n) k where
  toFun g :=
    ⟨g.1 ∘ Fin.castSucc,
      fun _ _ h ↦ g.1.isNaturalPPartition (Fin.castSucc_lt_castSucc_iff.mpr h),
      fun j ↦ g.1.le_bound j.castSucc⟩
  invFun g := ⟨⟨Fin.lastCases 0 g, isNaturalPPartition_iff_antitone.mpr fun i j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · exact Fin.lastCases (fun _ ↦ le_rfl)
        (fun j' hj ↦ absurd (lt_of_le_of_lt hj j'.castSucc_lt_last) (lt_irrefl _)) j
    · exact Fin.lastCases (fun _ ↦ by simp) (fun j' hj ↦ by
        simpa using isNaturalPPartition_iff_antitone.mp g.isNaturalPPartition
          (Fin.castSucc_le_castSucc_iff.mp hj)) j,
    fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [g.le_bound j]) i⟩, by simp⟩
  left_inv g := by ext i; exact Fin.lastCases (by simp [g.2]) (fun _ ↦ by simp) i
  right_inv g := by ext j; simp

private def chainPosEquiv (n k : ℕ) :
    {g : PPartitionBounded (Fin (n + 1)) (k + 1) // g (Fin.last n) ≠ 0} ≃
      PPartitionBounded (Fin (n + 1)) k where
  toFun g := ⟨fun i ↦ g.1 i - 1, fun _ _ h ↦ Nat.sub_le_sub_right (g.1.isNaturalPPartition h) 1,
    fun i ↦ Nat.sub_le_of_le_add (g.1.le_bound i)⟩
  invFun g := ⟨⟨fun i ↦ g i + 1, fun _ _ h ↦ Nat.add_le_add_right (g.isNaturalPPartition h) 1,
    fun i ↦ Nat.succ_le_succ (g.le_bound i)⟩, Nat.succ_ne_zero _⟩
  left_inv g := by
    ext i; exact Nat.sub_add_cancel ((Nat.pos_of_ne_zero g.2).trans_le
      (isNaturalPPartition_iff_antitone.mp g.1.isNaturalPPartition (Fin.le_last i)))
  right_inv g := by ext i; rfl

/-- On the finite chain `Fin n`, `pPartitionGenPoly (Fin n) m` equals the Gaussian $q$-binomial
polynomial $\binom{n + m}{n}_X \in \mathbb{Z}[X]$ for all `n, m : ℕ`. -/
theorem pPartitionGenPoly_fin (n m : ℕ) :
    pPartitionGenPoly (Fin n) m = QAnalogue.polyQBinom ℤ (n + m) n := by
  classical
  induction n generalizing m with
  | zero => simp [QAnalogue.polyQBinom_def]
  | succ n ih =>
    induction m with
    | zero => simp [QAnalogue.polyQBinom_def]
    | succ k ihk =>
      rw [pPartitionGenPoly_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun g : PPartitionBounded (Fin (n + 1)) (k + 1) ↦ g (Fin.last n) = 0)]
      have h0 : (∑ g ∈ Finset.univ.filter (fun g : PPartitionBounded (Fin (n + 1)) (k + 1) ↦
          g (Fin.last n) = 0), (Polynomial.X : Polynomial ℤ) ^ g.weight) =
            QAnalogue.polyQBinom ℤ (n + (k + 1)) n := by
        rw [← ih (k + 1), pPartitionGenPoly_def]
        refine Finset.sum_bij (fun g hg ↦ chainZeroEquiv n (k + 1) ⟨g, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ congrArg Subtype.val ((chainZeroEquiv n (k + 1)).injective heq))
          (fun b _ ↦ ⟨((chainZeroEquiv n (k + 1)).symm b).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ((chainZeroEquiv n (k + 1)).symm b).2⟩,
            (chainZeroEquiv n (k + 1)).apply_symm_apply b⟩) fun g hg ↦ congrArg _ ?_
        change (∑ j : Fin (n + 1), g j) = ∑ j : Fin n, g j.castSucc
        rw [Fin.sum_univ_castSucc, (Finset.mem_filter.mp hg).2, add_zero]
      have h1 : (∑ g ∈ Finset.univ.filter (fun g : PPartitionBounded (Fin (n + 1)) (k + 1) ↦
          ¬ g (Fin.last n) = 0), (Polynomial.X : Polynomial ℤ) ^ g.weight) =
            (Polynomial.X : Polynomial ℤ) ^ (n + 1) *
              QAnalogue.polyQBinom ℤ (n + 1 + k) (n + 1) := by
        rw [← ihk, pPartitionGenPoly_def, Finset.mul_sum]
        refine Finset.sum_bij (fun g hg ↦ chainPosEquiv n k ⟨g, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ congrArg Subtype.val ((chainPosEquiv n k).injective heq))
          (fun b _ ↦ ⟨((chainPosEquiv n k).symm b).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ((chainPosEquiv n k).symm b).2⟩,
            (chainPosEquiv n k).apply_symm_apply b⟩) fun g hg ↦ ?_
        have hge : ∀ j : Fin (n + 1), 1 ≤ g j := fun j ↦
          (Nat.pos_of_ne_zero (Finset.mem_filter.mp hg).2).trans_le
            (isNaturalPPartition_iff_antitone.mp g.isNaturalPPartition (Fin.le_last j))
        have hsum : g.weight = (n + 1) + ∑ j : Fin (n + 1), (g j - 1) := by
          rw [PPartitionBounded.weight_def, show (∑ j : Fin (n + 1), g j) =
            ∑ j : Fin (n + 1), (g j - 1 + 1) from Finset.sum_congr rfl fun j _ ↦
              (Nat.sub_add_cancel (hge j)).symm, Finset.sum_add_distrib]
          simp [add_comm]
        rw [hsum, pow_add]; rfl
      rw [h0, h1, add_comm, QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def,
        QAnalogue.polyQBinom_def, show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega,
        QAnalogue.qBinom_succ_succ, show n + (k + 1) = n + 1 + k by omega]

private def IsDescentStrict {n : ℕ} (w : Equiv.Perm (Fin n)) (m : ℕ) (h : Fin n → ℕ) : Prop :=
  Antitone h ∧ (∀ i : Fin n, h i ≤ m) ∧
    ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), i ∈ w.descentSet → h ⟨(i : ℕ) + 1, hi⟩ < h i

private noncomputable instance instFintypeDescentStrict {n : ℕ} (w : Equiv.Perm (Fin n))
    (m : ℕ) : Fintype {h : Fin n → ℕ // IsDescentStrict w m h} := by
  let e : {h : Fin n → ℕ // IsDescentStrict w m h} ↪ (Fin n → Fin (m + 1)) :=
    ⟨fun h i ↦ ⟨h.1 i, Nat.lt_succ_of_le (h.2.2.1 i)⟩, fun _ _ heq ↦ by
      ext i; exact congrArg Fin.val (congrFun heq i)⟩
  have : Finite {h : Fin n → ℕ // IsDescentStrict w m h} := Finite.of_injective _ e.injective
  exact Fintype.ofFinite _

private lemma antitone_of_succ_le {n : ℕ} {f : Fin n → ℕ}
    (hstep : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), f ⟨(i : ℕ) + 1, hi⟩ ≤ f i) : Antitone f := by
  rcases n with _ | m
  · exact Subsingleton.antitone f
  · exact Fin.antitone_iff_succ_le.mpr fun i ↦ hstep i.castSucc (Nat.succ_lt_succ i.isLt)

private lemma isStable_of_isDescentStrict {n m : ℕ} {w : Equiv.Perm (Fin n)} {h : Fin n → ℕ}
    (hh : IsDescentStrict w m h) : IsStable (h ∘ w.symm) w := fun a b _ heq ↦ by
  have hEq : h a = h b := by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using heq
  have haux : ∀ d (j : Fin n), (j : ℕ) = (a : ℕ) + d → j ≤ b → w a ≤ w j := fun d ↦ by
    induction d with
    | zero => intro j hj _; exact (Fin.ext (by omega) : j = a) ▸ le_rfl
    | succ d ih =>
      intro j hj hjb
      let prev : Fin n := ⟨(a : ℕ) + d, by omega⟩
      have hplt : (prev : ℕ) + 1 < n := by simp [prev]; omega
      have hj' : j = ⟨(prev : ℕ) + 1, hplt⟩ := Fin.ext (by simp [prev]; omega)
      have hveq : h j = h prev := le_antisymm (hh.1 (Fin.le_def.mpr (by simp [prev]; omega)))
        ((hh.1 (Fin.le_def.mpr (by simp [prev]))).trans (hEq.le.trans (hh.1 hjb)))
      refine (ih prev rfl (Fin.le_def.mpr (by simp [prev]; omega))).trans ?_
      by_contra hgt
      exact (hj' ▸ hh.2.2 prev hplt
        ((Equiv.Perm.mem_descentSet_iff w prev).mpr ⟨hplt, hj' ▸ lt_of_not_ge hgt⟩)).ne hveq
  exact haux ((b : ℕ) - (a : ℕ)) b (by omega) le_rfl

private def sortDescLinExt {P : Type*} [PartialOrder P] [Fintype P] {m : ℕ}
    (π : LinExt P) (f : PPartitionBounded P m) : LinExt P where
  toEquiv := π.toEquiv.trans (Tuple.sortDesc ((f : P → ℕ) ∘ π.toEquiv.symm)).symm
  strictMono' x y hxy := by
    set u : Fin (Fintype.card P) → ℕ := (f : P → ℕ) ∘ π.toEquiv.symm
    have hπ : π x < π y := π.strictMono hxy
    rcases eq_or_lt_of_le (by simpa [u] using f.isNaturalPPartition hxy :
        u (π y) ≤ u (π x)) with he | hlt
    · exact lt_of_le_of_ne (((Tuple.isStable_iff u _).mp (Tuple.isStable_sortDesc u) he.symm).mp
        hπ.le) fun h ↦ hπ.ne ((Tuple.sortDesc u).symm.injective h)
    · exact lt_of_not_ge fun hge ↦ not_lt_of_ge
        (by simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using
          Tuple.antitone_sortDesc u hge) hlt

private def pPartitionBoundedEquivSigma {P : Type*} [PartialOrder P] [Fintype P]
    (π : LinExt P) (m : ℕ) :
    PPartitionBounded P m ≃
      Σ σ : LinExt P, {h : Fin (Fintype.card P) → ℕ // IsDescentStrict (π.relPerm σ) m h} where
  toFun f := ⟨sortDescLinExt π f, ⟨(f ∘ π.toEquiv.symm) ∘ Tuple.sortDesc (f ∘ π.toEquiv.symm), by
    have hrel : π.relPerm (sortDescLinExt π f) = Tuple.sortDesc (f ∘ π.toEquiv.symm) := by
      ext i; simp [sortDescLinExt]
    rw [hrel]; set u : Fin (Fintype.card P) → ℕ := f ∘ π.toEquiv.symm
    refine ⟨Tuple.antitone_sortDesc u, fun _ ↦ f.le_bound _, fun i hi hdes ↦ ?_⟩
    rcases (Equiv.Perm.isDescentAt_iff _ i).mp ((Equiv.Perm.mem_descentSet_iff _ i).mp hdes) with
      ⟨_, hlt⟩
    exact lt_of_le_of_ne (Tuple.antitone_sortDesc u (Fin.le_def.mpr (Nat.le_succ _) : i ≤ ⟨_, hi⟩))
      fun heq ↦ not_lt_of_ge (Tuple.isStable_sortDesc u
        (Fin.le_def.mpr (Nat.le_succ _) : i ≤ ⟨_, hi⟩) heq.symm) hlt⟩⟩
  invFun p := ⟨fun x ↦ p.2.1 (p.1 x), fun _ _ hxy ↦ p.2.2.1 (p.1.strictMono hxy).le,
    fun x ↦ p.2.2.2.1 (p.1 x)⟩
  left_inv f := by ext x; simp [sortDescLinExt]
  right_inv := fun ⟨σ, ⟨h, hh⟩⟩ ↦ by
    have hcomp : (fun x ↦ h (σ x)) ∘ π.toEquiv.symm = h ∘ (π.relPerm σ).symm :=
      funext fun _ ↦ by simp
    have hsort : Tuple.sortDesc (h ∘ (π.relPerm σ).symm) = π.relPerm σ :=
      (Tuple.eq_sortDesc_iff.mpr ⟨by simpa only [(show (h ∘ (π.relPerm σ).symm) ∘ π.relPerm σ = h
        from funext fun _ ↦ by simp)] using hh.1, isStable_of_isDescentStrict hh⟩).symm
    have hσ : sortDescLinExt π ⟨fun x ↦ h (σ x), fun _ _ hxy ↦ hh.1 (σ.strictMono hxy).le,
        fun x ↦ hh.2.1 (σ x)⟩ = σ := LinExt.ext (Equiv.ext fun x ↦ by
      change (Tuple.sortDesc ((fun x ↦ h (σ x)) ∘ π.toEquiv.symm)).symm (π x) = σ x
      rw [hcomp, hsort]; simp)
    refine Sigma.ext hσ
      (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hσ]) |>.mpr (funext fun i ↦ ?_))
    change ((fun x ↦ h (σ x)) ∘ π.toEquiv.symm)
      (Tuple.sortDesc ((fun x ↦ h (σ x)) ∘ π.toEquiv.symm) i) = h i
    rw [hcomp, hsort]; simp

private def descentSuffix {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (w.descentSet.filter (fun r ↦ j ≤ r)).card

private lemma descentSuffix_zero {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) :
    descentSuffix w ⟨0, hn⟩ = w.descentCount := by
  rw [descentSuffix, Finset.filter_eq_self.mpr fun _ _ ↦ Fin.le_def.mpr (Nat.zero_le _),
    Equiv.Perm.descentCount_def]

private lemma descentSuffix_last {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) :
    descentSuffix w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by
  rw [descentSuffix, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr
  have := ((Equiv.Perm.isDescentAt_iff w r).mp ((Equiv.Perm.mem_descentSet_iff w r).mp hr)).1
  simp only [Fin.le_def]; omega

private lemma descentSuffix_step {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin n)
    (hj : (j : ℕ) + 1 < n) :
    descentSuffix w j =
      descentSuffix w ⟨(j : ℕ) + 1, hj⟩ + if j ∈ w.descentSet then 1 else 0 := by
  have hind : ∀ r : Fin n, (if j ≤ r then 1 else 0) =
      (if (⟨(j : ℕ) + 1, hj⟩ : Fin n) ≤ r then 1 else 0) + (if r = j then 1 else 0) :=
    fun _ ↦ by simp only [Fin.le_def, Fin.ext_iff]; split_ifs <;> omega
  simp only [descentSuffix, Finset.card_filter, hind, Finset.sum_add_distrib, Finset.sum_ite_eq']

private lemma sum_descentSuffix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, descentSuffix w j) = w.majorIndex := by
  have hcard : ∀ r : Fin n, (Finset.univ.filter fun j : Fin n ↦ j ≤ r).card = (r : ℕ) + 1 := by
    intro r
    have himg : (Finset.univ.filter fun j : Fin n ↦ j ≤ r).image Fin.val =
        Finset.range ((r : ℕ) + 1) := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Finset.mem_range]
      exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun hk ↦ ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  simp only [descentSuffix, Finset.card_filter]
  rw [Finset.sum_comm, w.majorIndex_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.card_filter, hcard]

private lemma descentSuffix_le_of_isDescentStrict {n m : ℕ} {w : Equiv.Perm (Fin n)}
    {h : Fin n → ℕ} (hh : IsDescentStrict w m h) (j : Fin n) : descentSuffix w j ≤ h j := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have haux : ∀ d (i : Fin n), (n - 1) - (i : ℕ) = d → descentSuffix w i ≤ h i := fun d ↦ by
    induction d with
    | zero =>
      intro i hi
      rw [(Fin.ext (by dsimp; omega) : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩),
        descentSuffix_last hn w]; exact Nat.zero_le _
    | succ d ih =>
      intro i hi
      have hilt : (i : ℕ) + 1 < n := by omega
      have hih := ih ⟨(i : ℕ) + 1, hilt⟩ (by dsimp; omega)
      rw [descentSuffix_step w i hilt]
      by_cases hmem : i ∈ w.descentSet
      · have hlt := hh.2.2 i hilt hmem; simp only [hmem, ↓reduceIte]; omega
      · simp only [hmem, ↓reduceIte, add_zero]
        exact hih.trans (hh.1 (Fin.le_def.mpr (Nat.le_succ _) : i ≤ ⟨_, hilt⟩))
  exact haux ((n - 1) - (j : ℕ)) j rfl

private def descentStrictEquivChain {n m : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n))
    (hle : w.descentCount ≤ m) :
    {h : Fin n → ℕ // IsDescentStrict w m h} ≃ PPartitionBounded (Fin n) (m - w.descentCount) where
  toFun h :=
    have hanti : Antitone (fun j : Fin n ↦ h.1 j - descentSuffix w j) :=
      antitone_of_succ_le fun j hj ↦ by
        have hd := descentSuffix_le_of_isDescentStrict h.2 ⟨(j : ℕ) + 1, hj⟩
        rw [descentSuffix_step w j hj]
        by_cases hmem : j ∈ w.descentSet
        · have := h.2.2.2 j hj hmem; simp only [hmem, ↓reduceIte]; omega
        · have := h.2.1 (Fin.le_def.mpr (Nat.le_succ _) : j ≤ ⟨_, hj⟩)
          simp only [hmem, ↓reduceIte, add_zero]; omega
    ⟨fun j ↦ h.1 j - descentSuffix w j, isNaturalPPartition_iff_antitone.mpr hanti, fun j ↦
      (hanti (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, hn⟩ ≤ j)).trans
        (by dsimp only; rw [descentSuffix_zero hn w]; exact Nat.sub_le_sub_right (h.2.2.1 _) _)⟩
  invFun g := ⟨fun j ↦ g j + descentSuffix w j,
    antitone_of_succ_le (fun j hj ↦ by
      rw [descentSuffix_step w j hj]
      have := isNaturalPPartition_iff_antitone.mp g.isNaturalPPartition
        (Fin.le_def.mpr (Nat.le_succ _) : j ≤ ⟨_, hj⟩)
      split_ifs <;> omega),
    fun j ↦ by
      have hg := g.le_bound j
      have hd : descentSuffix w j ≤ w.descentCount := by
        rw [descentSuffix, Equiv.Perm.descentCount_def]; exact Finset.card_filter_le _ _
      dsimp only; omega,
    fun j hj hmem ↦ by
      dsimp only; rw [descentSuffix_step w j hj]
      have := isNaturalPPartition_iff_antitone.mp g.isNaturalPPartition
        (Fin.le_def.mpr (Nat.le_succ _) : j ≤ ⟨_, hj⟩)
      simp only [hmem, ↓reduceIte]; omega⟩
  left_inv h := by ext j; exact Nat.sub_add_cancel (descentSuffix_le_of_isDescentStrict h.2 j)
  right_inv g := by ext j; exact Nat.add_sub_cancel _ _

private theorem sum_descentStrict_eq_polyQBinom {n : ℕ} (hn : 0 < n)
    (w : Equiv.Perm (Fin n)) (m : ℕ) :
    (∑ h : {h : Fin n → ℕ // IsDescentStrict w m h},
        (Polynomial.X : Polynomial ℤ) ^ (∑ j : Fin n, h.1 j)) =
      QAnalogue.polyQBinom ℤ (n + m - w.descentCount) n *
        (Polynomial.X : Polynomial ℤ) ^ w.majorIndex := by
  by_cases hle : w.descentCount ≤ m
  · rw [← Equiv.sum_comp (descentStrictEquivChain hn w hle).symm,
      ← show n + (m - w.descentCount) = n + m - w.descentCount by omega,
      ← pPartitionGenPoly_fin n (m - w.descentCount), pPartitionGenPoly_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change (Polynomial.X : Polynomial ℤ) ^ (∑ j : Fin n, (g j + descentSuffix w j)) = _
    rw [Finset.sum_add_distrib, sum_descentSuffix, pow_add, PPartitionBounded.weight_def]
  · have : IsEmpty {h : Fin n → ℕ // IsDescentStrict w m h} := ⟨fun h ↦ by
      have h0 := descentSuffix_zero hn w ▸ descentSuffix_le_of_isDescentStrict h.2 ⟨0, hn⟩
      exact not_lt_of_ge (h0.trans (h.2.2.1 ⟨0, hn⟩)) (Nat.lt_of_not_ge hle)⟩
    have := w.descentCount_le_pred
    rw [Finset.univ_eq_empty, Finset.sum_empty, QAnalogue.polyQBinom_def,
      QAnalogue.qBinom_eq_zero_of_lt _ (show n + m - w.descentCount < n by omega), zero_mul]

private theorem pPartitionGenPoly_eq_sum_linExt {P : Type*} [PartialOrder P] [Fintype P]
    [Nonempty P] (π : LinExt P) (m : ℕ) :
    pPartitionGenPoly P m = ∑ σ : LinExt P,
      QAnalogue.polyQBinom ℤ (Fintype.card P + m - (π.relPerm σ).descentCount) (Fintype.card P) *
        (Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex := by
  rw [pPartitionGenPoly_def, ← Equiv.sum_comp (pPartitionBoundedEquivSigma π m).symm,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← sum_descentStrict_eq_polyQBinom Fintype.card_pos (π.relPerm σ) m]
  exact Finset.sum_congr rfl fun h _ ↦ congrArg _
    (by rw [PPartitionBounded.weight_mk]; exact Equiv.sum_comp σ.toEquiv h.1)

/-- **Stanley's $P$-partition polynomial expansion** (Stanley, *Ordered Structures and Partitions*,
Proposition 8.2): for every finite nonempty poset `P`, reference linear extension `π : LinExt P`,
and `m : ℕ`,
$$U_{P; m}(q) = \sum_{i = 0}^{|P| - 1} \binom{|P| + m - i}{|P|}_q W_i(q).$$ -/
theorem pPartitionGenPoly_eq_sum_qBinom {P : Type*} [PartialOrder P] [Fintype P] [Nonempty P]
    (π : LinExt P) (m : ℕ) :
    pPartitionGenPoly P m =
      ∑ i ∈ Finset.range (Fintype.card P),
        QAnalogue.polyQBinom ℤ (Fintype.card P + m - i) (Fintype.card P) * linExtMajPoly π i := by
  rw [pPartitionGenPoly_eq_sum_linExt π m, ← Finset.sum_fiberwise_of_maps_to
    (g := fun σ : LinExt P ↦ (π.relPerm σ).descentCount) (t := Finset.range (Fintype.card P))
    (fun σ _ ↦ Finset.mem_range.mpr (lt_of_le_of_lt (π.relPerm σ).descentCount_le_pred
      (Nat.sub_lt Fintype.card_pos zero_lt_one)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [linExtMajPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]

/-- Evaluating Stanley's $P$-partition expansion at $q = 1$ expresses $|\mathcal{A}(P; m)|$ as
$\sum_{\sigma \in \mathcal{L}(P)} \binom{|P| + m - \mathrm{des}(\pi \circ \sigma^{-1})}{|P|}$. -/
theorem card_pPartitionBounded_eq_sum_choose {P : Type*} [PartialOrder P] [Fintype P]
    [Nonempty P] (π : LinExt P) (m : ℕ) :
    Fintype.card (PPartitionBounded P m) =
      ∑ σ : LinExt P,
        (Fintype.card P + m - (π.relPerm σ).descentCount).choose (Fintype.card P) := by
  have heval := congrArg (Polynomial.evalRingHom (1 : ℤ)) (pPartitionGenPoly_eq_sum_linExt π m)
  rw [show (Polynomial.evalRingHom (1 : ℤ)) (pPartitionGenPoly P m) =
    (pPartitionGenPoly P m).eval 1 from rfl, pPartitionGenPoly_eval_one, map_sum] at heval
  have hrhs : ∀ σ : LinExt P, (Polynomial.evalRingHom (1 : ℤ))
      (QAnalogue.polyQBinom ℤ (Fintype.card P + m - (π.relPerm σ).descentCount) (Fintype.card P) *
        (Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex) =
      (((Fintype.card P + m - (π.relPerm σ).descentCount).choose (Fintype.card P) : ℕ) : ℤ) :=
    fun _ ↦ by
      rw [map_mul, map_pow]
      change (QAnalogue.polyQBinom ℤ _ _).eval 1 * ((Polynomial.X : Polynomial ℤ).eval 1) ^ _ = _
      rw [QAnalogue.polyQBinom_eval_one, Polynomial.eval_X, one_pow, mul_one]
  simp_rw [hrhs, ← Nat.cast_sum] at heval
  exact Nat.cast_inj.mp heval

end StanleyProp82

/-! ### Rational formal power series identities (Proposition 8.3) -/

section StanleyProp83

/-- The generating series $\sum_{m \ge 0} U_{P; m}(q)\, t^m \in
(\mathbb{Z}[X])\llbracket X \rrbracket$ of bounded $P$-partitions. -/
noncomputable def pPartitionQSeries (P : Type*) [PartialOrder P] [Fintype P] :
    PowerSeries (Polynomial ℤ) := PowerSeries.mk fun m ↦ pPartitionGenPoly P m

/-- Explicit unfolding of `Order.pPartitionQSeries`. -/
theorem pPartitionQSeries_def (P : Type*) [PartialOrder P] [Fintype P] :
    pPartitionQSeries P = PowerSeries.mk fun m ↦ pPartitionGenPoly P m := by
  unfold pPartitionQSeries; rfl

@[simp, grind =] theorem coeff_pPartitionQSeries (P : Type*) [PartialOrder P] [Fintype P]
    (m : ℕ) : PowerSeries.coeff m (pPartitionQSeries P) = pPartitionGenPoly P m := by
  rw [pPartitionQSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) k` in
`PowerSeries R` equals `1`. -/
@[simp, grind =] theorem constantCoeff_qPochhammer_X {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    PowerSeries.constantCoeff
      (QAnalogue.qPochhammer (PowerSeries.X : PowerSeries R) (PowerSeries.C q) k) = 1 := by
  rw [QAnalogue.map_qPochhammer, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    QAnalogue.qPochhammer_def]; simp

/-- For any commutative ring `R`, `q : R`, and `k : ℕ`, the $q$-Pochhammer series
`(X; C q)_k` is a unit in `PowerSeries R`. -/
theorem isUnit_qPochhammer_X {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    IsUnit (QAnalogue.qPochhammer (PowerSeries.X : PowerSeries R) (PowerSeries.C q) k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private lemma one_sub_X_mul_qBinom_series {R : Type*} [CommRing R] (q : R) (p : ℕ) :
    (1 - PowerSeries.X * PowerSeries.C q ^ (p + 1)) *
      PowerSeries.mk (fun m ↦ QAnalogue.qBinom q (p + 1 + m) (p + 1)) =
      PowerSeries.mk (fun m ↦ QAnalogue.qBinom q (p + m) p) := PowerSeries.ext fun m ↦ by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← map_pow,
    mul_comm PowerSeries.X, mul_assoc, PowerSeries.coeff_C_mul]
  rcases m with _ | k
  · simp
  · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk,
      show p + 1 + (k + 1) = (p + 1 + k) + 1 by omega, QAnalogue.qBinom_succ_succ,
      show p + (k + 1) = p + 1 + k by omega, add_sub_cancel_left]

private lemma qPochhammer_mul_qBinom_series {R : Type*} [CommRing R] (q : R) (p : ℕ) :
    QAnalogue.qPochhammer (PowerSeries.X : PowerSeries R) (PowerSeries.C q) (p + 1) *
      PowerSeries.mk (fun m ↦ QAnalogue.qBinom q (p + m) p) = 1 := by
  induction p with
  | zero =>
    refine PowerSeries.ext fun m ↦ ?_; rw [QAnalogue.qPochhammer_one, sub_mul, one_mul, map_sub]
    rcases m with _ | k
    · simp
    · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul]; simp
  | succ p ih => rw [QAnalogue.qPochhammer_succ_right, mul_assoc, one_sub_X_mul_qBinom_series, ih]

private lemma qPochhammer_mul_shifted_qBinom_series {R : Type*} [CommRing R] (q : R)
    {p d : ℕ} (hd : d ≤ p) :
    QAnalogue.qPochhammer (PowerSeries.X : PowerSeries R) (PowerSeries.C q) (p + 1) *
      PowerSeries.mk (fun m ↦ QAnalogue.qBinom q (p + m - d) p) = PowerSeries.X ^ d := by
  have hshift : PowerSeries.mk (fun m ↦ QAnalogue.qBinom q (p + m - d) p) =
      (PowerSeries.X : PowerSeries R) ^ d * PowerSeries.mk (fun m ↦ QAnalogue.qBinom q (p + m) p) :=
    PowerSeries.ext fun m ↦ by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
      split_ifs with hdm
      · rw [PowerSeries.coeff_mk, show p + (m - d) = p + m - d by omega]
      · exact QAnalogue.qBinom_eq_zero_of_lt q (show p + m - d < p by omega)
  rw [hshift, ← mul_assoc, mul_comm (QAnalogue.qPochhammer _ _ _) (PowerSeries.X ^ d), mul_assoc,
    qPochhammer_mul_qBinom_series, mul_one]

/-- **Stanley's rational $P$-partition generating series identity** (Stanley, *Ordered Structures
and Partitions*, Proposition 8.3): for every finite poset `P` and reference linear extension
`π : LinExt P`,
$$(t; q)_{|P| + 1} \sum_{m \ge 0} U_{P; m}(q)\, t^m =
  \sum_{\sigma \in \mathcal{L}(P)}
    q^{\mathrm{maj}(\pi \circ \sigma^{-1})}\, t^{\mathrm{des}(\pi \circ \sigma^{-1})}.$$ -/
theorem qPochhammer_mul_pPartitionQSeries {P : Type*} [PartialOrder P] [Fintype P]
    (π : LinExt P) :
    QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C Polynomial.X) (Fintype.card P + 1) *
      pPartitionQSeries P =
    ∑ σ : LinExt P,
      PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex) *
        PowerSeries.X ^ (π.relPerm σ).descentCount := by
  by_cases hne : Nonempty P
  · have hser : pPartitionQSeries P = ∑ σ : LinExt P,
        PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex) *
          PowerSeries.mk (fun m ↦ QAnalogue.qBinom (Polynomial.X : Polynomial ℤ)
            (Fintype.card P + m - (π.relPerm σ).descentCount) (Fintype.card P)) :=
      PowerSeries.ext fun m ↦ by
        rw [coeff_pPartitionQSeries, pPartitionGenPoly_eq_sum_linExt π m,
          map_sum (PowerSeries.coeff (R := Polynomial ℤ) m)]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← QAnalogue.polyQBinom_def, mul_comm]
    rw [hser, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_assoc, mul_comm (QAnalogue.qPochhammer _ _ _) (PowerSeries.C _), mul_assoc,
      qPochhammer_mul_shifted_qBinom_series _
        ((π.relPerm σ).descentCount_le_pred.trans (Nat.sub_le _ _))]
  · have : IsEmpty P := not_nonempty_iff.mp hne
    have hser : pPartitionQSeries P = PowerSeries.mk (fun _ ↦ (1 : Polynomial ℤ)) :=
      PowerSeries.ext fun m ↦ by simp [pPartitionQSeries_def]
    rw [Fintype.sum_eq_single π fun _ h ↦ absurd (by ext x; exact isEmptyElim x) h,
      LinExt.relPerm_self, Equiv.Perm.majorIndex_perm_one, Equiv.Perm.descentCount_perm_one,
      pow_zero, pow_zero, map_one, mul_one, Fintype.card_eq_zero, hser]
    simpa [QAnalogue.qBinom_zero_right] using
      qPochhammer_mul_qBinom_series (Polynomial.X : Polynomial ℤ) 0

/-- Inverted form of Stanley's Proposition 8.3 expressing `pPartitionQSeries P` via `Ring.inverse`
of the unit `(X; C X)_{|P| + 1}` in `PowerSeries (Polynomial ℤ)`. -/
theorem pPartitionQSeries_eq {P : Type*} [PartialOrder P] [Fintype P] (π : LinExt P) :
    pPartitionQSeries P =
      Ring.inverse
        (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C Polynomial.X)
          (Fintype.card P + 1)) *
      ∑ σ : LinExt P,
        PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex) *
          PowerSeries.X ^ (π.relPerm σ).descentCount :=
  (Ring.inverse_mul_cancel_left _ (pPartitionQSeries P)
    (isUnit_qPochhammer_X Polynomial.X (Fintype.card P + 1))).symm.trans
    (congrArg _ (qPochhammer_mul_pPartitionQSeries π))

/-- The $i$-th power-series coefficient of `(X; C X)_{|P| + 1} * pPartitionQSeries P` equals
`linExtMajPoly π i`. -/
theorem coeff_qPochhammer_mul_pPartitionQSeries {P : Type*} [PartialOrder P] [Fintype P]
    (π : LinExt P) (i : ℕ) :
    PowerSeries.coeff i
      (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C Polynomial.X) (Fintype.card P + 1) *
        pPartitionQSeries P) = linExtMajPoly π i := by
  rw [qPochhammer_mul_pPartitionQSeries π,
    map_sum (PowerSeries.coeff (R := Polynomial ℤ) i) _ Finset.univ,
    linExtMajPoly_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases eq_or_ne (π.relPerm σ).descentCount i with h | h <;> simp [h, Ne.symm]

/-- The descent-stratified major-index polynomial `linExtMajPoly π i` is independent of the choice
of reference linear extension `π : LinExt P`. -/
theorem linExtMajPoly_eq {P : Type*} [PartialOrder P] [Fintype P] (π₁ π₂ : LinExt P) (i : ℕ) :
    linExtMajPoly π₁ i = linExtMajPoly π₂ i := by
  rw [← coeff_qPochhammer_mul_pPartitionQSeries π₁ i,
    coeff_qPochhammer_mul_pPartitionQSeries π₂ i]

/-- Generating series $\sum_{m \ge 0} |\mathcal{A}(P; m)|\, X^m \in
\mathbb{Z}\llbracket X \rrbracket$ counting $m$-bounded $P$-partitions on `P`. -/
noncomputable def pPartitionCountSeries (P : Type*) [PartialOrder P] [Fintype P] :
    PowerSeries ℤ := PowerSeries.mk fun m ↦ (Fintype.card (PPartitionBounded P m) : ℤ)

/-- Explicit unfolding of `Order.pPartitionCountSeries`. -/
theorem pPartitionCountSeries_def (P : Type*) [PartialOrder P] [Fintype P] :
    pPartitionCountSeries P =
      PowerSeries.mk fun m ↦ (Fintype.card (PPartitionBounded P m) : ℤ) := by
  unfold pPartitionCountSeries; rfl

@[simp, grind =] theorem coeff_pPartitionCountSeries (P : Type*) [PartialOrder P] [Fintype P]
    (m : ℕ) : PowerSeries.coeff m (pPartitionCountSeries P) =
      (Fintype.card (PPartitionBounded P m) : ℤ) := by
  rw [pPartitionCountSeries_def, PowerSeries.coeff_mk]

/-- Specialization of Stanley's Proposition 8.3 at $q = 1$ in `PowerSeries ℤ`:
$$(1 - X)^{|P| + 1} \sum_{m \ge 0} |\mathcal{A}(P; m)|\, X^m =
  \sum_{\sigma \in \mathcal{L}(P)} X^{\mathrm{des}(\pi \circ \sigma^{-1})}.$$ -/
theorem one_sub_X_pow_mul_pPartitionCountSeries {P : Type*} [PartialOrder P] [Fintype P]
    (π : LinExt P) :
    (1 - PowerSeries.X) ^ (Fintype.card P + 1) * pPartitionCountSeries P =
      ∑ σ : LinExt P, PowerSeries.X ^ (π.relPerm σ).descentCount := by
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℤ)))
    (qPochhammer_mul_pPartitionQSeries π)
  have hpoc : PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))
      (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C Polynomial.X) (Fintype.card P + 1)) =
      (1 - PowerSeries.X) ^ (Fintype.card P + 1) := by
    rw [QAnalogue.map_qPochhammer, PowerSeries.map_X, PowerSeries.map_C]
    change QAnalogue.qPochhammer PowerSeries.X
      (PowerSeries.C ((Polynomial.X : Polynomial ℤ).eval 1)) _ = _
    simp [QAnalogue.qPochhammer_def]
  have hser : PowerSeries.map (Polynomial.evalRingHom (1 : ℤ)) (pPartitionQSeries P) =
      pPartitionCountSeries P := PowerSeries.ext fun m ↦ by simp
  have hrhs : PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))
      (∑ σ : LinExt P, PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ (π.relPerm σ).majorIndex) *
        PowerSeries.X ^ (π.relPerm σ).descentCount) =
      ∑ σ : LinExt P, PowerSeries.X ^ (π.relPerm σ).descentCount := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, PowerSeries.map_C, map_pow (PowerSeries.map _), PowerSeries.map_X, map_pow]
    change PowerSeries.C (((Polynomial.X : Polynomial ℤ).eval 1) ^ _) * _ = _; simp
  rwa [map_mul, hpoc, hser, hrhs] at hmap

/-- Inverted form of the $q = 1$ generating series identity in `PowerSeries ℤ`. -/
theorem pPartitionCountSeries_eq {P : Type*} [PartialOrder P] [Fintype P] (π : LinExt P) :
    pPartitionCountSeries P =
      Ring.inverse ((1 - PowerSeries.X) ^ (Fintype.card P + 1)) *
        ∑ σ : LinExt P, PowerSeries.X ^ (π.relPerm σ).descentCount :=
  (Ring.inverse_mul_cancel_left _ (pPartitionCountSeries P)
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))).symm.trans
    (congrArg _ (one_sub_X_pow_mul_pPartitionCountSeries π))

end StanleyProp83

/-! ### Non-vacuity and sharpness witnesses on chains and the diamond poset -/

section Witnesses

/-- Positive and negative witnesses for `Order.IsNaturalPPartition` on the two-element chain
`Fin 2`. -/
theorem exists_isNaturalPPartition_and_not_fin_two :
    (∃ σ : Fin 2 → ℕ, IsNaturalPPartition σ ∧ σ 0 ≠ σ 1) ∧
      ∃ τ : Fin 2 → ℕ, ¬ IsNaturalPPartition τ := by
  refine ⟨⟨![1, 0], isNaturalPPartition_iff_antitone.mpr fun i j _ ↦ ?_, by decide⟩,
    ⟨(![0, 1] : Fin 2 → ℕ), fun h ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · rw [isNaturalPPartition_def] at h
    exact absurd (h (show (0 : Fin 2) < 1 by decide)) (by decide)

/-- The canonical identity linear extension of the finite chain `Fin n`. -/
def LinExt.fin (n : ℕ) : LinExt (Fin n) where
  toEquiv := finCongr (Fintype.card_fin n).symm
  strictMono' _ _ hxy := Fin.lt_def.mpr hxy

private def diamondEquiv₁ : (Fin 2 × Fin 2) ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv i := by ext; simp; omega

private def diamondLinExt₁ : LinExt (Fin 2 × Fin 2) where
  toEquiv := diamondEquiv₁.trans (finCongr (by decide : 4 = Fintype.card (Fin 2 × Fin 2)))
  strictMono' := fun ⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩ ⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩ hxy ↦ by
    have hle : a₁ ≤ a₂ ∧ b₁ ≤ b₂ := Prod.le_def.mp hxy.le
    have hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra h; push Not at h; exact hxy.ne (by ext <;> simp [h.1, h.2])
    simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast, diamondEquiv₁,
      Equiv.coe_fn_mk]; omega

private def diamondLinExt₂ : LinExt (Fin 2 × Fin 2) where
  toEquiv := (Equiv.prodComm (Fin 2) (Fin 2)).trans diamondLinExt₁.toEquiv
  strictMono' _ _ hxy := diamondLinExt₁.strictMono (lt_of_le_of_ne ⟨hxy.le.2, hxy.le.1⟩ fun h ↦
    hxy.ne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))

private lemma diamond_relPerm :
    diamondLinExt₁.relPerm diamondLinExt₂ = Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
      (diamondLinExt₁.relPerm diamondLinExt₂).descentCount = 1 ∧
      (diamondLinExt₁.relPerm diamondLinExt₂).majorIndex = 2 := by
  have h : diamondLinExt₁.relPerm diamondLinExt₂ =
      Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩ := by ext i; fin_cases i <;> rfl
  exact ⟨h, by rw [h]; decide, by rw [h]; decide⟩

private lemma univ_linExt_diamond :
    (Finset.univ : Finset (LinExt (Fin 2 × Fin 2))) = {diamondLinExt₁, diamondLinExt₂} := by
  ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  set e₄ : Fin 4 ≃ Fin (Fintype.card (Fin 2 × Fin 2)) :=
    finCongr (by decide : 4 = Fintype.card (Fin 2 × Fin 2))
  set w : Equiv.Perm (Fin 4) := (e₄.trans (diamondLinExt₁.relPerm σ)).trans e₄.symm with hw_def
  have hlt : ∀ p q : Fin 2 × Fin 2, p ≤ q → p ≠ q →
      w.symm (diamondEquiv₁ p) < w.symm (diamondEquiv₁ q) := fun p q hle hne ↦ by
    simpa [hw_def, e₄, diamondLinExt₁] using σ.strictMono (lt_of_le_of_ne hle hne)
  have hw : ∀ u : Equiv.Perm (Fin 4), u.symm 0 < u.symm 1 → u.symm 0 < u.symm 2 →
      u.symm 1 < u.symm 3 → u.symm 2 < u.symm 3 → u = 1 ∨ u = Equiv.swap 1 2 := by decide
  rcases hw w (hlt (0, 0) (0, 1) ⟨le_rfl, by decide⟩ (by decide))
      (hlt (0, 0) (1, 0) ⟨by decide, le_rfl⟩ (by decide))
      (hlt (0, 1) (1, 1) ⟨by decide, le_rfl⟩ (by decide))
      (hlt (1, 0) (1, 1) ⟨le_rfl, by decide⟩ (by decide)) with hw1 | hw2
  · left; refine diamondLinExt₁.relPerm_injective (Equiv.ext fun i ↦ ?_)
    simpa [hw_def] using congrArg (fun u : Equiv.Perm (Fin 4) ↦ e₄ (u (e₄.symm i))) hw1
  · right; refine diamondLinExt₁.relPerm_injective (Equiv.ext fun i ↦ ?_)
    have hi : (diamondLinExt₁.relPerm σ) i = e₄ (Equiv.swap 1 2 (e₄.symm i)) := by
      simpa only [hw_def, Equiv.trans_apply, Equiv.apply_symm_apply] using
        congrArg (fun u : Equiv.Perm (Fin 4) ↦ e₄ (u (e₄.symm i))) hw2
    rw [hi]; fin_cases i <;> rfl

/-- On the non-chain diamond poset `Fin 2 × Fin 2`, every reference linear extension `π` yields
$W_0(X) = 1$ and $W_1(X) = X^2$ (reflecting the relative permutation `swap 1 2` of major index `2`).
-/
theorem linExtMajPoly_fin_two_prod_one (π : LinExt (Fin 2 × Fin 2)) :
    linExtMajPoly π 0 = 1 ∧ linExtMajPoly π 1 = Polynomial.X ^ 2 := by
  rw [linExtMajPoly_eq π diamondLinExt₁ 0, linExtMajPoly_eq π diamondLinExt₁ 1]
  rcases diamond_relPerm with ⟨_, hdes₂, hmaj₂⟩
  constructor <;>
    rw [linExtMajPoly_def, univ_linExt_diamond, Finset.filter_insert, Finset.filter_singleton] <;>
    simp [hdes₂, hmaj₂]

/-- On the diamond poset `Fin 2 × Fin 2`, the $1$-bounded $P$-partition generating polynomial
evaluates to $1 + X + 2 X^2 + X^3 + X^4$. -/
theorem pPartitionGenPoly_fin_two_prod_one :
    pPartitionGenPoly (Fin 2 × Fin 2) 1 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have hne : diamondLinExt₁ ≠ diamondLinExt₂ := fun h ↦ by
    have := congrArg (fun σ : LinExt (Fin 2 × Fin 2) ↦ (σ (0, 1)).val) h
    simp [diamondLinExt₁, diamondLinExt₂, diamondEquiv₁] at this
  rcases diamond_relPerm with ⟨_, hdes₂, hmaj₂⟩
  rw [pPartitionGenPoly_eq_sum_linExt diamondLinExt₁ 1]
  change ∑ σ ∈ (Finset.univ : Finset (LinExt (Fin 2 × Fin 2))), _ = _
  rw [univ_linExt_diamond, Finset.sum_pair hne, LinExt.relPerm_self,
    Equiv.Perm.descentCount_perm_one, Equiv.Perm.majorIndex_perm_one, hdes₂, hmaj₂,
    show Fintype.card (Fin 2 × Fin 2) = 4 by decide]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, mul_one, QAnalogue.polyQBinom_def,
    QAnalogue.qBinom_self, one_mul]
  rw [← QAnalogue.qBinom_sub_self _ (by decide : 4 ≤ 5), show 5 - 4 = 1 from rfl,
    QAnalogue.qBinom_one_right, QAnalogue.qInt_def]
  simp [Finset.sum_range_succ]; ring

end Witnesses

end Order
