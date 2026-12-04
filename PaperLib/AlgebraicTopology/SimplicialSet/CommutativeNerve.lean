module

public import PaperLib.AlgebraicTopology.SimplicialSet.Cohomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange

/-!
# Commutative Nerves, Central Quotients, Decalage Total Spaces, and Power Maps

This module develops the commutative nerve `SSet.commutativeNerve d G` (`N(ℤ_d, G)`) of pairwise
commuting `d`-torsion tuples in a group `G`, together with its canonical embedding into
`nerve (SingleObj G)`, functoriality, central inclusion from
`nerve (SingleObj (ULift (Multiplicative (ZMod d))))`, central quotient `SSet.barCommutativeNerve`
(`N̄(ℤ_d, G)`), decalage total space `SSet.commutativeTotalSpace` (`E(ℤ_d, G)`), power maps `ω_m`,
opposite involution, and algebraic fundamental groups `Γ(ℤ_d, G)` and `K(ℤ_d, G)`.

## Main declarations

* `SSet.CommutativeNerveSimplex`, `SSet.commutativeNerve`, `SSet.commutativeNerve.toNerve`,
  `SSet.commutativeNerve.toNerve_injective`, `SSet.commutativeNerve.map`:
  the simplicial set `N(ℤ_d, G)` of pairwise commuting `d`-torsion tuples, explicit face and
  degeneracy formulas, functoriality, and degreewise injective embedding into `nerve (SingleObj G)`.
* `SSet.zmodPowHom`, `SSet.commutativeNerve.iotaCentral`, `SSet.barCommutativeNerve`,
  `SSet.barCommutativeNerve.mk`, `SSet.barCommutativeNerve.mk_surjective`,
  `SSet.barCommutativeNerve.iotaCentral_comp_mk_const`:
  central inclusion from `nerve (SingleObj (ULift (Multiplicative (ZMod d))))` and central quotient
  `N̄(ℤ_d, G)` modulo the coordinatewise action of `⟨J⟩`.
* `SSet.commutativeTotalSpace`, `SSet.commutativeTotalSpace.proj`, `SSet.commutativeNerve.powerMap`,
  `SSet.commutativeNerve.zpowMap`, `SSet.barCommutativeNerve.powerMap`,
  `SSet.barCommutativeNerve.zpowMap`, `SSet.commutativeNerve.opIso`:
  decalage total space `E(ℤ_d, G)`, power maps `ω_m : N(ℤ_{md}, G) ⟶ N(ℤ_d, G)`, integer power
  endomorphisms, descent to `N̄(ℤ_d, G)`, and opposite involution `(N(ℤ_d, G)).op ≅ N(ℤ_d, G)`.
* `SSet.commutativeFundamentalGroup`, `SSet.commutativeTotalPi1`,
  `SSet.commutativeFundamentalGroup.toTorsionClosure`,
  `SSet.commutativeFundamentalGroup.toTorsionClosure_surjective`:
  fundamental groups `Γ(ℤ_d, G)` and `K(ℤ_d, G)`, canonical surjection onto the `d`-torsion
  closure, and witnesses on `Multiplicative (ZMod 2)` and `DihedralGroup 4`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace SSet

section IntervalProd

variable {G : Type u} [Monoid G]

/-- Ordered product of `g k` over indices `k : Fin n` with `a ≤ k < b`. -/
def intervalProd {n : ℕ} (g : Fin n → G) (a b : ℕ) : G :=
  (((List.finRange n).filter fun k ↦ a ≤ k.val && k.val < b).map g).prod

lemma intervalProd_of_ge {n : ℕ} (g : Fin n → G) {a b : ℕ} (h : b ≤ a) :
    intervalProd g a b = 1 := by
  have hnil : ((List.finRange n).filter fun k ↦ a ≤ k.val && k.val < b) = [] :=
    List.filter_eq_nil_iff.mpr fun k _ ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [intervalProd, hnil, List.map_nil, List.prod_nil]

@[simp]
lemma intervalProd_self {n : ℕ} (g : Fin n → G) (a : ℕ) : intervalProd g a a = 1 :=
  intervalProd_of_ge g le_rfl

lemma intervalProd_of_le_left {n : ℕ} (g : Fin n → G) {a b : ℕ} (ha : n ≤ a) :
    intervalProd g a b = 1 := by
  have hf : ((List.finRange n).filter fun k ↦ a ≤ k.val && k.val < b) = [] :=
    List.filter_eq_nil_iff.mpr fun k _ ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [intervalProd, hf, List.map_nil, List.prod_nil]

lemma intervalProd_mul_intervalProd {n : ℕ} (g : Fin n → G) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) : intervalProd g a b * intervalProd g b c = intervalProd g a c := by
  suffices h : ∀ l : List (Fin n), List.Pairwise (· < ·) l →
      (l.filter fun k ↦ a ≤ k.val && k.val < b) ++ (l.filter fun k ↦ b ≤ k.val && k.val < c) =
      l.filter fun k ↦ a ≤ k.val && k.val < c by
    simp only [intervalProd, ← List.prod_append, ← List.map_append,
      h (List.finRange n) (List.pairwise_lt_finRange n)]
  intro l hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.pairwise_cons] at hl; have ih' := ih hl.2; simp only [List.filter_cons]
      by_cases hx1 : a ≤ x.val ∧ x.val < b
      · rw [show (a ≤ x.val && x.val < b) = true by simp [hx1],
          show (b ≤ x.val && x.val < c) = false by simp; omega,
          show (a ≤ x.val && x.val < c) = true by simp; omega]; simp [ih']
      · by_cases hx2 : b ≤ x.val ∧ x.val < c
        · have hxs1 : (xs.filter fun k ↦ a ≤ k.val && k.val < b) = [] :=
            List.filter_eq_nil_iff.mpr fun y hy ↦ by
              have hxy : x.val < y.val := hl.1 y hy
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [hxs1, List.nil_append] at ih'
          rw [show (a ≤ x.val && x.val < b) = false by simp; omega,
            show (b ≤ x.val && x.val < c) = true by simp [hx2],
            show (a ≤ x.val && x.val < c) = true by simp; omega]; simp [hxs1, ih']
        · have h1 : (a ≤ x.val && x.val < b) = false := by simp; omega
          have h2 : (b ≤ x.val && x.val < c) = false := by simp; omega
          have h3 : (a ≤ x.val && x.val < c) = false := by simp; omega
          simp [h1, h2, h3, ih']

lemma intervalProd_succ_eq {n : ℕ} (g : Fin n → G) (k : Fin n) :
    intervalProd g k.val (k.val + 1) = g k := by
  have hsub : ((List.finRange n).filter fun j ↦ k.val ≤ j.val && j.val < k.val + 1) =
      (List.finRange n).filter (· == k) := by
    refine List.filter_congr fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
      exact (show (decide (k.val ≤ j.val) && decide (j.val < k.val + 1)) = false by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega).trans
          (beq_false_of_ne hjk).symm
  have hlen : ((List.finRange n).filter (· == k)).length = 1 :=
    (List.countP_eq_length_filter ..).symm.trans
      (List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange k))
  have hfilter : ((List.finRange n).filter fun j ↦ k.val ≤ j.val && j.val < k.val + 1) = [k] := by
    rw [hsub]
    match hf : (List.finRange n).filter (· == k) with
    | [] | _ :: _ :: _ => simp [hf] at hlen
    | [x] =>
        have hx : x ∈ (List.finRange n).filter (· == k) := by simp [hf]
        rw [List.mem_filter, beq_iff_eq] at hx; rw [hx.2]
  rw [intervalProd, hfilter, List.map_singleton, List.prod_singleton]

lemma intervalProd_two_step {n : ℕ} (g : Fin n → G) (k : Fin n) (hk : k.val + 1 < n) :
    intervalProd g k.val (k.val + 2) = g k * g ⟨k.val + 1, hk⟩ := by
  rw [← intervalProd_mul_intervalProd g (b := k.val + 1) (by omega) (by omega),
    intervalProd_succ_eq g k, intervalProd_succ_eq g ⟨k.val + 1, hk⟩]

lemma commute_list_prod_left {l : List G} {x : G} (h : ∀ y ∈ l, Commute x y) :
    Commute x l.prod := by
  induction l with
  | nil => exact Commute.one_right x
  | cons a t ih =>
      rw [List.prod_cons]; exact (h a List.mem_cons_self).mul_right
        (ih fun y hy ↦ h y (List.mem_cons_of_mem a hy))

lemma list_prod_pow_of_pairwise_commute {l : List G} (hl : ∀ x ∈ l, ∀ y ∈ l, Commute x y)
    (d : ℕ) : l.prod ^ d = (l.map (· ^ d)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons,
        (commute_list_prod_left fun y hy ↦
          hl a List.mem_cons_self y (List.mem_cons_of_mem a hy)).mul_pow,
        ih fun x hx y hy ↦ hl x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)]

lemma list_prod_eq_one_of_forall {l : List G} (h : ∀ x ∈ l, x = 1) : l.prod = 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.prod_cons, h a List.mem_cons_self, one_mul,
        ih fun y hy ↦ h y (List.mem_cons_of_mem a hy)]

lemma commute_intervalProd {n : ℕ} {g : Fin n → G} (hg : ∀ i j, Commute (g i) (g j))
    (a₁ b₁ a₂ b₂ : ℕ) : Commute (intervalProd g a₁ b₁) (intervalProd g a₂ b₂) := by
  refine (commute_list_prod_left fun x hx ↦ (commute_list_prod_left fun y hy ↦ ?_).symm).symm
  rw [List.mem_map] at hx hy; obtain ⟨i, _, rfl⟩ := hx; obtain ⟨j, _, rfl⟩ := hy; exact hg i j

lemma intervalProd_pow_eq_one {n : ℕ} {g : Fin n → G} {d : ℕ}
    (ht : ∀ i, g i ^ d = 1) (hc : ∀ i j, Commute (g i) (g j)) (a b : ℕ) :
    intervalProd g a b ^ d = 1 := by
  unfold intervalProd; rw [list_prod_pow_of_pairwise_commute]
  · refine list_prod_eq_one_of_forall fun x hx ↦ ?_
    rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy; exact ht i
  · intro x hx y hy
    rw [List.mem_map] at hx hy; obtain ⟨i, _, rfl⟩ := hx; obtain ⟨j, _, rfl⟩ := hy; exact hc i j

lemma intervalProd_comp {n m : ℕ} (g : Fin n → G) (φ : Fin (m + 1) →o Fin (n + 1))
    (a b : Fin (m + 1)) (hab : a ≤ b) :
    intervalProd (fun k : Fin m ↦ intervalProd g (φ k.castSucc).val (φ k.succ).val) a.val b.val =
      intervalProd g (φ a).val (φ b).val := by
  suffices hstep : ∀ d : ℕ, ∀ (a b : Fin (m + 1)), a.val + d = b.val →
      intervalProd (fun k : Fin m ↦ intervalProd g (φ k.castSucc).val (φ k.succ).val) a.val b.val =
        intervalProd g (φ a).val (φ b).val from hstep (b.val - a.val) a b (Nat.add_sub_of_le hab)
  intro d; induction d with
  | zero => intro a b h; have hab' : a = b := Fin.ext (by omega); subst hab'; simp
  | succ d ih =>
      intro a b h; have ha : a.val < m := by omega
      let a' : Fin (m + 1) := ⟨a.val + 1, by omega⟩
      rw [← intervalProd_mul_intervalProd _ (Nat.le_succ _) (by omega), intervalProd_succ_eq
        (fun k : Fin m ↦ intervalProd g (φ k.castSucc).val (φ k.succ).val) ⟨a.val, ha⟩,
        ih a' b (by simp [a']; omega)]
      exact intervalProd_mul_intervalProd g (φ.monotone (show a ≤ a' from Nat.le_succ a.val))
        (φ.monotone (show a' ≤ b by change a.val + 1 ≤ b.val; omega))

lemma map_intervalProd {H : Type v} [Monoid H] {n : ℕ} (g : Fin n → G) (f : G → H)
    (h1 : f 1 = 1)
    (hmul : ∀ x y, (∃ a b, x = intervalProd g a b) → (∃ c d, y = intervalProd g c d) →
      f (x * y) = f x * f y)
    (a b : ℕ) : f (intervalProd g a b) = intervalProd (f ∘ g) a b := by
  by_cases hab : b ≤ a
  · rw [intervalProd_of_ge g hab, intervalProd_of_ge (f ∘ g) hab, h1]
  · have hlt : a < b := Nat.lt_of_not_ge hab
    suffices hstep : ∀ d a b : ℕ, a + d = b →
        f (intervalProd g a b) = intervalProd (f ∘ g) a b from
      hstep (b - a) a b (Nat.add_sub_of_le (Nat.le_of_lt hlt))
    intro d; induction d with
    | zero => intro a b h; subst h; simp [h1]
    | succ d ih =>
        intro a b h
        rw [← intervalProd_mul_intervalProd g (b := a + 1) (Nat.le_succ a) (by omega),
          hmul _ _ ⟨a, a + 1, rfl⟩ ⟨a + 1, b, rfl⟩, ih (a + 1) b (by omega),
          ← intervalProd_mul_intervalProd (f ∘ g) (b := a + 1) (Nat.le_succ a) (by omega)]
        congr 1
        by_cases ha : a < n
        · rw [intervalProd_succ_eq g ⟨a, ha⟩, intervalProd_succ_eq (f ∘ g) ⟨a, ha⟩]; rfl
        · rw [intervalProd_of_le_left g (Nat.le_of_not_lt ha),
            intervalProd_of_le_left (f ∘ g) (Nat.le_of_not_lt ha), h1]

lemma intervalProd_rev_eq {n : ℕ} {g : Fin n → G} (hc : ∀ i j, Commute (g i) (g j))
    (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    intervalProd (fun k : Fin n ↦ g k.rev) a b = intervalProd g (n - b) (n - a) := by
  suffices hstep : ∀ d a b : ℕ, a + d = b → b ≤ n →
      intervalProd (fun k : Fin n ↦ g k.rev) a b = intervalProd g (n - b) (n - a) from
    hstep (b - a) a b (Nat.add_sub_of_le hab) hbn
  intro d; induction d with
  | zero => intro a b h _; subst h; simp
  | succ d ih =>
      intro a b h hbn; have ha : a < n := by omega
      rw [← intervalProd_mul_intervalProd (fun k : Fin n ↦ g k.rev) (b := a + 1) (Nat.le_succ a)
        (by omega), intervalProd_succ_eq (fun k : Fin n ↦ g k.rev) ⟨a, ha⟩,
        ih (a + 1) b (by omega) hbn,
        show (⟨a, ha⟩ : Fin n).rev = ⟨n - (a + 1), by omega⟩ by ext; simp [Fin.val_rev]]
      have hcomm : Commute (g ⟨n - (a + 1), by omega⟩) (intervalProd g (n - b) (n - (a + 1))) :=
        commute_list_prod_left fun y hy ↦ by
          rw [List.mem_map] at hy; obtain ⟨j, _, rfl⟩ := hy; exact hc _ j
      rw [hcomm.eq, ← intervalProd_succ_eq g ⟨n - (a + 1), by omega⟩,
        show n - (a + 1) + 1 = n - a by omega]
      exact intervalProd_mul_intervalProd g (by omega) (by omega)

end IntervalProd

section CommutativeNerveDef

/-- An `n`-simplex of the commutative nerve `N(ℤ_d, G)`: a tuple `coords : Fin n → G` of pairwise
commuting `d`-torsion elements of `G`. -/
@[ext]
structure CommutativeNerveSimplex (d : ℕ) (G : Type u) [Group G] (n : ℕ) : Type u where
  /-- The `n` group coordinates `(g₀, …, g_{n-1})`. -/
  coords : Fin n → G
  /-- Each coordinate is `d`-torsion (`g_i ^ d = 1`). -/
  pow_eq_one : ∀ i : Fin n, coords i ^ d = 1
  /-- All coordinates pairwise commute. -/
  commute : ∀ i j : Fin n, Commute (coords i) (coords j)

namespace CommutativeNerveSimplex

variable {d : ℕ} {G : Type u} [Group G]

/-- Pull back a `CommutativeNerveSimplex` along `φ : ⦋m⦌ ⟶ ⦋n⦌` by multiplying over each interval
`[φ k, φ (k + 1))`. -/
def map {m n : SimplexCategory} (φ : m ⟶ n) (x : CommutativeNerveSimplex d G n.len) :
    CommutativeNerveSimplex d G m.len where
  coords k := intervalProd x.coords (φ.toOrderHom k.castSucc).val (φ.toOrderHom k.succ).val
  pow_eq_one _ := intervalProd_pow_eq_one x.pow_eq_one x.commute _ _
  commute _ _ := commute_intervalProd x.commute _ _ _ _

lemma map_id (n : SimplexCategory) (x : CommutativeNerveSimplex d G n.len) :
    map (𝟙 n) x = x := by
  ext k; simpa [map] using intervalProd_succ_eq x.coords k

lemma map_comp {k m n : SimplexCategory} (φ : k ⟶ m) (ψ : m ⟶ n)
    (x : CommutativeNerveSimplex d G n.len) :
    map (φ ≫ ψ) x = map φ (map ψ x) := by
  ext i
  exact (intervalProd_comp x.coords ψ.toOrderHom (φ.toOrderHom i.castSucc)
    (φ.toOrderHom i.succ) (φ.toOrderHom.monotone (Fin.castSucc_le_succ i))).symm

end CommutativeNerveSimplex

/-- The commutative nerve `N(ℤ_d, G)` of a group `G` as a simplicial set, whose `n`-simplices are
pairwise commuting `n`-tuples of `d`-torsion elements of `G`. -/
def commutativeNerve (d : ℕ) (G : Type u) [Group G] : SSet.{u} where
  obj n := CommutativeNerveSimplex d G n.unop.len
  map φ := ↾CommutativeNerveSimplex.map φ.unop
  map_id n := ConcreteCategory.hom_ext _ _ (CommutativeNerveSimplex.map_id n.unop)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ (CommutativeNerveSimplex.map_comp ψ.unop φ.unop)

namespace commutativeNerve

/-- The unique `0`-simplex of `commutativeNerve d G`. -/
def pt (d : ℕ) (G : Type u) [Group G] : (commutativeNerve d G) _⦋0⦌ where
  coords := Fin.elim0
  pow_eq_one i := i.elim0
  commute i := i.elim0

instance instUniqueZero (d : ℕ) (G : Type u) [Group G] : Unique ((commutativeNerve d G) _⦋0⦌) where
  default := pt d G
  uniq x := by apply CommutativeNerveSimplex.ext; funext i; exact i.elim0

/-- Construct a `1`-simplex of `commutativeNerve d G` from a `d`-torsion element `g : G`. -/
def edge {d : ℕ} {G : Type u} [Group G] (g : G) (hg : g ^ d = 1) : (commutativeNerve d G) _⦋1⦌ where
  coords _ := g
  pow_eq_one _ := hg
  commute _ _ := Commute.refl g

@[simp]
lemma edge_coords {d : ℕ} {G : Type u} [Group G] (g : G) (hg : g ^ d = 1) (i : Fin 1) :
    (edge g hg).coords i = g := rfl

/-- Construct a `2`-simplex of `commutativeNerve d G` from a pair of commuting `d`-torsion
elements `(g₀, g₁)`. -/
def simplex₂ {d : ℕ} {G : Type u} [Group G] (g₀ g₁ : G) (h₀ : g₀ ^ d = 1) (h₁ : g₁ ^ d = 1)
    (hc : Commute g₀ g₁) : (commutativeNerve d G) _⦋2⦌ where
  coords := ![g₀, g₁]
  pow_eq_one i := by fin_cases i <;> assumption
  commute i j := by
    fin_cases i <;> fin_cases j <;> first | exact Commute.refl _ | exact hc | exact hc.symm

@[simp]
lemma δ_zero_coords {d : ℕ} {G : Type u} [Group G] {n : ℕ} (x : (commutativeNerve d G) _⦋n + 1⦌)
    (k : Fin n) : ((commutativeNerve d G).δ 0 x).coords k = x.coords k.succ := by
  change intervalProd x.coords
    ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom k.castSucc).val
    ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom k.succ).val = x.coords k.succ
  exact intervalProd_succ_eq x.coords k.succ

@[simp]
lemma δ_last_coords {d : ℕ} {G : Type u} [Group G] {n : ℕ} (x : (commutativeNerve d G) _⦋n + 1⦌)
    (k : Fin n) :
    ((commutativeNerve d G).δ (Fin.last (n + 1)) x).coords k = x.coords k.castSucc := by
  have h1 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom k.castSucc = k.castSucc.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
  have h2 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom k.succ = k.succ.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
  change intervalProd x.coords
    ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom k.castSucc).val
    ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom k.succ).val = x.coords k.castSucc
  rw [h1, h2]; exact intervalProd_succ_eq x.coords k.castSucc

lemma δ_inner_coords {d : ℕ} {G : Type u} [Group G] {n : ℕ} (i : Fin (n + 2))
    (x : (commutativeNerve d G) _⦋n + 1⦌) (k : Fin n) :
    ((commutativeNerve d G).δ i x).coords k =
      if k.val + 1 < i.val then x.coords k.castSucc
      else if k.val + 1 = i.val then x.coords k.castSucc * x.coords k.succ
      else x.coords k.succ := by
  change intervalProd x.coords (i.succAbove k.castSucc).val (i.succAbove k.succ).val = _
  split_ifs with hlt heq
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
    exact intervalProd_succ_eq x.coords k.castSucc
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
    exact intervalProd_two_step x.coords k.castSucc (by simp)
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
    exact intervalProd_succ_eq x.coords k.succ

@[simp]
lemma δ_zero_simplex₂ {d : ℕ} {G : Type u} [Group G] (g₀ g₁ : G) (h₀ : g₀ ^ d = 1)
    (h₁ : g₁ ^ d = 1) (hc : Commute g₀ g₁) :
    (commutativeNerve d G).δ 0 (simplex₂ g₀ g₁ h₀ h₁ hc) = edge g₁ h₁ := by
  apply CommutativeNerveSimplex.ext; funext k; fin_cases k
  simpa [simplex₂] using δ_zero_coords (simplex₂ g₀ g₁ h₀ h₁ hc) 0

@[simp]
lemma δ_two_simplex₂ {d : ℕ} {G : Type u} [Group G] (g₀ g₁ : G) (h₀ : g₀ ^ d = 1)
    (h₁ : g₁ ^ d = 1) (hc : Commute g₀ g₁) :
    (commutativeNerve d G).δ 2 (simplex₂ g₀ g₁ h₀ h₁ hc) = edge g₀ h₀ := by
  apply CommutativeNerveSimplex.ext; funext k; fin_cases k
  simpa [simplex₂] using δ_last_coords (simplex₂ g₀ g₁ h₀ h₁ hc) 0

@[simp]
lemma δ_one_simplex₂ {d : ℕ} {G : Type u} [Group G] (g₀ g₁ : G) (h₀ : g₀ ^ d = 1)
    (h₁ : g₁ ^ d = 1) (hc : Commute g₀ g₁) :
    (commutativeNerve d G).δ 1 (simplex₂ g₀ g₁ h₀ h₁ hc) =
      edge (g₀ * g₁) (by rw [hc.mul_pow, h₀, h₁, mul_one]) := by
  apply CommutativeNerveSimplex.ext; funext k; fin_cases k
  simpa [simplex₂] using δ_inner_coords (1 : Fin 3) (simplex₂ g₀ g₁ h₀ h₁ hc) 0

lemma σ_coords {d : ℕ} {G : Type u} [Group G] {n : ℕ} (j : Fin (n + 1))
    (x : CommutativeNerveSimplex d G n) (k : Fin (n + 1)) :
    ((commutativeNerve d G).σ j x).coords k =
      if hlt : k.val < j.val then x.coords ⟨k.val, by omega⟩
      else if heq : k.val = j.val then 1
      else x.coords ⟨k.val - 1, by omega⟩ := by
  change intervalProd x.coords (j.predAbove k.castSucc).val (j.predAbove k.succ).val = _
  split_ifs with hlt heq
  · rw [Fin.predAbove_of_le_castSucc j k.castSucc (by rw [Fin.le_def]; simp; omega),
      Fin.predAbove_of_le_castSucc j k.succ (by rw [Fin.le_def]; simp; omega)]
    exact intervalProd_succ_eq x.coords ⟨k.val, by omega⟩
  · rw [Fin.predAbove_of_le_castSucc j k.castSucc (by rw [Fin.le_def]; simp; omega),
      Fin.predAbove_of_castSucc_lt j k.succ (by rw [Fin.lt_def]; simp; omega)]
    simp [heq]
  · rw [Fin.predAbove_of_castSucc_lt j k.castSucc (by rw [Fin.lt_def]; simp; omega),
      Fin.predAbove_of_castSucc_lt j k.succ (by rw [Fin.lt_def]; simp; omega)]
    have hsub : k.val - 1 + 1 = k.val := by omega
    simpa [hsub] using intervalProd_succ_eq x.coords ⟨k.val - 1, by omega⟩

@[simp]
lemma σ_zero_pt {d : ℕ} {G : Type u} [Group G] :
    (commutativeNerve d G).σ 0 (pt d G) = edge 1 (one_pow d) := by
  apply CommutativeNerveSimplex.ext; funext k; fin_cases k
  simpa using σ_coords (0 : Fin 1) (pt d G) 0

/-- The canonical simplicial morphism `N(ℤ_d, G) ⟶ nerve (SingleObj G)` sending a `1`-simplex
`edge g` to the edge `g` of `nerve (SingleObj G)`. -/
def toNerve (d : ℕ) (G : Type u) [Group G] : commutativeNerve d G ⟶ nerve (SingleObj G) :=
  homToNerveSingleObj (fun e ↦ e.coords 0)
    (fun v ↦ by rw [Subsingleton.elim v (pt d G), σ_zero_pt]; rfl)
    (fun τ ↦ by
      have h0 : ((commutativeNerve d G).δ 0 τ).coords 0 = τ.coords 1 := δ_zero_coords τ 0
      have h2 : ((commutativeNerve d G).δ 2 τ).coords 0 = τ.coords 0 := δ_last_coords τ 0
      have h1 : ((commutativeNerve d G).δ 1 τ).coords 0 = τ.coords 0 * τ.coords 1 := by
        simpa using δ_inner_coords (1 : Fin 3) τ 0
      rw [h0, h1, h2, (τ.commute 0 1).eq])

@[simp]
lemma edgeElem_toNerve_app {d : ℕ} {G : Type u} [Group G] (e : (commutativeNerve d G) _⦋1⦌) :
    nerve.edgeElem ((toNerve d G).app (op ⦋1⦌) e) = e.coords 0 :=
  edgeElem_homToNerveSingleObj_app _ _ _ e

/-- The canonical embedding `commutativeNerve.toNerve d G : N(ℤ_d, G) ⟶ nerve (SingleObj G)` is
injective in every simplicial degree `n`. -/
theorem toNerve_injective (d : ℕ) (G : Type u) [Group G] (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((toNerve d G).app n) := by
  rcases n with ⟨n⟩; intro x y hxy; apply CommutativeNerveSimplex.ext; funext k
  let α : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe k.castSucc k.succ (Fin.castSucc_le_succ k)
  have hstep : nerve.edgeElem ((toNerve d G).app (op ⦋1⦌) ((commutativeNerve d G).map α.op x)) =
      nerve.edgeElem ((toNerve d G).app (op ⦋1⦌) ((commutativeNerve d G).map α.op y)) := by
    have hx := ConcreteCategory.congr_hom ((toNerve d G).naturality α.op) x
    have hy := ConcreteCategory.congr_hom ((toNerve d G).naturality α.op) y
    exact congrArg nerve.edgeElem
      (hx.trans ((congrArg ((nerve (SingleObj G)).map α.op) hxy).trans hy.symm))
  rw [edgeElem_toNerve_app, edgeElem_toNerve_app] at hstep
  exact (intervalProd_succ_eq x.coords k).symm.trans (hstep.trans (intervalProd_succ_eq y.coords k))

/-- General functoriality of `commutativeNerve`: any function `f : G → H` sending `1 ↦ 1`,
mapping `d₁`-torsion elements to `d₂`-torsion elements, and preserving products of pairwise
commuting `d₁`-torsion elements induces a simplicial map `N(ℤ_{d₁}, G) ⟶ N(ℤ_{d₂}, H)`. -/
def mapOfTorsion {d₁ d₂ : ℕ} {G H : Type u} [Group G] [Group H] (f : G → H) (hf1 : f 1 = 1)
    (hpow : ∀ g : G, g ^ d₁ = 1 → f g ^ d₂ = 1)
    (hmul : ∀ x y : G, x ^ d₁ = 1 → y ^ d₁ = 1 → Commute x y → f (x * y) = f x * f y)
    (hcomm : ∀ x y : G, x ^ d₁ = 1 → y ^ d₁ = 1 → Commute x y → Commute (f x) (f y)) :
    commutativeNerve d₁ G ⟶ commutativeNerve d₂ H where
  app n := ↾fun x ↦
    { coords := f ∘ x.coords
      pow_eq_one := fun i ↦ hpow (x.coords i) (x.pow_eq_one i)
      commute := fun i j ↦ hcomm _ _ (x.pow_eq_one i) (x.pow_eq_one j) (x.commute i j) }
  naturality n m φ := by
    ext x; apply CommutativeNerveSimplex.ext; funext k
    exact map_intervalProd x.coords f hf1
      (fun u v ⟨a, b, hu⟩ ⟨c, e, hv⟩ ↦ by
        subst hu; subst hv
        exact hmul _ _ (intervalProd_pow_eq_one x.pow_eq_one x.commute a b)
          (intervalProd_pow_eq_one x.pow_eq_one x.commute c e)
          (commute_intervalProd x.commute a b c e))
      _ _

/-- Functoriality of `commutativeNerve d` on group homomorphisms `f : G →* H`. -/
def map (d : ℕ) {G H : Type u} [Group G] [Group H] (f : G →* H) :
    commutativeNerve d G ⟶ commutativeNerve d H :=
  mapOfTorsion f f.map_one (fun g hg ↦ by rw [← map_pow, hg, map_one])
    (fun x y _ _ _ ↦ f.map_mul x y) (fun _ _ _ _ h ↦ h.map f)

@[simp]
lemma map_app_coords (d : ℕ) {G H : Type u} [Group G] [Group H] (f : G →* H)
    (n : SimplexCategoryᵒᵖ) (x : (commutativeNerve d G).obj n) (k : Fin n.unop.len) :
    ((map d f).app n x).coords k = f (x.coords k) := rfl

@[simp]
lemma map_id (d : ℕ) (G : Type u) [Group G] :
    map d (MonoidHom.id G) = 𝟙 (commutativeNerve d G) := by
  ext n x; apply CommutativeNerveSimplex.ext; rfl

lemma map_comp (d : ℕ) {G H K : Type u} [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) :
    map d (g.comp f) = map d f ≫ map d g := by
  ext n x; apply CommutativeNerveSimplex.ext; rfl

end commutativeNerve
end CommutativeNerveDef

section CentralQuotient

/-- Group homomorphism `Multiplicative (ZMod d) →* G` sending `1 : ZMod d` to a `d`-torsion
element `J : G` (`J ^ d = 1`), defined uniformly for all `d : ℕ` (including `d = 0`). -/
def zmodPowHom (d : ℕ) {G : Type u} [Group G] (J : G) (hJd : J ^ d = 1) :
    Multiplicative (ZMod d) →* G :=
  match d with
  | 0 =>
      { toFun := fun a ↦ J ^ (Multiplicative.toAdd a : ℤ)
        map_one' := zpow_zero J
        map_mul' := fun a b ↦ zpow_add J (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  | d + 1 =>
      { toFun := fun a ↦ J ^ (Multiplicative.toAdd a).val
        map_one' := by change J ^ (0 : ZMod (d + 1)).val = 1; simp
        map_mul' := fun a b ↦ by
          change J ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b : ZMod (d + 1)).val) =
            J ^ (Multiplicative.toAdd a).val * J ^ (Multiplicative.toAdd b).val
          rw [← pow_add, ZMod.val_add]
          let s := (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val
          have hmod : (d + 1) * (s / (d + 1)) + s % (d + 1) = s := Nat.div_add_mod s (d + 1)
          change J ^ (s % (d + 1)) = J ^ s; conv_rhs => rw [← hmod]
          rw [pow_add, pow_mul, hJd, one_pow, one_mul] }

lemma zmodPowHom_pow_eq_one (d : ℕ) {G : Type u} [Group G] (J : G) (hJd : J ^ d = 1)
    (a : Multiplicative (ZMod d)) : zmodPowHom d J hJd a ^ d = 1 := by
  cases d with
  | zero => exact pow_zero _
  | succ d =>
      change (J ^ (Multiplicative.toAdd a).val) ^ (d + 1) = 1
      rw [← pow_mul, mul_comm, pow_mul, hJd, one_pow]

lemma zmodPowHom_commute (d : ℕ) {G : Type u} [Group G] (J : G) (hJd : J ^ d = 1)
    (a b : Multiplicative (ZMod d)) :
    Commute (zmodPowHom d J hJd a) (zmodPowHom d J hJd b) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Central inclusion `nerve (SingleObj (ULift (Multiplicative (ZMod d)))) ⟶ commutativeNerve d G`
induced by a `d`-torsion element `J : G`. -/
def commutativeNerve.iotaCentral (d : ℕ) {G : Type u} [Group G] (J : G) (hJd : J ^ d = 1) :
    nerve (SingleObj (ULift.{u} (Multiplicative (ZMod d)))) ⟶ commutativeNerve d G where
  app n := ↾fun F ↦
    { coords := fun k ↦ zmodPowHom d J hJd (F.map' k.val (k.val + 1)).down
      pow_eq_one := fun k ↦ zmodPowHom_pow_eq_one d J hJd _
      commute := fun i j ↦ zmodPowHom_commute d J hJd _ _ }
  naturality n m φ := by
    apply ConcreteCategory.hom_ext; intro F; apply CommutativeNerveSimplex.ext; funext k
    let a := φ.unop.toOrderHom k.castSucc; let b := φ.unop.toOrderHom k.succ
    have hab : a ≤ b := φ.unop.toOrderHom.monotone (Fin.castSucc_le_succ k)
    change zmodPowHom d J hJd (F.map (homOfLE hab)).down =
      intervalProd (fun r : Fin n.unop.len ↦ zmodPowHom d J hJd (F.map' r.val (r.val + 1)).down)
        a.val b.val
    suffices hstep : ∀ s : ℕ, ∀ (u v : Fin (n.unop.len + 1)) (huv : u ≤ v), u.val + s = v.val →
        zmodPowHom d J hJd (F.map (homOfLE huv)).down =
          intervalProd (fun r : Fin n.unop.len ↦ zmodPowHom d J hJd (F.map' r.val (r.val + 1)).down)
            u.val v.val from hstep (b.val - a.val) a b hab (Nat.add_sub_of_le hab)
    intro s; induction s with
    | zero =>
        intro u v huv h; have heq : u = v := Fin.ext (by omega); subst heq
        have hid : F.map (homOfLE huv) = (1 : ULift.{u} (Multiplicative (ZMod d))) := F.map_id u
        rw [hid]; simp
    | succ s ih =>
        intro u v huv h; have hu : u.val < n.unop.len := by omega
        let u' : Fin (n.unop.len + 1) := ⟨u.val + 1, by omega⟩
        have h1 : u ≤ u' := Nat.le_succ u.val; have h2 : u' ≤ v := by simp [Fin.le_def, u']; omega
        let x₁ : ULift.{u} (Multiplicative (ZMod d)) := F.map (homOfLE h1)
        let x₂ : ULift.{u} (Multiplicative (ZMod d)) := F.map (homOfLE h2)
        have hmul' : (F.map (homOfLE huv) : ULift.{u} (Multiplicative (ZMod d))).down =
            x₂.down * x₁.down := congrArg ULift.down (F.map_comp (homOfLE h1) (homOfLE h2))
        rw [hmul', map_mul, (zmodPowHom_commute d J hJd x₂.down x₁.down).eq,
          ih u' v h2 (by simp [u']; omega),
          ← intervalProd_mul_intervalProd _ (b := u'.val) (Nat.le_succ _) (by simp [u']; omega)]
        exact congrArg (· * _) (intervalProd_succ_eq
          (fun r : Fin n.unop.len ↦ zmodPowHom d J hJd (F.map' r.val (r.val + 1)).down)
          ⟨u.val, hu⟩).symm

/-- Coordinatewise `⟨J⟩`-orbit equivalence relation on `n`-simplices of `commutativeNerve d G`:
`x ~ y` iff for every `i`, `y.coords i = J ^ k * x.coords i` for some `k : ℤ`. -/
def barCommutativeNerveSetoid (d : ℕ) (G : Type u) [Group G] (J : G) (n : ℕ) :
    Setoid (CommutativeNerveSimplex d G n) where
  r x y := ∀ i : Fin n, ∃ k : ℤ, y.coords i = J ^ k * x.coords i
  iseqv :=
    ⟨fun _ _ ↦ ⟨0, by simp⟩,
      fun h i ↦ let ⟨k, hk⟩ := h i
        ⟨-k, by rw [hk, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]⟩,
      fun h₁ h₂ i ↦ let ⟨k₁, hk₁⟩ := h₁ i; let ⟨k₂, hk₂⟩ := h₂ i
        ⟨k₂ + k₁, by rw [hk₂, hk₁, ← mul_assoc, ← zpow_add]⟩⟩

lemma commute_zpow_of_mem_center {G : Type u} [Group G] {J : G} (hJc : J ∈ Subgroup.center G)
    (k : ℤ) (x : G) : Commute (J ^ k) x :=
  (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hJc k) x).symm

lemma intervalProd_zpow_mul_left {n : ℕ} {G : Type u} [Group G] {J : G}
    (hJc : J ∈ Subgroup.center G) (g : Fin n → G) (e : Fin n → ℤ) (a b : ℕ) :
    ∃ k : ℤ, intervalProd (fun i ↦ J ^ e i * g i) a b = J ^ k * intervalProd g a b := by
  suffices h : ∀ l : List (Fin n),
      ∃ k : ℤ, (l.map fun i ↦ J ^ e i * g i).prod = J ^ k * (l.map g).prod from
    h ((List.finRange n).filter fun k ↦ a ≤ k.val && k.val < b)
  intro l; induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
      obtain ⟨k, hk⟩ := ih; refine ⟨e x + k, ?_⟩
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hk, zpow_add, mul_assoc,
        ← mul_assoc (g x), (commute_zpow_of_mem_center hJc k (g x)).symm.eq, mul_assoc, mul_assoc]

/-- The central quotient simplicial set `N̄(ℤ_d, G)` obtained from `commutativeNerve d G` by
quotienting each degree by the coordinatewise action of the central subgroup `⟨J⟩`. -/
def barCommutativeNerve (d : ℕ) (G : Type u) [Group G] (J : G) (hJc : J ∈ Subgroup.center G) :
    SSet.{u} where
  obj n := Quotient (barCommutativeNerveSetoid d G J n.unop.len)
  map φ := ↾Quotient.map' (CommutativeNerveSimplex.map φ.unop) (fun x y hxy k ↦ by
    choose e he using hxy
    change ∃ m : ℤ, intervalProd y.coords _ _ = J ^ m * intervalProd x.coords _ _
    rw [show y.coords = fun i ↦ J ^ e i * x.coords i from funext he]
    exact intervalProd_zpow_mul_left hJc x.coords e _ _)
  map_id n := by
    apply ConcreteCategory.hom_ext; intro q
    refine Quotient.inductionOn' q fun x ↦
      congrArg Quotient.mk'' (CommutativeNerveSimplex.map_id _ x)
  map_comp φ ψ := by
    apply ConcreteCategory.hom_ext; intro q
    refine Quotient.inductionOn' q fun x ↦
      congrArg Quotient.mk'' (CommutativeNerveSimplex.map_comp ψ.unop φ.unop x)

namespace barCommutativeNerve

/-- The canonical quotient morphism `N(ℤ_d, G) ⟶ N̄(ℤ_d, G)`. -/
def mk (d : ℕ) (G : Type u) [Group G] (J : G) (hJc : J ∈ Subgroup.center G) :
    commutativeNerve d G ⟶ barCommutativeNerve d G J hJc where
  app n := ↾fun x ↦ @Quotient.mk'' _ (barCommutativeNerveSetoid d G J n.unop.len) x
  naturality _ _ _ := rfl

/-- The quotient projection `barCommutativeNerve.mk` is degreewise surjective. -/
theorem mk_surjective (d : ℕ) (G : Type u) [Group G] (J : G) (hJc : J ∈ Subgroup.center G)
    (n : SimplexCategoryᵒᵖ) : Function.Surjective ((mk d G J hJc).app n) :=
  @Quotient.mk''_surjective _ (barCommutativeNerveSetoid d G J n.unop.len)

/-- The central inclusion `iotaCentral` becomes constant after composing with
`barCommutativeNerve.mk`. -/
theorem iotaCentral_comp_mk_const (d : ℕ) (G : Type u) [Group G] (J : G)
    (hJc : J ∈ Subgroup.center G) (hJd : J ^ d = 1) (n : SimplexCategoryᵒᵖ)
    (F₁ F₂ : (nerve (SingleObj (ULift.{u} (Multiplicative (ZMod d))))).obj n) :
    ((commutativeNerve.iotaCentral d J hJd ≫ mk d G J hJc).app n) F₁ =
      ((commutativeNerve.iotaCentral d J hJd ≫ mk d G J hJc).app n) F₂ := by
  refine @Quotient.sound' _ (barCommutativeNerveSetoid d G J n.unop.len) _ _ fun i ↦ ?_
  have hmem : ∀ a : Multiplicative (ZMod d), ∃ k : ℤ, zmodPowHom d J hJd a = J ^ k := fun a ↦ by
    cases d with
    | zero => exact ⟨Multiplicative.toAdd a, rfl⟩
    | succ d => exact ⟨((Multiplicative.toAdd a).val : ℤ), (zpow_natCast J _).symm⟩
  obtain ⟨k₁, hk₁⟩ := hmem (F₁.map' i.val (i.val + 1)).down
  obtain ⟨k₂, hk₂⟩ := hmem (F₂.map' i.val (i.val + 1)).down
  refine ⟨k₂ - k₁, ?_⟩
  change zmodPowHom d J hJd (F₂.map' i.val (i.val + 1)).down =
    J ^ (k₂ - k₁) * zmodPowHom d J hJd (F₁.map' i.val (i.val + 1)).down
  rw [hk₁, hk₂, ← zpow_add, sub_add_cancel]

end barCommutativeNerve
end CentralQuotient

section TotalSpace

/-- The decalage total space `E(ℤ_d, G)` of `commutativeNerve d G`, with `n`-simplices
`G × (commutativeNerve d G) _⦋n⦌` and simplicial structure
`φ*(g₀, g) = (g₀ * ∏_{0 ≤ r < φ 0} g_r, φ* g)`. -/
def commutativeTotalSpace (d : ℕ) (G : Type u) [Group G] : SSet.{u} where
  obj n := G × CommutativeNerveSimplex d G n.unop.len
  map φ := ↾fun p ↦
    (p.1 * intervalProd p.2.coords 0 (φ.unop.toOrderHom 0).val,
      CommutativeNerveSimplex.map φ.unop p.2)
  map_id n := by
    apply ConcreteCategory.hom_ext; intro p
    exact Prod.ext ((congrArg (p.1 * ·) (intervalProd_self p.2.coords 0)).trans (mul_one p.1))
      (CommutativeNerveSimplex.map_id n.unop p.2)
  map_comp {n m k} φ ψ := by
    apply ConcreteCategory.hom_ext; intro p
    refine Prod.ext ?_ (CommutativeNerveSimplex.map_comp ψ.unop φ.unop p.2)
    change p.1 * intervalProd p.2.coords 0 ((ψ.unop ≫ φ.unop).toOrderHom 0).val =
      (p.1 * intervalProd p.2.coords 0 (φ.unop.toOrderHom 0).val) *
        intervalProd (CommutativeNerveSimplex.map φ.unop p.2).coords 0 (ψ.unop.toOrderHom 0).val
    rw [mul_assoc]; congr 1
    have hc : intervalProd (CommutativeNerveSimplex.map φ.unop p.2).coords 0
        (ψ.unop.toOrderHom 0).val =
        intervalProd p.2.coords (φ.unop.toOrderHom 0).val
          (φ.unop.toOrderHom (ψ.unop.toOrderHom 0)).val :=
      intervalProd_comp p.2.coords φ.unop.toOrderHom 0 (ψ.unop.toOrderHom 0) (Fin.zero_le _)
    rw [hc]
    exact (intervalProd_mul_intervalProd p.2.coords (Nat.zero_le _)
      (φ.unop.toOrderHom.monotone (Fin.zero_le _))).symm

namespace commutativeTotalSpace

/-- The canonical projection `E(ℤ_d, G) ⟶ N(ℤ_d, G)` forgetting the basepoint coordinate `g₀`. -/
def proj (d : ℕ) (G : Type u) [Group G] : commutativeTotalSpace d G ⟶ commutativeNerve d G where
  app _ := ↾fun p ↦ p.2
  naturality _ _ _ := rfl

@[simp]
lemma proj_app {d : ℕ} {G : Type u} [Group G] (n : SimplexCategoryᵒᵖ)
    (p : (commutativeTotalSpace d G).obj n) : (proj d G).app n p = p.2 := rfl

@[simp]
lemma δ_zero_fst {d : ℕ} {G : Type u} [Group G] {n : ℕ}
    (p : (commutativeTotalSpace d G) _⦋n + 1⦌) :
    ((commutativeTotalSpace d G).δ 0 p).1 = p.1 * p.2.coords 0 := by
  change p.1 * intervalProd p.2.coords 0 1 = p.1 * p.2.coords 0
  exact congrArg (p.1 * ·) (intervalProd_succ_eq p.2.coords 0)

lemma δ_succ_fst {d : ℕ} {G : Type u} [Group G] {n : ℕ} (i : Fin (n + 1))
    (p : (commutativeTotalSpace d G) _⦋n + 1⦌) :
    ((commutativeTotalSpace d G).δ i.succ p).1 = p.1 := by
  change p.1 * intervalProd p.2.coords 0 (i.succ.succAbove (0 : Fin (n + 1))).val = p.1
  rw [Fin.succAbove_of_castSucc_lt i.succ (0 : Fin (n + 1)) (Fin.succ_pos i)]; simp

@[simp]
lemma σ_fst {d : ℕ} {G : Type u} [Group G] {n : ℕ} (j : Fin (n + 1))
    (p : (commutativeTotalSpace d G) _⦋n⦌) :
    ((commutativeTotalSpace d G).σ j p).1 = p.1 := by
  change p.1 * intervalProd p.2.coords 0 (j.predAbove 0).val = p.1; simp [Fin.predAbove]

end commutativeTotalSpace
end TotalSpace

section PowerAndOp

namespace commutativeNerve

/-- The power map `ω_m : N(ℤ_{m * d}, G) ⟶ N(ℤ_d, G)` raising each coordinate to the `m`-th
power. -/
def powerMap (d m : ℕ) (G : Type u) [Group G] :
    commutativeNerve (m * d) G ⟶ commutativeNerve d G :=
  mapOfTorsion (fun g : G ↦ g ^ m) (one_pow m) (fun g hg ↦ by rw [← pow_mul, hg])
    (fun _ _ _ _ h ↦ h.mul_pow m) (fun _ _ _ _ h ↦ (h.pow_left m).pow_right m)

@[simp]
lemma powerMap_app_coords (d m : ℕ) (G : Type u) [Group G] (n : SimplexCategoryᵒᵖ)
    (x : (commutativeNerve (m * d) G).obj n) (k : Fin n.unop.len) :
    ((powerMap d m G).app n x).coords k = x.coords k ^ m := rfl

/-- The integer power endomorphism `N(ℤ_d, G) ⟶ N(ℤ_d, G)` raising each coordinate to `m : ℤ`. -/
def zpowMap (d : ℕ) (m : ℤ) (G : Type u) [Group G] :
    commutativeNerve d G ⟶ commutativeNerve d G :=
  mapOfTorsion (fun g : G ↦ g ^ m) (one_zpow m)
    (fun g hg ↦ by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow])
    (fun _ _ _ _ h ↦ h.mul_zpow m) (fun _ _ _ _ h ↦ (h.zpow_left m).zpow_right m)

@[simp]
lemma zpowMap_app_coords (d : ℕ) (m : ℤ) (G : Type u) [Group G] (n : SimplexCategoryᵒᵖ)
    (x : (commutativeNerve d G).obj n) (k : Fin n.unop.len) :
    ((zpowMap d m G).app n x).coords k = x.coords k ^ m := rfl

/-- The opposite involution isomorphism `(commutativeNerve d G).op ≅ commutativeNerve d G` sending
each tuple `(g₀, …, g_{n-1})` to its coordinate reversal `(g_{n-1}, …, g₀)`. -/
def opIso (d : ℕ) (G : Type u) [Group G] :
    (commutativeNerve d G).op ≅ commutativeNerve d G :=
  NatIso.ofComponents
    (fun n ↦ Equiv.toIso
      { toFun := fun x ↦
          { coords := fun k ↦ (opObjEquiv x).coords k.rev
            pow_eq_one := fun k ↦ (opObjEquiv x).pow_eq_one k.rev
            commute := fun i j ↦ (opObjEquiv x).commute i.rev j.rev }
        invFun := fun x ↦ opObjEquiv.symm
          { coords := fun k ↦ x.coords k.rev
            pow_eq_one := fun k ↦ x.pow_eq_one k.rev
            commute := fun i j ↦ x.commute i.rev j.rev }
        left_inv := fun x ↦ by
          apply opObjEquiv.injective; apply CommutativeNerveSimplex.ext; funext k
          change (opObjEquiv x).coords k.rev.rev = (opObjEquiv x).coords k; simp
        right_inv := fun x ↦ by
          apply CommutativeNerveSimplex.ext; funext k
          change x.coords k.rev.rev = x.coords k; simp })
    (fun {n m} φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      apply CommutativeNerveSimplex.ext; funext k
      change intervalProd (opObjEquiv x).coords
          ((SimplexCategory.rev.map φ.unop).toOrderHom k.rev.castSucc).val
          ((SimplexCategory.rev.map φ.unop).toOrderHom k.rev.succ).val =
        intervalProd (fun r : Fin n.unop.len ↦ (opObjEquiv x).coords r.rev)
          (φ.unop.toOrderHom k.castSucc).val (φ.unop.toOrderHom k.succ).val
      rw [intervalProd_rev_eq (opObjEquiv x).commute _ _
        (φ.unop.toOrderHom.monotone (Fin.castSucc_le_succ k))
        (Nat.le_of_lt_succ (φ.unop.toOrderHom k.succ).isLt)]
      congr 1
      · simp only [SimplexCategory.rev_map_apply, SimplexCategory.rev_obj, Fin.val_rev,
          Fin.rev_castSucc, Fin.rev_rev]; omega
      · simp only [SimplexCategory.rev_map_apply, SimplexCategory.rev_obj, Fin.val_rev,
          Fin.rev_succ, Fin.rev_rev]; omega)

@[simp]
lemma opIso_hom_app_coords (d : ℕ) (G : Type u) [Group G] (n : SimplexCategoryᵒᵖ)
    (x : (commutativeNerve d G).op.obj n) (k : Fin n.unop.len) :
    ((opIso d G).hom.app n x).coords k = (opObjEquiv x).coords k.rev := rfl

@[simp]
lemma opIso_inv_app_coords (d : ℕ) (G : Type u) [Group G] (n : SimplexCategoryᵒᵖ)
    (x : (commutativeNerve d G).obj n) (k : Fin n.unop.len) :
    (opObjEquiv ((opIso d G).inv.app n x)).coords k = x.coords k.rev := rfl

end commutativeNerve

namespace barCommutativeNerve

/-- Descent of `ω_m : N(ℤ_{m * d}, G) ⟶ N(ℤ_d, G)` to `N̄(ℤ_{m * d}, G) ⟶ N̄(ℤ_d, G)`. -/
def powerMap (d m : ℕ) (G : Type u) [Group G] (J : G) (hJc : J ∈ Subgroup.center G) :
    barCommutativeNerve (m * d) G J hJc ⟶ barCommutativeNerve d G J hJc where
  app n := ↾Quotient.map' ((commutativeNerve.powerMap d m G).app n) (fun x y hxy i ↦ by
    obtain ⟨k, hk⟩ := hxy i; refine ⟨m * k, ?_⟩
    change y.coords i ^ m = J ^ (m * k : ℤ) * x.coords i ^ m
    rw [hk, (commute_zpow_of_mem_center hJc k (x.coords i)).mul_pow, ← zpow_natCast (J ^ k),
      ← zpow_mul, mul_comm k m])
  naturality _ _ φ := by
    ext q; refine Quotient.inductionOn' q fun x ↦
      congrArg Quotient.mk'' (ConcreteCategory.congr_hom
        ((commutativeNerve.powerMap d m G).naturality φ) x)

lemma mk_comp_powerMap (d m : ℕ) (G : Type u) [Group G] (J : G) (hJc : J ∈ Subgroup.center G) :
    mk (m * d) G J hJc ≫ powerMap d m G J hJc =
      commutativeNerve.powerMap d m G ≫ mk d G J hJc := rfl

/-- Descent of the integer power endomorphism `g ↦ g ^ m` to `N̄(ℤ_d, G)`. -/
def zpowMap (d : ℕ) (m : ℤ) (G : Type u) [Group G] (J : G) (hJc : J ∈ Subgroup.center G) :
    barCommutativeNerve d G J hJc ⟶ barCommutativeNerve d G J hJc where
  app n := ↾Quotient.map' ((commutativeNerve.zpowMap d m G).app n) (fun x y hxy i ↦ by
    obtain ⟨k, hk⟩ := hxy i; refine ⟨k * m, ?_⟩
    change y.coords i ^ m = J ^ (k * m) * x.coords i ^ m
    rw [hk, (commute_zpow_of_mem_center hJc k (x.coords i)).mul_zpow, ← zpow_mul])
  naturality _ _ φ := by
    ext q; refine Quotient.inductionOn' q fun x ↦
      congrArg Quotient.mk'' (ConcreteCategory.congr_hom
        ((commutativeNerve.zpowMap d m G).naturality φ) x)

lemma mk_comp_zpowMap (d : ℕ) (m : ℤ) (G : Type u) [Group G] (J : G) (hJc : J ∈ Subgroup.center G) :
    mk d G J hJc ≫ zpowMap d m G J hJc = commutativeNerve.zpowMap d m G ≫ mk d G J hJc := rfl

end barCommutativeNerve
end PowerAndOp

section FundamentalGroups

/-- The algebraic fundamental group `Γ(ℤ_d, G) := π₁(N(ℤ_d, G))` of the commutative nerve. -/
def commutativeFundamentalGroup (d : ℕ) (G : Type u) [Group G] : Type u :=
  pi1 (commutativeNerve d G)

instance instGroupCommutativeFundamentalGroup (d : ℕ) (G : Type u) [Group G] :
    Group (commutativeFundamentalGroup d G) :=
  inferInstanceAs (Group (pi1 (commutativeNerve d G)))

/-- The algebraic fundamental group `K(ℤ_d, G) := π₁(E(ℤ_d, G))` of the decalage total space. -/
def commutativeTotalPi1 (d : ℕ) (G : Type u) [Group G] : Type u :=
  pi1 (commutativeTotalSpace d G)

instance instGroupCommutativeTotalPi1 (d : ℕ) (G : Type u) [Group G] :
    Group (commutativeTotalPi1 d G) :=
  inferInstanceAs (Group (pi1 (commutativeTotalSpace d G)))

namespace commutativeFundamentalGroup

/-- The canonical homomorphism `Γ(ℤ_d, G) →* G` induced by `commutativeNerve.toNerve d G`. -/
def toGroup (d : ℕ) (G : Type u) [Group G] : commutativeFundamentalGroup d G →* G :=
  (pi1NerveAdjunctionEquiv (commutativeNerve d G) G).symm (commutativeNerve.toNerve d G)

@[simp]
lemma toGroup_of {d : ℕ} {G : Type u} [Group G] (e : (commutativeNerve d G) _⦋1⦌) :
    toGroup d G (pi1.of e) = e.coords 0 :=
  (pi1NerveAdjunctionEquiv_symm_of (commutativeNerve.toNerve d G) e).trans
    (commutativeNerve.edgeElem_toNerve_app e)

/-- The canonical homomorphism `Γ(ℤ_d, G) →* Subgroup.closure {g : G | g ^ d = 1}` mapping each
generator `pi1.of e` to its `d`-torsion coordinate `e.coords 0`. -/
def toTorsionClosure (d : ℕ) (G : Type u) [Group G] :
    commutativeFundamentalGroup d G →* Subgroup.closure {g : G | g ^ d = 1} :=
  pi1.lift (fun e ↦ ⟨e.coords 0, Subgroup.subset_closure (e.pow_eq_one 0)⟩) fun τ ↦ by
    apply Subtype.ext
    have h0 : ((commutativeNerve d G).δ 0 τ).coords 0 = τ.coords 1 :=
      commutativeNerve.δ_zero_coords τ 0
    have h2 : ((commutativeNerve d G).δ 2 τ).coords 0 = τ.coords 0 :=
      commutativeNerve.δ_last_coords τ 0
    have h1 : ((commutativeNerve d G).δ 1 τ).coords 0 = τ.coords 0 * τ.coords 1 := by
      simpa using commutativeNerve.δ_inner_coords (1 : Fin 3) τ 0
    change ((commutativeNerve d G).δ 0 τ).coords 0 * ((commutativeNerve d G).δ 2 τ).coords 0 =
      ((commutativeNerve d G).δ 1 τ).coords 0
    rw [h0, h1, h2, (τ.commute 0 1).eq]

@[simp]
lemma toTorsionClosure_of {d : ℕ} {G : Type u} [Group G] (e : (commutativeNerve d G) _⦋1⦌) :
    (toTorsionClosure d G (pi1.of e) : G) = e.coords 0 :=
  congrArg Subtype.val (pi1.lift_of _ _ e)

/-- The homomorphism `Γ(ℤ_d, G) →* Subgroup.closure {g : G | g ^ d = 1}` is surjective. -/
theorem toTorsionClosure_surjective (d : ℕ) (G : Type u) [Group G] :
    Function.Surjective (toTorsionClosure d G) := by
  intro ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨pi1.of (commutativeNerve.edge x hx), Subtype.ext (toTorsionClosure_of _)⟩
  | one => exact ⟨1, map_one _⟩
  | mul x y _ _ ihx ihy =>
      obtain ⟨a, ha⟩ := ihx; obtain ⟨b, hb⟩ := ihy
      exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
  | inv x _ ihx => obtain ⟨a, ha⟩ := ihx; exact ⟨a⁻¹, by rw [map_inv, ha]; rfl⟩

end commutativeFundamentalGroup

/-- The homomorphism `K(ℤ_d, G) →* Γ(ℤ_d, G)` induced by `commutativeTotalSpace.proj`. -/
def commutativeTotalPi1.toCommutativeFundamentalGroup (d : ℕ) (G : Type u) [Group G] :
    commutativeTotalPi1 d G →* commutativeFundamentalGroup d G :=
  pi1.map (commutativeTotalSpace.proj d G)

end FundamentalGroups

section Witnesses

/-- Non-vacuity witness: `Γ(ℤ_2, Multiplicative (ZMod 2))` is nontrivial. -/
instance instNontrivialCommutativeFundamentalGroupTwoZModTwo :
    Nontrivial (commutativeFundamentalGroup 2 (Multiplicative (ZMod 2))) := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₁ : g₁ ^ 2 = 1 := by
    rw [sq]; change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; decide
  refine ⟨⟨pi1.of (commutativeNerve.edge g₁ hg₁), 1, fun h ↦ ?_⟩⟩
  have hval := congrArg (commutativeFundamentalGroup.toGroup 2 (Multiplicative (ZMod 2))) h
  simp only [commutativeFundamentalGroup.toGroup_of, commutativeNerve.edge_coords, map_one] at hval
  exact (by decide : g₁ ≠ 1) hval

/-- Non-vacuity witness: `Γ(ℤ_2, DihedralGroup 4)` is nontrivial. -/
instance instNontrivialCommutativeFundamentalGroupTwoDihedralFour :
    Nontrivial (commutativeFundamentalGroup 2 (DihedralGroup 4)) := by
  have hsr : (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 := by decide
  refine ⟨⟨pi1.of (commutativeNerve.edge (DihedralGroup.sr 0) hsr), 1, fun h ↦ ?_⟩⟩
  have hval := congrArg (commutativeFundamentalGroup.toGroup 2 (DihedralGroup 4)) h
  simp only [commutativeFundamentalGroup.toGroup_of, commutativeNerve.edge_coords, map_one] at hval
  exact (by decide : DihedralGroup.sr (0 : ZMod 4) ≠ 1) hval

/-- Negative witness: `DihedralGroup.sr 0` and `DihedralGroup.sr 1` are `2`-torsion in
`DihedralGroup 4`, yet no `2`-simplex of `commutativeNerve 2 (DihedralGroup 4)` has coordinates
`(sr 0, sr 1)` because they do not commute. -/
theorem not_exists_simplex₂_dihedralFour_sr0_sr1 :
    ¬ ∃ τ : (commutativeNerve 2 (DihedralGroup 4)) _⦋2⦌,
      τ.coords 0 = DihedralGroup.sr 0 ∧ τ.coords 1 = DihedralGroup.sr 1 := by
  rintro ⟨τ, h0, h1⟩
  have hc : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 1 =
      DihedralGroup.sr 1 * DihedralGroup.sr 0 := by
    have h := (τ.commute 0 1).eq; rwa [h0, h1] at h
  exact (by decide : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 1 ≠
    DihedralGroup.sr 1 * DihedralGroup.sr 0) hc

end Witnesses
end SSet
