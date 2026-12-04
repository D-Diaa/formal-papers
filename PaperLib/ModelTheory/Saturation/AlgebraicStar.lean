module

public import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

import Mathlib.Order.Filter.FilterProduct

/-!
# Algebraic and Order-Theoretic Ultrapower Star Calculus

This module develops the algebraic and order-theoretic star-set calculus on nonstandard ultrapowers
^{*}G = G^I / \mathcal{U}$ (`Filter.Germ`).

We construct the injective diagonal monoid and additive monoid homomorphisms into `Filter.Germ`,
the internal star subgroup ^{*}H \le {}^{*}G$ of a subgroup $H \le G$, pointwise algebraic set
identities and $n$-fold product/sum representation sets, strict monotonicity of diagonal embeddings,
ray and positivity-cone extensions, translation-monotonicity instances on `Filter.Germ`, and $n$-ary
product and sum sublevel extensions.

## Main declarations

- `Filter.Germ.constMonoidHom`, `Filter.Germ.constAddMonoidHom`, `Filter.Germ.const_injective`:
  injective diagonal monoid homomorphisms $G \hookrightarrow G^I / l$.
- `Ultrafilter.starSubgroup`, `Ultrafilter.starAddSubgroup`: internal star-subgroup extensions
  ^{*}H \le {}^{*}G$ for $H \le G$.
- `Filter.Germ.coe_list_prod`, `Filter.Germ.coe_list_sum`, `Ultrafilter.starSet_mul`,
  `Ultrafilter.starSet_add`, `Ultrafilter.starSet_inv`, `Ultrafilter.starSet_neg`,
  `Ultrafilter.starSet_div`, `Ultrafilter.starSet_sub`, `Ultrafilter.starSet_one`,
  `Ultrafilter.starSet_zero`, `Ultrafilter.starSet_list_prod`, `Ultrafilter.starSet_list_sum`,
  `Ultrafilter.starSet_ofFn_prod`, `Ultrafilter.starSet_ofFn_sum`,
  `Ultrafilter.starTupleSet_ofFn_prod_eq`, `Ultrafilter.starTupleSet_ofFn_sum_eq`: pointwise
  algebraic operations and $n$-fold product/sum representation sets on internal star sets.
- `Filter.Germ.germ_const_lt_iff`, `Filter.Germ.const_strictMono`, `Ultrafilter.starSet_Iic`,
  `Ultrafilter.starSet_Ici`, `Ultrafilter.starSet_Iio`, `Ultrafilter.starSet_Ioi`,
  `Ultrafilter.starSet_setOf_pos`, `Filter.Germ.instMulLeftMono`, `Filter.Germ.instAddLeftMono`,
  `Filter.Germ.instMulRightMono`, `Filter.Germ.instAddRightMono`,
  `Filter.Germ.instMulLeftStrictMono`, `Filter.Germ.instAddLeftStrictMono`,
  `Filter.Germ.instMulRightStrictMono`, `Filter.Germ.instAddRightStrictMono`,
  `Ultrafilter.starTupleSet_prod_le`, `Ultrafilter.starTupleSet_sum_le`,
  `Ultrafilter.starTupleSet_prod_lt`, `Ultrafilter.starTupleSet_sum_lt`: ordered ultrapowers,
  order rays, positivity cones, and $n$-ary sublevel sets.
-/

@[expose] public section

section MulOneClassUltrapowers

open Filter

universe u v

variable {I : Type v} {G : Type u}

/-- For any proper (`NeBot`) filter $l$ on $I$, the diagonal embedding $g \mapsto {}^{*}g$ into
`Filter.Germ l G` is injective. -/
theorem _root_.Filter.Germ.const_injective {l : Filter I} [l.NeBot] :
    Function.Injective (fun g : G ↦ (↑g : Germ l G)) :=
  fun _ _ ↦ Germ.const_inj.mp

variable [MulOneClass G]

/-- The diagonal embedding $g \mapsto {}^{*}g$ of a type $G$ with unital multiplication into its
filter-germ quotient `Filter.Germ l G` bundled as a monoid homomorphism. -/
@[to_additive
/-- The diagonal embedding $g \mapsto {}^{*}g$ of a type $G$ with unital addition into its
filter-germ quotient `Filter.Germ l G` bundled as an additive monoid homomorphism. -/]
def _root_.Filter.Germ.constMonoidHom (l : Filter I) : G →* Germ l G where
  toFun g := (↑g : Germ l G)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional characterization of `Filter.Germ.constMonoidHom` on underlying functions. -/
@[to_additive
/-- Definitional characterization of `Filter.Germ.constAddMonoidHom` on underlying functions. -/]
theorem _root_.Filter.Germ.constMonoidHom_def (l : Filter I) :
    ⇑(Germ.constMonoidHom l : G →* Germ l G) = fun g : G ↦ (↑g : Germ l G) :=
  rfl

/-- Applying `Filter.Germ.constMonoidHom` evaluates to the constant germ coercion. -/
@[to_additive (attr := simp)
/-- Applying `Filter.Germ.constAddMonoidHom` evaluates to the constant germ coercion. -/]
lemma _root_.Filter.Germ.constMonoidHom_apply (l : Filter I) (g : G) :
    Germ.constMonoidHom l g = (↑g : Germ l G) :=
  rfl

attribute [grind =] Germ.constMonoidHom_apply Germ.constAddMonoidHom_apply

/-- For any proper (`NeBot`) filter $l$ on $I$, the diagonal monoid homomorphism
`Filter.Germ.constMonoidHom` is injective. -/
@[to_additive
/-- For any proper (`NeBot`) filter $l$ on $I$, the diagonal additive monoid homomorphism
`Filter.Germ.constAddMonoidHom` is injective. -/]
theorem _root_.Filter.Germ.constMonoidHom_injective {l : Filter I} [l.NeBot] :
    Function.Injective (Germ.constMonoidHom l : G →* Germ l G) :=
  Germ.const_injective

end MulOneClassUltrapowers

section GroupStarSubgroups

open Filter

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u} [Group G]

namespace Ultrafilter

/-- Given a subgroup $H \le G$, its internal star extension ^{*}H$ forms a subgroup of the
ultrapower ^{*}G = G^I / \mathcal{U}$. -/
@[to_additive
/-- Given an additive subgroup $H \le G$, its internal star extension ^{*}H$ forms an additive
subgroup of the ultrapower ^{*}G = G^I / \mathcal{U}$. -/]
def starSubgroup (H : Subgroup G) : Subgroup (Germ (U : Filter I) G) where
  carrier := U.starSet H
  one_mem' := (const_mem_starSet U).mpr H.one_mem
  mul_mem' {x y} := Germ.inductionOn₂ x y fun fx fy hx hy ↦ by
    rw [← Germ.coe_mul, coe_mem_starSet]
    exact (((coe_mem_starSet U fx).mp hx).and ((coe_mem_starSet U fy).mp hy)).mono
      fun _ h ↦ H.mul_mem h.1 h.2
  inv_mem' {x} := Germ.inductionOn x fun fx hx ↦ by
    rw [← Germ.coe_inv, coe_mem_starSet]
    exact ((coe_mem_starSet U fx).mp hx).mono fun _ ↦ H.inv_mem

/-- Definitional carrier characterization of `Ultrafilter.starSubgroup`. -/
@[to_additive
/-- Definitional carrier characterization of `Ultrafilter.starAddSubgroup`. -/]
theorem starSubgroup_def (H : Subgroup G) :
    (U.starSubgroup H).carrier = U.starSet H :=
  rfl

/-- The underlying set of `Ultrafilter.starSubgroup` is `Ultrafilter.starSet`. -/
@[to_additive (attr := simp)
/-- The underlying set of `Ultrafilter.starAddSubgroup` is `Ultrafilter.starSet`. -/]
lemma coe_starSubgroup (H : Subgroup G) :
    (U.starSubgroup H : Set (Germ (U : Filter I) G)) = U.starSet H :=
  rfl

attribute [grind =] coe_starSubgroup coe_starAddSubgroup

/-- An element belongs to `Ultrafilter.starSubgroup` if and only if it belongs to
`Ultrafilter.starSet`. -/
@[to_additive (attr := simp)
/-- An element belongs to `Ultrafilter.starAddSubgroup` if and only if it belongs to
`Ultrafilter.starSet`. -/]
lemma mem_starSubgroup_iff {H : Subgroup G} {x : Germ (U : Filter I) G} :
    x ∈ U.starSubgroup H ↔ x ∈ U.starSet H :=
  Iff.rfl

attribute [grind =] mem_starSubgroup_iff mem_starAddSubgroup_iff

/-- The internal star subgroup of the trivial subgroup $\bot \le G$ is $\bot \le {}^{*}G$. -/
@[to_additive (attr := simp)
/-- The internal star additive subgroup of $\bot \le G$ is $\bot \le {}^{*}G$. -/]
lemma starSubgroup_bot :
    U.starSubgroup (⊥ : Subgroup G) = ⊥ := by
  rw [← SetLike.coe_set_eq, coe_starSubgroup, Subgroup.coe_bot, Subgroup.coe_bot,
    starSet_singleton]
  rfl

/-- The internal star subgroup of the full subgroup $\top \le G$ is $\top \le {}^{*}G$. -/
@[to_additive (attr := simp)
/-- The internal star additive subgroup of $\top \le G$ is $\top \le {}^{*}G$. -/]
lemma starSubgroup_top :
    U.starSubgroup (⊤ : Subgroup G) = ⊤ :=
  SetLike.coe_injective (by simp)

/-- Internal star-subgroup formation reflects and preserves subgroup inclusion. -/
@[to_additive (attr := simp)
/-- Internal star-additive-subgroup formation reflects and preserves subgroup inclusion. -/]
lemma starSubgroup_le_starSubgroup_iff {H K : Subgroup G} :
    U.starSubgroup H ≤ U.starSubgroup K ↔ H ≤ K := by
  rw [← SetLike.coe_subset_coe, coe_starSubgroup, coe_starSubgroup, starSet_subset_starSet_iff,
    SetLike.coe_subset_coe]

/-- Internal star-subgroup formation is injective on subgroups of $G$. -/
@[to_additive (attr := simp)
/-- Internal star-additive-subgroup formation is injective on additive subgroups of $G$. -/]
lemma starSubgroup_inj {H K : Subgroup G} :
    U.starSubgroup H = U.starSubgroup K ↔ H = K := by
  rw [← SetLike.coe_set_eq, coe_starSubgroup, coe_starSubgroup, starSet_inj, SetLike.coe_set_eq]

end Ultrafilter

end GroupStarSubgroups

section PointwiseStarSets

open Filter
open scoped Pointwise

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u}

namespace Ultrafilter

/-- For any subsets $A, B \subseteq G$ of a type with multiplication, the internal extension of
their pointwise product satisfies ^{*}(A \cdot B) = {}^{*}A \cdot {}^{*}B$. -/
@[to_additive (attr := simp)
/-- For any subsets $A, B \subseteq G$ of a type with addition, the internal extension of their
pointwise sum satisfies ^{*}(A + B) = {}^{*}A + {}^{*}B$. -/]
theorem starSet_mul [Mul G] (A B : Set G) :
    U.starSet (A * B) = U.starSet A * U.starSet B :=
  U.starSet_image2 (· * ·) A B

attribute [grind =] starSet_mul starSet_add

/-- For any subset $A \subseteq G$ of a type with inversion, the internal extension of its
pointwise inverse satisfies ^{*}(A^{-1}) = ({}^{*}A)^{-1}$. -/
@[to_additive (attr := simp)
/-- For any subset $A \subseteq G$ of a type with negation, the internal extension of its pointwise
negation satisfies ^{*}(-A) = -{}^{*}A$. -/]
theorem starSet_inv [Inv G] (A : Set G) :
    U.starSet A⁻¹ = (U.starSet A)⁻¹ :=
  U.starSet_preimage Inv.inv A

attribute [grind =] starSet_inv starSet_neg

/-- For any subsets $A, B \subseteq G$ of a type with division, the internal extension of their
pointwise quotient satisfies ^{*}(A / B) = {}^{*}A / {}^{*}B$. -/
@[to_additive (attr := simp)
/-- For any subsets $A, B \subseteq G$ of a type with subtraction, the internal extension of their
pointwise difference satisfies ^{*}(A - B) = {}^{*}A - {}^{*}B$. -/]
theorem starSet_div [Div G] (A B : Set G) :
    U.starSet (A / B) = U.starSet A / U.starSet B :=
  U.starSet_image2 (· / ·) A B

attribute [grind =] starSet_div starSet_sub

/-- The internal extension of the singleton identity subset $\{1\} \subseteq G$ is
$\{1\} \subseteq {}^{*}G$. -/
@[to_additive (attr := simp)
/-- The internal extension of the singleton zero subset $\{0\} \subseteq G$ is
$\{0\} \subseteq {}^{*}G$. -/]
theorem starSet_one [One G] :
    U.starSet (1 : Set G) = (1 : Set (Germ (U : Filter I) G)) :=
  starSet_singleton U 1

attribute [grind =] starSet_one starSet_zero

end Ultrafilter

end PointwiseStarSets

section MonoidUltrapowers

open Filter
open scoped Pointwise

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u} [Monoid G]

/-- The product of a list of filter germs formed from a family $f : \mathrm{Fin}\,n \to I \to G$ is
the germ of the coordinatewise list products. -/
@[to_additive (attr := simp, norm_cast)
/-- The sum of a list of filter germs formed from a family $f : \mathrm{Fin}\,n \to I \to G$ is the
germ of the coordinatewise list sums. -/]
lemma _root_.Filter.Germ.coe_list_prod {l : Filter I} {n : ℕ} (f : Fin n → I → G) :
    (List.ofFn fun k ↦ (f k : Germ l G)).prod =
      ((fun i ↦ (List.ofFn fun k ↦ f k i).prod) : Germ l G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, ← Germ.coe_mul]
    congr 1
    funext i
    exact (congrArg List.prod (List.ofFn_succ (f := fun k ↦ f k i))).symm

namespace Ultrafilter

/-- The internal extension commutes with iterated pointwise products of lists of subsets of a
monoid $G$. -/
@[to_additive (attr := simp)
/-- The internal extension commutes with iterated pointwise sums of lists of subsets of an additive
monoid $G$. -/]
theorem starSet_list_prod (L : List (Set G)) :
    U.starSet L.prod = (L.map U.starSet).prod := by
  induction L with
  | nil => exact starSet_one U
  | cons A L ih => simp [ih]

/-- The internal extension of the set of $n$-fold products from $T_0, \dots, T_{n-1} \subseteq G$
equals the set of $n$-fold products from ^{*}T_0, \dots, {}^{*}T_{n-1} \subseteq {}^{*}G$. -/
@[to_additive
/-- The internal extension of the set of $n$-fold sums from $T_0, \dots, T_{n-1} \subseteq G$
equals the set of $n$-fold sums from ^{*}T_0, \dots, {}^{*}T_{n-1} \subseteq {}^{*}G$. -/]
theorem starSet_ofFn_prod {n : ℕ} (T : Fin n → Set G) :
    U.starSet {g : G | ∃ a : Fin n → G, (∀ k, a k ∈ T k) ∧ (List.ofFn a).prod = g} =
      {x : Germ (U : Filter I) G | ∃ y : Fin n → Germ (U : Filter I) G,
        (∀ k, y k ∈ U.starSet (T k)) ∧ (List.ofFn y).prod = x} := by
  ext x
  induction x using Germ.inductionOn with
  | h f =>
    constructor
    · intro hf
      have hne : (U.starSet {g : G | ∃ a : Fin n → G,
          (∀ k, a k ∈ T k) ∧ (List.ofFn a).prod = g}).Nonempty :=
        ⟨(f : Germ (U : Filter I) G), hf⟩
      rw [starSet_nonempty_iff] at hne
      obtain ⟨_, ⟨a₀, ha₀, rfl⟩⟩ := hne
      rw [coe_mem_starSet] at hf
      classical
      have hchoice : ∀ i : I, ∃ a : Fin n → G, (∀ k, a k ∈ T k) ∧
          ((∃ b : Fin n → G, (∀ k, b k ∈ T k) ∧ (List.ofFn b).prod = f i) →
            (List.ofFn a).prod = f i) := by
        intro i
        by_cases hi : ∃ b : Fin n → G, (∀ k, b k ∈ T k) ∧ (List.ofFn b).prod = f i
        · rcases hi with ⟨b, hb, hbprod⟩
          exact ⟨b, hb, fun _ ↦ hbprod⟩
        · exact ⟨a₀, ha₀, fun h ↦ False.elim (hi h)⟩
      choose a haT ha_prod using hchoice
      refine ⟨fun k ↦ ((fun i ↦ a i k) : Germ (U : Filter I) G),
        fun k ↦ (coe_mem_starSet U _).mpr (Eventually.of_forall fun i ↦ haT i k), ?_⟩
      rw [Germ.coe_list_prod, Germ.coe_eq]
      exact hf.mono fun i hi ↦ ha_prod i hi
    · rintro ⟨y, hyT, hyprod⟩
      obtain ⟨fy, rfl⟩ := exists_tuple_rep U y
      rw [coe_mem_starSet]
      have hy_ev : ∀ᶠ i in U, ∀ k, fy k i ∈ T k :=
        eventually_all.mpr fun k ↦ (coe_mem_starSet U _).mp (hyT k)
      have hprod_ev : ∀ᶠ i in U, (List.ofFn fun k ↦ fy k i).prod = f i := by
        rw [Germ.coe_list_prod] at hyprod
        exact Germ.coe_eq.mp hyprod
      exact (hy_ev.and hprod_ev).mono fun i ⟨hiT, hiprod⟩ ↦ ⟨fun k ↦ fy k i, hiT, hiprod⟩

/-- For any subsets $T_0, \dots, T_{n-1} \subseteq G$ and $g \in G$, the internal extension of the
set of $n$-tuple product representations of $g$ satisfies
^{*}\{a \in \prod_{k=0}^{n-1} T_k \mid \prod_{k=0}^{n-1} a_k = g\} =
\{y \in \prod_{k=0}^{n-1} {}^{*}T_k \mid \prod_{k=0}^{n-1} y_k = {}^{*}g\}$. -/
@[to_additive
/-- For any subsets $T_0, \dots, T_{n-1} \subseteq G$ and $g \in G$, the internal extension of the
set of $n$-tuple sum representations of $g$ satisfies
^{*}\{a \in \prod_{k=0}^{n-1} T_k \mid \sum_{k=0}^{n-1} a_k = g\} =
\{y \in \prod_{k=0}^{n-1} {}^{*}T_k \mid \sum_{k=0}^{n-1} y_k = {}^{*}g\}$. -/]
theorem starTupleSet_ofFn_prod_eq {n : ℕ} (T : Fin n → Set G) (g : G) :
    U.starTupleSet {a : Fin n → G | (∀ k, a k ∈ T k) ∧ (List.ofFn a).prod = g} =
      {y : Fin n → Germ (U : Filter I) G |
        (∀ k, y k ∈ U.starSet (T k)) ∧ (List.ofFn y).prod = (g : Germ (U : Filter I) G)} := by
  ext y
  obtain ⟨f, rfl⟩ := exists_tuple_rep U y
  simp only [coe_mem_starTupleSet, Set.mem_ofPred, eventually_and, eventually_all,
    coe_mem_starSet, Germ.coe_list_prod]
  exact and_congr_right' Germ.coe_eq.symm

end Ultrafilter

end MonoidUltrapowers

section PreorderUltrapowers

open Filter

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u} [Preorder G]

/-- For any proper (`NeBot`) filter $l$ on $I$, a constant germ ^{*}a$ is strictly less than
^{*}b$ in `Filter.Germ l G` if and only if $a < b$. -/
@[simp, norm_cast]
lemma _root_.Filter.Germ.germ_const_lt_iff {l : Filter I} [l.NeBot] {a b : G} :
    (a : Germ l G) < (b : Germ l G) ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, Germ.const_le_iff, Germ.const_le_iff]

/-- For any proper (`NeBot`) filter $l$ on $I$, the diagonal embedding $g \mapsto {}^{*}g$ into
`Filter.Germ l G` is strictly monotone. -/
theorem _root_.Filter.Germ.const_strictMono {l : Filter I} [l.NeBot] :
    StrictMono (fun g : G ↦ (↑g : Germ l G)) :=
  fun _ _ ↦ Germ.germ_const_lt_iff.mpr

namespace Ultrafilter

/-- For any $a \in G$, the internal extension of the lower closed ray $(-\infty, a]$ is
$(-\infty, {}^{*}a]$. -/
@[simp, grind =]
theorem starSet_Iic (a : G) :
    U.starSet (Set.Iic a) = Set.Iic (a : Germ (U : Filter I) G) :=
  Set.ext fun x ↦ Germ.inductionOn x fun _ ↦ by
    simp only [coe_mem_starSet, Set.mem_Iic]
    exact Germ.coe_le.symm

/-- For any $a \in G$, the internal extension of the upper closed ray $[a, \infty)$ is
$[{}^{*}a, \infty)$. -/
@[simp, grind =]
theorem starSet_Ici (a : G) :
    U.starSet (Set.Ici a) = Set.Ici (a : Germ (U : Filter I) G) :=
  Set.ext fun x ↦ Germ.inductionOn x fun _ ↦ by
    simp only [coe_mem_starSet, Set.mem_Ici]
    exact Germ.coe_le.symm

/-- For any $a \in G$, the internal extension of the lower open ray $(-\infty, a)$ is
$(-\infty, {}^{*}a)$. -/
@[simp, grind =]
theorem starSet_Iio (a : G) :
    U.starSet (Set.Iio a) = Set.Iio (a : Germ (U : Filter I) G) :=
  Set.ext fun x ↦ Germ.inductionOn x fun _ ↦ by
    simp only [coe_mem_starSet, Set.mem_Iio]
    exact Germ.coe_lt.symm

/-- For any $a \in G$, the internal extension of the upper open ray $(a, \infty)$ is
$({}^{*}a, \infty)$. -/
@[simp, grind =]
theorem starSet_Ioi (a : G) :
    U.starSet (Set.Ioi a) = Set.Ioi (a : Germ (U : Filter I) G) :=
  Set.ext fun x ↦ Germ.inductionOn x fun _ ↦ by
    simp only [coe_mem_starSet, Set.mem_Ioi]
    exact Germ.coe_lt.symm

/-- The internal extension of the strict positive cone $\{g \in G \mid 0 < g\}$ is
$\{x \in {}^{*}G \mid 0 < x\}$. -/
@[simp, grind =]
theorem starSet_setOf_pos [Zero G] :
    U.starSet {g : G | 0 < g} = {x : Germ (U : Filter I) G | 0 < x} :=
  starSet_Ioi U 0

end Ultrafilter

end PreorderUltrapowers

section OrderedGroupUltrapowers

open Filter

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u}

namespace Filter.Germ

/-- If left multiplication on $G$ is monotone, then left multiplication on `Filter.Germ l G` is
monotone. -/
@[to_additive
/-- If left addition on $G$ is monotone, then left addition on `Filter.Germ l G` is monotone. -/]
instance instMulLeftMono [LE G] [Mul G] [MulLeftMono G] {l : Filter I} :
    MulLeftMono (Germ l G) :=
  ⟨fun f g h ↦ Germ.inductionOn₃ f g h fun _ _ _ hgh ↦
    Germ.coe_le.mpr ((Germ.coe_le.mp hgh).mono fun _ hi ↦ mul_le_mul_right hi _)⟩

/-- If right multiplication on $G$ is monotone, then right multiplication on `Filter.Germ l G` is
monotone. -/
@[to_additive
/-- If right addition on $G$ is monotone, then right addition on `Filter.Germ l G` is monotone. -/]
instance instMulRightMono [LE G] [Mul G] [MulRightMono G] {l : Filter I} :
    MulRightMono (Germ l G) :=
  ⟨fun f g h ↦ Germ.inductionOn₃ f g h fun _ _ _ hgh ↦
    Germ.coe_le.mpr ((Germ.coe_le.mp hgh).mono fun _ hi ↦ mul_le_mul_left hi _)⟩

/-- If $G$ is a left-cancellative partially ordered type with monotone left multiplication, then
left multiplication on `Filter.Germ l G` is strictly monotone. -/
@[to_additive
/-- If $G$ is a left-cancellative partially ordered type with monotone left addition, then left
addition on `Filter.Germ l G` is strictly monotone. -/]
instance instMulLeftStrictMono [PartialOrder G] [Mul G] [IsLeftCancelMul G]
    [MulLeftMono G] {l : Filter I} :
    MulLeftStrictMono (Germ l G) :=
  ⟨fun f _ _ hgh ↦ lt_of_le_of_ne (mul_le_mul_right (le_of_lt hgh) f)
    (fun heq ↦ ne_of_lt hgh (mul_left_cancel heq))⟩

/-- If $G$ is a right-cancellative partially ordered type with monotone right multiplication, then
right multiplication on `Filter.Germ l G` is strictly monotone. -/
@[to_additive
/-- If $G$ is a right-cancellative partially ordered type with monotone right addition, then right
addition on `Filter.Germ l G` is strictly monotone. -/]
instance instMulRightStrictMono [PartialOrder G] [Mul G] [IsRightCancelMul G]
    [MulRightMono G] {l : Filter I} :
    MulRightStrictMono (Germ l G) :=
  ⟨fun f _ _ hgh ↦ lt_of_le_of_ne (mul_le_mul_left (le_of_lt hgh) f)
    (fun heq ↦ ne_of_lt hgh (mul_right_cancel heq))⟩

end Filter.Germ

namespace Ultrafilter

/-- For any $b \in G$, the internal extension of the $n$-ary product sublevel set satisfies
^{*}\{a \in G^n \mid \prod_{k=0}^{n-1} a_k \le b\} =
\{y \in ({}^{*}G)^n \mid \prod_{k=0}^{n-1} y_k \le {}^{*}b\}$. -/
@[to_additive
/-- For any $b \in G$, the internal extension of the $n$-ary sum sublevel set satisfies
^{*}\{a \in G^n \mid \sum_{k=0}^{n-1} a_k \le b\} =
\{y \in ({}^{*}G)^n \mid \sum_{k=0}^{n-1} y_k \le {}^{*}b\}$. -/]
theorem starTupleSet_prod_le [LE G] [Monoid G] {n : ℕ} (b : G) :
    U.starTupleSet {a : Fin n → G | (List.ofFn a).prod ≤ b} =
      {y : Fin n → Germ (U : Filter I) G |
        (List.ofFn y).prod ≤ (b : Germ (U : Filter I) G)} := by
  ext y
  obtain ⟨f, rfl⟩ := exists_tuple_rep U y
  simp only [coe_mem_starTupleSet, Set.mem_ofPred, Germ.coe_list_prod]
  exact Germ.coe_le.symm

/-- For any $b \in G$, the internal extension of the strict $n$-ary product sublevel set satisfies
^{*}\{a \in G^n \mid \prod_{k=0}^{n-1} a_k < b\} =
\{y \in ({}^{*}G)^n \mid \prod_{k=0}^{n-1} y_k < {}^{*}b\}$. -/
@[to_additive
/-- For any $b \in G$, the internal extension of the strict $n$-ary sum sublevel set satisfies
^{*}\{a \in G^n \mid \sum_{k=0}^{n-1} a_k < b\} =
\{y \in ({}^{*}G)^n \mid \sum_{k=0}^{n-1} y_k < {}^{*}b\}$. -/]
theorem starTupleSet_prod_lt [Preorder G] [Monoid G] {n : ℕ} (b : G) :
    U.starTupleSet {a : Fin n → G | (List.ofFn a).prod < b} =
      {y : Fin n → Germ (U : Filter I) G |
        (List.ofFn y).prod < (b : Germ (U : Filter I) G)} := by
  ext y
  obtain ⟨f, rfl⟩ := exists_tuple_rep U y
  simp only [coe_mem_starTupleSet, Set.mem_ofPred, Germ.coe_list_prod]
  exact Germ.coe_lt.symm

end Ultrafilter

end OrderedGroupUltrapowers
