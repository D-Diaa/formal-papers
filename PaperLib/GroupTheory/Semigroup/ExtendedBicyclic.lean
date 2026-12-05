/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.InverseStructure

/-!
# The Extended Bicyclic Inverse Semigroup

Constructs Warne's extended bicyclic inverse semigroup $\mathcal{C}_{\mathbb{Z}} = \mathbb{Z}
\times \mathbb{Z}$ (`Semigroup.ExtendedBicyclic`) as an infinite, noncommutative, simple,
bisimple, combinatorial, $E$-unitary inverse semigroup without left or right identity, establishes
its idempotent structure ($E(\mathcal{C}_{\mathbb{Z}}) \simeq_o \mathbb{Z}^{\mathrm{op}}$),
Green's relations, trivial maximal subgroups, canonical embedding of `Semigroup.BicyclicMonoid`,
maximal group quotient and enveloping group isomorphisms $\mathcal{C}_{\mathbb{Z}} / \sigma
\simeq^* \mathcal{G}(\mathcal{C}_{\mathbb{Z}}) \simeq^* (\mathbb{Z}, +)$, coordinate
translations preserving ternary products $x y^* z$, the four-case triple-product formula for
$a_{i, j} a_{p, q}^* a_{r, s}$, and exact formulas for idempotent projections $e_i x$, $x e_j$,
and $e_i x e_j$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Semigroup.ExtendedBicyclic`, `Semigroup.ExtendedBicyclic.instMul`,
  `Semigroup.ExtendedBicyclic.instSemigroup`, `Semigroup.ExtendedBicyclic.instStar`,
  `Semigroup.ExtendedBicyclic.instStarMul`, `Semigroup.ExtendedBicyclic.instInverseSemigroup`:
  carrier $\mathbb{Z} \times \mathbb{Z}$, multiplication, involution, and inverse semigroup
  structure.
- `Semigroup.ExtendedBicyclic.idem`, `Semigroup.ExtendedBicyclic.idemOrderIso`: diagonal
  idempotents $e_i = (i, i)$ and the idempotent semilattice order isomorphism
  $\mathbb{Z}^{\mathrm{op}} \simeq_o E(\mathcal{C}_{\mathbb{Z}})$.
- `Semigroup.ExtendedBicyclic.bicyclicEmbedding`,
  `Semigroup.ExtendedBicyclic.toMultiplicativeInt`,
  `Semigroup.ExtendedBicyclic.maxGroupQuotientMulEquivInt`,
  `Semigroup.ExtendedBicyclic.envelopingGroupMulEquivInt`: canonical embedding of
  `Semigroup.BicyclicMonoid`, coordinate-difference homomorphism, and group-quotient /
  enveloping-group isomorphisms onto $(\mathbb{Z}, +)$.
- `Semigroup.ExtendedBicyclic.translate`, `Semigroup.ExtendedBicyclic.translateEquiv`:
  coordinate translations $\tau_{\alpha, \beta}$ and diagonal semigroup automorphisms.

## Main results

- `Semigroup.ExtendedBicyclic.mul_mk_eq_ite`, `Semigroup.ExtendedBicyclic.mul_mk_eq_max`,
  `Semigroup.ExtendedBicyclic.mul_diff`, `Semigroup.ExtendedBicyclic.not_comm`,
  `Semigroup.ExtendedBicyclic.not_commutative`, `Semigroup.ExtendedBicyclic.not_exists_left_id`,
  `Semigroup.ExtendedBicyclic.not_exists_right_id`: piecewise and $\max$-based product laws,
  difference additivity, noncommutativity, and absence of one-sided identities.
- `Semigroup.ExtendedBicyclic.mul_star_self`, `Semigroup.ExtendedBicyclic.star_mul_self`,
  `Semigroup.ExtendedBicyclic.isIdempotentElem_iff`,
  `Semigroup.ExtendedBicyclic.mem_idempotents_iff`, `Semigroup.ExtendedBicyclic.idem_mul_idem`,
  `Semigroup.ExtendedBicyclic.naturalLE_iff`, `Semigroup.ExtendedBicyclic.naturalLE_idem_iff`:
  idempotent characterization and natural partial order.
- `Semigroup.ExtendedBicyclic.greenR_iff`, `Semigroup.ExtendedBicyclic.greenL_iff`,
  `Semigroup.ExtendedBicyclic.greenH_iff`, `Semigroup.ExtendedBicyclic.greenD`,
  `Semigroup.ExtendedBicyclic.greenJ`, `Semigroup.ExtendedBicyclic.isBisimple`,
  `Semigroup.ExtendedBicyclic.isSimple`, `Semigroup.ExtendedBicyclic.isCombinatorial`,
  `Semigroup.ExtendedBicyclic.instSubsingletonMaximalSubgroup`,
  `Semigroup.ExtendedBicyclic.isEUnitary`, `Semigroup.ExtendedBicyclic.not_isPeriodic`,
  `Semigroup.ExtendedBicyclic.not_isStable`,
  `Semigroup.ExtendedBicyclic.not_isCompletelySemisimple`: Green's relations, trivial maximal
  subgroups, $E$-unitarity, and counterexamples to periodicity, stability, and complete
  semisimplicity.
- `Semigroup.ExtendedBicyclic.bicyclicEmbedding_star`,
  `Semigroup.ExtendedBicyclic.bicyclicEmbedding_injective`,
  `Semigroup.ExtendedBicyclic.bicyclicEmbedding_not_surjective`,
  `Semigroup.ExtendedBicyclic.bicyclicEmbedding_naturalLE_iff`,
  `Semigroup.ExtendedBicyclic.minGroupCon_iff`: embedding properties and minimum group
  congruence characterization.
- `Semigroup.ExtendedBicyclic.translate_mul_star_mul`,
  `Semigroup.ExtendedBicyclic.mul_star_mul_diff`,
  `Semigroup.ExtendedBicyclic.mul_star_mul_eq_ite`,
  `Semigroup.ExtendedBicyclic.mul_star_mul_eq_cases`, `Semigroup.ExtendedBicyclic.idem_mul`,
  `Semigroup.ExtendedBicyclic.mul_idem`,
  `Semigroup.ExtendedBicyclic.idem_mul_mul_idem_eq_ite`,
  `Semigroup.ExtendedBicyclic.idem_mul_mul_idem_eq_cases`,
  `Semigroup.ExtendedBicyclic.idem_mul_mul_idem_eq_shift`,
  `Semigroup.ExtendedBicyclic.naturalLE_idem_mul_mul_idem`: ternary translation invariance,
  four-case triple product, and idempotent sandwich formulas.

## References

- R. J. Warne, *I-bisimple semigroups*, Trans. Amer. Math. Soc. **130** (1968), 367–386,
  `doi:10.1090/s0002-9947-1968-0223476-8`.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume II*, Mathematical
  Surveys **7**, American Mathematical Society, Providence, RI (1967), `doi:10.1090/surv/007.2`,
  ISBN 978-0-8218-0272-4.
- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs,
  New Series **12**, Oxford University Press (1995), Chapters 2, 3, and 5,
  `doi:10.1093/oso/9780198511946.001.0001`, ISBN 0-19-851194-9.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific
  Publishing Co., Singapore (1998), Chapters 1–3, `doi:10.1142/3645`, ISBN 981-02-3316-7.
- N. R. Reilly, *Bisimple ω-Semigroups*, Proc. Glasgow Math. Assoc. **7** (1966), 160–167,
  `doi:10.1017/s2040618500035346`.
- W. D. Munn, *Uniform semilattices and bisimple inverse semigroups*, Quart. J. Math. **17**
  (1966), 151–159, `doi:10.1093/qmath/17.1.151`.

## Tags

extended bicyclic semigroup, inverse semigroup, Green's relations, E-unitary, semiheap
-/

public section

namespace Semigroup

/-! ### 1. Carrier, Semigroup, Involution, and Inverse Semigroup Structure -/

/-- The extended bicyclic semigroup $\mathcal{C}_{\mathbb{Z}} = \mathbb{Z} \times \mathbb{Z}$,
representing elements as integer pairs $(i, j)$. -/
@[ext]
structure ExtendedBicyclic where
  /-- The left integer coordinate $i$ of $(i, j) \in \mathbb{Z} \times \mathbb{Z}$. -/
  left : ℤ
  /-- The right integer coordinate $j$ of $(i, j) \in \mathbb{Z} \times \mathbb{Z}$. -/
  right : ℤ
  deriving @[expose] DecidableEq

namespace ExtendedBicyclic

/-- Multiplication on the extended bicyclic semigroup:
$(i, j)(p, q) = (i + p - \min(j, p),\, j + q - \min(j, p))$. -/
instance instMul : Mul ExtendedBicyclic where
  mul x y := ⟨x.left + y.left - min x.right y.left, x.right + y.right - min x.right y.left⟩

@[simp, grind =] lemma mul_left (x y : ExtendedBicyclic) :
    (x * y).left = x.left + y.left - min x.right y.left := rfl

@[simp, grind =] lemma mul_right (x y : ExtendedBicyclic) :
    (x * y).right = x.right + y.right - min x.right y.left := rfl

/-- Explicit `min`-based coordinate formula for multiplication in `ExtendedBicyclic`. -/
lemma mul_mk (i j p q : ℤ) :
    (⟨i, j⟩ : ExtendedBicyclic) * ⟨p, q⟩ = ⟨i + p - min j p, j + q - min j p⟩ := rfl

/-- Two-branch piecewise formula for multiplication in `ExtendedBicyclic`:
$(i, j)(p, q) = (i, q + j - p)$ when $p \le j$, and $(i + p - j, q)$ when $j < p$. -/
theorem mul_mk_eq_ite (i j p q : ℤ) :
    (⟨i, j⟩ : ExtendedBicyclic) * ⟨p, q⟩ =
      if p ≤ j then ⟨i, q + j - p⟩ else ⟨i + p - j, q⟩ := by
  split_ifs <;> ext <;> simp only [mul_left, mul_right] <;> omega

/-- Equivalent `max`-based coordinate formula for multiplication in `ExtendedBicyclic`:
$(i, j)(p, q) = (i + \max(j, p) - j,\, q + \max(j, p) - p)$. -/
theorem mul_mk_eq_max (i j p q : ℤ) :
    (⟨i, j⟩ : ExtendedBicyclic) * ⟨p, q⟩ = ⟨i + max j p - j, q + max j p - p⟩ := by
  ext <;> simp only [mul_left, mul_right] <;> omega

/-- The coordinate difference `x.left - x.right` is additive under multiplication in
`ExtendedBicyclic`. -/
theorem mul_diff (x y : ExtendedBicyclic) :
    (x * y).left - (x * y).right = (x.left - x.right) + (y.left - y.right) := by
  simp only [mul_left, mul_right]
  omega

/-- Semigroup structure on the extended bicyclic semigroup $\mathcal{C}_{\mathbb{Z}}$. -/
instance instSemigroup : Semigroup ExtendedBicyclic where
  mul_assoc x y z := by ext <;> simp only [mul_left, mul_right] <;> omega

/-- Involution $(i, j)^* = (j, i)$ on the extended bicyclic semigroup. -/
instance instStar : Star ExtendedBicyclic where
  star x := ⟨x.right, x.left⟩

/-- Definitional expansion of `star` on `ExtendedBicyclic`. -/
lemma star_def (x : ExtendedBicyclic) : star x = ⟨x.right, x.left⟩ := rfl

@[simp, grind =] lemma star_left (x : ExtendedBicyclic) : (star x).left = x.right := rfl

@[simp, grind =] lemma star_right (x : ExtendedBicyclic) : (star x).right = x.left := rfl

@[simp, grind =] lemma star_mk (i j : ℤ) : star (⟨i, j⟩ : ExtendedBicyclic) = ⟨j, i⟩ := rfl

/-- Involutive anti-automorphism structure on `ExtendedBicyclic`. -/
instance instStarMul : StarMul ExtendedBicyclic where
  star_involutive _ := rfl
  star_mul x y := by ext <;> simp only [star_left, star_right, mul_left, mul_right] <;> omega

private lemma eq_right_of_mul_self_eq {e : ExtendedBicyclic} (he : e * e = e) :
    e.left = e.right := by
  have hl := congrArg left he
  have hr := congrArg right he
  simp only [mul_left, mul_right] at hl hr
  omega

/-- Inverse semigroup structure on the extended bicyclic semigroup $\mathcal{C}_{\mathbb{Z}}$. -/
instance instInverseSemigroup : InverseSemigroup ExtendedBicyclic where
  mul_star_mul_self x := by ext <;> simp only [mul_left, mul_right, star_left, star_right] <;> omega
  comm_of_idempotent {e f} he hf := by
    have he' := eq_right_of_mul_self_eq he
    have hf' := eq_right_of_mul_self_eq hf
    ext <;> simp only [mul_left, mul_right] <;> omega

/-- The extended bicyclic semigroup is nontrivial ($(0, 1) \ne (1, 0)$). -/
instance instNontrivial : Nontrivial ExtendedBicyclic :=
  ⟨⟨⟨0, 1⟩, ⟨1, 0⟩, by decide⟩⟩

/-- The extended bicyclic semigroup is infinite ($i \mapsto (0, i)$ is injective). -/
instance instInfinite : Infinite ExtendedBicyclic :=
  Infinite.of_injective (fun i : ℤ ↦ (⟨0, i⟩ : ExtendedBicyclic)) fun _ _ h ↦ congrArg right h

/-- Concrete noncommutativity witness in `ExtendedBicyclic`: $(0, 1)(1, 0) \ne (1, 0)(0, 1)$. -/
theorem not_comm :
    (⟨0, 1⟩ : ExtendedBicyclic) * ⟨1, 0⟩ ≠ ⟨1, 0⟩ * ⟨0, 1⟩ := by
  intro h
  have hl := congrArg left h
  simp only [mul_left] at hl
  omega

/-- The extended bicyclic semigroup is not commutative. -/
theorem not_commutative : ¬ ∀ x y : ExtendedBicyclic, x * y = y * x := fun h ↦
  not_comm (h ⟨0, 1⟩ ⟨1, 0⟩)

/-- The extended bicyclic semigroup has no left identity element. -/
theorem not_exists_left_id : ¬ ∃ e : ExtendedBicyclic, ∀ x : ExtendedBicyclic, e * x = x := by
  rintro ⟨e, he⟩
  have hl := congrArg left (he ⟨min e.left e.right - 1, 0⟩)
  simp only [mul_left] at hl
  omega

/-- The extended bicyclic semigroup has no right identity element. -/
theorem not_exists_right_id : ¬ ∃ e : ExtendedBicyclic, ∀ x : ExtendedBicyclic, x * e = x := by
  rintro ⟨e, he⟩
  have hr := congrArg right (he ⟨0, min e.left e.right - 1⟩)
  simp only [mul_right] at hr
  omega

/-! ### 2. Idempotents, Natural Partial Order, Green's Relations, and Structural Properties -/

/-- The $i$-th diagonal idempotent $e_i = (i, i)$ ($i \in \mathbb{Z}$) of the extended bicyclic
semigroup. -/
@[expose]
def idem (i : ℤ) : ExtendedBicyclic := ⟨i, i⟩

/-- Definitional expansion of `ExtendedBicyclic.idem`. -/
lemma idem_def (i : ℤ) : idem i = ⟨i, i⟩ := rfl

@[simp, grind =] lemma idem_left (i : ℤ) : (idem i).left = i := rfl

@[simp, grind =] lemma idem_right (i : ℤ) : (idem i).right = i := rfl

@[simp, grind =] theorem star_idem (i : ℤ) : star (idem i) = idem i := rfl

/-- The diagonal map `idem : ℤ → ExtendedBicyclic` is injective. -/
theorem idem_injective : Function.Injective idem := fun _ _ h ↦ congrArg left h

@[simp, grind =] theorem idem_inj {i j : ℤ} : idem i = idem j ↔ i = j := idem_injective.eq_iff

/-- Right-source idempotent in $\mathcal{C}_{\mathbb{Z}}$: $(i, j)(i, j)^* = (i, i)$. -/
@[simp, grind =] theorem mul_star_self (x : ExtendedBicyclic) : x * star x = idem x.left := by
  ext <;> simp only [mul_left, mul_right, star_left, star_right, idem_left, idem_right] <;> omega

/-- Left-source idempotent in $\mathcal{C}_{\mathbb{Z}}$: $(i, j)^*(i, j) = (j, j)$. -/
@[simp, grind =] theorem star_mul_self (x : ExtendedBicyclic) : star x * x = idem x.right := by
  ext <;> simp only [mul_left, mul_right, star_left, star_right, idem_left, idem_right] <;> omega

/-- An element $(i, j) \in \mathcal{C}_{\mathbb{Z}}$ is idempotent if and only if $i = j$. -/
@[simp, grind =] theorem isIdempotentElem_iff {x : ExtendedBicyclic} :
    IsIdempotentElem x ↔ x.left = x.right :=
  ⟨fun h ↦ eq_right_of_mul_self_eq h.eq, fun h ↦ by
    change x * x = x
    ext <;> simp only [mul_left, mul_right] <;> omega⟩

/-- Membership in $E(\mathcal{C}_{\mathbb{Z}})$: $(i, j) \in E(\mathcal{C}_{\mathbb{Z}}) \iff
i = j$. -/
theorem mem_idempotents_iff {x : ExtendedBicyclic} :
    x ∈ InverseSemigroup.idempotents ExtendedBicyclic ↔ x.left = x.right :=
  InverseSemigroup.mem_idempotents_iff_isIdempotentElem.trans isIdempotentElem_iff

/-- Every diagonal element `idem i = (i, i)` is an idempotent of `ExtendedBicyclic`. -/
theorem idem_mem_idempotents (i : ℤ) :
    idem i ∈ InverseSemigroup.idempotents ExtendedBicyclic :=
  mem_idempotents_iff.mpr rfl

/-- Product of diagonal idempotents in $\mathcal{C}_{\mathbb{Z}}$:
$(i, i)(j, j) = (\max(i, j), \max(i, j))$. -/
@[simp, grind =] theorem idem_mul_idem (i j : ℤ) : idem i * idem j = idem (max i j) := by
  ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Natural partial order on $\mathcal{C}_{\mathbb{Z}}$: $x \le_{\mathcal{E}} y$ if and only if
$y_1 \le x_1$ and $x_1 - x_2 = y_1 - y_2$. -/
theorem naturalLE_iff {x y : ExtendedBicyclic} :
    InverseSemigroup.NaturalLE x y ↔ y.left ≤ x.left ∧ x.left - x.right = y.left - y.right := by
  rw [InverseSemigroup.naturalLE_iff]
  constructor
  · intro h
    have hl := congrArg left h
    have hr := congrArg right h
    simp only [mul_assoc, star_mul_self, mul_left, mul_right, idem_left, idem_right] at hl hr
    omega
  · rintro ⟨hle, hdiff⟩
    ext <;> simp only [mul_assoc, star_mul_self, mul_left, mul_right, idem_left, idem_right] <;>
      omega

/-- Natural partial order on diagonal idempotents of $\mathcal{C}_{\mathbb{Z}}$:
$e_i \le_{\mathcal{E}} e_j \iff j \le i$. -/
theorem naturalLE_idem_iff (i j : ℤ) :
    InverseSemigroup.NaturalLE (idem i) (idem j) ↔ j ≤ i := by
  rw [naturalLE_iff]
  simp only [idem_left, idem_right, sub_self, and_true]

/-- Order isomorphism $(\mathbb{Z}, \ge) \simeq_o (E(\mathcal{C}_{\mathbb{Z}}),
\le_{\mathcal{E}})$ sending $i \mapsto (i, i)$. -/
@[expose]
def idemOrderIso : ℤᵒᵈ ≃o IdempotentPoset ExtendedBicyclic where
  toFun i := ⟨idem (OrderDual.ofDual i), isIdempotentElem_iff.mpr rfl⟩
  invFun e := OrderDual.toDual e.val.left
  left_inv _ := rfl
  right_inv e :=
    IdempotentPoset.ext (ExtendedBicyclic.ext rfl (isIdempotentElem_iff.mp e.isIdempotent))
  map_rel_iff' {a b} := by
    rw [IdempotentPoset.le_iff_mul_eq_left]
    change idem (OrderDual.ofDual a) * idem (OrderDual.ofDual b) = idem (OrderDual.ofDual a) ↔
      (OrderDual.ofDual b : ℤ) ≤ OrderDual.ofDual a
    rw [idem_mul_idem, idem_inj]
    exact ⟨fun h ↦ by omega, fun h ↦ max_eq_left h⟩

@[simp, grind =] lemma idemOrderIso_apply (i : ℤᵒᵈ) :
    (idemOrderIso i).val = idem (OrderDual.ofDual i) := rfl

@[simp, grind =] lemma idemOrderIso_symm_apply (e : IdempotentPoset ExtendedBicyclic) :
    idemOrderIso.symm e = OrderDual.toDual e.val.left := rfl

/-- Green's $\mathcal{R}$-relation on $\mathcal{C}_{\mathbb{Z}}$:
$(i, j) \mathrel{\mathcal{R}} (p, q) \iff i = p$. -/
theorem greenR_iff {x y : ExtendedBicyclic} : GreenR x y ↔ x.left = y.left := by
  rw [InverseSemigroup.greenR_iff_mul_star_eq, mul_star_self, mul_star_self]
  exact ⟨fun h ↦ by simpa only [idem_left] using congrArg left h, fun h ↦ by rw [h]⟩

/-- Green's $\mathcal{L}$-relation on $\mathcal{C}_{\mathbb{Z}}$:
$(i, j) \mathrel{\mathcal{L}} (p, q) \iff j = q$. -/
theorem greenL_iff {x y : ExtendedBicyclic} : GreenL x y ↔ x.right = y.right := by
  rw [InverseSemigroup.greenL_iff_star_mul_eq, star_mul_self, star_mul_self]
  exact ⟨fun h ↦ by simpa only [idem_left] using congrArg left h, fun h ↦ by rw [h]⟩

/-- Green's $\mathcal{H}$-relation on $\mathcal{C}_{\mathbb{Z}}$ is equality. -/
theorem greenH_iff {x y : ExtendedBicyclic} : GreenH x y ↔ x = y := by
  rw [Semigroup.greenH_iff, greenL_iff, greenR_iff]
  exact ⟨fun ⟨hr, hl⟩ ↦ ExtendedBicyclic.ext hl hr, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Any two elements of the extended bicyclic semigroup are $\mathcal{D}$-related. -/
theorem greenD (x y : ExtendedBicyclic) : GreenD x y :=
  ⟨⟨y.left, x.right⟩, greenL_iff.mpr rfl, greenR_iff.mpr rfl⟩

/-- Any two elements of the extended bicyclic semigroup are $\mathcal{J}$-related. -/
theorem greenJ (x y : ExtendedBicyclic) : GreenJ x y := (greenD x y).greenJ

/-- The extended bicyclic semigroup is bisimple. -/
theorem isBisimple : IsBisimple ExtendedBicyclic := greenD

/-- The extended bicyclic semigroup is simple. -/
theorem isSimple : IsSimple ExtendedBicyclic := isBisimple.isSimple

/-- The extended bicyclic semigroup is combinatorial ($\mathcal{H}$ is equality). -/
theorem isCombinatorial : IsCombinatorial ExtendedBicyclic := fun _ _ h ↦ greenH_iff.mp h

/-- Every maximal subgroup of `ExtendedBicyclic` is a subsingleton (trivial). -/
instance instSubsingletonMaximalSubgroup (e : IdempotentPoset ExtendedBicyclic) :
    Subsingleton (InverseSemigroup.MaximalSubgroup e) :=
  ⟨fun a b ↦ Subtype.ext (isCombinatorial (a.2.trans b.2.symm))⟩

/-- Every element of a maximal subgroup of `ExtendedBicyclic` equals its identity. -/
theorem maximalSubgroup_eq_one {e : IdempotentPoset ExtendedBicyclic}
    (x : InverseSemigroup.MaximalSubgroup e) : x = 1 :=
  Subsingleton.elim x 1

/-- The extended bicyclic semigroup is $E$-unitary. -/
theorem isEUnitary : IsEUnitary ExtendedBicyclic := fun _ _ he hes ↦ by
  rw [isIdempotentElem_iff] at he hes ⊢
  simp only [mul_left, mul_right] at hes
  omega

private lemma ppow_zero_one (k : ℕ+) :
    ppow (⟨0, 1⟩ : ExtendedBicyclic) k = ⟨0, k⟩ := by
  induction k using PNat.recOn with
  | one => rfl
  | succ k ih =>
    rw [ppow_succ, ih, PNat.add_coe, PNat.one_coe]
    ext <;> simp only [mul_left, mul_right] <;> omega

/-- The extended bicyclic semigroup is not periodic ($(0, 1)^{(k)} = (0, k)$ are pairwise
distinct for $k \in \mathbb{N}_+$). -/
theorem not_isPeriodic : ¬ IsPeriodic ExtendedBicyclic := fun h ↦
  finite_closure_singleton_iff_not_injective_ppow.mp (h (⟨0, 1⟩ : ExtendedBicyclic))
    fun m n hmn ↦ PNat.eq <| by
      rw [ppow_zero_one m, ppow_zero_one n, ExtendedBicyclic.mk.injEq] at hmn
      exact Int.ofNat.inj hmn.2

/-- The extended bicyclic semigroup is not stable: $(0, 0)(1, 0) = (1, 0) \mathrel{\mathcal{J}}
(0, 0)$ whereas $(1, 0) \not\mathrel{\mathcal{R}} (0, 0)$. -/
theorem not_isStable : ¬ IsStable ExtendedBicyclic := fun h ↦ by
  have hr := greenR_iff.mp ((h (a := idem 0) (b := ⟨1, 0⟩)).1 (greenJ _ _))
  simp only [idem_left, idem_right, mul_left] at hr
  omega

/-- The extended bicyclic semigroup is not completely semisimple: $(1, 1) \mathrel{\mathcal{D}}
(0, 0)$ and $(1, 1) <_{\mathcal{E}} (0, 0)$. -/
theorem not_isCompletelySemisimple : ¬ IsCompletelySemisimple ExtendedBicyclic := fun h ↦ by
  have heq : idem 1 = idem 0 :=
    h (idem_mem_idempotents 1) (idem_mem_idempotents 0) (greenD _ _)
      (by rw [idem_mul_idem]; rfl) (by rw [idem_mul_idem]; rfl)
  have h0 := congrArg left heq
  simp only [idem_left] at h0
  omega

/-! ### 3. Bicyclic Embedding and Maximal Group Quotient -/

/-- Canonical embedding $\iota : \mathcal{B} \to_{\mathrm{n}*} \mathcal{C}_{\mathbb{Z}}$ sending
$(m, n) \in \mathbb{N} \times \mathbb{N}$ to $(m, n) \in \mathbb{Z} \times \mathbb{Z}$. -/
@[expose]
def bicyclicEmbedding : BicyclicMonoid →ₙ* ExtendedBicyclic where
  toFun x := ⟨x.left, x.right⟩
  map_mul' x y := by
    ext <;> simp only [mul_left, mul_right, BicyclicMonoid.mul_left, BicyclicMonoid.mul_right]
    · have hle : min x.right y.left ≤ x.left + y.left :=
        (min_le_right _ _).trans (Nat.le_add_left _ _)
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_min]
    · have hle : min x.right y.left ≤ x.right + y.right :=
        (min_le_left _ _).trans (Nat.le_add_right _ _)
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_min]

@[simp, grind =] lemma bicyclicEmbedding_apply (x : BicyclicMonoid) :
    bicyclicEmbedding x = ⟨x.left, x.right⟩ := rfl

@[simp, grind =] lemma bicyclicEmbedding_mk (m n : ℕ) :
    bicyclicEmbedding ⟨m, n⟩ = ⟨m, n⟩ := rfl

/-- `bicyclicEmbedding` preserves the involution `star`. -/
@[simp, grind =] theorem bicyclicEmbedding_star (x : BicyclicMonoid) :
    bicyclicEmbedding (star x) = star (bicyclicEmbedding x) := rfl

/-- `bicyclicEmbedding` sends `BicyclicMonoid.idem n` to `ExtendedBicyclic.idem n`. -/
@[grind =] theorem bicyclicEmbedding_idem (n : ℕ) :
    bicyclicEmbedding (BicyclicMonoid.idem n) = idem n := rfl

/-- `bicyclicEmbedding` is injective. -/
theorem bicyclicEmbedding_injective : Function.Injective bicyclicEmbedding := by
  intro x y h
  have hl := Int.ofNat.inj (congrArg left h)
  have hr := Int.ofNat.inj (congrArg right h)
  exact BicyclicMonoid.ext hl hr

/-- `bicyclicEmbedding` is not surjective: $(-1, 0)$ lies outside its range. -/
theorem bicyclicEmbedding_not_surjective : ¬ Function.Surjective bicyclicEmbedding := fun h ↦ by
  obtain ⟨x, hx⟩ := h ⟨-1, 0⟩
  have hl := congrArg left hx
  simp only [bicyclicEmbedding_apply] at hl
  omega

/-- `bicyclicEmbedding` preserves and reflects the natural partial order. -/
theorem bicyclicEmbedding_naturalLE_iff {x y : BicyclicMonoid} :
    InverseSemigroup.NaturalLE (bicyclicEmbedding x) (bicyclicEmbedding y) ↔
      InverseSemigroup.NaturalLE x y := by
  simp only [InverseSemigroup.naturalLE_iff, ← bicyclicEmbedding_star, ← map_mul,
    bicyclicEmbedding_injective.eq_iff]

/-- Canonical difference homomorphism $\chi : \mathcal{C}_{\mathbb{Z}} \to_{\mathrm{n}*}
(\mathbb{Z}, +)$ given by $(i, j) \mapsto i - j$. -/
@[expose]
def toMultiplicativeInt : ExtendedBicyclic →ₙ* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (x.left - x.right)
  map_mul' x y := by
    rw [← ofAdd_add, mul_diff]

@[simp, grind =] lemma toMultiplicativeInt_apply (x : ExtendedBicyclic) :
    toMultiplicativeInt x = Multiplicative.ofAdd (x.left - x.right) := rfl

/-- Characterization of the minimum group congruence $\sigma$ on $\mathcal{C}_{\mathbb{Z}}$:
$(i, j) \mathrel{\sigma} (p, q) \iff i - j = p - q$ in $\mathbb{Z}$. -/
theorem minGroupCon_iff {x y : ExtendedBicyclic} :
    InverseSemigroup.minGroupCon ExtendedBicyclic x y ↔ x.left - x.right = y.left - y.right := by
  rw [InverseSemigroup.minGroupCon_iff]
  refine ⟨fun ⟨e, he, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hchi := congrArg toMultiplicativeInt hxy
    simp only [map_mul, toMultiplicativeInt_apply, mem_idempotents_iff.mp he, sub_self,
      ofAdd_zero, mul_one] at hchi
    exact Multiplicative.ofAdd.injective hchi
  · refine ⟨idem (max x.right y.right), idem_mem_idempotents _, ?_⟩
    ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

private lemma mkMaxGroupQuotient_eq_of_sub_eq {x y : ExtendedBicyclic}
    (h : x.left - x.right = y.left - y.right) :
    InverseSemigroup.mkMaxGroupQuotient x = InverseSemigroup.mkMaxGroupQuotient y :=
  (Con.eq (InverseSemigroup.minGroupCon ExtendedBicyclic)).mpr (minGroupCon_iff.mpr h)

/-- Canonical group isomorphism $\mathcal{C}_{\mathbb{Z}} / \sigma \simeq^* (\mathbb{Z}, +)$
induced by $(i, j) \mapsto i - j$. -/
@[expose]
noncomputable def maxGroupQuotientMulEquivInt :
    InverseSemigroup.MaxGroupQuotient ExtendedBicyclic ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (InverseSemigroup.MaxGroupQuotient.lift toMultiplicativeInt)
    { toFun := fun z ↦ InverseSemigroup.mkMaxGroupQuotient ⟨Multiplicative.toAdd z, 0⟩
      map_one' := by
        change InverseSemigroup.mkMaxGroupQuotient (idem 0) = 1
        exact InverseSemigroup.mkMaxGroupQuotient_eq_one_of_mem_idempotents
          (idem_mem_idempotents 0)
      map_mul' := fun a b ↦ by
        rw [← map_mul]
        exact mkMaxGroupQuotient_eq_of_sub_eq (by simp only [mul_diff, sub_zero, toAdd_mul]) }
    (InverseSemigroup.MaxGroupQuotient.hom_ext fun x ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        InverseSemigroup.MaxGroupQuotient.lift_mk, toMultiplicativeInt_apply, toAdd_ofAdd,
        MonoidHom.id_apply]
      exact mkMaxGroupQuotient_eq_of_sub_eq (by simp only [sub_zero]))
    (MonoidHom.ext fun z ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        InverseSemigroup.MaxGroupQuotient.lift_mk, toMultiplicativeInt_apply, sub_zero,
        ofAdd_toAdd, MonoidHom.id_apply])

@[simp, grind =] lemma maxGroupQuotientMulEquivInt_mk (x : ExtendedBicyclic) :
    maxGroupQuotientMulEquivInt (InverseSemigroup.mkMaxGroupQuotient x) =
      Multiplicative.ofAdd (x.left - x.right) := rfl

@[simp, grind =] lemma maxGroupQuotientMulEquivInt_symm_ofAdd (z : ℤ) :
    maxGroupQuotientMulEquivInt.symm (Multiplicative.ofAdd z) =
      InverseSemigroup.mkMaxGroupQuotient ⟨z, 0⟩ := rfl

/-- Canonical group isomorphism $\mathcal{G}(\mathcal{C}_{\mathbb{Z}}) \simeq^* (\mathbb{Z}, +)$
for the universal enveloping group of the extended bicyclic semigroup. -/
@[expose]
noncomputable def envelopingGroupMulEquivInt :
    EnvelopingGroup ExtendedBicyclic ≃* Multiplicative ℤ :=
  (InverseSemigroup.MaxGroupQuotient.mulEquivEnvelopingGroup ExtendedBicyclic).symm.trans
    maxGroupQuotientMulEquivInt

@[simp, grind =] lemma envelopingGroupMulEquivInt_of (x : ExtendedBicyclic) :
    envelopingGroupMulEquivInt (EnvelopingGroup.of x) =
      Multiplicative.ofAdd (x.left - x.right) := by
  simp only [envelopingGroupMulEquivInt, MulEquiv.trans_apply,
    InverseSemigroup.MaxGroupQuotient.mulEquivEnvelopingGroup_symm_of,
    maxGroupQuotientMulEquivInt_mk]

@[simp, grind =] lemma envelopingGroupMulEquivInt_symm_ofAdd (z : ℤ) :
    envelopingGroupMulEquivInt.symm (Multiplicative.ofAdd z) = EnvelopingGroup.of ⟨z, 0⟩ := by
  simp only [envelopingGroupMulEquivInt, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    maxGroupQuotientMulEquivInt_symm_ofAdd,
    InverseSemigroup.MaxGroupQuotient.mulEquivEnvelopingGroup_mk]

/-! ### 4. Translations, Triple Products, and Idempotent Sandwiches -/

/-- Coordinate translation $\tau_{\alpha, \beta}(i, j) = (i + \alpha, j + \beta)$ on
`ExtendedBicyclic`. -/
@[expose]
def translate (α β : ℤ) (x : ExtendedBicyclic) : ExtendedBicyclic :=
  ⟨x.left + α, x.right + β⟩

/-- Definitional expansion of `ExtendedBicyclic.translate`. -/
lemma translate_def (α β : ℤ) (x : ExtendedBicyclic) :
    translate α β x = ⟨x.left + α, x.right + β⟩ := rfl

@[simp, grind =] lemma translate_left (α β : ℤ) (x : ExtendedBicyclic) :
    (translate α β x).left = x.left + α := rfl

@[simp, grind =] lemma translate_right (α β : ℤ) (x : ExtendedBicyclic) :
    (translate α β x).right = x.right + β := rfl

@[simp, grind =] lemma translate_mk (α β i j : ℤ) :
    translate α β ⟨i, j⟩ = ⟨i + α, j + β⟩ := rfl

/-- Translating by `(0, 0)` is the identity map. -/
@[simp, grind =] theorem translate_zero (x : ExtendedBicyclic) : translate 0 0 x = x := by
  ext <;> simp only [translate_left, translate_right, add_zero]

/-- Composition law for coordinate translations on `ExtendedBicyclic`. -/
theorem translate_comp (α₁ β₁ α₂ β₂ : ℤ) (x : ExtendedBicyclic) :
    translate α₁ β₁ (translate α₂ β₂ x) = translate (α₁ + α₂) (β₁ + β₂) x := by
  ext <;> simp only [translate_left, translate_right] <;> omega

/-- Every coordinate translation `translate α β` is injective. -/
theorem translate_injective (α β : ℤ) : Function.Injective (translate α β) := fun _ _ h ↦ by
  ext
  · have hl := congrArg left h; simp only [translate_left] at hl; omega
  · have hr := congrArg right h; simp only [translate_right] at hr; omega

/-- Every coordinate translation `translate α β` is bijective, with inverse
`translate (-α) (-β)`. -/
theorem translate_bijective (α β : ℤ) : Function.Bijective (translate α β) :=
  ⟨translate_injective α β, fun y ↦ ⟨translate (-α) (-β) y, by
    rw [translate_comp, add_neg_cancel, add_neg_cancel, translate_zero]⟩⟩

/-- Coordinate translations are ternary automorphisms for the operation $(x, y, z) \mapsto
x y^* z$. -/
theorem translate_mul_star_mul (α β : ℤ) (x y z : ExtendedBicyclic) :
    translate α β (x * star y * z) =
      translate α β x * star (translate α β y) * translate α β z := by
  ext <;>
    simp only [translate_left, translate_right, mul_left, mul_right, star_left, star_right] <;>
    omega

/-- Diagonal coordinate translations `translate α α` form semigroup automorphisms of
`ExtendedBicyclic`. -/
@[expose]
def translateEquiv (α : ℤ) : ExtendedBicyclic ≃* ExtendedBicyclic where
  toFun := translate α α
  invFun := translate (-α) (-α)
  left_inv x := by rw [translate_comp, neg_add_cancel, translate_zero]
  right_inv x := by rw [translate_comp, add_neg_cancel, translate_zero]
  map_mul' x y := by
    ext <;> simp only [translate_left, translate_right, mul_left, mul_right] <;> omega

@[simp, grind =] lemma translateEquiv_apply (α : ℤ) (x : ExtendedBicyclic) :
    translateEquiv α x = translate α α x := rfl

@[simp, grind =] lemma translateEquiv_symm_apply (α : ℤ) (x : ExtendedBicyclic) :
    (translateEquiv α).symm x = translate (-α) (-α) x := rfl

/-- Coordinate difference law for ternary products:
$(x y^* z)_1 - (x y^* z)_2 = (x_1 - x_2) - (y_1 - y_2) + (z_1 - z_2)$. -/
theorem mul_star_mul_diff (x y z : ExtendedBicyclic) :
    (x * star y * z).left - (x * star y * z).right =
      (x.left - x.right) - (y.left - y.right) + (z.left - z.right) := by
  simp only [mul_diff, star_left, star_right]
  omega

/-- Piecewise `if`-formula for the triple product $a_{i, j} a_{p, q}^* a_{r, s}$ in
`ExtendedBicyclic`. -/
theorem mul_star_mul_eq_ite (i j p q r s : ℤ) :
    (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ =
      if q ≤ j then
        if r ≤ p + j - q then ⟨i, p + j - q + s - r⟩ else ⟨i + q - j + r - p, s⟩
      else
        if p ≤ r then ⟨i + q - j + r - p, s⟩ else ⟨i + q - j, p + s - r⟩ := by
  split_ifs <;> ext <;> simp only [mul_left, mul_right, star_mk] <;> omega

/-- Triple product $a_{i, j} a_{p, q}^* a_{r, s}$ in the first case ($q \le j$ and
$r \le p + j - q$). -/
theorem mul_star_mul_of_le_of_le_add_sub {i j p q r s : ℤ}
    (hqj : q ≤ j) (hr : r ≤ p + j - q) :
    (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i, p + j - q + s - r⟩ := by
  ext <;> simp only [mul_left, mul_right, star_mk] <;> omega

/-- Triple product $a_{i, j} a_{p, q}^* a_{r, s}$ in the second case ($q \le j$ and
$p + j - q \le r$). -/
theorem mul_star_mul_of_le_of_add_sub_le {i j p q r s : ℤ}
    (hqj : q ≤ j) (hr : p + j - q ≤ r) :
    (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i + q - j + r - p, s⟩ := by
  ext <;> simp only [mul_left, mul_right, star_mk] <;> omega

/-- Triple product $a_{i, j} a_{p, q}^* a_{r, s}$ in the third case ($j \le q$ and
$p \le r$). -/
theorem mul_star_mul_of_le_of_le_right {i j p q r s : ℤ}
    (hjq : j ≤ q) (hpr : p ≤ r) :
    (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i + q - j + r - p, s⟩ := by
  ext <;> simp only [mul_left, mul_right, star_mk] <;> omega

/-- Triple product $a_{i, j} a_{p, q}^* a_{r, s}$ in the fourth case ($j \le q$ and
$r \le p$). -/
theorem mul_star_mul_of_le_of_le_left {i j p q r s : ℤ}
    (hjq : j ≤ q) (hrp : r ≤ p) :
    (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i + q - j, p + s - r⟩ := by
  ext <;> simp only [mul_left, mul_right, star_mk] <;> omega

/-- Four-case formula for the triple product $a_{i, j} a_{p, q}^* a_{r, s}$ in
`ExtendedBicyclic`. -/
theorem mul_star_mul_eq_cases (i j p q r s : ℤ) :
    (q ≤ j ∧ r ≤ p + j - q →
      (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i, p + j - q + s - r⟩) ∧
    (q ≤ j ∧ p + j - q ≤ r →
      (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i + q - j + r - p, s⟩) ∧
    (j ≤ q ∧ p ≤ r →
      (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i + q - j + r - p, s⟩) ∧
    (j ≤ q ∧ r ≤ p →
      (⟨i, j⟩ : ExtendedBicyclic) * star ⟨p, q⟩ * ⟨r, s⟩ = ⟨i + q - j, p + s - r⟩) :=
  ⟨fun ⟨h1, h2⟩ ↦ mul_star_mul_of_le_of_le_add_sub h1 h2,
   fun ⟨h1, h2⟩ ↦ mul_star_mul_of_le_of_add_sub_le h1 h2,
   fun ⟨h1, h2⟩ ↦ mul_star_mul_of_le_of_le_right h1 h2,
   fun ⟨h1, h2⟩ ↦ mul_star_mul_of_le_of_le_left h1 h2⟩

/-- Piecewise formula for left multiplication by a diagonal idempotent $e_i = (i, i)$. -/
theorem idem_mul (i : ℤ) (x : ExtendedBicyclic) :
    idem i * x = if x.left ≤ i then ⟨i, x.right + i - x.left⟩ else x := by
  split_ifs <;> ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Coordinate piecewise formula for $e_i \cdot (p, q)$. -/
theorem idem_mul_mk (i p q : ℤ) :
    idem i * ⟨p, q⟩ = if p ≤ i then ⟨i, q + i - p⟩ else ⟨p, q⟩ :=
  idem_mul i ⟨p, q⟩

/-- Left multiplication by $e_i$ when $x_1 \le i$. -/
theorem idem_mul_of_le {i : ℤ} {x : ExtendedBicyclic} (h : x.left ≤ i) :
    idem i * x = ⟨i, x.right + i - x.left⟩ := by
  ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Left multiplication by $e_i$ fixes $x$ when $i \le x_1$. -/
theorem idem_mul_of_ge {i : ℤ} {x : ExtendedBicyclic} (h : i ≤ x.left) :
    idem i * x = x := by
  ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Piecewise formula for right multiplication by a diagonal idempotent $e_j = (j, j)$. -/
theorem mul_idem (x : ExtendedBicyclic) (j : ℤ) :
    x * idem j = if j ≤ x.right then x else ⟨x.left + j - x.right, j⟩ := by
  split_ifs <;> ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Coordinate piecewise formula for $(p, q) \cdot e_j$. -/
theorem mk_mul_idem (p q j : ℤ) :
    (⟨p, q⟩ : ExtendedBicyclic) * idem j = if j ≤ q then ⟨p, q⟩ else ⟨p + j - q, j⟩ :=
  mul_idem ⟨p, q⟩ j

/-- Right multiplication by $e_j$ fixes $x$ when $j \le x_2$. -/
theorem mul_idem_of_le {x : ExtendedBicyclic} {j : ℤ} (h : j ≤ x.right) :
    x * idem j = x := by
  ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Right multiplication by $e_j$ when $x_2 \le j$. -/
theorem mul_idem_of_ge {x : ExtendedBicyclic} {j : ℤ} (h : x.right ≤ j) :
    x * idem j = ⟨x.left + j - x.right, j⟩ := by
  ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Piecewise `if`-formula for the two-sided idempotent sandwich $e_i (p, q) e_j$. -/
theorem idem_mul_mul_idem_eq_ite (i p q j : ℤ) :
    idem i * ⟨p, q⟩ * idem j =
      if p ≤ i then
        if j ≤ q + i - p then ⟨i, q + i - p⟩ else ⟨j - q + p, j⟩
      else
        if j ≤ q then ⟨p, q⟩ else ⟨p + j - q, j⟩ := by
  split_ifs <;> ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Four-case formula for the two-sided idempotent sandwich $e_i (p, q) e_j$. -/
theorem idem_mul_mul_idem_eq_cases (i p q j : ℤ) :
    (p ≤ i ∧ j ≤ q + i - p → idem i * ⟨p, q⟩ * idem j = ⟨i, q + i - p⟩) ∧
    (p ≤ i ∧ q + i - p ≤ j → idem i * ⟨p, q⟩ * idem j = ⟨j - q + p, j⟩) ∧
    (i ≤ p ∧ j ≤ q → idem i * ⟨p, q⟩ * idem j = ⟨p, q⟩) ∧
    (i ≤ p ∧ q ≤ j → idem i * ⟨p, q⟩ * idem j = ⟨p + j - q, j⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;>
    ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Four-case formula for $e_i x e_j$ at any $x \in \mathcal{C}_{\mathbb{Z}}$. -/
theorem idem_mul_x_mul_idem_eq_cases (i j : ℤ) (x : ExtendedBicyclic) :
    (x.left ≤ i ∧ j ≤ x.right + i - x.left →
      idem i * x * idem j = ⟨i, x.right + i - x.left⟩) ∧
    (x.left ≤ i ∧ x.right + i - x.left ≤ j →
      idem i * x * idem j = ⟨j - x.right + x.left, j⟩) ∧
    (i ≤ x.left ∧ j ≤ x.right → idem i * x * idem j = x) ∧
    (i ≤ x.left ∧ x.right ≤ j →
      idem i * x * idem j = ⟨x.left + j - x.right, j⟩) := by
  rcases x with ⟨p, q⟩
  exact idem_mul_mul_idem_eq_cases i p q j

/-- Diagonal-shift formula for the idempotent sandwich $e_i x e_j$: it shifts both coordinates of
$x$ down by $\max(0, i - x_1, j - x_2)$. -/
theorem idem_mul_mul_idem_eq_shift (i j : ℤ) (x : ExtendedBicyclic) :
    idem i * x * idem j =
      ⟨x.left + max 0 (max (i - x.left) (j - x.right)),
       x.right + max 0 (max (i - x.left) (j - x.right))⟩ := by
  ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Every idempotent sandwich $e_i x e_j$ lies below $x$ in the natural partial order. -/
theorem naturalLE_idem_mul_mul_idem (i j : ℤ) (x : ExtendedBicyclic) :
    InverseSemigroup.NaturalLE (idem i * x * idem j) x := by
  rw [idem_mul_mul_idem_eq_shift, naturalLE_iff]
  dsimp only
  omega

end ExtendedBicyclic

end Semigroup
