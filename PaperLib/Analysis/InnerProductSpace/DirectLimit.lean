module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Order.Cofinal

/-!
# Directed Inductive Limits of Hilbert Spaces

This module develops algebraic pre-direct limits and completed Hilbert direct limits
$\varinjlim_{\gamma \in \Gamma} H_\gamma$ of direct systems of linear isometries over an
arbitrary nonempty directed preorder $\Gamma$ and scalar field $\mathbb{k} \in \{\mathbb{R},
\mathbb{C}\}$.

## Main declarations

* `InnerProductSpace.IsDirectIsometryFamily`: functoriality predicate for a family of linear
  isometries $f_{i,j} \colon H_i \toₗᵢ[\mathbb{k}] H_j$ ($i \le j$), together with cofinal
  restriction `InnerProductSpace.IsDirectIsometryFamily.restrict`.
* `InnerProductSpace.PreDirectLimit`: the algebraic quotient inner product space
  $(\bigsqcup_{i \in \Gamma} H_i) / {\sim}$, equipped with `PreDirectLimit.instNormedAddCommGroup`,
  `PreDirectLimit.instInnerProductSpace`, canonical linear isometries
  `PreDirectLimit.of`, and algebraic universal lifts `PreDirectLimit.preLift`.
* `InnerProductSpace.HilbertDirectLimit`: the completed Hilbert direct limit
  $\widehat{H_0} = \varinjlim_{i \in \Gamma} H_i$, equipped with canonical linear isometries
  `HilbertDirectLimit.of`, union density `HilbertDirectLimit.dense_iUnion_range_of`, and
  extensionality (`HilbertDirectLimit.hom_ext`, `HilbertDirectLimit.isometry_ext`,
  `HilbertDirectLimit.isometryEquiv_ext`, `HilbertDirectLimit.ext_inner_of_right`).
* `HilbertDirectLimit.lift`, `HilbertDirectLimit.liftIsometry`,
  `HilbertDirectLimit.liftEquivOfDenseSpan`, and `HilbertDirectLimit.liftEquiv`: universal
  properties for bounded linear cocones, isometric cocones, and dense-span unitary cocones into
  any Banach or Hilbert space.
* `HilbertDirectLimit.cofinalEquiv`, `HilbertDirectLimit.liftIsometryOfCofinal`, and
  `HilbertDirectLimit.liftEquivOfCofinalOfDenseSpan`: canonical unitary equivalence under cofinal
  restriction and direct lifting from cofinal subsets.
* `HilbertDirectLimit.map` and `HilbertDirectLimit.congrEquiv`: functoriality for compatible
  families of linear isometries and unitary equivalences.
* Infinite-dimensional $\ell^2(\mathbb{N}; \mathbb{k})$ realization and unbounded-cocone sharpness
  witnesses (`InnerProductSpace.euclideanDirectLimitEquivLp`,
  `InnerProductSpace.exists_hilbertDirectLimit_lp_equiv`,
  `InnerProductSpace.exists_compatible_linear_cocone_not_bounded`).
-/

@[expose] public section

open Filter Set UniformSpace

namespace InnerProductSpace

section Family

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

/-- A direct isometry family over a preorder `ι` consists of linear isometries
$f_{i,j} \colon H_i \toₗᵢ[\mathbb{k}] H_j$ ($i \le j$) satisfying $f_{i,i} = \mathrm{id}$ and
$f_{j,k} \circ f_{i,j} = f_{i,k}$ for all $i \le j \le k$. -/
class IsDirectIsometryFamily (f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j) : Prop where
  /-- Diagonal transition maps are the identity. -/
  map_self : ∀ i : ι, f (le_refl i) = LinearIsometry.id
  /-- Composition law for transition isometries: `f_{j,k} ∘ f_{i,j} = f_{i,k}`. -/
  map_trans : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k),
    (f hjk).comp (f hij) = f (hij.trans hjk)

namespace IsDirectIsometryFamily

@[simp]
lemma map_refl (f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j) [IsDirectIsometryFamily f]
    {i : ι} (h : i ≤ i) (x : H i) : f h x = x := by
  have hsub : h = le_refl i := Subsingleton.elim h (le_refl i)
  rw [hsub, map_self (f := f) i, LinearIsometry.id_apply]

@[simp]
lemma map_trans_apply (f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j) [IsDirectIsometryFamily f]
    {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : H i) :
    f hjk (f hij x) = f (hij.trans hjk) x := by
  have h := DFunLike.congr_fun (map_trans (f := f) hij hjk) x
  simpa only [LinearIsometry.coe_comp, Function.comp_apply] using h

lemma inner_map_map (f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j)
    {i j : ι} (hij : i ≤ j) (x y : H i) :
    inner 𝕜 (f hij x) (f hij y) = inner 𝕜 x y :=
  (f hij).inner_map_map x y

/-- Restriction of a direct isometry family to a subset `S : Set ι`. -/
lemma restrict (f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j) [IsDirectIsometryFamily f]
    (S : Set ι) :
    IsDirectIsometryFamily (𝕜 := 𝕜) (H := fun i : S ↦ H i.1) (fun _ _ h ↦ f h) where
  map_self i := map_self (f := f) i.1
  map_trans hij hjk := map_trans (f := f) hij hjk

end IsDirectIsometryFamily

/-- A cofinal subset `S` of a directed preorder `(ι, ≤)` is directed under the induced order. -/
lemma isDirectedOrder_of_isCofinal [IsDirectedOrder ι] {S : Set ι} (hcof : IsCofinal S) :
    IsDirectedOrder S where
  directed a b := by
    obtain ⟨z, haz, hbz⟩ := exists_ge_ge a.1 b.1
    obtain ⟨w, hw, hzw⟩ := hcof z
    exact ⟨⟨w, hw⟩, haz.trans hzw, hbz.trans hzw⟩

end Family

section PreDirectLimit

variable {ι : Type*} [Preorder ι] (𝕜 : Type*) [RCLike 𝕜]
  (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  (f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j)

/-- Two pairs `(i, x)` and `(j, y)` in $\bigsqcup_{i \in \Gamma} H_i$ are directly equivalent
when their images agree under $f_{i,k}$ and $f_{j,k}$ at some common upper bound $k \ge i, j$. -/
def DirectEquiv (a b : Σ i : ι, H i) : Prop :=
  ∃ k : ι, ∃ (hak : a.1 ≤ k) (hbk : b.1 ≤ k), f hak a.2 = f hbk b.2

lemma equivalence_directEquiv [IsDirectedOrder ι] [IsDirectIsometryFamily f] :
    Equivalence (DirectEquiv 𝕜 H f) where
  refl a := ⟨a.1, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨k, hak, hbk, h⟩ ↦ ⟨k, hbk, hak, h.symm⟩
  trans := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨k₁, hik₁, hjk₁, h₁⟩ ⟨k₂, hjk₂, hlk₂, h₂⟩
    obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge k₁ k₂
    refine ⟨k, hik₁.trans hk₁, hlk₂.trans hk₂, ?_⟩
    calc
      f (hik₁.trans hk₁) x = f hk₁ (f hik₁ x) :=
        (IsDirectIsometryFamily.map_trans_apply f hik₁ hk₁ x).symm
      _ = f hk₁ (f hjk₁ y) := by rw [h₁]
      _ = f (hjk₁.trans hk₁) y := IsDirectIsometryFamily.map_trans_apply f hjk₁ hk₁ y
      _ = f (hjk₂.trans hk₂) y := rfl
      _ = f hk₂ (f hjk₂ y) :=
        (IsDirectIsometryFamily.map_trans_apply f hjk₂ hk₂ y).symm
      _ = f hk₂ (f hlk₂ z) := by rw [h₂]
      _ = f (hlk₂.trans hk₂) z := IsDirectIsometryFamily.map_trans_apply f hlk₂ hk₂ z

/-- Canonical setoid on $\bigsqcup_{i \in \Gamma} H_i$ whose quotient is the algebraic pre-direct
limit. -/
def directSetoid [IsDirectedOrder ι] [IsDirectIsometryFamily f] : Setoid (Σ i : ι, H i) where
  r := DirectEquiv 𝕜 H f
  iseqv := equivalence_directEquiv 𝕜 H f

/-- Algebraic pre-direct limit $(\bigsqcup_{i \in \Gamma} H_i) / {\sim}$ of a direct isometry
family over a directed preorder `(ι, ≤)`. -/
def PreDirectLimit [IsDirectedOrder ι] [IsDirectIsometryFamily f] : Type _ :=
  Quotient (directSetoid 𝕜 H f)

end PreDirectLimit

namespace PreDirectLimit

section Algebraic

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j}
  [IsDirectedOrder ι] [IsDirectIsometryFamily f]

/-- Canonical quotient representative of `(i, x)` in `PreDirectLimit 𝕜 H f`. -/
def mk (i : ι) (x : H i) : PreDirectLimit 𝕜 H f :=
  Quotient.mk (directSetoid 𝕜 H f) ⟨i, x⟩

lemma mk_def (i : ι) (x : H i) :
    mk (f := f) i x = Quotient.mk (directSetoid 𝕜 H f) ⟨i, x⟩ := rfl

lemma mk_eq_mk_iff {i j k : ι} (hik : i ≤ k) (hjk : j ≤ k) (x : H i) (y : H j) :
    mk (f := f) i x = mk j y ↔ f hik x = f hjk y := by
  refine ⟨fun h ↦ ?_, fun h ↦ Quotient.sound ⟨k, hik, hjk, h⟩⟩
  obtain ⟨m, him, hjm, hm⟩ := Quotient.exact h
  obtain ⟨n, hkn, hmn⟩ := exists_ge_ge k m
  apply (f hkn).injective
  calc
    f hkn (f hik x) = f (hik.trans hkn) x :=
      IsDirectIsometryFamily.map_trans_apply f hik hkn x
    _ = f hmn (f him x) := by
      rw [← IsDirectIsometryFamily.map_trans_apply f him hmn]
    _ = f hmn (f hjm y) := by rw [hm]
    _ = f hkn (f hjk y) := by
      rw [IsDirectIsometryFamily.map_trans_apply f hjm hmn,
        ← IsDirectIsometryFamily.map_trans_apply f hjk hkn]

@[simp]
lemma mk_map_apply {i j : ι} (hij : i ≤ j) (x : H i) :
    mk (f := f) j (f hij x) = mk i x :=
  Quotient.sound ⟨j, le_rfl, hij, by simp⟩

lemma exists_rep (u : PreDirectLimit 𝕜 H f) : ∃ i : ι, ∃ x : H i, u = mk i x := by
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep u
  exact ⟨i, x, rfl⟩

lemma exists_rep₂ (u v : PreDirectLimit 𝕜 H f) :
    ∃ k : ι, ∃ x y : H k, u = mk k x ∧ v = mk k y := by
  obtain ⟨i, x, rfl⟩ := exists_rep u
  obtain ⟨j, y, rfl⟩ := exists_rep v
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨k, f hik x, f hjk y, (mk_map_apply hik x).symm, (mk_map_apply hjk y).symm⟩

lemma exists_rep₃ (u v w : PreDirectLimit 𝕜 H f) :
    ∃ k : ι, ∃ x y z : H k, u = mk k x ∧ v = mk k y ∧ w = mk k z := by
  obtain ⟨k₁, x₁, y₁, rfl, rfl⟩ := exists_rep₂ u v
  obtain ⟨l, z₁, rfl⟩ := exists_rep w
  obtain ⟨k, hk₁, hlk⟩ := exists_ge_ge k₁ l
  exact ⟨k, f hk₁ x₁, f hk₁ y₁, f hlk z₁,
    (mk_map_apply hk₁ x₁).symm, (mk_map_apply hk₁ y₁).symm, (mk_map_apply hlk z₁).symm⟩

private lemma directEquiv_map_eq {a₁ a₂ : Σ i : ι, H i} {k₁ k₂ K : ι}
    (ha₁ : a₁.1 ≤ k₁) (hk₁ : k₁ ≤ K) (ha₂ : a₂.1 ≤ k₂) (hk₂ : k₂ ≤ K)
    (hm : directSetoid 𝕜 H f a₁ a₂) :
    f (ha₁.trans hk₁) a₁.2 = f (ha₂.trans hk₂) a₂.2 := by
  obtain ⟨m', h₁, h₂, h12⟩ := hm
  obtain ⟨n, hKn, hmn⟩ := exists_ge_ge K m'
  apply (f hKn).injective
  calc
    f hKn (f (ha₁.trans hk₁) a₁.2) = f ((ha₁.trans hk₁).trans hKn) a₁.2 :=
      IsDirectIsometryFamily.map_trans_apply f (ha₁.trans hk₁) hKn a₁.2
    _ = f (h₁.trans hmn) a₁.2 := rfl
    _ = f hmn (f h₁ a₁.2) := (IsDirectIsometryFamily.map_trans_apply f h₁ hmn a₁.2).symm
    _ = f hmn (f h₂ a₂.2) := by rw [h12]
    _ = f (h₂.trans hmn) a₂.2 := IsDirectIsometryFamily.map_trans_apply f h₂ hmn a₂.2
    _ = f ((ha₂.trans hk₂).trans hKn) a₂.2 := rfl
    _ = f hKn (f (ha₂.trans hk₂) a₂.2) :=
      (IsDirectIsometryFamily.map_trans_apply f (ha₂.trans hk₂) hKn a₂.2).symm

lemma mk_add_congr {a₁ b₁ a₂ b₂ : Σ i : ι, H i} {k₁ k₂ : ι}
    (ha₁ : a₁.1 ≤ k₁) (hb₁ : b₁.1 ≤ k₁) (ha₂ : a₂.1 ≤ k₂) (hb₂ : b₂.1 ≤ k₂)
    (ha : directSetoid 𝕜 H f a₁ a₂) (hb : directSetoid 𝕜 H f b₁ b₂) :
    mk (f := f) k₁ (f ha₁ a₁.2 + f hb₁ b₁.2) =
      mk (f := f) k₂ (f ha₂ a₂.2 + f hb₂ b₂.2) := by
  obtain ⟨K, hk₁K, hk₂K⟩ := exists_ge_ge k₁ k₂
  refine Quotient.sound ⟨K, hk₁K, hk₂K, ?_⟩
  rw [map_add, map_add,
    IsDirectIsometryFamily.map_trans_apply f ha₁,
    IsDirectIsometryFamily.map_trans_apply f hb₁,
    IsDirectIsometryFamily.map_trans_apply f ha₂,
    IsDirectIsometryFamily.map_trans_apply f hb₂,
    directEquiv_map_eq ha₁ hk₁K ha₂ hk₂K ha,
    directEquiv_map_eq hb₁ hk₁K hb₂ hk₂K hb]

/-- Pointwise addition on `PreDirectLimit 𝕜 H f` via common upper bounds. -/
noncomputable instance instAdd : Add (PreDirectLimit 𝕜 H f) where
  add := Quotient.lift₂
    (fun a b ↦ mk (f := f) (exists_ge_ge a.1 b.1).choose
      (f (exists_ge_ge a.1 b.1).choose_spec.1 a.2 +
       f (exists_ge_ge a.1 b.1).choose_spec.2 b.2))
    fun _ _ _ _ ha hb ↦ mk_add_congr _ _ _ _ ha hb

lemma mk_add_of_le {i j k : ι} (hik : i ≤ k) (hjk : j ≤ k) (x : H i) (y : H j) :
    mk (f := f) i x + mk j y = mk k (f hik x + f hjk y) :=
  mk_add_congr (a₁ := ⟨i, x⟩) (b₁ := ⟨j, y⟩) (a₂ := ⟨i, x⟩) (b₂ := ⟨j, y⟩)
    _ _ hik hjk ((directSetoid 𝕜 H f).refl _) ((directSetoid 𝕜 H f).refl _)

@[simp]
lemma mk_add (k : ι) (x y : H k) : mk (f := f) k x + mk k y = mk k (x + y) := by
  simpa using mk_add_of_le (f := f) (le_refl k) (le_refl k) x y

/-- Negation on `PreDirectLimit 𝕜 H f` induced fiberwise. -/
instance instNeg : Neg (PreDirectLimit 𝕜 H f) where
  neg := Quotient.map (fun a ↦ ⟨a.1, -a.2⟩) fun a b ⟨k, hak, hbk, h⟩ ↦
    ⟨k, hak, hbk, by simp only [map_neg, h]⟩

@[simp]
lemma mk_neg (k : ι) (x : H k) : -mk (f := f) k x = mk k (-x) := rfl

/-- Scalar multiplication on `PreDirectLimit 𝕜 H f` induced fiberwise. -/
instance instSMul : SMul 𝕜 (PreDirectLimit 𝕜 H f) where
  smul c := Quotient.map (fun a ↦ ⟨a.1, c • a.2⟩) fun a b ⟨k, hak, hbk, h⟩ ↦
    ⟨k, hak, hbk, by simp only [map_smul, h]⟩

@[simp]
lemma mk_smul (c : 𝕜) (k : ι) (x : H k) : c • mk (f := f) k x = mk k (c • x) := rfl

lemma mk_inner_congr {a₁ b₁ a₂ b₂ : Σ i : ι, H i} {k₁ k₂ : ι}
    (ha₁ : a₁.1 ≤ k₁) (hb₁ : b₁.1 ≤ k₁) (ha₂ : a₂.1 ≤ k₂) (hb₂ : b₂.1 ≤ k₂)
    (ha : directSetoid 𝕜 H f a₁ a₂) (hb : directSetoid 𝕜 H f b₁ b₂) :
    inner 𝕜 (f ha₁ a₁.2) (f hb₁ b₁.2) = inner 𝕜 (f ha₂ a₂.2) (f hb₂ b₂.2) := by
  obtain ⟨K, hk₁K, hk₂K⟩ := exists_ge_ge k₁ k₂
  rw [← IsDirectIsometryFamily.inner_map_map f hk₁K,
    ← IsDirectIsometryFamily.inner_map_map f hk₂K,
    IsDirectIsometryFamily.map_trans_apply f ha₁,
    IsDirectIsometryFamily.map_trans_apply f hb₁,
    IsDirectIsometryFamily.map_trans_apply f ha₂,
    IsDirectIsometryFamily.map_trans_apply f hb₂,
    directEquiv_map_eq ha₁ hk₁K ha₂ hk₂K ha,
    directEquiv_map_eq hb₁ hk₁K hb₂ hk₂K hb]

/-- Pre-inner product on `PreDirectLimit 𝕜 H f` induced from a common upper bound of two
representatives. -/
noncomputable def preInner (u v : PreDirectLimit 𝕜 H f) : 𝕜 :=
  Quotient.liftOn₂ u v
    (fun a b ↦ inner 𝕜 (f (exists_ge_ge a.1 b.1).choose_spec.1 a.2)
      (f (exists_ge_ge a.1 b.1).choose_spec.2 b.2))
    fun _ _ _ _ ha hb ↦ mk_inner_congr _ _ _ _ ha hb

lemma preInner_mk_of_le {i j k : ι} (hik : i ≤ k) (hjk : j ≤ k) (x : H i) (y : H j) :
    preInner (f := f) (mk i x) (mk j y) = inner 𝕜 (f hik x) (f hjk y) :=
  mk_inner_congr (a₁ := ⟨i, x⟩) (b₁ := ⟨j, y⟩) (a₂ := ⟨i, x⟩) (b₂ := ⟨j, y⟩)
    _ _ hik hjk ((directSetoid 𝕜 H f).refl _) ((directSetoid 𝕜 H f).refl _)

lemma preInner_mk_mk (k : ι) (x y : H k) :
    preInner (f := f) (mk k x) (mk k y) = inner 𝕜 x y := by
  simpa using preInner_mk_of_le (f := f) (le_refl k) (le_refl k) x y

lemma preLift_well_defined {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x)
    {a b : Σ i : ι, H i} (h : directSetoid 𝕜 H f a b) :
    φ a.1 a.2 = φ b.1 b.2 := by
  obtain ⟨k, hak, hbk, hk⟩ := h
  calc
    φ a.1 a.2 = φ k (f hak a.2) := (hφ hak a.2).symm
    _ = φ k (f hbk b.2) := by rw [hk]
    _ = φ b.1 b.2 := hφ hbk b.2

section NonemptyBase

variable [Nonempty ι]

/-- Canonical zero element of `PreDirectLimit 𝕜 H f`. -/
noncomputable instance instZero : Zero (PreDirectLimit 𝕜 H f) where
  zero := mk (Classical.arbitrary ι) 0

@[simp]
lemma mk_zero (i : ι) : mk (f := f) i 0 = 0 := by
  let j := Classical.arbitrary ι
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact (mk_eq_mk_iff (f := f) hik hjk 0 0).mpr (by simp)

/-- Additive commutative group structure on `PreDirectLimit 𝕜 H f`. -/
noncomputable instance instAddCommGroup : AddCommGroup (PreDirectLimit 𝕜 H f) where
  add_assoc u v w := by
    obtain ⟨k, x, y, z, rfl, rfl, rfl⟩ := exists_rep₃ u v w
    simp [add_assoc]
  zero_add u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    rw [← mk_zero (f := f) k, mk_add, zero_add]
  add_zero u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    rw [← mk_zero (f := f) k, mk_add, add_zero]
  neg_add_cancel u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    rw [mk_neg, mk_add, neg_add_cancel, mk_zero]
  add_comm u v := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ u v
    simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Scalar module structure on `PreDirectLimit 𝕜 H f`. -/
instance instModule : Module 𝕜 (PreDirectLimit 𝕜 H f) where
  one_smul u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    simp
  mul_smul c₁ c₂ u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    simp [mul_smul]
  smul_zero c := by
    let k := Classical.arbitrary ι
    rw [← mk_zero (f := f) k, mk_smul, smul_zero]
  smul_add c u v := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ u v
    simp [smul_add]
  add_smul c₁ c₂ u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    simp [add_smul]
  zero_smul u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    simp

/-- Inner product core certifying the conjugate-symmetric positive-definite sesquilinear form on
`PreDirectLimit 𝕜 H f`. -/
@[instance_reducible]
noncomputable def innerProductSpaceCore :
    InnerProductSpace.Core 𝕜 (PreDirectLimit 𝕜 H f) where
  inner := preInner (f := f)
  conj_inner_symm u v := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ u v
    simp only [preInner_mk_mk, inner_conj_symm]
  re_inner_nonneg u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    simp only [preInner_mk_mk, inner_self_nonneg]
  add_left u v w := by
    obtain ⟨k, x, y, z, rfl, rfl, rfl⟩ := exists_rep₃ u v w
    simp only [mk_add, preInner_mk_mk, inner_add_left]
  smul_left u v c := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ u v
    simp only [mk_smul, preInner_mk_mk, inner_smul_left]
  definite u hu := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    rw [preInner_mk_mk, inner_self_eq_zero] at hu
    simp [hu]

/-- Normed additive commutative group structure on `PreDirectLimit 𝕜 H f`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (PreDirectLimit 𝕜 H f) :=
  (innerProductSpaceCore (𝕜 := 𝕜) (H := H) (f := f)).toNormedAddCommGroup

/-- Inner product space structure on `PreDirectLimit 𝕜 H f`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace 𝕜 (PreDirectLimit 𝕜 H f) :=
  InnerProductSpace.ofCore (innerProductSpaceCore (𝕜 := 𝕜) (H := H) (f := f)).toCore

@[simp]
lemma inner_mk_mk (k : ι) (x y : H k) :
    inner 𝕜 (mk (f := f) k x) (mk k y) = inner 𝕜 x y :=
  preInner_mk_mk k x y

lemma inner_mk_of_le {i j k : ι} (hik : i ≤ k) (hjk : j ≤ k) (x : H i) (y : H j) :
    inner 𝕜 (mk (f := f) i x) (mk j y) = inner 𝕜 (f hik x) (f hjk y) :=
  preInner_mk_of_le hik hjk x y

@[simp]
lemma norm_mk (i : ι) (x : H i) : ‖mk (f := f) i x‖ = ‖x‖ := by
  have hsq : ‖mk (f := f) i x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [norm_sq_eq_re_inner (𝕜 := 𝕜), inner_mk_mk]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical linear isometry $\iota^0_i \colon H_i \toₗᵢ[\mathbb{k}] H_0$ into the algebraic
pre-direct limit. -/
noncomputable def of (i : ι) : H i →ₗᵢ[𝕜] PreDirectLimit 𝕜 H f where
  toFun := mk i
  map_add' x y := (mk_add i x y).symm
  map_smul' c x := (mk_smul c i x).symm
  norm_map' x := norm_mk i x

lemma of_def (i : ι) : ⇑(of (𝕜 := 𝕜) (H := H) (f := f) i) = mk i := rfl

lemma of_apply (i : ι) (x : H i) : of (f := f) i x = mk i x := rfl

@[simp]
lemma of_map_apply {i j : ι} (hij : i ≤ j) (x : H i) :
    of (f := f) j (f hij x) = of i x :=
  mk_map_apply hij x

lemma of_comp_map {i j : ι} (hij : i ≤ j) :
    (of (f := f) j).comp (f hij) = of i := by
  ext x
  exact of_map_apply hij x

lemma inner_of_of (i : ι) (x y : H i) :
    inner 𝕜 (of (f := f) i x) (of i y) = inner 𝕜 x y :=
  inner_mk_mk i x y

lemma iUnion_range_of :
    (⋃ i : ι, Set.range (of (𝕜 := 𝕜) (H := H) (f := f) i)) = Set.univ := by
  ext u
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨i, x, rfl⟩ := exists_rep u
  exact Set.mem_iUnion.mpr ⟨i, x, rfl⟩

/-- Algebraic linear map `PreDirectLimit 𝕜 H f →ₗ[𝕜] G` induced by a compatible linear cocone
`φ i : H i →ₗ[𝕜] G`. -/
noncomputable def preLift {G : Type*} [AddCommGroup G] [Module 𝕜 G] (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x) :
    PreDirectLimit 𝕜 H f →ₗ[𝕜] G where
  toFun u := Quotient.liftOn u (fun a ↦ φ a.1 a.2)
    fun _ _ h ↦ preLift_well_defined φ hφ h
  map_add' u v := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ u v
    rw [mk_add]
    change φ k (x + y) = φ k x + φ k y
    exact (φ k).map_add x y
  map_smul' c u := by
    obtain ⟨k, x, rfl⟩ := exists_rep u
    rw [mk_smul]
    change φ k (c • x) = c • φ k x
    exact (φ k).map_smul c x

@[simp]
lemma preLift_of {G : Type*} [AddCommGroup G] [Module 𝕜 G] (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x)
    (i : ι) (x : H i) :
    preLift φ hφ (of (f := f) i x) = φ i x := rfl

lemma norm_preLift_le {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x)
    {C : ℝ} (hbound : ∀ i (x : H i), ‖φ i x‖ ≤ C * ‖x‖) (u : PreDirectLimit 𝕜 H f) :
    ‖preLift (f := f) φ hφ u‖ ≤ C * ‖u‖ := by
  obtain ⟨k, x, rfl⟩ := exists_rep u
  rw [← of_apply k x, preLift_of, of_apply, norm_mk]
  exact hbound k x

lemma norm_preLift_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (u : PreDirectLimit 𝕜 H f) :
    ‖preLift (f := f) (fun i ↦ (φ i).toLinearMap)
      (fun ⦃_ _⦄ hij x ↦ DFunLike.congr_fun (hφ hij) x) u‖ = ‖u‖ := by
  obtain ⟨k, x, rfl⟩ := exists_rep u
  change ‖φ k x‖ = ‖mk (f := f) k x‖
  rw [norm_mk]
  exact (φ k).norm_map x

end NonemptyBase

end Algebraic

end PreDirectLimit

section HilbertDirectLimit

variable {ι : Type*} [Preorder ι] (𝕜 : Type*) [RCLike 𝕜]
  (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  (f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j)
  [IsDirectedOrder ι] [IsDirectIsometryFamily f] [Nonempty ι]

/-- Hilbert direct limit $\varinjlim_{i \in \Gamma} H_i$, realized as the uniform metric
completion of the algebraic pre-direct limit `PreDirectLimit 𝕜 H f`. -/
abbrev HilbertDirectLimit : Type _ :=
  UniformSpace.Completion (PreDirectLimit 𝕜 H f)

end HilbertDirectLimit

namespace HilbertDirectLimit

section Basic

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j}
  [IsDirectedOrder ι] [IsDirectIsometryFamily f] [Nonempty ι]

/-- Canonical linear isometry $\iota_i \colon H_i \toₗᵢ[\mathbb{k}] \varinjlim_j H_j$ into the
Hilbert direct limit. -/
noncomputable def of (i : ι) : H i →ₗᵢ[𝕜] HilbertDirectLimit 𝕜 H f :=
  (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := PreDirectLimit 𝕜 H f)).comp (PreDirectLimit.of i)

lemma of_apply (i : ι) (x : H i) :
    of (f := f) i x = ((PreDirectLimit.of (f := f) i x : PreDirectLimit 𝕜 H f) :
      HilbertDirectLimit 𝕜 H f) := rfl

@[simp]
lemma of_map_apply {i j : ι} (hij : i ≤ j) (x : H i) :
    of (f := f) j (f hij x) = of i x := by
  simp only [of_apply, PreDirectLimit.of_map_apply]

lemma of_comp_map {i j : ι} (hij : i ≤ j) :
    (of (f := f) j).comp (f hij) = of i := by
  ext x
  exact of_map_apply hij x

lemma inner_of_of (i : ι) (x y : H i) :
    inner 𝕜 (of (f := f) i x) (of i y) = inner 𝕜 x y := by
  simp only [of_apply, Completion.inner_coe, PreDirectLimit.inner_of_of]

lemma range_toCompl_eq_iUnion :
    Set.range ((↑) : PreDirectLimit 𝕜 H f → HilbertDirectLimit 𝕜 H f) =
      ⋃ i : ι, Set.range (of (𝕜 := 𝕜) (H := H) (f := f) i) := by
  ext w
  simp only [Set.mem_range, Set.mem_iUnion]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨i, x, hx⟩ ↦ ⟨PreDirectLimit.of i x, hx⟩⟩
  obtain ⟨i, x, rfl⟩ := PreDirectLimit.exists_rep u
  exact ⟨i, x, hu⟩

/-- The union of the canonical images `Set.range (of i)` is dense in `HilbertDirectLimit 𝕜 H f`. -/
lemma dense_iUnion_range_of :
    Dense (⋃ i : ι, Set.range (of (𝕜 := 𝕜) (H := H) (f := f) i)) := by
  rw [← range_toCompl_eq_iUnion]
  exact Completion.denseRange_coe

/-- The closed linear span of the canonical ranges `LinearMap.range (of i)` is the entire
`HilbertDirectLimit 𝕜 H f`. -/
lemma iSup_range_of_topologicalClosure_eq_top :
    (⨆ i : ι, LinearMap.range (of (𝕜 := 𝕜) (H := H) (f := f) i).toLinearMap).topologicalClosure =
      ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : x ∈ closure (⋃ i : ι, Set.range (of (𝕜 := 𝕜) (H := H) (f := f) i)) :=
    (dense_iUnion_range_of (𝕜 := 𝕜) (H := H) (f := f)).closure_eq ▸ Set.mem_univ x
  refine closure_mono ?_ hx
  refine Set.iUnion_subset fun i _ ⟨y, hy⟩ ↦ ?_
  exact Submodule.mem_iSup_of_mem i ⟨y, hy⟩

/-- Two continuous maps from `HilbertDirectLimit 𝕜 H f` to a Hausdorff space `X` agreeing on
every `of i x` are equal. -/
lemma continuous_ext {X : Type*} [TopologicalSpace X] [T2Space X]
    {S T : HilbertDirectLimit 𝕜 H f → X} (hS : Continuous S) (hT : Continuous T)
    (h : ∀ i (x : H i), S (of (f := f) i x) = T (of i x)) : S = T := by
  refine Completion.ext hS hT fun u ↦ ?_
  obtain ⟨i, x, rfl⟩ := PreDirectLimit.exists_rep u
  exact h i x

/-- Extensionality for continuous semilinear maps out of `HilbertDirectLimit 𝕜 H f`. -/
lemma hom_ext {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [TopologicalSpace M] [T2Space M] [AddCommMonoid M] [Module 𝕜₂ M]
    {S T : HilbertDirectLimit 𝕜 H f →SL[σ] M}
    (h : ∀ i (x : H i), S (of (f := f) i x) = T (of i x)) : S = T :=
  DFunLike.coe_injective (continuous_ext S.continuous T.continuous h)

/-- Extensionality for semilinear isometries out of `HilbertDirectLimit 𝕜 H f`. -/
lemma isometry_ext {𝕜₂ M : Type*} [Ring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [NormedAddCommGroup M] [Module 𝕜₂ M]
    {S T : HilbertDirectLimit 𝕜 H f →ₛₗᵢ[σ] M}
    (h : ∀ i (x : H i), S (of (f := f) i x) = T (of i x)) : S = T :=
  DFunLike.coe_injective (continuous_ext S.continuous T.continuous h)

/-- Extensionality for semilinear isometric equivalences out of `HilbertDirectLimit 𝕜 H f`. -/
lemma isometryEquiv_ext {𝕜₂ M : Type*} [Ring 𝕜₂] {σ : 𝕜 →+* 𝕜₂} {σ' : 𝕜₂ →+* 𝕜}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [NormedAddCommGroup M] [Module 𝕜₂ M]
    {S T : HilbertDirectLimit 𝕜 H f ≃ₛₗᵢ[σ] M}
    (h : ∀ i (x : H i), S (of (f := f) i x) = T (of i x)) : S = T :=
  DFunLike.coe_injective (continuous_ext S.continuous T.continuous h)

/-- Extensionality by inner products against generators `of i x`. -/
lemma ext_inner_of_right {u v : HilbertDirectLimit 𝕜 H f}
    (h : ∀ i (x : H i), inner 𝕜 (of (f := f) i x) u = inner 𝕜 (of i x) v) : u = v := by
  have hzero : ∀ w ∈ ⨆ i : ι,
      LinearMap.range (of (𝕜 := 𝕜) (H := H) (f := f) i).toLinearMap,
      inner 𝕜 w (u - v) = 0 := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem i z hz =>
      rcases hz with ⟨x, rfl⟩
      rw [LinearIsometry.coe_toLinearMap, inner_sub_right, h i x, sub_self]
    | zero => simp only [inner_zero_left]
    | add x y _ _ hx hy => simp only [inner_add_left, hx, hy, add_zero]
  have hcl : ∀ w : HilbertDirectLimit 𝕜 H f, inner 𝕜 w (u - v) = 0 := fun w ↦ by
    have hw : w ∈ (⨆ i : ι,
        LinearMap.range (of (𝕜 := 𝕜) (H := H) (f := f) i).toLinearMap).topologicalClosure := by
      rw [iSup_range_of_topologicalClosure_eq_top]
      trivial
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
      |>.closure_subset_iff.mpr hzero hw
  have huv := hcl (u - v)
  rw [inner_self_eq_zero, sub_eq_zero] at huv
  exact huv

end Basic

section Universal

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j}
  [IsDirectedOrder ι] [IsDirectIsometryFamily f] [Nonempty ι]

section BanachLift

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- Universal continuous linear operator $\Phi \colon \varinjlim_i H_i \toL[\mathbb{k}] G$ induced
by a uniformly norm-bounded compatible linear cocone $\varphi_i \colon H_i \toₗ[\mathbb{k}] G$. -/
noncomputable def lift (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x) :
    HilbertDirectLimit 𝕜 H f →L[𝕜] G :=
  (PreDirectLimit.preLift (f := f) φ hφ).extendOfNorm
    (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := PreDirectLimit 𝕜 H f)).toLinearMap

lemma lift_of (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x)
    {C : ℝ} (hbound : ∀ i (x : H i), ‖φ i x‖ ≤ C * ‖x‖)
    (i : ι) (x : H i) :
    lift (f := f) φ hφ (of (f := f) i x) = φ i x := by
  have hdense : DenseRange
      (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := PreDirectLimit 𝕜 H f)).toLinearMap := by
    simpa only [LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ] using
      (Completion.denseRange_coe (α := PreDirectLimit 𝕜 H f))
  have hnorm : ∃ C', ∀ u : PreDirectLimit 𝕜 H f,
      ‖PreDirectLimit.preLift (f := f) φ hφ u‖ ≤
        C' * ‖(Completion.toComplₗᵢ (𝕜 := 𝕜) (E := PreDirectLimit 𝕜 H f)).toLinearMap u‖ := by
    refine ⟨C, fun u ↦ ?_⟩
    simpa only [LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ, Completion.norm_coe]
      using PreDirectLimit.norm_preLift_le φ hφ hbound u
  exact (PreDirectLimit.preLift (f := f) φ hφ).extendOfNorm_eq hdense hnorm
    (PreDirectLimit.of i x)

lemma opNorm_lift_le (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i (x : H i), ‖φ i x‖ ≤ C * ‖x‖) :
    ‖lift (f := f) φ hφ‖ ≤ C := by
  have hdense : DenseRange
      (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := PreDirectLimit 𝕜 H f)).toLinearMap := by
    simpa only [LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ] using
      (Completion.denseRange_coe (α := PreDirectLimit 𝕜 H f))
  refine LinearMap.opNorm_extendOfNorm_le hdense hC fun u ↦ ?_
  simpa only [LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ, Completion.norm_coe]
    using PreDirectLimit.norm_preLift_le φ hφ hbound u

lemma lift_unique (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x)
    {C : ℝ} (hbound : ∀ i (x : H i), ‖φ i x‖ ≤ C * ‖x‖)
    {T : HilbertDirectLimit 𝕜 H f →L[𝕜] G}
    (hT : ∀ i (x : H i), T (of (f := f) i x) = φ i x) :
    T = lift (f := f) φ hφ :=
  hom_ext fun i x ↦ (hT i x).trans (lift_of φ hφ hbound i x).symm

/-- Bounded linear cocone universal property of `HilbertDirectLimit`: existence, uniqueness, and
operator-norm bound `‖Φ‖ ≤ C`. -/
theorem existsUnique_lift (φ : ∀ i : ι, H i →ₗ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : H i), φ j (f hij x) = φ i x)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i (x : H i), ‖φ i x‖ ≤ C * ‖x‖) :
    ∃! Φ : HilbertDirectLimit 𝕜 H f →L[𝕜] G,
      (∀ i (x : H i), Φ (of (f := f) i x) = φ i x) ∧ ‖Φ‖ ≤ C :=
  ⟨lift φ hφ, ⟨lift_of φ hφ hbound, opNorm_lift_le φ hφ hC hbound⟩,
    fun _ ⟨hT, _⟩ ↦ lift_unique φ hφ hbound hT⟩

end BanachLift

section IsometryLift

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- Universal linear isometry $\Phi \colon \varinjlim_i H_i \toₗᵢ[\mathbb{k}] G$ induced by a
compatible family of linear isometries $\varphi_i \colon H_i \toₗᵢ[\mathbb{k}] G$. -/
noncomputable def liftIsometry (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i) :
    HilbertDirectLimit 𝕜 H f →ₗᵢ[𝕜] G :=
  ({ toLinearMap := PreDirectLimit.preLift (f := f) (fun i ↦ (φ i).toLinearMap)
        fun ⦃_ _⦄ hij x ↦ DFunLike.congr_fun (hφ hij) x
     norm_map' := PreDirectLimit.norm_preLift_eq φ hφ } :
    PreDirectLimit 𝕜 H f →ₗᵢ[𝕜] G).fromCompletion

@[simp]
lemma liftIsometry_of (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (i : ι) (x : H i) :
    liftIsometry (f := f) φ hφ (of (f := f) i x) = φ i x :=
  LinearIsometry.fromCompletion_apply_coe _ (PreDirectLimit.of i x)

lemma liftIsometry_comp_of (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i) (i : ι) :
    (liftIsometry (f := f) φ hφ).comp (of i) = φ i := by
  ext x
  exact liftIsometry_of φ hφ i x

lemma liftIsometry_unique (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    {T : HilbertDirectLimit 𝕜 H f →ₗᵢ[𝕜] G}
    (hT : ∀ i (x : H i), T (of (f := f) i x) = φ i x) :
    T = liftIsometry (f := f) φ hφ :=
  isometry_ext fun i x ↦ (hT i x).trans (liftIsometry_of φ hφ i x).symm

/-- Density of the linear span of $\bigcup_i \mathrm{ran}(\varphi_i)$ forces `liftIsometry` to
be surjective onto `G`. -/
theorem surjective_liftIsometry_of_dense_span (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense ((Submodule.span 𝕜 (⋃ i : ι, Set.range (φ i)) : Submodule 𝕜 G) : Set G)) :
    Function.Surjective (liftIsometry (f := f) φ hφ) := by
  let T := liftIsometry (f := f) φ hφ
  have hclosed : IsClosed (Set.range T) :=
    T.isometry.isUniformInducing.isComplete_range.isClosed
  have hspan : (Submodule.span 𝕜 (⋃ i : ι, Set.range (φ i)) : Submodule 𝕜 G) ≤
      LinearMap.range T.toLinearMap := by
    refine Submodule.span_le.mpr (Set.iUnion_subset fun i _ ⟨x, hx⟩ ↦ ?_)
    exact ⟨of i x, by rw [← hx]; exact liftIsometry_of φ hφ i x⟩
  intro y
  have hy : y ∈ closure (Submodule.span 𝕜 (⋃ i : ι, Set.range (φ i)) : Set G) :=
    hdense.closure_eq ▸ Set.mem_univ y
  have hyT : y ∈ closure (Set.range T) := closure_mono hspan hy
  rw [hclosed.closure_eq] at hyT
  exact hyT

/-- Density of $\bigcup_i \mathrm{ran}(\varphi_i)$ forces `liftIsometry` to be surjective. -/
theorem surjective_liftIsometry_of_dense (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense (⋃ i : ι, Set.range (φ i))) :
    Function.Surjective (liftIsometry (f := f) φ hφ) :=
  surjective_liftIsometry_of_dense_span φ hφ (hdense.mono Submodule.subset_span)

/-- Unitary (linear isometric) equivalence $\varinjlim_i H_i \simeqₗᵢ[\mathbb{k}] G$ from a
compatible isometric cocone whose union of ranges has dense linear span in `G`. -/
noncomputable def liftEquivOfDenseSpan (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense ((Submodule.span 𝕜 (⋃ i : ι, Set.range (φ i)) : Submodule 𝕜 G) : Set G)) :
    HilbertDirectLimit 𝕜 H f ≃ₗᵢ[𝕜] G :=
  LinearIsometryEquiv.ofSurjective (liftIsometry φ hφ)
    (surjective_liftIsometry_of_dense_span φ hφ hdense)

@[simp]
lemma liftEquivOfDenseSpan_of (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense ((Submodule.span 𝕜 (⋃ i : ι, Set.range (φ i)) : Submodule 𝕜 G) : Set G))
    (i : ι) (x : H i) :
    liftEquivOfDenseSpan φ hφ hdense (of (f := f) i x) = φ i x := by
  simp [liftEquivOfDenseSpan]

@[simp]
lemma liftEquivOfDenseSpan_symm_of (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense ((Submodule.span 𝕜 (⋃ i : ι, Set.range (φ i)) : Submodule 𝕜 G) : Set G))
    (i : ι) (x : H i) :
    (liftEquivOfDenseSpan φ hφ hdense).symm (φ i x) = of (f := f) i x := by
  apply (liftEquivOfDenseSpan φ hφ hdense).injective
  simp

/-- Unitary equivalence $\varinjlim_i H_i \simeqₗᵢ[\mathbb{k}] G$ from a compatible isometric
cocone with dense union of ranges. -/
noncomputable def liftEquiv (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense (⋃ i : ι, Set.range (φ i))) :
    HilbertDirectLimit 𝕜 H f ≃ₗᵢ[𝕜] G :=
  liftEquivOfDenseSpan φ hφ (hdense.mono Submodule.subset_span)

@[simp]
lemma liftEquiv_of (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense (⋃ i : ι, Set.range (φ i)))
    (i : ι) (x : H i) :
    liftEquiv φ hφ hdense (of (f := f) i x) = φ i x :=
  liftEquivOfDenseSpan_of φ hφ _ i x

@[simp]
lemma liftEquiv_symm_of (φ : ∀ i : ι, H i →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense (⋃ i : ι, Set.range (φ i)))
    (i : ι) (x : H i) :
    (liftEquiv φ hφ hdense).symm (φ i x) = of (f := f) i x :=
  liftEquivOfDenseSpan_symm_of φ hφ _ i x

end IsometryLift

end Universal

section Cofinal

section CofinalCocone

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j}
  [IsDirectedOrder ι] [IsDirectIsometryFamily f]

private lemma cofinalCocone_indep {G : Type*} [SeminormedAddCommGroup G] [Module 𝕜 G]
    {S : Set ι} (hcof : IsCofinal S) (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    {i : ι} {j₁ j₂ : S} (hij₁ : i ≤ j₁.1) (hij₂ : i ≤ j₂.1) (x : H i) :
    φ j₁ (f hij₁ x) = φ j₂ (f hij₂ x) := by
  obtain ⟨k, hj₁k, hj₂k⟩ := exists_ge_ge j₁.1 j₂.1
  obtain ⟨w, hw, hkw⟩ := hcof k
  let w' : S := ⟨w, hw⟩
  have h₁ : j₁.1 ≤ w'.1 := hj₁k.trans hkw
  have h₂ : j₂.1 ≤ w'.1 := hj₂k.trans hkw
  have hL : φ w' (f h₁ (f hij₁ x)) = φ j₁ (f hij₁ x) :=
    DFunLike.congr_fun (hφ (show j₁ ≤ w' from h₁)) (f hij₁ x)
  have hR : φ w' (f h₂ (f hij₂ x)) = φ j₂ (f hij₂ x) :=
    DFunLike.congr_fun (hφ (show j₂ ≤ w' from h₂)) (f hij₂ x)
  rw [← hL, ← hR, IsDirectIsometryFamily.map_trans_apply f hij₁ h₁,
    IsDirectIsometryFamily.map_trans_apply f hij₂ h₂]

/-- Extension of a cofinal family `φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G` to all `i : ι`. -/
noncomputable def cofinalCocone {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {S : Set ι} (hcof : IsCofinal S) (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (i : ι) : H i →ₗᵢ[𝕜] G :=
  (φ ⟨(hcof i).choose, (hcof i).choose_spec.1⟩).comp (f (hcof i).choose_spec.2)

lemma cofinalCocone_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {S : Set ι} (hcof : IsCofinal S) (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    {i j : ι} (hij : i ≤ j) :
    (cofinalCocone (f := f) hcof φ j).comp (f hij) = cofinalCocone (f := f) hcof φ i := by
  ext x
  simp only [cofinalCocone, LinearIsometry.coe_comp, Function.comp_apply]
  rw [IsDirectIsometryFamily.map_trans_apply f hij]
  exact cofinalCocone_indep hcof φ hφ _ _ x

lemma cofinalCocone_coe {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {S : Set ι} (hcof : IsCofinal S) (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (i : S) (x : H i.1) :
    cofinalCocone (f := f) hcof φ i.1 x = φ i x := by
  have heq := cofinalCocone_indep hcof φ hφ
    (j₁ := ⟨(hcof i.1).choose, (hcof i.1).choose_spec.1⟩) (j₂ := i)
    (hcof i.1).choose_spec.2 (le_refl i.1) x
  simpa only [cofinalCocone, LinearIsometry.coe_comp, Function.comp_apply,
    IsDirectIsometryFamily.map_refl] using heq

end CofinalCocone

section CofinalLimit

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → H i →ₗᵢ[𝕜] H j}
  [IsDirectedOrder ι] [IsDirectIsometryFamily f] [Nonempty ι]

/-- Extensionality on a cofinal subset `S`: two continuous maps out of `HilbertDirectLimit 𝕜 H f`
into a Hausdorff space agreeing on `of i x` for all `i ∈ S` coincide everywhere. -/
lemma continuous_ext_of_cofinal {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set ι} (hcof : IsCofinal S) {T₁ T₂ : HilbertDirectLimit 𝕜 H f → X}
    (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (h : ∀ i ∈ S, ∀ (x : H i), T₁ (of (f := f) i x) = T₂ (of i x)) : T₁ = T₂ := by
  refine continuous_ext hT₁ hT₂ fun i x ↦ ?_
  obtain ⟨j, hj, hij⟩ := hcof i
  rw [← of_map_apply (f := f) hij x]
  exact h j hj (f hij x)

/-- Extensionality for continuous semilinear maps agreeing on a cofinal subset `S`. -/
lemma hom_ext_of_cofinal {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [TopologicalSpace M] [T2Space M] [AddCommMonoid M] [Module 𝕜₂ M]
    {S : Set ι} (hcof : IsCofinal S) {T₁ T₂ : HilbertDirectLimit 𝕜 H f →SL[σ] M}
    (h : ∀ i ∈ S, ∀ (x : H i), T₁ (of (f := f) i x) = T₂ (of i x)) : T₁ = T₂ :=
  DFunLike.coe_injective (continuous_ext_of_cofinal hcof T₁.continuous T₂.continuous h)

/-- Extensionality for linear isometries agreeing on a cofinal subset `S`. -/
lemma isometry_ext_of_cofinal {𝕜₂ M : Type*} [Ring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [NormedAddCommGroup M] [Module 𝕜₂ M]
    {S : Set ι} (hcof : IsCofinal S) {T₁ T₂ : HilbertDirectLimit 𝕜 H f →ₛₗᵢ[σ] M}
    (h : ∀ i ∈ S, ∀ (x : H i), T₁ (of (f := f) i x) = T₂ (of i x)) : T₁ = T₂ :=
  DFunLike.coe_injective (continuous_ext_of_cofinal hcof T₁.continuous T₂.continuous h)

section CofinalLift

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- Universal linear isometry $\varinjlim_i H_i \toₗᵢ[\mathbb{k}] G$ determined on a cofinal
subset `S : Set ι` of indices. -/
noncomputable def liftIsometryOfCofinal {S : Set ι} (hcof : IsCofinal S)
    (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i) :
    HilbertDirectLimit 𝕜 H f →ₗᵢ[𝕜] G :=
  liftIsometry (cofinalCocone (f := f) hcof φ) fun _ _ hij ↦
    cofinalCocone_comp (f := f) hcof φ hφ hij

@[simp]
lemma liftIsometryOfCofinal_of {S : Set ι} (hcof : IsCofinal S)
    (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (i : S) (x : H i.1) :
    liftIsometryOfCofinal hcof φ hφ (of (f := f) i.1 x) = φ i x := by
  rw [liftIsometryOfCofinal, liftIsometry_of]
  exact cofinalCocone_coe (f := f) hcof φ hφ i x

/-- Universal unitary equivalence $\varinjlim_i H_i \simeqₗᵢ[\mathbb{k}] G$ determined by a
compatible isometric cocone on a cofinal subset `S : Set ι` whose span is dense in `G`. -/
noncomputable def liftEquivOfCofinalOfDenseSpan {S : Set ι} (hcof : IsCofinal S)
    (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense ((Submodule.span 𝕜 (⋃ i : S, Set.range (φ i)) : Submodule 𝕜 G) : Set G)) :
    HilbertDirectLimit 𝕜 H f ≃ₗᵢ[𝕜] G :=
  LinearIsometryEquiv.ofSurjective (liftIsometryOfCofinal hcof φ hφ) <| by
    rw [liftIsometryOfCofinal]
    refine surjective_liftIsometry_of_dense_span (cofinalCocone (f := f) hcof φ)
      (fun _ _ hij ↦ cofinalCocone_comp (f := f) hcof φ hφ hij) (hdense.mono fun z hz ↦ ?_)
    have hsub : (⋃ i : S, Set.range (φ i)) ⊆
        ⋃ i : ι, Set.range (cofinalCocone (f := f) hcof φ i) := by
      rintro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i, x, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i.1, x, cofinalCocone_coe (f := f) hcof φ hφ i x⟩
    exact Submodule.span_mono hsub hz

@[simp]
lemma liftEquivOfCofinalOfDenseSpan_of {S : Set ι} (hcof : IsCofinal S)
    (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense ((Submodule.span 𝕜 (⋃ i : S, Set.range (φ i)) : Submodule 𝕜 G) : Set G))
    (i : S) (x : H i.1) :
    liftEquivOfCofinalOfDenseSpan hcof φ hφ hdense (of (f := f) i.1 x) = φ i x := by
  simp [liftEquivOfCofinalOfDenseSpan]

@[simp]
lemma liftEquivOfCofinalOfDenseSpan_symm_of {S : Set ι} (hcof : IsCofinal S)
    (φ : ∀ i : S, H i.1 →ₗᵢ[𝕜] G)
    (hφ : ∀ ⦃i j : S⦄ (hij : i ≤ j), (φ j).comp (f hij) = φ i)
    (hdense : Dense ((Submodule.span 𝕜 (⋃ i : S, Set.range (φ i)) : Submodule 𝕜 G) : Set G))
    (i : S) (x : H i.1) :
    (liftEquivOfCofinalOfDenseSpan hcof φ hφ hdense).symm (φ i x) = of (f := f) i.1 x := by
  apply (liftEquivOfCofinalOfDenseSpan hcof φ hφ hdense).injective
  simp

end CofinalLift

/-- Canonical unitary equivalence between a Hilbert direct limit over `ι` and its restriction
to a cofinal subset `S : Set ι`. -/
noncomputable def cofinalEquiv {S : Set ι} (hcof : IsCofinal S) :
    HilbertDirectLimit 𝕜 H f ≃ₗᵢ[𝕜]
      @HilbertDirectLimit S _ 𝕜 _ (fun i : S ↦ H i.1) _ _ (fun _ _ h ↦ f h)
        (isDirectedOrder_of_isCofinal hcof) (IsDirectIsometryFamily.restrict f S)
        hcof.nonempty.to_subtype :=
  liftEquivOfCofinalOfDenseSpan
    (G := @HilbertDirectLimit S _ 𝕜 _ (fun i : S ↦ H i.1) _ _ (fun _ _ h ↦ f h)
      (isDirectedOrder_of_isCofinal hcof) (IsDirectIsometryFamily.restrict f S)
      hcof.nonempty.to_subtype)
    hcof
    (fun i : S ↦
      @of S _ 𝕜 _ (fun j : S ↦ H j.1) _ _ (fun _ _ h ↦ f h)
        (isDirectedOrder_of_isCofinal hcof) (IsDirectIsometryFamily.restrict f S)
        hcof.nonempty.to_subtype i)
    (fun _ _ hij ↦
      @of_comp_map S _ 𝕜 _ (fun j : S ↦ H j.1) _ _ (fun _ _ h ↦ f h)
        (isDirectedOrder_of_isCofinal hcof) (IsDirectIsometryFamily.restrict f S)
        hcof.nonempty.to_subtype _ _ hij)
    ((@dense_iUnion_range_of S _ 𝕜 _ (fun j : S ↦ H j.1) _ _ (fun _ _ h ↦ f h)
      (isDirectedOrder_of_isCofinal hcof) (IsDirectIsometryFamily.restrict f S)
      hcof.nonempty.to_subtype).mono Submodule.subset_span)

@[simp]
lemma cofinalEquiv_of {S : Set ι} (hcof : IsCofinal S) (i : S) (x : H i.1) :
    cofinalEquiv (f := f) hcof (of (f := f) i.1 x) =
      @of S _ 𝕜 _ (fun j : S ↦ H j.1) _ _ (fun _ _ h ↦ f h)
        (isDirectedOrder_of_isCofinal hcof) (IsDirectIsometryFamily.restrict f S)
        hcof.nonempty.to_subtype i x :=
  liftEquivOfCofinalOfDenseSpan_of hcof _ _ _ i x

@[simp]
lemma cofinalEquiv_symm_of {S : Set ι} (hcof : IsCofinal S) (i : S) (x : H i.1) :
    (cofinalEquiv (f := f) hcof).symm
      (@of S _ 𝕜 _ (fun j : S ↦ H j.1) _ _ (fun _ _ h ↦ f h)
        (isDirectedOrder_of_isCofinal hcof) (IsDirectIsometryFamily.restrict f S)
        hcof.nonempty.to_subtype i x) =
      of (f := f) i.1 x :=
  liftEquivOfCofinalOfDenseSpan_symm_of hcof _ _ _ i x

end CofinalLimit

end Cofinal

section Functoriality

section FunctorialBase

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H₁ H₂ : ι → Type*}
  [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace 𝕜 (H₁ i)]
  [∀ i, NormedAddCommGroup (H₂ i)] [∀ i, InnerProductSpace 𝕜 (H₂ i)]
  {f₁ : ∀ ⦃i j : ι⦄, i ≤ j → H₁ i →ₗᵢ[𝕜] H₁ j}
  {f₂ : ∀ ⦃i j : ι⦄, i ≤ j → H₂ i →ₗᵢ[𝕜] H₂ j}

lemma congrEquiv_symm_comm (θ : ∀ i : ι, H₁ i ≃ₗᵢ[𝕜] H₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j),
      (θ j).toLinearIsometry.comp (f₁ hij) = (f₂ hij).comp (θ i).toLinearIsometry)
    ⦃i j : ι⦄ (hij : i ≤ j) :
    (θ j).symm.toLinearIsometry.comp (f₂ hij) =
      (f₁ hij).comp (θ i).symm.toLinearIsometry := by
  ext y
  apply (θ j).injective
  have h1 := DFunLike.congr_fun (hθ hij) ((θ i).symm y)
  simp only [LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at h1 ⊢
  rw [h1]

end FunctorialBase

variable {ι : Type*} [Preorder ι] {𝕜 : Type*} [RCLike 𝕜]
  {H₁ H₂ : ι → Type*}
  [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace 𝕜 (H₁ i)]
  [∀ i, NormedAddCommGroup (H₂ i)] [∀ i, InnerProductSpace 𝕜 (H₂ i)]
  {f₁ : ∀ ⦃i j : ι⦄, i ≤ j → H₁ i →ₗᵢ[𝕜] H₁ j}
  {f₂ : ∀ ⦃i j : ι⦄, i ≤ j → H₂ i →ₗᵢ[𝕜] H₂ j}
  [IsDirectedOrder ι] [IsDirectIsometryFamily f₁] [IsDirectIsometryFamily f₂] [Nonempty ι]

/-- Functorial linear isometry $\varinjlim_i H^{(1)}_i \toₗᵢ[\mathbb{k}] \varinjlim_i H^{(2)}_i$
induced by a compatible family of linear isometries $\theta_i \colon H^{(1)}_i \to H^{(2)}_i$. -/
noncomputable def map (θ : ∀ i : ι, H₁ i →ₗᵢ[𝕜] H₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (θ j).comp (f₁ hij) = (f₂ hij).comp (θ i)) :
    HilbertDirectLimit 𝕜 H₁ f₁ →ₗᵢ[𝕜] HilbertDirectLimit 𝕜 H₂ f₂ :=
  liftIsometry (fun i ↦ (of (f := f₂) i).comp (θ i)) fun i j hij ↦ by
    rw [LinearIsometry.comp_assoc, hθ hij, ← LinearIsometry.comp_assoc, of_comp_map]

@[simp]
lemma map_of (θ : ∀ i : ι, H₁ i →ₗᵢ[𝕜] H₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (θ j).comp (f₁ hij) = (f₂ hij).comp (θ i))
    (i : ι) (x : H₁ i) :
    map (f₁ := f₁) (f₂ := f₂) θ hθ (of (f := f₁) i x) = of (f := f₂) i (θ i x) := by
  simp [map]

lemma map_unique (θ : ∀ i : ι, H₁ i →ₗᵢ[𝕜] H₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (θ j).comp (f₁ hij) = (f₂ hij).comp (θ i))
    {T : HilbertDirectLimit 𝕜 H₁ f₁ →ₗᵢ[𝕜] HilbertDirectLimit 𝕜 H₂ f₂}
    (hT : ∀ i (x : H₁ i), T (of (f := f₁) i x) = of (f := f₂) i (θ i x)) :
    T = map (f₁ := f₁) (f₂ := f₂) θ hθ :=
  isometry_ext fun i x ↦ (hT i x).trans (map_of θ hθ i x).symm

/-- Canonical unitary equivalence $\varinjlim_i H^{(1)}_i \simeqₗᵢ[\mathbb{k}]
\varinjlim_i H^{(2)}_i$ induced by a compatible family of unitary equivalences
$\theta_i \colon H^{(1)}_i \simeqₗᵢ[\mathbb{k}] H^{(2)}_i$. -/
noncomputable def congrEquiv (θ : ∀ i : ι, H₁ i ≃ₗᵢ[𝕜] H₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j),
      (θ j).toLinearIsometry.comp (f₁ hij) = (f₂ hij).comp (θ i).toLinearIsometry) :
    HilbertDirectLimit 𝕜 H₁ f₁ ≃ₗᵢ[𝕜] HilbertDirectLimit 𝕜 H₂ f₂ :=
  LinearIsometryEquiv.ofLinearIsometry
    (map (f₁ := f₁) (f₂ := f₂) (fun i ↦ (θ i).toLinearIsometry) hθ)
    (map (f₁ := f₂) (f₂ := f₁) (fun i ↦ (θ i).symm.toLinearIsometry)
      (congrEquiv_symm_comm θ hθ)).toLinearMap
    (by
      ext y
      have hcomp :
          (map (f₁ := f₁) (f₂ := f₂) (fun i ↦ (θ i).toLinearIsometry) hθ).comp
            (map (f₁ := f₂) (f₂ := f₁) (fun i ↦ (θ i).symm.toLinearIsometry)
              (congrEquiv_symm_comm θ hθ)) = LinearIsometry.id := by
        apply isometry_ext
        intro i x
        simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.id_apply, map_of,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
      exact DFunLike.congr_fun hcomp y)
    (by
      ext x
      have hcomp :
          (map (f₁ := f₂) (f₂ := f₁) (fun i ↦ (θ i).symm.toLinearIsometry)
            (congrEquiv_symm_comm θ hθ)).comp
            (map (f₁ := f₁) (f₂ := f₂) (fun i ↦ (θ i).toLinearIsometry) hθ) =
              LinearIsometry.id := by
        apply isometry_ext
        intro i x
        simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.id_apply, map_of,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
      exact DFunLike.congr_fun hcomp x)

@[simp]
lemma congrEquiv_of (θ : ∀ i : ι, H₁ i ≃ₗᵢ[𝕜] H₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j),
      (θ j).toLinearIsometry.comp (f₁ hij) = (f₂ hij).comp (θ i).toLinearIsometry)
    (i : ι) (x : H₁ i) :
    congrEquiv (f₁ := f₁) (f₂ := f₂) θ hθ (of (f := f₁) i x) = of (f := f₂) i (θ i x) := by
  simp [congrEquiv]

@[simp]
lemma congrEquiv_symm_of (θ : ∀ i : ι, H₁ i ≃ₗᵢ[𝕜] H₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j),
      (θ j).toLinearIsometry.comp (f₁ hij) = (f₂ hij).comp (θ i).toLinearIsometry)
    (i : ι) (x : H₂ i) :
    (congrEquiv (f₁ := f₁) (f₂ := f₂) θ hθ).symm (of (f := f₂) i x) =
      of (f := f₁) i ((θ i).symm x) := by
  simp [congrEquiv]

end Functoriality

end HilbertDirectLimit

section Witnesses

private lemma sum_dite_lt_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m ≤ n)
    (g : Fin m → α) :
    (∑ i : Fin n, if hi : (i : ℕ) < m then g ⟨i.1, hi⟩ else 0) = ∑ j : Fin m, g j := by
  calc
    (∑ i : Fin n, if hi : (i : ℕ) < m then g ⟨i.1, hi⟩ else 0)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m),
            if hi : (i : ℕ) < m then g ⟨i.1, hi⟩ else 0 := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
    _ = ∑ j : Fin m, g j := by
          refine (Finset.sum_bij' (fun j _ ↦ Fin.castLE h j)
            (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_ ?_).symm
          · intro j _; simp [Fin.is_lt]
          · intro _ _; exact Finset.mem_univ _
          · intro _ _; ext; rfl
          · intro _ _; ext; rfl
          · intro j _; simp [Fin.is_lt]

/-- Standard zero-padding linear isometry $\mathbb{k}^m \hookrightarrow \mathbb{k}^n$ ($m \le n$)
between Euclidean spaces. -/
noncomputable def euclideanPad (𝕜 : Type*) [RCLike 𝕜] ⦃m n : ℕ⦄ (h : m ≤ n) :
    EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦ if hi : (i : ℕ) < m then x ⟨i.1, hi⟩ else 0
  map_add' x y := by
    ext i
    dsimp
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    dsimp
    split_ifs <;> simp
  norm_map' x := by
    have hsq :
        ‖WithLp.toLp 2 (fun i : Fin n ↦ if hi : (i : ℕ) < m then x ⟨i.1, hi⟩ else 0)‖ ^ 2 =
          ‖x‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin n,
          ‖if hi : (i : ℕ) < m then x ⟨i.1, hi⟩ else 0‖ ^ 2 =
            if hi : (i : ℕ) < m then ‖x ⟨i.1, hi⟩‖ ^ 2 else 0 := fun i ↦ by
        split_ifs <;> simp
      simp_rw [hterm]
      exact sum_dite_lt_eq h fun j ↦ ‖x j‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
lemma euclideanPad_apply (𝕜 : Type*) [RCLike 𝕜] ⦃m n : ℕ⦄ (h : m ≤ n)
    (x : EuclideanSpace 𝕜 (Fin m)) (i : Fin n) :
    euclideanPad 𝕜 h x i = if hi : (i : ℕ) < m then x ⟨i.1, hi⟩ else 0 := rfl

/-- The standard zero-padding inclusions `euclideanPad 𝕜` form a direct isometry family over `ℕ`. -/
instance isDirectIsometryFamily_euclideanPad (𝕜 : Type*) [RCLike 𝕜] :
    IsDirectIsometryFamily (euclideanPad 𝕜) where
  map_self n := by
    ext x i
    simp [Fin.is_lt]
  map_trans hij hjk := by
    ext x i
    dsimp [euclideanPad]
    split_ifs <;> first | rfl | omega

lemma memℓp_euclideanToLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (x : EuclideanSpace 𝕜 (Fin n)) :
    Memℓp (fun i : ℕ ↦ if hi : i < n then x ⟨i, hi⟩ else 0) 2 := by
  refine memℓp_gen ?_
  have hfin : ∀ i ∉ Finset.range n,
      ‖if hi : i < n then x ⟨i, hi⟩ else 0‖ ^ (ENNReal.toReal 2) = 0 := by
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    simp [not_lt.mpr hi]
  exact summable_of_ne_finset_zero hfin

/-- Isometric embedding $\mathbb{k}^n \hookrightarrow \ell^2(\mathbb{N}; \mathbb{k})$ padding
by zero outside `Fin n`. -/
noncomputable def euclideanToLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 where
  toFun x := ⟨fun i : ℕ ↦ if hi : i < n then x ⟨i, hi⟩ else 0, memℓp_euclideanToLp 𝕜 n x⟩
  map_add' x y := by
    refine lp.ext (funext fun i ↦ ?_)
    change (if hi : i < n then (x + y) ⟨i, hi⟩ else 0) =
      (if hi : i < n then x ⟨i, hi⟩ else 0) + (if hi : i < n then y ⟨i, hi⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    refine lp.ext (funext fun i ↦ ?_)
    change (if hi : i < n then (c • x) ⟨i, hi⟩ else 0) =
      c • (if hi : i < n then x ⟨i, hi⟩ else 0)
    split_ifs <;> simp
  norm_map' x := by
    have hp : 0 < ENNReal.toReal 2 := by norm_num
    let y : lp (fun _ : ℕ ↦ 𝕜) 2 :=
      ⟨fun i : ℕ ↦ if hi : i < n then x ⟨i, hi⟩ else 0, memℓp_euclideanToLp 𝕜 n x⟩
    have hpow : ‖y‖ ^ (ENNReal.toReal 2) = ‖x‖ ^ 2 := by
      rw [lp.norm_rpow_eq_tsum hp, ENNReal.toReal_ofNat]
      have hfin : ∀ i ∉ Finset.range n,
          ‖if hi : i < n then x ⟨i, hi⟩ else 0‖ ^ (2 : ℝ) = 0 := by
        intro i hi
        rw [Finset.mem_range, not_lt] at hi
        simp [not_lt.mpr hi]
      change (∑' i : ℕ, ‖if hi : i < n then x ⟨i, hi⟩ else 0‖ ^ (2 : ℝ)) = ‖x‖ ^ 2
      rw [tsum_eq_sum hfin, PiLp.norm_sq_eq_of_L2]
      refine (Finset.sum_bij' (fun (j : Fin n) _ ↦ (j : ℕ))
        (fun i hi ↦ ⟨i, Finset.mem_range.mp hi⟩)
        (fun j _ ↦ Finset.mem_range.mpr j.isLt)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun j _ ↦ ?_)).symm
      simp [j.isLt]
    rw [ENNReal.toReal_ofNat] at hpow
    norm_cast at hpow
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpow

@[simp]
lemma euclideanToLp_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : ℕ) :
    euclideanToLp 𝕜 n x i = if hi : i < n then x ⟨i, hi⟩ else 0 := rfl

lemma euclideanToLp_comp_pad (𝕜 : Type*) [RCLike 𝕜] {m n : ℕ} (h : m ≤ n) :
    (euclideanToLp 𝕜 n).comp (euclideanPad 𝕜 h) = euclideanToLp 𝕜 m := by
  ext x i
  dsimp [euclideanToLp, euclideanPad]
  split_ifs <;> first | rfl | omega

lemma dense_iUnion_range_euclideanToLp (𝕜 : Type*) [RCLike 𝕜] :
    Dense (⋃ n : ℕ, Set.range (euclideanToLp 𝕜 n)) := by
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_iff_forall.mpr fun f ↦ ?_
  have hsum : HasSum (fun i : ℕ ↦ lp.single 2 i (f i : 𝕜)) f :=
    lp.hasSum_single ENNReal.ofNat_ne_top f
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
  let N := s.sup id + 1
  have hmem : ∀ k ∈ s, k < N := fun k hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  refine Set.mem_iUnion.mpr
    ⟨N, WithLp.toLp 2 (fun i : Fin N ↦ if (i : ℕ) ∈ s then f i else 0), ?_⟩
  ext i
  rw [euclideanToLp_apply]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
  by_cases hi : i < N
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < N := hmem k hk
    simp [show i ≠ k by omega]

/-- Canonical unitary equivalence $\varinjlim_{n \in \mathbb{N}} \mathbb{k}^n \simeqₗᵢ[\mathbb{k}]
\ell^2(\mathbb{N}; \mathbb{k})$. -/
noncomputable def euclideanDirectLimitEquivLp (𝕜 : Type*) [RCLike 𝕜] :
    HilbertDirectLimit 𝕜 (fun n ↦ EuclideanSpace 𝕜 (Fin n)) (euclideanPad 𝕜) ≃ₗᵢ[𝕜]
      lp (fun _ : ℕ ↦ 𝕜) 2 :=
  HilbertDirectLimit.liftEquiv (euclideanToLp 𝕜)
    (fun _ _ h ↦ euclideanToLp_comp_pad 𝕜 h) (dense_iUnion_range_euclideanToLp 𝕜)

/-- Infinite-dimensional witness under standard Lean axioms: the Hilbert direct limit of the
finite-dimensional Euclidean spaces `EuclideanSpace 𝕜 (Fin n)` is unitarily equivalent to
`lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem exists_hilbertDirectLimit_lp_equiv (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (f : ∀ ⦃m n : ℕ⦄, m ≤ n → EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n))
      (_ : IsDirectIsometryFamily f),
      Nonempty (HilbertDirectLimit 𝕜 (fun n : ℕ ↦ EuclideanSpace 𝕜 (Fin n)) f ≃ₗᵢ[𝕜]
        lp (fun _ : ℕ ↦ 𝕜) 2) :=
  ⟨euclideanPad 𝕜, isDirectIsometryFamily_euclideanPad 𝕜, ⟨euclideanDirectLimitEquivLp 𝕜⟩⟩

/-- Sharpness witness showing that the uniform operator-norm bound hypothesis in
`HilbertDirectLimit.lift` cannot be omitted: the coordinate-sum functionals on `ℝⁿ` form a
compatible linear cocone that does not extend continuously to $\varinjlim_{n \in \mathbb{N}}
\mathbb{R}^n$. -/
theorem exists_compatible_linear_cocone_not_bounded :
    ∃ (f : ∀ ⦃m n : ℕ⦄, m ≤ n → EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (_ : IsDirectIsometryFamily f)
      (φ : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ),
      (∀ ⦃m n : ℕ⦄ (h : m ≤ n) (x : EuclideanSpace ℝ (Fin m)), φ n (f h x) = φ m x) ∧
      ¬ ∃ Φ : HilbertDirectLimit ℝ (fun n : ℕ ↦ EuclideanSpace ℝ (Fin n)) f →L[ℝ] ℝ,
        ∀ n (x : EuclideanSpace ℝ (Fin n)), Φ (HilbertDirectLimit.of n x) = φ n x := by
  let instFam := isDirectIsometryFamily_euclideanPad ℝ
  let φ : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := fun n ↦
    { toFun := fun x ↦ ∑ i : Fin n, x i
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  refine ⟨euclideanPad ℝ, instFam, φ, fun m n h x ↦ ?_, ?_⟩
  · change (∑ i : Fin n, if hi : (i : ℕ) < m then x ⟨i.1, hi⟩ else 0) = ∑ j : Fin m, x j
    exact sum_dite_lt_eq h fun j ↦ x j
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((‖Φ‖ + 1) ^ 2)
    have hnpos : (0 : ℝ) < n := by
      have : 0 ≤ (‖Φ‖ + 1) ^ 2 := sq_nonneg _
      linarith
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
    have hxnorm : ‖x‖ = √n := by
      have hsq : ‖x‖ ^ 2 = (√n) ^ 2 := by
        simp only [x, PiLp.norm_sq_eq_of_L2, norm_one, one_pow, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Real.sq_sqrt hnpos.le]
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    have hval : Φ (HilbertDirectLimit.of n x) = (n : ℝ) := by
      rw [hΦ n x]
      simp [φ, x]
    have hbound : (n : ℝ) ≤ ‖Φ‖ * √n := by
      calc
        (n : ℝ) = ‖Φ (HilbertDirectLimit.of n x)‖ := by rw [hval, Real.norm_of_nonneg hnpos.le]
        _ ≤ ‖Φ‖ * ‖HilbertDirectLimit.of (f := euclideanPad ℝ) n x‖ := Φ.le_opNorm _
        _ = ‖Φ‖ * ‖x‖ := by rw [(HilbertDirectLimit.of n).norm_map]
        _ = ‖Φ‖ * √n := by rw [hxnorm]
    have hsqrt : √(n : ℝ) ≤ ‖Φ‖ := by
      have hspos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
      nlinarith [Real.mul_self_sqrt hnpos.le]
    have hlt : ‖Φ‖ < √(n : ℝ) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      have : ‖Φ‖ ^ 2 < (‖Φ‖ + 1) ^ 2 := by nlinarith [norm_nonneg Φ]
      exact this.trans hn
    linarith

end Witnesses

end InnerProductSpace
