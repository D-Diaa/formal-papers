module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import Mathlib.Algebra.DirectSum.Ring

/-!
# Operational Chow Rings, Excess Intersection, and Fulton Equivalence Numbers

This module formalizes Fulton and MacPherson's graded operational Chow operator rings, pushforward
projection compatibility, polynomial Chern evaluation on commuting codimension-one operators,
splitting-root Segre series, the excess intersection formula, and Fulton's zero-dimensional excess
Bézout equivalence numbers in the truncated hyperplane Chow ring $\mathbb{Z}[h]/(h^{n+1})$.

## Main declarations

- `AlgebraicGeometry.GradedChowOp`, `AlgebraicGeometry.GradedChowOp.comp`,
  `AlgebraicGeometry.ChowOp`, `AlgebraicGeometry.IsOperationalProjCompatible`,
  `AlgebraicGeometry.GradedChowOp.operationalEvalRingHom`,
  `AlgebraicGeometry.GradedChowOp.operationalChernOp`: graded operational Chow rings, projection
  compatibility, and permutation-invariant polynomial Chern operators.
- `AlgebraicGeometry.fultonEquivZero`, `AlgebraicGeometry.truncatedChowTopCoord`,
  `AlgebraicGeometry.prod_mk_C_mul_X_truncated`,
  `AlgebraicGeometry.fultonEquivZero_plane_shared_line`: Fulton's zero-dimensional excess Bézout
  equivalence number $\mathrm{eq}_0(s, d)$ in $\mathbb{Z}[X]/(X^{n+1})$ and shared-line residual
  $(d_1 - 1)(d_2 - 1)$ count.
- `AlgebraicTopology.totalSegreSeries`, `AlgebraicTopology.rootSegreClass`,
  `AlgebraicTopology.excessGysinOp`, `AlgebraicTopology.excess_gysin_proper`,
  `AlgebraicTopology.excess_gysin_self`, `AlgebraicTopology.excess_gysin_two_step`: splitting-root
  Segre series, Whitney multiplicativity, and Fulton–MacPherson excess Gysin specializations.
-/

public section

open scoped DirectSum
namespace AlgebraicGeometry
section GradedOperational
variable {A B : ℤ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
/-- A graded operational Chow operator of codimension $p \in \mathbb{Z}$ on a $\mathbb{Z}$-graded
family $A = (A_k)_{k \in \mathbb{Z}}$ of additive commutative groups, consisting of additive group
homomorphisms $c_k : A_k \to A_{k - p}$ for each $k \in \mathbb{Z}$. -/
@[ext]
structure GradedChowOp (A : ℤ → Type*) [∀ k, AddCommGroup (A k)] (p : ℤ) where
  /-- Degree-$k$ additive group homomorphism $A_k \to A_{k - p}$. -/
  hom : ∀ k : ℤ, A k →+ A (k - p)

namespace GradedChowOp
/-- `DFunLike` coercion sending $c \in \mathrm{GradedChowOp}\, A\, p$ and $k \in \mathbb{Z}$ to
$c_k : A_k \to+ A_{k - p}$, so `c k α` evaluates $c_k(\alpha) \in A_{k - p}$. -/
instance instDFunLike (p : ℤ) : DFunLike (GradedChowOp A p) ℤ (fun k ↦ A k →+ A (k - p)) where
  coe := GradedChowOp.hom
  coe_injective := fun f g h ↦ by cases f; cases g; congr
/-- The underlying `hom` field of `c : GradedChowOp A p` coincides with its `DFunLike` coercion. -/
lemma hom_def {p : ℤ} (c : GradedChowOp A p) : c.hom = ⇑c := by rfl
/-- Evaluating a constructed `GradedChowOp A p` at degree `k` and class `α`. -/
@[simp, grind =] lemma mk_apply {p : ℤ} (h : ∀ k : ℤ, A k →+ A (k - p)) (k : ℤ) (α : A k) :
    (⟨h⟩ : GradedChowOp A p) k α = h k α := by rfl
/-- Pointwise extensionality of codimension-$p$ graded operators across $k \in \mathbb{Z}$ and
$\alpha \in A_k$. -/
theorem ext_apply {p : ℤ} {c c' : GradedChowOp A p}
    (h : ∀ (k : ℤ) (α : A k), c k α = c' k α) : c = c' :=
  DFunLike.ext c c' fun k ↦ AddMonoidHom.ext (h k)
/-- Zero codimension-$p$ graded operator. -/
instance instZero (p : ℤ) : Zero (GradedChowOp A p) where zero := ⟨fun _ ↦ 0⟩
/-- Definitional unfolding of `0 : GradedChowOp A p`. -/
lemma zero_def (p : ℤ) : (0 : GradedChowOp A p) = ⟨fun _ ↦ 0⟩ := by rfl
/-- Evaluating the zero graded operator at degree `k` and class `α` yields `0`. -/
@[simp, grind =] lemma zero_apply (p k : ℤ) (α : A k) : (0 : GradedChowOp A p) k α = 0 := by rfl
/-- Pointwise addition of codimension-$p$ graded operators. -/
instance instAdd (p : ℤ) : Add (GradedChowOp A p) where add c c' := ⟨fun k ↦ c k + c' k⟩
/-- Definitional unfolding of pointwise addition `c + c'` on `GradedChowOp A p`. -/
lemma add_def {p : ℤ} (c c' : GradedChowOp A p) : c + c' = ⟨fun k ↦ c k + c' k⟩ := by rfl
/-- Pointwise evaluation of `c + c'` at degree `k` and class `α`. -/
@[simp, grind =] lemma add_apply {p : ℤ} (c c' : GradedChowOp A p) (k : ℤ) (α : A k) :
    (c + c') k α = c k α + c' k α := by rfl
/-- Pointwise negation of codimension-$p$ graded operators. -/
instance instNeg (p : ℤ) : Neg (GradedChowOp A p) where neg c := ⟨fun k ↦ -c k⟩
/-- Definitional unfolding of pointwise negation `-c` on `GradedChowOp A p`. -/
lemma neg_def {p : ℤ} (c : GradedChowOp A p) : -c = ⟨fun k ↦ -c k⟩ := by rfl
/-- Pointwise evaluation of `-c` at degree `k` and class `α`. -/
@[simp, grind =]
lemma neg_apply {p : ℤ} (c : GradedChowOp A p) (k : ℤ) (α : A k) : (-c) k α = -c k α := by rfl
/-- Pointwise subtraction of codimension-$p$ graded operators. -/
instance instSub (p : ℤ) : Sub (GradedChowOp A p) where sub c c' := ⟨fun k ↦ c k - c' k⟩
/-- Definitional unfolding of pointwise subtraction `c - c'` on `GradedChowOp A p`. -/
lemma sub_def {p : ℤ} (c c' : GradedChowOp A p) : c - c' = ⟨fun k ↦ c k - c' k⟩ := by rfl
/-- Pointwise evaluation of `c - c'` at degree `k` and class `α`. -/
@[simp, grind =] lemma sub_apply {p : ℤ} (c c' : GradedChowOp A p) (k : ℤ) (α : A k) :
    (c - c') k α = c k α - c' k α := by rfl
/-- Pointwise $\mathbb{N}$-scalar multiplication on codimension-$p$ graded operators. -/
instance instSMulNat (p : ℤ) : SMul ℕ (GradedChowOp A p) where smul n c := ⟨fun k ↦ n • c k⟩
/-- Pointwise evaluation of natural-number scalar multiplication `n • c`. -/
@[simp, grind =] lemma nsmul_apply {p : ℤ} (n : ℕ) (c : GradedChowOp A p) (k : ℤ) (α : A k) :
    (n • c) k α = n • c k α := by rfl
/-- Pointwise $\mathbb{Z}$-scalar multiplication on codimension-$p$ graded operators. -/
instance instSMulInt (p : ℤ) : SMul ℤ (GradedChowOp A p) where smul n c := ⟨fun k ↦ n • c k⟩
/-- Pointwise evaluation of integer scalar multiplication `n • c`. -/
@[simp, grind =] lemma zsmul_apply {p : ℤ} (n : ℤ) (c : GradedChowOp A p) (k : ℤ) (α : A k) :
    (n • c) k α = n • c k α := by rfl
/-- Codimension-$p$ graded operators on $A$ form an additive commutative group. -/
instance instAddCommGroup (p : ℤ) : AddCommGroup (GradedChowOp A p) where
  add_assoc a b c := ext_apply fun k α ↦ add_assoc (a k α) (b k α) (c k α)
  zero_add a := ext_apply fun k α ↦ zero_add (a k α)
  add_zero a := ext_apply fun k α ↦ add_zero (a k α)
  nsmul := (· • ·)
  nsmul_zero a := ext_apply fun k α ↦ zero_nsmul (a k α)
  nsmul_succ n a := ext_apply fun k α ↦ succ_nsmul (a k α) n
  zsmul := (· • ·)
  zsmul_zero' a := ext_apply fun k α ↦ zero_zsmul (a k α)
  zsmul_succ' n a := ext_apply fun k α ↦ SubNegMonoid.zsmul_succ' n (a k α)
  zsmul_neg' n a := ext_apply fun k α ↦ SubNegMonoid.zsmul_neg' n (a k α)
  neg_add_cancel a := ext_apply fun k α ↦ neg_add_cancel (a k α)
  sub_eq_add_neg a b := ext_apply fun k α ↦ sub_eq_add_neg (a k α) (b k α)
  add_comm a b := ext_apply fun k α ↦ add_comm (a k α) (b k α)
/-- Pointwise evaluation of a finite sum of codimension-$p$ graded operators. -/
@[simp, grind =]
lemma sum_apply {ι : Type*} {p : ℤ} (s : Finset ι) (c : ι → GradedChowOp A p) (k : ℤ) (α : A k) :
    (∑ i ∈ s, c i) k α = ∑ i ∈ s, c i k α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]
private def gradeCastHom {m n : ℤ} (h : m = n) : A m →+ A n where
  toFun x := h ▸ x
  map_zero' := by subst h; rfl
  map_add' x y := by subst h; rfl
/-- Canonical grade transport `GradedChowOp A p →+ GradedChowOp A q` along an equality $p = q$. -/
def cast {p q : ℤ} (h : p = q) : GradedChowOp A p →+ GradedChowOp A q where
  toFun c := ⟨fun k ↦ (gradeCastHom (congrArg (k - ·) h)).comp (c k)⟩
  map_zero' := ext_apply fun k _ ↦ by subst h; rfl
  map_add' c c' := ext_apply fun k α ↦ by subst h; rfl
/-- Pointwise evaluation of grade-transported operator `cast h c`. -/
@[simp, grind =] lemma cast_apply {p q : ℤ} (h : p = q) (c : GradedChowOp A p) (k : ℤ) (α : A k) :
    cast h c k α = congrArg (k - ·) h ▸ c k α := by rfl
/-- Grade transport along `rfl` is the identity on `GradedChowOp A p`. -/
@[simp, grind =] lemma cast_rfl {p : ℤ} (c : GradedChowOp A p) : cast rfl c = c :=
  ext_apply fun _ _ ↦ rfl
/-- Canonical additive equivalence $A_m \simeq_+ A_n$ induced by $m = n$. -/
def gradeEquiv {m n : ℤ} (h : m = n) : A m ≃+ A n := h ▸ AddEquiv.refl (A m)
/-- Definitional unfolding of `gradeEquiv h` as `h ▸ AddEquiv.refl (A m)`. -/
lemma gradeEquiv_def {m n : ℤ} (h : m = n) :
    gradeEquiv (A := A) h = h ▸ AddEquiv.refl (A m) := by rfl
/-- Pointwise evaluation of `gradeEquiv h` as transport `h ▸ x`. -/
@[simp, grind =] lemma gradeEquiv_apply {m n : ℤ} (h : m = n) (x : A m) :
    gradeEquiv h x = h ▸ x := by cases h; rfl
/-- The identity codimension-$0$ graded operator on $A$, acting on $A_k \to A_{k - 0}$ via $(k - 0)
= k$. -/
def id : GradedChowOp A 0 where
  hom k := (gradeEquiv (sub_zero k).symm).toAddMonoidHom
/-- Definitional unfolding of `GradedChowOp.id`. -/
lemma id_def :
    (id : GradedChowOp A 0) = ⟨fun k ↦ (gradeEquiv (sub_zero k).symm).toAddMonoidHom⟩ := by rfl
/-- Pointwise evaluation of `GradedChowOp.id` at degree `k` and class `α`. -/
@[simp, grind =] lemma id_apply (k : ℤ) (α : A k) :
    (id : GradedChowOp A 0) k α = (sub_zero k).symm ▸ α := by
  exact gradeEquiv_apply (sub_zero k).symm α
/-- Graded operational composition $(c \circ c')_k(\alpha) = c_{k - q}(c'_k(\alpha))$, sending a
codimension-$p$ operator $c$ and a codimension-$q$ operator $c'$ to a codimension-$(p + q)$
operator. -/
def comp {p q : ℤ} (c : GradedChowOp A p) (c' : GradedChowOp A q) : GradedChowOp A (p + q) where
  hom k := (gradeCastHom (show k - q - p = k - (p + q) by omega)).comp ((c (k - q)).comp (c' k))
/-- Pointwise evaluation of `c.comp c'` at degree `k` and class `α`. -/
@[simp, grind =]
lemma comp_apply {p q : ℤ} (c : GradedChowOp A p) (c' : GradedChowOp A q) (k : ℤ) (α : A k) :
    c.comp c' k α = (show k - q - p = k - (p + q) by omega) ▸ c (k - q) (c' k α) := by rfl
/-- Equality criterion for composites of operators of the same codimensions $(p, q)$: no grade
casts remain in the pointwise condition. -/
theorem comp_eq_comp_iff {p q : ℤ} {c₁ c₂ : GradedChowOp A p} {d₁ d₂ : GradedChowOp A q} :
    c₁.comp d₁ = c₂.comp d₂ ↔ ∀ (k : ℤ) (α : A k), c₁ (k - q) (d₁ k α) = c₂ (k - q) (d₂ k α) where
  mp h k α := by
    have hk := congrArg (fun op : GradedChowOp A (p + q) ↦ op k α) h
    simp only [comp_apply] at hk
    exact eq_of_heq ((eqRec_heq _ _).symm.trans ((heq_of_eq hk).trans (eqRec_heq _ _)))
  mpr h := ext_apply fun k α ↦ by simp only [comp_apply, h k α]
/-- Two codimension-$p$ operators commute under `comp` if and only if they commute pointwise at
every degree $k \in \mathbb{Z}$. -/
theorem comp_comm_iff {p : ℤ} (c c' : GradedChowOp A p) :
    c.comp c' = c'.comp c ↔ ∀ (k : ℤ) (α : A k), c (k - p) (c' k α) = c' (k - p) (c k α) :=
  comp_eq_comp_iff
/-- Right annihilation by zero for graded operator composition: `c.comp 0 = 0`. -/
@[simp, grind =]
theorem comp_zero {p q : ℤ} (c : GradedChowOp A p) : c.comp (0 : GradedChowOp A q) = 0 :=
  ext_apply fun k α ↦ by
    change gradeCastHom _ (c (k - q) ((0 : GradedChowOp A q) k α)) = 0
    rw [zero_apply, map_zero, map_zero]
/-- Left annihilation by zero for graded operator composition: `0.comp c = 0`. -/
@[simp, grind =]
theorem zero_comp {p q : ℤ} (c : GradedChowOp A q) : (0 : GradedChowOp A p).comp c = 0 :=
  ext_apply fun k α ↦ by
    change gradeCastHom _ ((0 : GradedChowOp A p) (k - q) (c k α)) = 0
    rw [zero_apply, map_zero]
/-- Right additivity (bilinearity in the second argument) of `GradedChowOp.comp`. -/
@[simp, grind =] theorem comp_add {p q : ℤ} (c : GradedChowOp A p) (d₁ d₂ : GradedChowOp A q) :
    c.comp (d₁ + d₂) = c.comp d₁ + c.comp d₂ :=
  ext_apply fun k α ↦ by
    let h := (show k - q - p = k - (p + q) by omega)
    change gradeCastHom h (c (k - q) (d₁ k α + d₂ k α)) =
      gradeCastHom h (c (k - q) (d₁ k α)) + gradeCastHom h (c (k - q) (d₂ k α))
    rw [map_add, map_add]
/-- Left additivity (bilinearity in the first argument) of `GradedChowOp.comp`. -/
@[simp, grind =] theorem add_comp {p q : ℤ} (c₁ c₂ : GradedChowOp A p) (d : GradedChowOp A q) :
    (c₁ + c₂).comp d = c₁.comp d + c₂.comp d :=
  ext_apply fun k α ↦ by
    let h := (show k - q - p = k - (p + q) by omega)
    change gradeCastHom h (c₁ (k - q) (d k α) + c₂ (k - q) (d k α)) =
      gradeCastHom h (c₁ (k - q) (d k α)) + gradeCastHom h (c₂ (k - q) (d k α))
    rw [map_add]
/-- Right negation law for `GradedChowOp.comp`: `c.comp (-d) = -(c.comp d)`. -/
@[simp, grind =] theorem comp_neg {p q : ℤ} (c : GradedChowOp A p) (d : GradedChowOp A q) :
    c.comp (-d) = -(c.comp d) :=
  ext_apply fun k α ↦ by
    let h := (show k - q - p = k - (p + q) by omega)
    change gradeCastHom h (c (k - q) (-d k α)) = -gradeCastHom h (c (k - q) (d k α))
    rw [map_neg, map_neg]
/-- Left negation law for `GradedChowOp.comp`: `(-c).comp d = -(c.comp d)`. -/
@[simp, grind =] theorem neg_comp {p q : ℤ} (c : GradedChowOp A p) (d : GradedChowOp A q) :
    (-c).comp d = -(c.comp d) :=
  ext_apply fun k α ↦ by
    let h := (show k - q - p = k - (p + q) by omega)
    change gradeCastHom h (-c (k - q) (d k α)) = -gradeCastHom h (c (k - q) (d k α))
    rw [map_neg]
private lemma heq_gradeCast_apply {k₁ k₂ p : ℤ} (h : k₁ = k₂) (c : GradedChowOp A p)
    {x : A k₁} {y : A k₂} (hxy : HEq x y) : HEq (c k₁ x) (c k₂ y) := by
  subst h; cases hxy; rfl
/-- Associativity of `GradedChowOp.comp` along `add_assoc p q r : p + q + r = p + (q + r)`. -/
theorem comp_assoc_cast {p q r : ℤ} (c₁ : GradedChowOp A p) (c₂ : GradedChowOp A q)
    (c₃ : GradedChowOp A r) :
    cast (add_assoc p q r) ((c₁.comp c₂).comp c₃) = c₁.comp (c₂.comp c₃) :=
  ext_apply fun k α ↦ eq_of_heq <| by
    have h₂ : HEq (c₁.comp (c₂.comp c₃) k α) (c₁ (k - (q + r)) ((c₂.comp c₃) k α)) := by
      simp only [comp_apply]; exact eqRec_heq _ _
    have h₃ : HEq (c₁ (k - r - q) (c₂ (k - r) (c₃ k α)))
        (c₁ (k - (q + r)) ((c₂.comp c₃) k α)) := by
      refine heq_gradeCast_apply (by omega) c₁ ?_
      simp only [comp_apply]; exact (eqRec_heq _ _).symm
    simp only [cast_apply, comp_apply] at h₂ ⊢
    exact ((eqRec_heq _ _).trans ((eqRec_heq _ _).trans (eqRec_heq _ _))).trans (h₃.trans h₂.symm)
/-- Left identity law `cast (zero_add p) (id.comp c) = c` for `GradedChowOp.comp`. -/
@[simp, grind =] theorem id_comp_cast {p : ℤ} (c : GradedChowOp A p) :
    cast (zero_add p) ((id : GradedChowOp A 0).comp c) = c :=
  ext_apply fun k α ↦ eq_of_heq <| by
    simp only [cast_apply, comp_apply, id_apply]
    exact (eqRec_heq _ _).trans ((eqRec_heq _ _).trans (eqRec_heq _ _))
/-- Right identity law `cast (add_zero p) (c.comp id) = c` for `GradedChowOp.comp`. -/
@[simp, grind =] theorem comp_id_cast {p : ℤ} (c : GradedChowOp A p) :
    cast (add_zero p) (c.comp (id : GradedChowOp A 0)) = c :=
  ext_apply fun k α ↦ eq_of_heq <| by
    simp only [cast_apply, comp_apply, id_apply]
    exact (eqRec_heq _ _).trans ((eqRec_heq _ _).trans
      (heq_gradeCast_apply (sub_zero k) c (eqRec_heq _ _)))
private lemma gradedMonoid_mk_eq_of_cast {p q : ℤ} {c : GradedChowOp A p} {d : GradedChowOp A q}
    (h : p = q) (hcd : cast h c = d) : GradedMonoid.mk p c = GradedMonoid.mk q d := by
  subst h
  rw [← hcd, cast_rfl]
/-- Graded multiplication instance `GMul` on `GradedChowOp A` via `GradedChowOp.comp`. -/
instance instGMul : GradedMonoid.GMul (GradedChowOp A) where mul c d := c.comp d
/-- Graded identity instance `GOne` on `GradedChowOp A` via `GradedChowOp.id`. -/
instance instGOne : GradedMonoid.GOne (GradedChowOp A) where one := id
/-- Graded monoid structure on `GradedChowOp A`. -/
instance instGMonoid : GradedMonoid.GMonoid (GradedChowOp A) where
  one_mul := by intro ⟨p, c⟩; exact gradedMonoid_mk_eq_of_cast (zero_add p) (id_comp_cast c)
  mul_one := by intro ⟨p, c⟩; exact gradedMonoid_mk_eq_of_cast (add_zero p) (comp_id_cast c)
  mul_assoc := by
    intro ⟨p, c₁⟩ ⟨q, c₂⟩ ⟨r, c₃⟩
    exact gradedMonoid_mk_eq_of_cast (add_assoc p q r) (comp_assoc_cast c₁ c₂ c₃)
/-- Graded ring structure on `GradedChowOp A`, endowing the external direct sum `⨁ p : ℤ,
GradedChowOp A p` with an associative unital `Ring` structure. -/
instance instGRing : DirectSum.GRing (GradedChowOp A) where
  mul_zero c := comp_zero c
  zero_mul c := zero_comp c
  mul_add c d₁ d₂ := comp_add c d₁ d₂
  add_mul c₁ c₂ d := add_comp c₁ c₂ d
  natCast n := n • id
  natCast_zero := zero_nsmul id
  natCast_succ n := succ_nsmul id n
  intCast n := n • id
  intCast_ofNat n := natCast_zsmul id n
  intCast_negSucc_ofNat n := negSucc_zsmul id n
/-- Multiplication of homogeneous elements in `⨁ p : ℤ, GradedChowOp A p` is given by
`GradedChowOp.comp`. -/
@[simp, grind =] theorem of_mul_of {p q : ℤ} (c : GradedChowOp A p) (d : GradedChowOp A q) :
    DirectSum.of (GradedChowOp A) p c * DirectSum.of (GradedChowOp A) q d =
      DirectSum.of (GradedChowOp A) (p + q) (c.comp d) :=
  DirectSum.of_mul_of c d
/-- Multiplicative identity of `⨁ p : ℤ, GradedChowOp A p` as `GradedChowOp.id` in degree $0$. -/
theorem one_directSum_eq (A : ℤ → Type*) [∀ k, AddCommGroup (A k)] :
    (1 : ⨁ p : ℤ, GradedChowOp A p) = DirectSum.of (GradedChowOp A) 0 id := by
  exact DirectSum.one_def (GradedChowOp A)
/-- Two homogeneous operators of the same codimension $p$ commute in `⨁ p, GradedChowOp A p` if and
only if they commute under `GradedChowOp.comp`. -/
@[simp, grind =] theorem commute_of_iff {p : ℤ} (c d : GradedChowOp A p) :
    Commute (DirectSum.of (GradedChowOp A) p c) (DirectSum.of (GradedChowOp A) p d) ↔
      c.comp d = d.comp c := by
  rw [commute_iff_eq, of_mul_of, of_mul_of,
    (DirectSum.of_injective (β := GradedChowOp A) (p + p)).eq_iff]
end GradedChowOp

/-- Operational projection compatibility of a pair of codimension-$p$ operators $(c_A, c_B)$ along
a degree-preserving family of pushforward homomorphisms $f_* = (f_{*, k} : A_k \to+ B_k)_{k \in
\mathbb{Z}}$: $f_{*, k - p}(c_{A, k}(\alpha)) = c_{B, k}(f_{*, k}(\alpha))$ for all $k \in
\mathbb{Z}$ and $\alpha \in A_k$. -/
def IsOperationalProjCompatible {p : ℤ} (f : ∀ k : ℤ, A k →+ B k)
    (cA : GradedChowOp A p) (cB : GradedChowOp B p) : Prop :=
  ∀ (k : ℤ) (α : A k), f (k - p) (cA k α) = cB k (f k α)
/-- Definitional unfolding of `IsOperationalProjCompatible f cA cB`. -/
lemma isOperationalProjCompatible_def {p : ℤ} (f : ∀ k : ℤ, A k →+ B k)
    (cA : GradedChowOp A p) (cB : GradedChowOp B p) :
    IsOperationalProjCompatible f cA cB =
      ∀ (k : ℤ) (α : A k), f (k - p) (cA k α) = cB k (f k α) := by rfl
/-- Pointwise characterization of operational projection compatibility
`IsOperationalProjCompatible`. -/
@[simp, grind =] theorem isOperationalProjCompatible_iff {p : ℤ} {f : ∀ k : ℤ, A k →+ B k}
    {cA : GradedChowOp A p} {cB : GradedChowOp B p} :
    IsOperationalProjCompatible f cA cB ↔
      ∀ (k : ℤ) (α : A k), f (k - p) (cA k α) = cB k (f k α) := by rfl
private lemma apply_eqRec {m n : ℤ} (f : ∀ k : ℤ, A k →+ B k) (h : m = n) (x : A m) :
    f n (h ▸ x) = h ▸ f m x := by
  subst h; rfl

namespace IsOperationalProjCompatible
/-- The zero codimension-$p$ operators are compatible along every pushforward $f_*$. -/
theorem zero (p : ℤ) (f : ∀ k : ℤ, A k →+ B k) :
    IsOperationalProjCompatible (p := p) f 0 0 := fun k _ ↦ by simp
/-- The identity codimension-$0$ operators are compatible along every pushforward $f_*$. -/
theorem id (f : ∀ k : ℤ, A k →+ B k) :
    IsOperationalProjCompatible f GradedChowOp.id GradedChowOp.id := fun k α ↦ by
  simp only [GradedChowOp.id_apply, apply_eqRec]
/-- Operational projection compatibility is closed under pointwise addition. -/
theorem add {p : ℤ} {f : ∀ k : ℤ, A k →+ B k} {cA cA' : GradedChowOp A p}
    {cB cB' : GradedChowOp B p} (h : IsOperationalProjCompatible f cA cB)
    (h' : IsOperationalProjCompatible f cA' cB') :
    IsOperationalProjCompatible f (cA + cA') (cB + cB') := fun k α ↦ by
  simp only [GradedChowOp.add_apply, map_add, h k α, h' k α]
/-- Operational projection compatibility is closed under pointwise negation. -/
theorem neg {p : ℤ} {f : ∀ k : ℤ, A k →+ B k} {cA : GradedChowOp A p} {cB : GradedChowOp B p}
    (h : IsOperationalProjCompatible f cA cB) :
    IsOperationalProjCompatible f (-cA) (-cB) := fun k α ↦ by
  simp only [GradedChowOp.neg_apply, map_neg, h k α]
/-- Operational projection compatibility is closed under pointwise subtraction. -/
theorem sub {p : ℤ} {f : ∀ k : ℤ, A k →+ B k} {cA cA' : GradedChowOp A p}
    {cB cB' : GradedChowOp B p} (h : IsOperationalProjCompatible f cA cB)
    (h' : IsOperationalProjCompatible f cA' cB') :
    IsOperationalProjCompatible f (cA - cA') (cB - cB') := fun k α ↦ by
  simp only [GradedChowOp.sub_apply, map_sub, h k α, h' k α]
/-- Operational projection compatibility is closed under $\mathbb{Z}$-scalar multiples. -/
theorem zsmul {p : ℤ} {f : ∀ k : ℤ, A k →+ B k} {cA : GradedChowOp A p} {cB : GradedChowOp B p}
    (n : ℤ) (h : IsOperationalProjCompatible f cA cB) :
    IsOperationalProjCompatible f (n • cA) (n • cB) := fun k α ↦ by
  simp only [GradedChowOp.zsmul_apply, map_zsmul, h k α]
/-- Pushforward stability of graded operational composition: if $(c_A, c_B)$ (of codimension $p$)
and $(c'_A, c'_B)$ (of codimension $q$) satisfy the operational projection law along $f_*$, then so
does $(c_A \circ c'_A, c_B \circ c'_B)$ (of codimension $p + q$). -/
theorem comp {p q : ℤ} {f : ∀ k : ℤ, A k →+ B k} {cA : GradedChowOp A p} {cB : GradedChowOp B p}
    {cA' : GradedChowOp A q} {cB' : GradedChowOp B q}
    (h : IsOperationalProjCompatible f cA cB)
    (h' : IsOperationalProjCompatible f cA' cB') :
    IsOperationalProjCompatible f (cA.comp cA') (cB.comp cB') := fun k α ↦ by
  simp only [GradedChowOp.comp_apply, apply_eqRec, h (k - q) (cA' k α), h' k α]
end IsOperationalProjCompatible

namespace GradedChowOp
private lemma commute_closure_of_pairwise {R : Type*} [Ring R] {ι : Type*} (g : ι → R)
    (hg : Pairwise fun i j ↦ Commute (g i) (g j)) {x y : R}
    (hx : x ∈ Subring.closure (Set.range g)) (hy : y ∈ Subring.closure (Set.range g)) :
    Commute x y := by
  have hgen (i : ι) {z : R} (hz : z ∈ Subring.closure (Set.range g)) : Commute (g i) z := by
    induction hz using Subring.closure_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      rcases eq_or_ne i j with rfl | hij
      · exact Commute.refl _
      · exact hg hij
    | zero => exact Commute.zero_right _
    | one => exact Commute.one_right _
    | add _ _ _ _ h₁ h₂ => exact h₁.add_right h₂
    | neg _ _ h₁ => exact h₁.neg_right
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul_right h₂
  induction hx using Subring.closure_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hgen i hy
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | add _ _ _ _ h₁ h₂ => exact h₁.add_left h₂
  | neg _ _ h₁ => exact h₁.neg_left
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul_left h₂
private noncomputable def evalMvPolyOfPairwiseCommute {R : Type*} [Ring R] {ι : Type*} (g : ι → R)
    (hg : Pairwise fun i j ↦ Commute (g i) (g j)) : MvPolynomial ι ℤ →+* R :=
  let C : Subring R := Subring.closure (Set.range g)
  let _ : CommRing C :=
    { C.toRing with mul_comm := fun a b ↦ Subtype.ext (commute_closure_of_pairwise g hg a.2 b.2) }
  C.subtype.comp (MvPolynomial.eval₂Hom (Int.castRingHom C)
    fun j ↦ ⟨g j, Subring.subset_closure ⟨j, rfl⟩⟩)
private lemma evalMvPolyOfPairwiseCommute_X {R : Type*} [Ring R] {ι : Type*} (g : ι → R)
    (hg : Pairwise fun i j ↦ Commute (g i) (g j)) (j : ι) :
    evalMvPolyOfPairwiseCommute g hg (MvPolynomial.X j) = g j := by
  let C : Subring R := Subring.closure (Set.range g)
  let _ : CommRing C :=
    { C.toRing with mul_comm := fun a b ↦ Subtype.ext (commute_closure_of_pairwise g hg a.2 b.2) }
  change C.subtype (MvPolynomial.eval₂Hom (Int.castRingHom C)
    (fun i ↦ ⟨g i, Subring.subset_closure ⟨i, rfl⟩⟩) (MvPolynomial.X j)) = g j
  rw [MvPolynomial.eval₂Hom_X']
  rfl
private lemma mvPolynomial_int_ringHom_eq {R : Type*} [Ring R] {ι : Type*}
    {φ₁ φ₂ : MvPolynomial ι ℤ →+* R}
    (hX : ∀ j : ι, φ₁ (MvPolynomial.X j) = φ₂ (MvPolynomial.X j)) : φ₁ = φ₂ := by
  refine RingHom.ext fun P ↦ ?_
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact RingHom.congr_fun (Subsingleton.elim (φ₁.comp MvPolynomial.C) (φ₂.comp MvPolynomial.C)) a
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P j hP => rw [map_mul, map_mul, hP, hX j]
/-- Ring homomorphism $\mathbb{Z}[T_i]_{i \in \iota} \to \bigoplus_{p \in \mathbb{Z}}
\mathrm{GradedChowOp}\, A\, p$ induced by a family $\xi : \iota \to \mathrm{GradedChowOp}\, A\, 1$
of pairwise commuting codimension-$1$ operators, sending $T_j \mapsto \xi_j$ in degree $1$. -/
noncomputable def operationalEvalRingHom {ι : Type*} (ξ : ι → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) :
    MvPolynomial ι ℤ →+* ⨁ p : ℤ, GradedChowOp A p :=
  evalMvPolyOfPairwiseCommute (fun j ↦ DirectSum.of (GradedChowOp A) 1 (ξ j))
    fun _ _ hij ↦ (commute_of_iff _ _).mpr (hcomm hij)
/-- Evaluating `operationalEvalRingHom ξ hcomm` on the variable `MvPolynomial.X j` gives `ξ j` in
degree `1`. -/
@[simp, grind =] theorem operationalEvalRingHom_X {ι : Type*} (ξ : ι → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) (j : ι) :
    operationalEvalRingHom ξ hcomm (MvPolynomial.X j) =
      DirectSum.of (GradedChowOp A) 1 (ξ j) := by exact evalMvPolyOfPairwiseCommute_X _ _ j
/-- Evaluating `operationalEvalRingHom ξ hcomm` on a constant integer polynomial `MvPolynomial.C n`
yields the integer cast `n`. -/
@[grind =] theorem operationalEvalRingHom_C {ι : Type*} (ξ : ι → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) (n : ℤ) :
    operationalEvalRingHom ξ hcomm (MvPolynomial.C n) = n :=
  RingHom.congr_fun
    (Subsingleton.elim ((operationalEvalRingHom ξ hcomm).comp MvPolynomial.C) (Int.castRingHom _)) n
/-- Existence and uniqueness of the ring homomorphism $\mathbb{Z}[T_i]_{i \in \iota} \to
\bigoplus_p \mathrm{GradedChowOp}\, A\, p$ sending each variable $T_j$ to $\xi_j$ in codimension
$1$. -/
theorem existsUnique_operationalEvalRingHom {ι : Type*} (ξ : ι → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) :
    ∃! φ : MvPolynomial ι ℤ →+* (⨁ p : ℤ, GradedChowOp A p),
      ∀ j : ι, φ (MvPolynomial.X j) = DirectSum.of (GradedChowOp A) 1 (ξ j) :=
by
  refine ⟨operationalEvalRingHom ξ hcomm, operationalEvalRingHom_X ξ hcomm, fun _ hφ ↦ ?_⟩
  exact mvPolynomial_int_ringHom_eq fun j ↦ (hφ j).trans (operationalEvalRingHom_X ξ hcomm j).symm
/-- Reindexing functoriality of `operationalEvalRingHom` along any map $\sigma : \iota \to \kappa$
preserving pairwise commutativity. -/
theorem operationalEvalRingHom_comp_rename {ι κ : Type*} (σ : ι → κ) (ξ : κ → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i))
    (hcomm' : Pairwise fun i j ↦ (ξ (σ i)).comp (ξ (σ j)) = (ξ (σ j)).comp (ξ (σ i)))
    (P : MvPolynomial ι ℤ) :
    operationalEvalRingHom (ξ ∘ σ) hcomm' P =
      operationalEvalRingHom ξ hcomm (MvPolynomial.rename σ P) := by
  have heq : operationalEvalRingHom (ξ ∘ σ) hcomm' =
      (operationalEvalRingHom ξ hcomm).comp (MvPolynomial.rename σ).toRingHom :=
    mvPolynomial_int_ringHom_eq fun j ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, operationalEvalRingHom_X, Function.comp_apply]
  exact DFunLike.congr_fun heq P
/-- Bijection invariance of symmetric Chern polynomial evaluation: for any equivalence $e : \iota
\simeq \kappa$ of finite index types and any $m \in \mathbb{N}$, evaluating `MvPolynomial.esymm`
along $\xi \circ e$ agrees with evaluating `MvPolynomial.esymm` along $\xi$. -/
theorem operationalEvalRingHom_esymm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ξ : κ → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) (m : ℕ) :
    operationalEvalRingHom (ξ ∘ e) (hcomm.comp_of_injective e.injective)
        (MvPolynomial.esymm ι ℤ m) =
      operationalEvalRingHom ξ hcomm (MvPolynomial.esymm κ ℤ m) := by
  rw [operationalEvalRingHom_comp_rename e ξ hcomm, MvPolynomial.rename_esymm]
/-- Permutation invariance of symmetric Chern polynomial evaluation on $\mathrm{Fin}\, e$: for any
permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, e)$ and $m \in \mathbb{N}$,
`operationalEvalRingHom` evaluates `MvPolynomial.esymm (Fin e) ℤ m` invariantly under $\sigma$. -/
theorem operationalEvalRingHom_esymm_perm {e : ℕ} (σ : Equiv.Perm (Fin e))
    (ξ : Fin e → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) (m : ℕ) :
    operationalEvalRingHom (ξ ∘ σ) (hcomm.comp_of_injective σ.injective)
        (MvPolynomial.esymm (Fin e) ℤ m) =
      operationalEvalRingHom ξ hcomm (MvPolynomial.esymm (Fin e) ℤ m) :=
  operationalEvalRingHom_esymm_comp_equiv σ ξ hcomm m
/-- The codimension-$m$ symmetric Chern operator $c_m(\xi) \in \mathrm{GradedChowOp}\, A\, m$ of a
pairwise commuting codimension-$1$ operator family $\xi : \iota \to \mathrm{GradedChowOp}\, A\, 1$,
extracted as the degree-$m$ homogeneous component of `operationalEvalRingHom`. -/
noncomputable def operationalChernOp {ι : Type*} [Fintype ι] (ξ : ι → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) (m : ℕ) :
    GradedChowOp A (m : ℤ) :=
  operationalEvalRingHom ξ hcomm (MvPolynomial.esymm ι ℤ m) (m : ℤ)
/-- Definitional unfolding of `operationalChernOp ξ hcomm m` as the degree-$m$ component of
`operationalEvalRingHom`. -/
lemma operationalChernOp_def {ι : Type*} [Fintype ι] (ξ : ι → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) (m : ℕ) :
    operationalChernOp ξ hcomm m =
      operationalEvalRingHom ξ hcomm (MvPolynomial.esymm ι ℤ m) (m : ℤ) := by rfl
/-- Permutation invariance of the extracted codimension-$m$ operator `operationalChernOp` under
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, e)$. -/
theorem operationalChernOp_perm {e : ℕ} (σ : Equiv.Perm (Fin e)) (ξ : Fin e → GradedChowOp A 1)
    (hcomm : Pairwise fun i j ↦ (ξ i).comp (ξ j) = (ξ j).comp (ξ i)) (m : ℕ) :
    operationalChernOp (ξ ∘ σ) (hcomm.comp_of_injective σ.injective) m =
      operationalChernOp ξ hcomm m := by
  rw [operationalChernOp_def, operationalChernOp_def, operationalEvalRingHom_esymm_perm]
end GradedChowOp
end GradedOperational

section ChowSpecialization
open TauCeti.AlgebraicGeometry.Chow
universe u
/-- Canonical specialization of `GradedChowOp` to the dimension-graded Chow groups
`TauCeti.AlgebraicGeometry.Chow.ChowGroup X` of a locally Noetherian scheme $X$: an element of
`ChowOp X p` acts as $\mathrm{CH}_k(X) \to+ \mathrm{CH}_{k - p}(X)$ for every $k \in \mathbb{Z}$.
-/
abbrev ChowOp (X : Scheme.{u}) [IsLocallyNoetherian X] (p : ℤ) : Type u :=
  GradedChowOp (ChowGroup X) p
private lemma chowOp_id_ne_zero_of_unique (X : Scheme.{u}) [IsLocallyNoetherian X] [Unique X] :
    (GradedChowOp.id : ChowOp X 0) ≠ 0 := fun h ↦ by
  let α₀ : ChowGroup X 0 := (ChowGroup.equivIntOfUnique X).symm 1
  have hα : (GradedChowOp.id : ChowOp X 0) 0 α₀ = (0 : ChowOp X 0) 0 α₀ :=
    congrArg (fun c : ChowOp X 0 ↦ c 0 α₀) h
  simp only [GradedChowOp.id_apply, GradedChowOp.zero_apply] at hα
  have h10 : (1 : ℤ) = 0 := by simpa [α₀] using congrArg (ChowGroup.equivIntOfUnique X) hα
  exact one_ne_zero h10
/-- Over any one-point locally Noetherian scheme $X$ (such as $\mathrm{Spec}(K)$ for a field $K$),
the codimension-$0$ operational Chow group `ChowOp X 0` is nontrivial because $\mathrm{CH}_0(X)
\simeq \mathbb{Z}$. -/
instance instNontrivialChowOpZeroOfUnique (X : Scheme.{u}) [IsLocallyNoetherian X] [Unique X] :
    Nontrivial (ChowOp X 0) :=
  ⟨GradedChowOp.id, 0, chowOp_id_ne_zero_of_unique X⟩
/-- Positive non-vacuity witness on `ChowGroup (Spec (.of ℚ))`: a nonzero codimension-$0$ operator
pair satisfying `IsOperationalProjCompatible` along the identity pushforward. -/
theorem exists_isOperationalProjCompatible_chowGroup_spec_rat : ∃ c : ChowOp (Spec (.of ℚ)) 0,
      c ≠ 0 ∧ IsOperationalProjCompatible (fun k ↦ AddMonoidHom.id (ChowGroup (Spec (.of ℚ)) k))
        c c :=
  ⟨GradedChowOp.id, chowOp_id_ne_zero_of_unique (Spec (.of ℚ)), IsOperationalProjCompatible.id _⟩
/-- Negative non-tautology witness on `ChowGroup (Spec (.of ℚ))`: `(id, 0)` fails
`IsOperationalProjCompatible` along the identity pushforward because $\mathrm{CH}_0(\mathrm{Spec}\,
\mathbb{Q}) \simeq \mathbb{Z}$ is nontrivial. -/
theorem exists_not_isOperationalProjCompatible_chowGroup_spec_rat :
    ∃ p : ChowOp (Spec (.of ℚ)) 0 × ChowOp (Spec (.of ℚ)) 0,
      ¬ IsOperationalProjCompatible (fun k ↦ AddMonoidHom.id (ChowGroup (Spec (.of ℚ)) k))
        p.1 p.2 := by
  refine ⟨(GradedChowOp.id, 0), fun h ↦ chowOp_id_ne_zero_of_unique (Spec (.of ℚ)) ?_⟩
  refine GradedChowOp.ext_apply fun k α ↦ ?_
  have hk := h k α
  simpa only [AddMonoidHom.id_apply] using hk
end ChowSpecialization

section FultonEquivAndTruncatedChow
open Polynomial AlgebraicTopology
/-- Fulton's zero-dimensional excess Bézout equivalence contribution $\mathrm{eq}_0(s, d) =
\sum_{m=0}^n c_{n-m}(d) \, s_m \in \mathbb{Z}$. -/
noncomputable def fultonEquivZero {n : ℕ} (s : Fin (n + 1) → ℤ) (d : Fin n → ℤ) : ℤ :=
  ∑ m : Fin (n + 1), chernClass d (n - (m : ℕ)) * s m
/-- Definitional unfolding of `fultonEquivZero s d`. -/
lemma fultonEquivZero_def {n : ℕ} (s : Fin (n + 1) → ℤ) (d : Fin n → ℤ) :
    fultonEquivZero s d = ∑ m : Fin (n + 1), chernClass d (n - (m : ℕ)) * s m := by rfl
/-- The zero Segre vector contributes `0` to `fultonEquivZero`. -/
@[simp, grind =] theorem fultonEquivZero_zero_left {n : ℕ} (d : Fin n → ℤ) :
    fultonEquivZero (0 : Fin (n + 1) → ℤ) d = 0 := by simp [fultonEquivZero_def]
/-- Additivity of `fultonEquivZero` in the Segre vector `s`. -/
@[simp, grind =] theorem fultonEquivZero_add_left {n : ℕ} (s₁ s₂ : Fin (n + 1) → ℤ)
    (d : Fin n → ℤ) :
    fultonEquivZero (s₁ + s₂) d = fultonEquivZero s₁ d + fultonEquivZero s₂ d := by
  simp only [fultonEquivZero_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Negation of `fultonEquivZero` in the Segre vector `s`. -/
@[simp, grind =] theorem fultonEquivZero_neg_left {n : ℕ} (s : Fin (n + 1) → ℤ) (d : Fin n → ℤ) :
    fultonEquivZero (-s) d = -fultonEquivZero s d := by
  simp only [fultonEquivZero_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
/-- Integer homogeneity of `fultonEquivZero` in the Segre vector `s`. -/
@[grind =] theorem fultonEquivZero_smul_left {n : ℕ} (a : ℤ) (s : Fin (n + 1) → ℤ)
    (d : Fin n → ℤ) : fultonEquivZero (a • s) d = a * fultonEquivZero s d := by
  simp only [fultonEquivZero_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Permutation invariance of `fultonEquivZero s d` in the degree tuple `d`. -/
@[simp, grind =] theorem fultonEquivZero_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Fin (n + 1) → ℤ) (d : Fin n → ℤ) :
    fultonEquivZero s (d ∘ σ) = fultonEquivZero s d := by
  simp [fultonEquivZero_def, chernClass_comp_equiv]
/-- The truncated hyperplane Chow ring $\mathbb{Z}[X]/(X^{n+1})$ is nontrivial for every $n$. -/
instance instNontrivialTruncatedHyperplaneChow (n : ℕ) :
    Nontrivial (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := (1 : Polynomial ℤ)))
  have h0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hq
  simp only [AddMonoidAlgebra.coeff_one_zero, coeff_X_pow_mul'] at h0; omega
/-- Product of degree-weighted hyperplane classes in $\mathbb{Z}[X]/(X^{n+1})$: $\prod_{j=1}^n (d_j
h) = (d_1 \cdots d_n) h^n$. -/
theorem prod_mk_C_mul_X_truncated {n : ℕ} (d : Fin n → ℤ) : ∏ j : Fin n,
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) (C (d j) * X) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)})
        (C (∏ j : Fin n, d j) * X ^ n) := by
  rw [← map_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← map_prod C]
/-- In $\mathbb{Z}[X]$, the $X^n$-coefficient of $\bigl(\prod_{j=1}^n (1 + d_j
X)\bigr)\bigl(\sum_{m=0}^n s_m X^m\bigr)$ is `fultonEquivZero s d`. -/
theorem coeff_prod_one_add_mul_segrePoly_eq_fultonEquivZero {n : ℕ} (s : Fin (n + 1) → ℤ)
    (d : Fin n → ℤ) :
    ((∏ j : Fin n, (1 + C (d j) * X)) *
      (∑ m : Fin (n + 1), C (s m) * X ^ (m : ℕ))).coeff n = fultonEquivZero s d := by
  rw [← totalChernPoly_def, Finset.mul_sum, finsetSum_coeff, fultonEquivZero_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hle : (m : ℕ) ≤ n := Nat.le_of_lt_succ m.isLt
  rw [← mul_assoc, mul_comm _ (C (s m)), mul_assoc, coeff_C_mul,
    mul_comm (totalChernPoly d) (X ^ (m : ℕ)), coeff_X_pow_mul',
    ite_eq_left_iff.mpr fun h ↦ absurd hle h, ← chernClass_def, mul_comm]
/-- Top-degree $h^n$-coordinate functional on $\mathbb{Z}[X]/(X^{n+1})$. -/
noncomputable def truncatedChowTopCoord (n : ℕ) :
    (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) →+ ℤ where
  toFun := Quotient.lift (fun p : Polynomial ℤ ↦ (p %ₘ X ^ (n + 1)).coeff n) fun p q hpq ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hpq))
    have hdiv : (p - q) %ₘ X ^ (n + 1) = 0 :=
      hr ▸ (modByMonic_eq_zero_iff_dvd (monic_X_pow (n + 1))).mpr ⟨r, rfl⟩
    rw [sub_eq_zero.mp ((sub_modByMonic p q (X ^ (n + 1))).symm.trans hdiv)]
  map_zero' := by change ((0 : Polynomial ℤ) %ₘ X ^ (n + 1)).coeff n = 0; simp
  map_add' x y := by
    induction x using Quotient.inductionOn with | _ p =>
    induction y using Quotient.inductionOn with | _ q =>
    change ((p + q) %ₘ X ^ (n + 1)).coeff n =
      (p %ₘ X ^ (n + 1)).coeff n + (q %ₘ X ^ (n + 1)).coeff n
    rw [add_modByMonic p q, coeff_add]
/-- Definitional unfolding of `truncatedChowTopCoord n` on a quotient class via remainder modulo
$X^{n+1}$. -/
lemma truncatedChowTopCoord_def (n : ℕ) (p : Polynomial ℤ) : truncatedChowTopCoord n
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) p) =
      (p %ₘ X ^ (n + 1)).coeff n := by rfl
/-- Evaluating `truncatedChowTopCoord n` on the class of $p \in \mathbb{Z}[X]$ extracts
`p.coeff n`. -/
@[simp, grind =] theorem truncatedChowTopCoord_mk (n : ℕ) (p : Polynomial ℤ) :
    truncatedChowTopCoord n
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) p) =
      p.coeff n := by
  rw [truncatedChowTopCoord_def]
  have hc := congrArg (fun q : Polynomial ℤ ↦ q.coeff n) (modByMonic_add_div p (X ^ (n + 1)))
  simpa [coeff_X_pow_mul', show ¬ n + 1 ≤ n by omega] using hc
/-- Truncated basis expansion of any $P \in \mathbb{Z}[X]$ in $\mathbb{Z}[X]/(X^{n+1})$. -/
theorem mk_prod_one_add_mul_segrePoly_truncated {n : ℕ} (P : Polynomial ℤ) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) P = ∑ k : Fin (n + 1),
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)})
          (C (P.coeff k) * X ^ (k : ℕ)) := by
  let I := Ideal.span {(X : Polynomial ℤ) ^ (n + 1)}
  have hmod : Ideal.Quotient.mk I P = Ideal.Quotient.mk I (P %ₘ X ^ (n + 1)) := by
    refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨P /ₘ X ^ (n + 1), ?_⟩)
    have hdiv := modByMonic_add_div P ((X : Polynomial ℤ) ^ (n + 1)); linear_combination -hdiv
  have hdeg : (P %ₘ X ^ (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    simpa [degree_X_pow] using degree_modByMonic_lt P (monic_X_pow (n + 1))
  have hsum : P %ₘ X ^ (n + 1) = ∑ k : Fin (n + 1), C (P.coeff k) * X ^ (k : ℕ) := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ ?_; rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rcases lt_or_ge m (n + 1) with hlt | hge
    · rw [Finset.sum_eq_single ⟨m, hlt⟩]
      · have hc := congrArg (fun q : Polynomial ℤ ↦ q.coeff m) (modByMonic_add_div P (X ^ (n + 1)))
        simpa [coeff_X_pow_mul', show ¬ n + 1 ≤ m by omega] using hc
      · intro k _ hk; simp [show m ≠ (k : ℕ) from fun h ↦ hk (Fin.ext h.symm)]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hge))]
      exact (Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ k.isLt) (not_lt.mpr hge)).symm
  rw [hmod, hsum, map_sum]
/-- Top $h^n$-coordinate of $\bigl(\prod_j (1 + d_j h)\bigr)\bigl(\sum_m s_m h^m\bigr)$ in
$\mathbb{Z}[X]/(X^{n+1})$. -/
theorem truncatedChowTopCoord_prod_one_add_mul_segrePoly {n : ℕ}
    (s : Fin (n + 1) → ℤ) (d : Fin n → ℤ) :
    truncatedChowTopCoord n
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)})
        ((∏ j : Fin n, (1 + C (d j) * X)) * (∑ m : Fin (n + 1), C (s m) * X ^ (m : ℕ)))) =
      fultonEquivZero s d := by
  rw [truncatedChowTopCoord_mk, coeff_prod_one_add_mul_segrePoly_eq_fultonEquivZero]
/-- Fulton's excess Bézout decomposition for isolated proper intersection points. -/
theorem isolated_point_count_eq_prod_sub_fultonEquivZero {ι : Type*} {n : ℕ}
    (Pset : Finset ι) (mult resDeg : ι → ℤ) (s : Fin (n + 1) → ℤ) (d : Fin n → ℤ)
    (htot : (∑ P ∈ Pset, mult P * resDeg P) + fultonEquivZero s d = ∏ j : Fin n, d j) :
    (∑ P ∈ Pset, mult P * resDeg P) = (∏ j : Fin n, d j) - fultonEquivZero s d :=
  eq_sub_of_add_eq htot
/-- Classical Bézout specialization at $s = 0$. -/
theorem isolated_point_count_of_zero_segre {ι : Type*} {n : ℕ}
    (Pset : Finset ι) (mult resDeg : ι → ℤ) (d : Fin n → ℤ)
    (htot : (∑ P ∈ Pset, mult P * resDeg P) + fultonEquivZero 0 d = ∏ j : Fin n, d j) :
    (∑ P ∈ Pset, mult P * resDeg P) = ∏ j : Fin n, d j := by
  rw [isolated_point_count_eq_prod_sub_fultonEquivZero Pset mult resDeg 0 d htot,
    fultonEquivZero_zero_left, sub_zero]
/-- Excess equivalence contribution $\mathrm{eq}_0((0, 1, -1), (d_1, d_2)) = d_1 + d_2 - 1$ of a
shared line $L \subset \mathbb{P}^2_k$ ($s(L, \mathbb{P}^2_k) = h - h^2$). -/
@[simp, grind =] theorem fultonEquivZero_plane_shared_line (d₁ d₂ : ℤ) :
    fultonEquivZero ![0, 1, -1] ![d₁, d₂] = d₁ + d₂ - 1 := by
  rw [fultonEquivZero_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
    zero_add, mul_one]
  rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, chernClass_one, chernClass_zero,
    firstChernClass_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- Residual proper intersection count $(d_1 - 1)(d_2 - 1)$ for plane curves sharing a line. -/
theorem bezout_residual_plane_shared_line (d₁ d₂ : ℤ) :
    d₁ * d₂ - fultonEquivZero ![0, 1, -1] ![d₁, d₂] = (d₁ - 1) * (d₂ - 1) := by
  rw [fultonEquivZero_plane_shared_line]; ring
/-- Isolated proper intersection count $(d_1 - 1)(d_2 - 1)$ for plane curves sharing a line. -/
theorem isolated_point_count_plane_shared_line {ι : Type*} (Pset : Finset ι)
    (mult resDeg : ι → ℤ) (d₁ d₂ : ℤ)
    (htot : (∑ P ∈ Pset, mult P * resDeg P) + fultonEquivZero ![0, 1, -1] ![d₁, d₂] =
      ∏ j : Fin 2, (![d₁, d₂] : Fin 2 → ℤ) j) :
    (∑ P ∈ Pset, mult P * resDeg P) = (d₁ - 1) * (d₂ - 1) := by
  rw [isolated_point_count_eq_prod_sub_fultonEquivZero Pset mult resDeg _ _ htot]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact bezout_residual_plane_shared_line d₁ d₂
end FultonEquivAndTruncatedChow
end AlgebraicGeometry

namespace AlgebraicTopology
open Polynomial
section SplittingSegreAndWhitney
variable {ι κ R S : Type*} [Fintype ι] [Fintype κ]
private lemma finAppend_eq_sumElim_comp {α : Type*} {r d : ℕ} (η : Fin r → α) (ζ : Fin d → α) :
    Fin.append η ζ = Sum.elim η ζ ∘ finSumFinEquiv.symm := by
  ext i; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i; cases s <;> simp
/-- Whitney product formula for `totalChernPoly` on concatenated finite tuples `Fin.append η ζ :
Fin (r + d) → R` over any commutative semiring $R$. -/
@[simp, grind =]
theorem totalChernPoly_finAppend [CommSemiring R] {r d : ℕ} (η : Fin r → R) (ζ : Fin d → R) :
    totalChernPoly (Fin.append η ζ) = totalChernPoly η * totalChernPoly ζ := by
  rw [finAppend_eq_sumElim_comp, totalChernPoly_comp_equiv, totalChernPoly_sumElim]
/-- Multiplicativity of `topChernClass` across concatenated normal root tuples `Fin.append η ζ :
Fin (r + d) → R`: $c_{r + d}(\eta \oplus \zeta) = c_r(\eta) \cdot c_d(\zeta)$. -/
@[simp, grind =]
theorem topChernClass_finAppend [CommSemiring R] {r d : ℕ} (η : Fin r → R) (ζ : Fin d → R) :
    topChernClass (Fin.append η ζ) = topChernClass η * topChernClass ζ := by
  rw [finAppend_eq_sumElim_comp, topChernClass_comp_equiv, topChernClass_sumElim]
/-- Top-degree Chern factorization on `Sum.elim η ζ`: $c_{|\iota| + |\kappa|}(\eta \oplus \zeta) =
c_{|\iota|}(\eta) \cdot c_{|\kappa|}(\zeta)$. -/
theorem chernClass_sumElim_card [CommSemiring R] (η : ι → R) (ζ : κ → R) :
    chernClass (Sum.elim η ζ) (Fintype.card ι + Fintype.card κ) =
      chernClass η (Fintype.card ι) * chernClass ζ (Fintype.card κ) := by
  rw [← Fintype.card_sum, chernClass_card, chernClass_card, chernClass_card, topChernClass_sumElim]
/-- Top-degree Chern factorization on concatenated tuples `Fin.append η ζ`: $c_{r + d}(\eta \oplus
\zeta) = c_r(\eta) \cdot c_d(\zeta)$. -/
theorem chernClass_finAppend_add [CommSemiring R] {r d : ℕ} (η : Fin r → R) (ζ : Fin d → R) :
    chernClass (Fin.append η ζ) (r + d) = chernClass η r * chernClass ζ d := by
  simpa only [finAppend_eq_sumElim_comp, chernClass_comp_equiv, Fintype.card_fin] using
    chernClass_sumElim_card η ζ
/-- Over an empty index type $\varepsilon$, the top Chern class of $\zeta : \varepsilon \to R$ is
$1$. -/
@[simp, grind =]
theorem topChernClass_of_isEmpty [CommSemiring R] {ε : Type*} [Fintype ε] [IsEmpty ε]
    (ζ : ε → R) : topChernClass ζ = 1 := by
  rw [topChernClass_def, Finset.univ_eq_empty, Finset.prod_empty]
/-- For $d = 0$, the excess top Chern class of $\zeta : \mathrm{Fin}\, 0 \to R$ is $1$. -/
@[grind =]
theorem topChernClass_fin_zero [CommSemiring R] (ζ : Fin 0 → R) : topChernClass ζ = 1 :=
  topChernClass_of_isEmpty ζ
variable [CommRing R] [CommRing S]
/-- The constant coefficient of `totalChernPoly ξ` viewed as a power series is `1`. -/
@[grind =] lemma constantCoeff_coe_totalChernPoly (ξ : ι → R) :
    PowerSeries.constantCoeff (totalChernPoly ξ : PowerSeries R) = 1 := by
  rw [Polynomial.constantCoeff_coe, ← chernClass_def, chernClass_zero]
/-- The inverse Segre formal power series $s_t(\xi) = c_t(\xi)^{-1} \in R\llbracket t \rrbracket$
associated to formal splitting roots $\xi : \iota \to R$ over a commutative ring $R$. -/
noncomputable def totalSegreSeries (ξ : ι → R) : PowerSeries R :=
  PowerSeries.invOfUnit (totalChernPoly ξ : PowerSeries R) 1
/-- Definitional unfolding of `totalSegreSeries ξ` as `PowerSeries.invOfUnit`. -/
lemma totalSegreSeries_def (ξ : ι → R) :
    totalSegreSeries ξ = PowerSeries.invOfUnit (totalChernPoly ξ : PowerSeries R) 1 := by rfl
/-- The $m$-th Segre class $s_m(\xi) \in R$ of a formal splitting-root family $\xi : \iota \to R$,
defined as the $t^m$-coefficient of `totalSegreSeries ξ`. -/
noncomputable def rootSegreClass (ξ : ι → R) (m : ℕ) : R :=
  PowerSeries.coeff m (totalSegreSeries ξ)
/-- Definitional unfolding of `rootSegreClass ξ m` as `PowerSeries.coeff m (totalSegreSeries ξ)`. -/
lemma rootSegreClass_def (ξ : ι → R) (m : ℕ) :
    rootSegreClass ξ m = PowerSeries.coeff m (totalSegreSeries ξ) := by rfl
/-- Right inverse identity $c_t(\xi) \cdot s_t(\xi) = 1$ in $R\llbracket t \rrbracket$. -/
@[simp, grind =] theorem coe_totalChernPoly_mul_totalSegreSeries (ξ : ι → R) :
    (totalChernPoly ξ : PowerSeries R) * totalSegreSeries ξ = 1 := by
  rw [totalSegreSeries_def]
  exact PowerSeries.mul_invOfUnit (totalChernPoly ξ : PowerSeries R) 1
    (constantCoeff_coe_totalChernPoly ξ)
/-- Left inverse identity $s_t(\xi) \cdot c_t(\xi) = 1$ in $R\llbracket t \rrbracket$. -/
@[simp, grind =] theorem totalSegreSeries_mul_coe_totalChernPoly (ξ : ι → R) :
    totalSegreSeries ξ * (totalChernPoly ξ : PowerSeries R) = 1 := by
  rw [mul_comm, coe_totalChernPoly_mul_totalSegreSeries]
/-- The constant coefficient of `totalSegreSeries ξ` is `1`. -/
@[simp, grind =] theorem constantCoeff_totalSegreSeries (ξ : ι → R) :
    PowerSeries.constantCoeff (totalSegreSeries ξ) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (coe_totalChernPoly_mul_totalSegreSeries ξ)
  rwa [map_mul, constantCoeff_coe_totalChernPoly, one_mul, map_one] at h
/-- The degree-$0$ Segre class `rootSegreClass ξ 0` is `1`. -/
@[simp, grind =] theorem rootSegreClass_zero (ξ : ι → R) : rootSegreClass ξ 0 = 1 := by
  rw [rootSegreClass_def, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_totalSegreSeries]
/-- Bijection invariance of `totalSegreSeries` along $e : \iota \simeq \kappa$. -/
@[simp, grind =] theorem totalSegreSeries_comp_equiv (e : ι ≃ κ) (ξ : κ → R) :
    totalSegreSeries (ξ ∘ e) = totalSegreSeries ξ := by
  rw [totalSegreSeries_def, totalChernPoly_comp_equiv, ← totalSegreSeries_def]
/-- Bijection invariance of `rootSegreClass` along $e : \iota \simeq \kappa$. -/
@[simp, grind =] theorem rootSegreClass_comp_equiv (e : ι ≃ κ) (ξ : κ → R) (m : ℕ) :
    rootSegreClass (ξ ∘ e) m = rootSegreClass ξ m := by
  rw [rootSegreClass_def, totalSegreSeries_comp_equiv, ← rootSegreClass_def]
/-- Ring-homomorphism functoriality of `totalSegreSeries`. -/
theorem map_totalSegreSeries (f : R →+* S) (ξ : ι → R) :
    PowerSeries.map f (totalSegreSeries ξ) = totalSegreSeries (f ∘ ξ) := by
  have hmul : PowerSeries.map f (totalSegreSeries ξ) *
      (totalChernPoly (f ∘ ξ) : PowerSeries S) = 1 := by
    have hcoe : (totalChernPoly (f ∘ ξ) : PowerSeries S) =
        PowerSeries.map f (totalChernPoly ξ : PowerSeries R) := by
      rw [← map_totalChernPoly]
      ext n
      simp
    rw [hcoe, ← map_mul, totalSegreSeries_mul_coe_totalChernPoly, map_one]
  calc PowerSeries.map f (totalSegreSeries ξ) = PowerSeries.map f (totalSegreSeries ξ) *
          ((totalChernPoly (f ∘ ξ) : PowerSeries S) * totalSegreSeries (f ∘ ξ)) := by
        rw [coe_totalChernPoly_mul_totalSegreSeries, mul_one]
    _ = (PowerSeries.map f (totalSegreSeries ξ) * (totalChernPoly (f ∘ ξ) : PowerSeries S)) *
          totalSegreSeries (f ∘ ξ) := by ring
    _ = totalSegreSeries (f ∘ ξ) := by rw [hmul, one_mul]
/-- Whitney multiplicativity of `totalSegreSeries` across disjoint sums of splitting roots:
$s_t(\eta \oplus \zeta) = s_t(\eta) \cdot s_t(\zeta)$ in $R\llbracket t \rrbracket$. -/
@[simp, grind =] theorem totalSegreSeries_sumElim (η : ι → R) (ζ : κ → R) :
    totalSegreSeries (Sum.elim η ζ) = totalSegreSeries η * totalSegreSeries ζ := by
  have hmul : (totalSegreSeries η * totalSegreSeries ζ) *
      (totalChernPoly (Sum.elim η ζ) : PowerSeries R) = 1 := by
    rw [totalChernPoly_sumElim, Polynomial.coe_mul]
    calc (totalSegreSeries η * totalSegreSeries ζ) *
          ((totalChernPoly η : PowerSeries R) * (totalChernPoly ζ : PowerSeries R))
        = (totalSegreSeries η * (totalChernPoly η : PowerSeries R)) *
            (totalSegreSeries ζ * (totalChernPoly ζ : PowerSeries R)) := by ring
      _ = 1 := by
        rw [totalSegreSeries_mul_coe_totalChernPoly, totalSegreSeries_mul_coe_totalChernPoly,
          mul_one]
  calc totalSegreSeries (Sum.elim η ζ) = ((totalSegreSeries η * totalSegreSeries ζ) *
          (totalChernPoly (Sum.elim η ζ) : PowerSeries R)) *
          totalSegreSeries (Sum.elim η ζ) := by rw [hmul, one_mul]
    _ = (totalSegreSeries η * totalSegreSeries ζ) *
          ((totalChernPoly (Sum.elim η ζ) : PowerSeries R) *
            totalSegreSeries (Sum.elim η ζ)) := by ring
    _ = totalSegreSeries η * totalSegreSeries ζ := by
      rw [coe_totalChernPoly_mul_totalSegreSeries, mul_one]
/-- Whitney multiplicativity of `totalSegreSeries` across concatenated root tuples `Fin.append η
ζ`: $s_t(\eta \oplus \zeta) = s_t(\eta) \cdot s_t(\zeta)$ in $R\llbracket t \rrbracket$. -/
@[simp, grind =] theorem totalSegreSeries_finAppend {r d : ℕ} (η : Fin r → R) (ζ : Fin d → R) :
    totalSegreSeries (Fin.append η ζ) = totalSegreSeries η * totalSegreSeries ζ := by
  rw [finAppend_eq_sumElim_comp, totalSegreSeries_comp_equiv, totalSegreSeries_sumElim]
/-- Cauchy convolution formula $s_m(\eta \oplus \zeta) = \sum_{a + b = m} s_a(\eta) s_b(\zeta)$ for
`rootSegreClass`. -/
theorem rootSegreClass_sumElim (η : ι → R) (ζ : κ → R) (m : ℕ) : rootSegreClass (Sum.elim η ζ) m =
      ∑ p ∈ Finset.antidiagonal m, rootSegreClass η p.1 * rootSegreClass ζ p.2 := by
  rw [rootSegreClass_def, totalSegreSeries_sumElim, PowerSeries.coeff_mul]
  rfl
/-- Bridge to `AlgebraicGeometry.ProjectiveBundle.totalChernSeries`: for $\xi : \mathrm{Fin}\, r
\to R$, the coerced polynomial `(totalChernPoly ξ : PowerSeries R)` equals
`ProjectiveBundle.totalChernSeries (fun k ↦ chernClass ξ (k + 1))`. -/
theorem coe_totalChernPoly_eq_projectiveBundle_totalChernSeries {r : ℕ} (ξ : Fin r → R) :
    (totalChernPoly ξ : PowerSeries R) =
      AlgebraicGeometry.ProjectiveBundle.totalChernSeries fun k : Fin r ↦
        chernClass ξ ((k : ℕ) + 1) := by
  ext n
  rw [Polynomial.coeff_coe, ← chernClass_def,
    AlgebraicGeometry.ProjectiveBundle.totalChernSeries_def, map_add, PowerSeries.coeff_one,
    map_sum]
  rcases n with _ | m
  · simp [PowerSeries.coeff_X_pow]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rcases lt_or_ge m r with hlt | hge
    · rw [Finset.sum_eq_single ⟨m, hlt⟩]
      · simp
      · intro k _ hk
        have hne : m ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · rw [chernClass_eq_zero_of_card_lt ξ (by simpa using Nat.lt_succ_of_le hge)]; symm
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
/-- Bridge to `AlgebraicGeometry.ProjectiveBundle.totalSegreSeries`: for $\xi : \mathrm{Fin}\, r
\to R$, `totalSegreSeries ξ` agrees with `ProjectiveBundle.totalSegreSeries` applied to the
elementary symmetric Chern classes $(c_1(\xi), \dots, c_r(\xi))$. -/
theorem totalSegreSeries_eq_projectiveBundle_totalSegreSeries {r : ℕ} (ξ : Fin r → R) :
    totalSegreSeries ξ = AlgebraicGeometry.ProjectiveBundle.totalSegreSeries fun k : Fin r ↦
        chernClass ξ ((k : ℕ) + 1) := by
  rw [totalSegreSeries_def, AlgebraicGeometry.ProjectiveBundle.totalSegreSeries_def,
    coe_totalChernPoly_eq_projectiveBundle_totalChernSeries]
/-- Bridge identifying `rootSegreClass ξ m` with `ProjectiveBundle.segreClass` of $(c_1(\xi),
\dots, c_r(\xi))$. -/
theorem rootSegreClass_eq_projectiveBundle_segreClass {r : ℕ} (ξ : Fin r → R) (m : ℕ) :
    rootSegreClass ξ m = AlgebraicGeometry.ProjectiveBundle.segreClass
        (fun k : Fin r ↦ chernClass ξ ((k : ℕ) + 1)) m := by
  rw [rootSegreClass_def, AlgebraicGeometry.ProjectiveBundle.segreClass_def,
    totalSegreSeries_eq_projectiveBundle_totalSegreSeries]
end SplittingSegreAndWhitney

section ExcessPlainMap
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
/-- Proper intersection specialization ($d = 0$, empty excess root index $\varepsilon$):
$c_0(\zeta) = 1$, so any operators satisfying $i^!_{\mathrm{amb}}(\alpha) = c_0(\zeta) \cdot
i^!_{\mathrm{red}}(\alpha)$ agree identically ($i^!_{\mathrm{amb}}(\alpha) =
i^!_{\mathrm{red}}(\alpha)$). -/
theorem excess_gysin_proper_of_isEmpty {ε : Type*} [Fintype ε] [IsEmpty ε] (ζ : ε → R)
    {iAmb iRed : M → N} (hexcess : ∀ α : M, iAmb α = topChernClass ζ • iRed α) (α : M) :
    iAmb α = iRed α := by rw [hexcess α, topChernClass_of_isEmpty ζ, one_smul]
/-- Proper intersection specialization ($d = 0$, $\zeta : \mathrm{Fin}\, 0 \to R$): $c_0(\zeta) =
1$ and $i^!_{\mathrm{amb}}(\alpha) = i^!_{\mathrm{red}}(\alpha)$. -/
theorem excess_gysin_proper (ζ : Fin 0 → R) {iAmb iRed : M → N}
    (hexcess : ∀ α : M, iAmb α = topChernClass ζ • iRed α) (α : M) :
    iAmb α = iRed α :=
  excess_gysin_proper_of_isEmpty ζ hexcess α
/-- Self-intersection specialization ($i^!_{\mathrm{red}} = \mathrm{id}_N$):
$i^!_{\mathrm{amb}}(\alpha) = c_e(\xi) \cdot \alpha$. -/
theorem excess_gysin_self {ι : Type*} [Fintype ι] (ξ : ι → R) {iAmb : N → N}
    (hexcess : ∀ α : N, iAmb α = topChernClass ξ • id α) (α : N) :
    iAmb α = topChernClass ξ • α :=
  hexcess α
/-- Self-intersection specialization for split normal roots $\xi = \eta \oplus \zeta$ with $r = 0$
($\eta : \mathrm{Fin}\, 0 \to R$, $\zeta : \mathrm{Fin}\, e \to R$) and $i^!_{\mathrm{red}} =
\mathrm{id}_N$: $i^!_{\mathrm{amb}}(\alpha) = c_e(\eta \oplus \zeta) \cdot \alpha$. -/
theorem excess_gysin_self_finAppend {e : ℕ} (η : Fin 0 → R) (ζ : Fin e → R) {iAmb : N → N}
    (hexcess : ∀ α : N, iAmb α = topChernClass ζ • id α) (α : N) :
    iAmb α = topChernClass (Fin.append η ζ) • α := by
  rw [topChernClass_finAppend, topChernClass_fin_zero, one_mul]
  exact hexcess α
/-- Transitivity of the Fulton–MacPherson excess intersection law across a two-step excess
filtration $\zeta = \zeta^{(1)} \oplus \zeta^{(2)}$ ($\zeta^{(1)} : \mathrm{Fin}\, d_1 \to R$,
$\zeta^{(2)} : \mathrm{Fin}\, d_2 \to R$): if $i^!_{\mathrm{amb}}(\alpha) = c_{d_1}(\zeta^{(1)})
\cdot i^!_{\mathrm{mid}}(\alpha)$ and $i^!_{\mathrm{mid}}(\alpha) = c_{d_2}(\zeta^{(2)}) \cdot
i^!_{\mathrm{red}}(\alpha)$, then $i^!_{\mathrm{amb}}(\alpha) = c_{d_1 + d_2}(\zeta^{(1)} \oplus
\zeta^{(2)}) \cdot i^!_{\mathrm{red}}(\alpha)$. -/
theorem excess_gysin_two_step {d₁ d₂ : ℕ} (ζ₁ : Fin d₁ → R) (ζ₂ : Fin d₂ → R)
    {iAmb iMid iRed : M → N}
    (h₁ : ∀ α : M, iAmb α = topChernClass ζ₁ • iMid α)
    (h₂ : ∀ α : M, iMid α = topChernClass ζ₂ • iRed α) (α : M) :
    iAmb α = topChernClass (Fin.append ζ₁ ζ₂) • iRed α := by
  rw [h₁ α, h₂ α, smul_smul, ← topChernClass_finAppend]
end ExcessPlainMap

section ExcessLinearOp
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]
/-- Excess Gysin linear operator $c_{|\iota|}(\zeta) \cdot i^!_{\mathrm{red}} : M \to_R N$
multiplying a reduced Gysin pullback $i^!_{\mathrm{red}} : M \to_R N$ by the top Chern class of the
excess normal roots $\zeta : \iota \to R$. -/
def excessGysinOp {ι : Type*} [Fintype ι] (ζ : ι → R) (iRed : M →ₗ[R] N) : M →ₗ[R] N :=
  topChernClass ζ • iRed
/-- Definitional unfolding of `excessGysinOp ζ iRed` as `topChernClass ζ • iRed`. -/
lemma excessGysinOp_def {ι : Type*} [Fintype ι] (ζ : ι → R) (iRed : M →ₗ[R] N) :
    excessGysinOp ζ iRed = topChernClass ζ • iRed := by rfl
/-- Pointwise evaluation of `excessGysinOp ζ iRed` on `α : M`. -/
@[simp, grind =]
lemma excessGysinOp_apply {ι : Type*} [Fintype ι] (ζ : ι → R) (iRed : M →ₗ[R] N) (α : M) :
    excessGysinOp ζ iRed α = topChernClass ζ • iRed α := by rfl
/-- Proper intersection case ($d = 0$): `excessGysinOp` with empty excess bundle reduces to `iRed`.
-/
@[simp, grind =] theorem excessGysinOp_fin_zero (ζ : Fin 0 → R) (iRed : M →ₗ[R] N) :
    excessGysinOp ζ iRed = iRed := by
  ext α; simp
/-- Multiplicative composition of `excessGysinOp` across concatenated excess root tuples
`Fin.append ζ₁ ζ₂`. -/
@[simp, grind =] theorem excessGysinOp_comp {d₁ d₂ : ℕ} (ζ₁ : Fin d₁ → R) (ζ₂ : Fin d₂ → R)
    (f : N →ₗ[R] P) (g : M →ₗ[R] N) :
    (excessGysinOp ζ₁ f).comp (excessGysinOp ζ₂ g) =
      excessGysinOp (Fin.append ζ₁ ζ₂) (f.comp g) := by
  ext α
  rw [LinearMap.comp_apply, excessGysinOp_apply, excessGysinOp_apply, map_smul, smul_smul,
    ← topChernClass_finAppend]
  rfl
/-- Associativity of three-step `excessGysinOp` compositions, matching the associativity of
two-step excess normal filtrations. -/
theorem excessGysinOp_comp_assoc {Q : Type*} [AddCommMonoid Q] [Module R Q]
    {d₁ d₂ d₃ : ℕ} (ζ₁ : Fin d₁ → R) (ζ₂ : Fin d₂ → R) (ζ₃ : Fin d₃ → R)
    (f : P →ₗ[R] Q) (g : N →ₗ[R] P) (h : M →ₗ[R] N) :
    ((excessGysinOp ζ₁ f).comp (excessGysinOp ζ₂ g)).comp (excessGysinOp ζ₃ h) =
      (excessGysinOp ζ₁ f).comp ((excessGysinOp ζ₂ g).comp (excessGysinOp ζ₃ h)) :=
  LinearMap.comp_assoc _ _ _
end ExcessLinearOp
end AlgebraicTopology
