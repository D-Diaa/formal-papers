module

public import PaperLib.Algebra.VectorLattice.Means

/-!
# Vector Semi-Inner Products and the Vector-Valued Cauchy–Schwarz Inequality

Vector-valued semi-inner products taking values in an ordered real vector space, together with the
Buskes–Schwanke Cauchy–Schwarz inequality in geometric mean closed vector lattices:

1. **Vector semi-inner products**: both the unbundled predicate
   `VectorLattice.IsVectorSemiInnerProduct` (symmetric, positive semidefinite $\mathbb{R}$-bilinear
   maps $V \times V \to F$) and the bundled canonical carrier
   `VectorLattice.VectorSemiInnerProduct V F` (with `CoeFun`, `@[ext]`, `Zero`, `Add`, nonnegative
   scaling, and bridges `toBilinMap`/`ofBilin` to `V →ₗ[ℝ] V →ₗ[ℝ] F`).
2. **Vector-valued Cauchy–Schwarz inequality** (Buskes–Schwanke): for a vector semi-inner
   product $T : V \times V \to F$ into a geometric mean closed vector lattice $F$ and $x, y \in V$,
   the set `cauchySchwarzSet T x y` has GLB $2 (T(x, x) \boxtimes T(y, y)) - 2 |T(x, y)|$, yielding
   existence of the infimum, the exact defect identity
   $|T(x, y)| = T(x, x) \boxtimes T(y, y) - \tfrac{1}{2} \inf A$, the inequality
   $|T(x, y)| \le T(x, x) \boxtimes T(y, y)$, and the equality criterion
   $|T(x, y)| = T(x, x) \boxtimes T(y, y) \iff \inf A = 0$.
3. **Non-vacuity and separation witnesses**: positive witnesses on `ℝ`, `ℝ × ℝ`, and `0`;
   negative witnesses refuting symmetry (`ℝ × ℝ`) and positive semidefiniteness (`-(x * y)`).

## Main declarations

- `VectorLattice.IsVectorSemiInnerProduct`, `VectorLattice.isVectorSemiInnerProduct_iff`,
  `VectorLattice.IsVectorSemiInnerProduct.of_left`,
  `VectorLattice.IsVectorSemiInnerProduct.toBilinMap`,
  `VectorLattice.VectorSemiInnerProduct`, `VectorLattice.VectorSemiInnerProduct.ofBilin`
- `VectorLattice.cauchySchwarzSet`,
  `VectorLattice.IsVectorSemiInnerProduct.isGLB_cauchySchwarzSet`,
  `VectorLattice.IsVectorSemiInnerProduct.exists_isGLB_cauchySchwarzSet`,
  `VectorLattice.IsVectorSemiInnerProduct.abs_eq_geomMean_sub_half_latticeInf`,
  `VectorLattice.IsVectorSemiInnerProduct.abs_le_geomMean`,
  `VectorLattice.IsVectorSemiInnerProduct.abs_eq_geomMean_iff`,
  `VectorLattice.IsVectorSemiInnerProduct.abs_eq_geomMean_iff_isGLB_zero`
- `VectorLattice.isVectorSemiInnerProduct_mul_real`,
  `VectorLattice.isVectorSemiInnerProduct_prod_real`,
  `VectorLattice.isVectorSemiInnerProduct_zero`,
  `VectorLattice.not_isVectorSemiInnerProduct_skew`,
  `VectorLattice.not_isVectorSemiInnerProduct_neg_mul`
-/

@[expose] public section

namespace VectorLattice

/-! ### Vector Semi-Inner Products -/

section Unbundled

variable {V F : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup F] [PartialOrder F] [Module ℝ F]

/-- A map `T : V → V → F` from a real vector space `V` to an ordered real vector space `F` is a
*vector semi-inner product* if it is $\mathbb{R}$-bilinear, symmetric, and positive semidefinite. -/
structure IsVectorSemiInnerProduct (T : V → V → F) : Prop where
  /-- Additivity in the first argument. -/
  map_add_left : ∀ x y z : V, T (x + y) z = T x z + T y z
  /-- Additivity in the second argument. -/
  map_add_right : ∀ x y z : V, T x (y + z) = T x y + T x z
  /-- Real homogeneity in the first argument. -/
  map_smul_left : ∀ (r : ℝ) (x y : V), T (r • x) y = r • T x y
  /-- Real homogeneity in the second argument. -/
  map_smul_right : ∀ (r : ℝ) (x y : V), T x (r • y) = r • T x y
  /-- Symmetry: `T x y = T y x`. -/
  symm : ∀ x y : V, T x y = T y x
  /-- Positive semidefiniteness: `0 ≤ T x x`. -/
  self_nonneg : ∀ x : V, 0 ≤ T x x

/-- Unfolding characterization of `VectorLattice.IsVectorSemiInnerProduct`. -/
@[simp, grind =]
theorem isVectorSemiInnerProduct_iff (T : V → V → F) :
    IsVectorSemiInnerProduct T ↔
      (∀ x y z : V, T (x + y) z = T x z + T y z) ∧
      (∀ x y z : V, T x (y + z) = T x y + T x z) ∧
      (∀ (r : ℝ) (x y : V), T (r • x) y = r • T x y) ∧
      (∀ (r : ℝ) (x y : V), T x (r • y) = r • T x y) ∧
      (∀ x y : V, T x y = T y x) ∧
      (∀ x : V, 0 ≤ T x x) :=
  ⟨fun h ↦ ⟨h.map_add_left, h.map_add_right, h.map_smul_left, h.map_smul_right, h.symm,
      h.self_nonneg⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsVectorSemiInnerProduct

/-- Convenience constructor deducing right linearity from left linearity and symmetry. -/
theorem of_left {T : V → V → F}
    (map_add_left : ∀ x y z : V, T (x + y) z = T x z + T y z)
    (map_smul_left : ∀ (r : ℝ) (x y : V), T (r • x) y = r • T x y)
    (symm : ∀ x y : V, T x y = T y x)
    (self_nonneg : ∀ x : V, 0 ≤ T x x) :
    IsVectorSemiInnerProduct T where
  map_add_left := map_add_left
  map_add_right x y z := by rw [symm, map_add_left, symm y x, symm z x]
  map_smul_left := map_smul_left
  map_smul_right r x y := by rw [symm, map_smul_left, symm y x]
  symm := symm
  self_nonneg := self_nonneg

variable {T : V → V → F}

/-- View a vector semi-inner product as a bilinear map `V →ₗ[ℝ] V →ₗ[ℝ] F`. -/
def toBilinMap (hT : IsVectorSemiInnerProduct T) : V →ₗ[ℝ] V →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ T hT.map_add_left hT.map_smul_left hT.map_add_right hT.map_smul_right

@[simp, grind =]
lemma toBilinMap_apply (hT : IsVectorSemiInnerProduct T) (x y : V) :
    hT.toBilinMap x y = T x y := rfl

/-- Left zero evaluation: `T 0 y = 0`. -/
theorem map_zero_left (hT : IsVectorSemiInnerProduct T) (y : V) : T 0 y = 0 := by
  simpa using hT.map_smul_left 0 0 y

/-- Right zero evaluation: `T x 0 = 0`. -/
theorem map_zero_right (hT : IsVectorSemiInnerProduct T) (x : V) : T x 0 = 0 := by
  rw [hT.symm, hT.map_zero_left]

/-- Left negation: `T (-x) y = -T x y`. -/
theorem map_neg_left (hT : IsVectorSemiInnerProduct T) (x y : V) : T (-x) y = -T x y := by
  simpa using hT.map_smul_left (-1) x y

/-- Right negation: `T x (-y) = -T x y`. -/
theorem map_neg_right (hT : IsVectorSemiInnerProduct T) (x y : V) : T x (-y) = -T x y := by
  rw [hT.symm, hT.map_neg_left, hT.symm]

/-- Left subtraction: `T (x - y) z = T x z - T y z`. -/
theorem map_sub_left (hT : IsVectorSemiInnerProduct T) (x y z : V) :
    T (x - y) z = T x z - T y z := by
  rw [sub_eq_add_neg, hT.map_add_left, hT.map_neg_left, sub_eq_add_neg]

/-- Right subtraction: `T x (y - z) = T x y - T x z`. -/
theorem map_sub_right (hT : IsVectorSemiInnerProduct T) (x y z : V) :
    T x (y - z) = T x y - T x z := by
  rw [hT.symm, hT.map_sub_left, hT.symm y x, hT.symm z x]

/-- Diagonal expansion of a sum: `T (x + y) (x + y) = T x x + 2 • T x y + T y y`. -/
theorem map_add_self (hT : IsVectorSemiInnerProduct T) (x y : V) :
    T (x + y) (x + y) = T x x + (2 : ℝ) • T x y + T y y := by
  rw [hT.map_add_left, hT.map_add_right, hT.map_add_right, hT.symm y x, two_smul]; abel

/-- Diagonal expansion of a difference: `T (x - y) (x - y) = T x x - 2 • T x y + T y y`. -/
theorem map_sub_self (hT : IsVectorSemiInnerProduct T) (x y : V) :
    T (x - y) (x - y) = T x x - (2 : ℝ) • T x y + T y y := by
  rw [hT.map_sub_left, hT.map_sub_right, hT.map_sub_right, hT.symm y x, two_smul]; abel

/-- Quadratic scaling on the diagonal: `T (r • x) (r • x) = r ^ 2 • T x x`. -/
theorem map_smul_self (hT : IsVectorSemiInnerProduct T) (r : ℝ) (x : V) :
    T (r • x) (r • x) = (r ^ 2) • T x x := by
  rw [hT.map_smul_left, hT.map_smul_right, smul_smul, sq]

end IsVectorSemiInnerProduct

end Unbundled

/-- Bundled vector semi-inner product `V × V → F`: a symmetric, positive semidefinite
$\mathbb{R}$-bilinear map into an ordered real vector space `F`. -/
@[ext]
structure VectorSemiInnerProduct (V F : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F] where
  /-- Underlying binary map `V → V → F`. -/
  toFun : V → V → F
  /-- Proof that `toFun` satisfies the vector semi-inner product axioms. -/
  isVectorSemiInnerProduct : IsVectorSemiInnerProduct toFun

section Bundled

variable {V F : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup F] [PartialOrder F] [Module ℝ F]

namespace VectorSemiInnerProduct

/-- Coercion of a bundled `VectorSemiInnerProduct` to a binary function `V → V → F`. -/
instance instCoeFun : CoeFun (VectorSemiInnerProduct V F) (fun _ ↦ V → V → F) where
  coe := VectorSemiInnerProduct.toFun

@[simp]
lemma coe_mk (f : V → V → F) (hf : IsVectorSemiInnerProduct f) (x y : V) :
    (⟨f, hf⟩ : VectorSemiInnerProduct V F) x y = f x y := rfl

/-- Construct a bundled `VectorSemiInnerProduct` from a symmetric, positive semidefinite
$\mathbb{R}$-bilinear map `B : V →ₗ[ℝ] V →ₗ[ℝ] F`. -/
def ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] F) (hsymm : ∀ x y : V, B x y = B y x)
    (hnonneg : ∀ x : V, 0 ≤ B x x) : VectorSemiInnerProduct V F where
  toFun x y := B x y
  isVectorSemiInnerProduct :=
    IsVectorSemiInnerProduct.of_left (fun x y z ↦ by simp) (fun r x y ↦ by simp) hsymm hnonneg

@[simp, grind =]
lemma ofBilin_apply (B : V →ₗ[ℝ] V →ₗ[ℝ] F) (hsymm : ∀ x y : V, B x y = B y x)
    (hnonneg : ∀ x : V, 0 ≤ B x x) (x y : V) :
    ofBilin B hsymm hnonneg x y = B x y := rfl

/-- Underlying Mathlib $\mathbb{R}$-bilinear map `V →ₗ[ℝ] V →ₗ[ℝ] F`. -/
def toBilinMap (T : VectorSemiInnerProduct V F) : V →ₗ[ℝ] V →ₗ[ℝ] F :=
  T.isVectorSemiInnerProduct.toBilinMap

@[simp, grind =]
lemma toBilinMap_apply (T : VectorSemiInnerProduct V F) (x y : V) :
    T.toBilinMap x y = T x y := rfl

@[simp] lemma map_add_left (T : VectorSemiInnerProduct V F) (x y z : V) :
    T (x + y) z = T x z + T y z := T.isVectorSemiInnerProduct.map_add_left x y z

@[simp] lemma map_add_right (T : VectorSemiInnerProduct V F) (x y z : V) :
    T x (y + z) = T x y + T x z := T.isVectorSemiInnerProduct.map_add_right x y z

@[simp] lemma map_smul_left (T : VectorSemiInnerProduct V F) (r : ℝ) (x y : V) :
    T (r • x) y = r • T x y := T.isVectorSemiInnerProduct.map_smul_left r x y

@[simp] lemma map_smul_right (T : VectorSemiInnerProduct V F) (r : ℝ) (x y : V) :
    T x (r • y) = r • T x y := T.isVectorSemiInnerProduct.map_smul_right r x y

lemma symm (T : VectorSemiInnerProduct V F) (x y : V) : T x y = T y x :=
  T.isVectorSemiInnerProduct.symm x y

lemma self_nonneg (T : VectorSemiInnerProduct V F) (x : V) : 0 ≤ T x x :=
  T.isVectorSemiInnerProduct.self_nonneg x

@[simp] lemma map_zero_left (T : VectorSemiInnerProduct V F) (y : V) : T 0 y = 0 :=
  T.isVectorSemiInnerProduct.map_zero_left y

@[simp] lemma map_zero_right (T : VectorSemiInnerProduct V F) (x : V) : T x 0 = 0 :=
  T.isVectorSemiInnerProduct.map_zero_right x

@[simp] lemma map_neg_left (T : VectorSemiInnerProduct V F) (x y : V) : T (-x) y = -T x y :=
  T.isVectorSemiInnerProduct.map_neg_left x y

@[simp] lemma map_neg_right (T : VectorSemiInnerProduct V F) (x y : V) : T x (-y) = -T x y :=
  T.isVectorSemiInnerProduct.map_neg_right x y

lemma map_sub_left (T : VectorSemiInnerProduct V F) (x y z : V) :
    T (x - y) z = T x z - T y z := T.isVectorSemiInnerProduct.map_sub_left x y z

lemma map_sub_right (T : VectorSemiInnerProduct V F) (x y z : V) :
    T x (y - z) = T x y - T x z := T.isVectorSemiInnerProduct.map_sub_right x y z

/-- The zero vector semi-inner product `0 : VectorSemiInnerProduct V F`. -/
instance instZero : Zero (VectorSemiInnerProduct V F) where
  zero :=
    { toFun := fun _ _ ↦ 0
      isVectorSemiInnerProduct :=
        IsVectorSemiInnerProduct.of_left
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) }

@[simp, grind =]
lemma zero_apply (x y : V) : (0 : VectorSemiInnerProduct V F) x y = 0 := rfl

/-- Pointwise sum of two vector semi-inner products when `F` is an ordered additive monoid. -/
instance instAdd [IsOrderedAddMonoid F] : Add (VectorSemiInnerProduct V F) where
  add S T :=
    { toFun := fun x y ↦ S x y + T x y
      isVectorSemiInnerProduct :=
        IsVectorSemiInnerProduct.of_left
          (fun x y z ↦ by rw [S.map_add_left, T.map_add_left]; abel)
          (fun r x y ↦ by rw [S.map_smul_left, T.map_smul_left, smul_add])
          (fun x y ↦ by rw [S.symm, T.symm])
          (fun x ↦ add_nonneg (S.self_nonneg x) (T.self_nonneg x)) }

@[simp, grind =]
lemma add_apply [IsOrderedAddMonoid F] (S T : VectorSemiInnerProduct V F) (x y : V) :
    (S + T) x y = S x y + T x y := rfl

/-- Scaling a vector semi-inner product by a nonnegative scalar `c ≥ 0`. -/
def smulOfNonneg [PosSMulMono ℝ F] {c : ℝ} (hc : 0 ≤ c) (T : VectorSemiInnerProduct V F) :
    VectorSemiInnerProduct V F where
  toFun x y := c • T x y
  isVectorSemiInnerProduct :=
    IsVectorSemiInnerProduct.of_left
      (fun x y z ↦ by rw [T.map_add_left, smul_add])
      (fun r x y ↦ by rw [T.map_smul_left, smul_comm])
      (fun x y ↦ by rw [T.symm])
      (fun x ↦ smul_nonneg hc (T.self_nonneg x))

@[simp, grind =]
lemma smulOfNonneg_apply [PosSMulMono ℝ F] {c : ℝ} (hc : 0 ≤ c)
    (T : VectorSemiInnerProduct V F) (x y : V) :
    T.smulOfNonneg hc x y = c • T x y := rfl

end VectorSemiInnerProduct

end Bundled

/-! ### Vector-Valued Cauchy–Schwarz Inequality -/

section CauchySchwarz

/-- The Buskes–Schwanke Cauchy–Schwarz family
`{|r|⁻¹ • T (r • x - y) (r • x - y) | r ∈ ℝ \ {0}}`. -/
def cauchySchwarzSet {V F : Type*} [Sub V] [SMul ℝ V] [SMul ℝ F]
    (T : V → V → F) (x y : V) : Set F :=
  {z : F | ∃ r : ℝ, r ≠ 0 ∧ z = |r|⁻¹ • T (r • x - y) (r • x - y)}

/-- Definitional unfolding of `VectorLattice.cauchySchwarzSet`. -/
lemma cauchySchwarzSet_def {V F : Type*} [Sub V] [SMul ℝ V] [SMul ℝ F]
    (T : V → V → F) (x y : V) :
    cauchySchwarzSet T x y =
      {z : F | ∃ r : ℝ, r ≠ 0 ∧ z = |r|⁻¹ • T (r • x - y) (r • x - y)} := rfl

/-- Membership in `VectorLattice.cauchySchwarzSet`. -/
@[simp, grind =]
lemma mem_cauchySchwarzSet_iff {V F : Type*} [Sub V] [SMul ℝ V] [SMul ℝ F]
    {T : V → V → F} {x y : V} {z : F} :
    z ∈ cauchySchwarzSet T x y ↔
      ∃ r : ℝ, r ≠ 0 ∧ z = |r|⁻¹ • T (r • x - y) (r • x - y) := Iff.rfl

private lemma isGLB_union_inf {F : Type*} [Lattice F] {A B : Set F} {a b : F}
    (ha : IsGLB A a) (hb : IsGLB B b) : IsGLB (A ∪ B) (a ⊓ b) := by
  refine ⟨?_, fun w hw ↦ le_inf
    (ha.2 fun x hx ↦ hw (Or.inl hx)) (hb.2 fun x hx ↦ hw (Or.inr hx))⟩
  rintro x (hx | hx)
  · exact inf_le_left.trans (ha.1 hx)
  · exact inf_le_right.trans (hb.1 hx)

private lemma cauchySchwarzSet_eq_union {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F] {T : V → V → F}
    (hT : IsVectorSemiInnerProduct T) (x y : V) :
    cauchySchwarzSet T x y =
      ((· + -((2 : ℝ) • T x y)) '' geomMeanSet (T x x) (T y y)) ∪
      ((· + (2 : ℝ) • T x y) '' geomMeanSet (T x x) (T y y)) := by
  have hpos : ∀ θ : ℝ, 0 < θ →
      |θ|⁻¹ • T (θ • x - y) (θ • x - y) =
        (θ • T x x + θ⁻¹ • T y y) + -((2 : ℝ) • T x y) := by
    intro θ hθ
    rw [abs_of_pos hθ, hT.map_sub_self, hT.map_smul_self, hT.map_smul_left,
      smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
      show θ⁻¹ * θ ^ 2 = θ by field_simp,
      show θ⁻¹ * 2 * θ = 2 by field_simp, sub_eq_add_neg]
    abel
  have hneg : ∀ θ : ℝ, 0 < θ →
      |-θ|⁻¹ • T ((-θ) • x - y) ((-θ) • x - y) =
        (θ • T x x + θ⁻¹ • T y y) + (2 : ℝ) • T x y := by
    intro θ hθ
    rw [abs_neg, abs_of_pos hθ, hT.map_sub_self, hT.map_smul_self, hT.map_smul_left,
      smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
      show θ⁻¹ * (-θ) ^ 2 = θ by field_simp,
      show θ⁻¹ * 2 * -θ = -2 by field_simp, neg_smul, sub_neg_eq_add]
    abel
  ext z
  simp only [mem_cauchySchwarzSet_iff, Set.mem_union, Set.mem_image, mem_geomMeanSet_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr.lt_or_gt with hlt | hgt
    · refine Or.inr ⟨(-r) • T x x + (-r)⁻¹ • T y y, ⟨-r, neg_pos.mpr hlt, rfl⟩, ?_⟩
      simpa [neg_neg] using (hneg (-r) (neg_pos.mpr hlt)).symm
    · exact Or.inl ⟨r • T x x + r⁻¹ • T y y, ⟨r, hgt, rfl⟩, (hpos r hgt).symm⟩
  · rintro (⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ | ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩)
    · exact ⟨θ, hθ.ne', (hpos θ hθ).symm⟩
    · exact ⟨-θ, (neg_lt_zero.mpr hθ).ne, (hneg θ hθ).symm⟩

section BuskesSchwanke

variable {V F : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
  [IsGeomMeanClosed F] {T : V → V → F}

/-- **Buskes–Schwanke Cauchy–Schwarz Infimum Formula**: in a geometric mean closed vector
lattice, `cauchySchwarzSet T x y` has GLB `2 • geomMean (T x x) (T y y) - 2 • |T x y|`. -/
theorem IsVectorSemiInnerProduct.isGLB_cauchySchwarzSet
    (hT : IsVectorSemiInnerProduct T) (x y : V) :
    IsGLB (cauchySchwarzSet T x y)
      ((2 : ℝ) • geomMean (T x x) (T y y) - (2 : ℝ) • |T x y|) := by
  set m : F := (2 : ℝ) • geomMean (T x x) (T y y)
  set w : F := (2 : ℝ) • T x y
  have hm : IsGLB (geomMeanSet (T x x) (T y y)) m :=
    isGLB_geomMeanSet_two_smul_geomMean (hT.self_nonneg x) (hT.self_nonneg y)
  have hunion : IsGLB (cauchySchwarzSet T x y) ((m + -w) ⊓ (m + w)) := by
    rw [cauchySchwarzSet_eq_union hT x y]
    exact isGLB_union_inf (isGLB_image_add_right hm (-w)) (isGLB_image_add_right hm w)
  have hneg_abs : -w ⊓ w = -|w| := by rw [abs, neg_sup, neg_neg]
  have hmeet : (m + -w) ⊓ (m + w) = m - (2 : ℝ) • |T x y| := by
    rw [← add_inf, hneg_abs,
      show |w| = (2 : ℝ) • |T x y| by
        rw [abs_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      sub_eq_add_neg]
  rwa [hmeet] at hunion

/-- Part (1) of the vector-valued Cauchy–Schwarz theorem: the infimum of
`cauchySchwarzSet T x y` exists in `F`. -/
theorem IsVectorSemiInnerProduct.exists_isGLB_cauchySchwarzSet
    (hT : IsVectorSemiInnerProduct T) (x y : V) :
    ∃ a : F, IsGLB (cauchySchwarzSet T x y) a :=
  ⟨_, hT.isGLB_cauchySchwarzSet x y⟩

/-- Part (2) of the vector-valued Cauchy–Schwarz theorem:
`|T x y| = geomMean (T x x) (T y y) - 2⁻¹ • latticeInf (cauchySchwarzSet T x y)`. -/
theorem IsVectorSemiInnerProduct.abs_eq_geomMean_sub_half_latticeInf
    (hT : IsVectorSemiInnerProduct T) (x y : V) :
    |T x y| =
      geomMean (T x x) (T y y) - (2 : ℝ)⁻¹ • latticeInf (cauchySchwarzSet T x y) := by
  rw [(hT.isGLB_cauchySchwarzSet x y).latticeInf_eq, smul_sub, smul_smul, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, one_smul]
  abel

/-- Part (3) of the vector-valued Cauchy–Schwarz theorem:
`|T x y| ≤ geomMean (T x x) (T y y)`. -/
theorem IsVectorSemiInnerProduct.abs_le_geomMean
    (hT : IsVectorSemiInnerProduct T) (x y : V) :
    |T x y| ≤ geomMean (T x x) (T y y) := by
  have hinf_nonneg : 0 ≤ latticeInf (cauchySchwarzSet T x y) := by
    refine latticeInf_nonneg (hT.exists_isGLB_cauchySchwarzSet x y) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact smul_nonneg (inv_nonneg.mpr (abs_nonneg r)) (hT.self_nonneg _)
  rw [hT.abs_eq_geomMean_sub_half_latticeInf x y]
  exact sub_le_self _ (smul_nonneg (by norm_num) hinf_nonneg)

/-- Part (4) of the vector-valued Cauchy–Schwarz theorem (infimum form):
`|T x y| = geomMean (T x x) (T y y) ↔ latticeInf (cauchySchwarzSet T x y) = 0`. -/
theorem IsVectorSemiInnerProduct.abs_eq_geomMean_iff
    (hT : IsVectorSemiInnerProduct T) (x y : V) :
    |T x y| = geomMean (T x x) (T y y) ↔ latticeInf (cauchySchwarzSet T x y) = 0 := by
  rw [hT.abs_eq_geomMean_sub_half_latticeInf x y, sub_eq_self, smul_eq_zero]
  simp

/-- Part (4) of the vector-valued Cauchy–Schwarz theorem (`IsGLB` form):
`|T x y| = geomMean (T x x) (T y y) ↔ IsGLB (cauchySchwarzSet T x y) 0`. -/
theorem IsVectorSemiInnerProduct.abs_eq_geomMean_iff_isGLB_zero
    (hT : IsVectorSemiInnerProduct T) (x y : V) :
    |T x y| = geomMean (T x x) (T y y) ↔ IsGLB (cauchySchwarzSet T x y) 0 := by
  rw [hT.abs_eq_geomMean_iff x y]
  exact ⟨fun h0 ↦ h0 ▸ isGLB_latticeInf (hT.exists_isGLB_cauchySchwarzSet x y),
    fun hglb ↦ hglb.latticeInf_eq⟩

end BuskesSchwanke

end CauchySchwarz

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: real multiplication `x * y` is a vector semi-inner product on `ℝ`. -/
theorem isVectorSemiInnerProduct_mul_real :
    IsVectorSemiInnerProduct (fun x y : ℝ ↦ x * y) :=
  IsVectorSemiInnerProduct.of_left
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _) mul_comm mul_self_nonneg

/-- Positive witness: coordinatewise product on `ℝ × ℝ` is a vector semi-inner product into the
nontrivial non-totally-ordered vector lattice `ℝ × ℝ`. -/
theorem isVectorSemiInnerProduct_prod_real :
    IsVectorSemiInnerProduct (fun x y : ℝ × ℝ ↦ (x.1 * y.1, x.2 * y.2)) :=
  IsVectorSemiInnerProduct.of_left
    (fun _ _ _ ↦ Prod.ext (add_mul _ _ _) (add_mul _ _ _))
    (fun _ _ _ ↦ Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
    (fun _ _ ↦ Prod.ext (mul_comm _ _) (mul_comm _ _))
    (fun _ ↦ ⟨mul_self_nonneg _, mul_self_nonneg _⟩)

/-- Positive witness: the zero map `fun _ _ ↦ 0` is a vector semi-inner product. -/
theorem isVectorSemiInnerProduct_zero {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F] :
    IsVectorSemiInnerProduct (fun (_ _ : V) ↦ (0 : F)) :=
  (0 : VectorSemiInnerProduct V F).isVectorSemiInnerProduct

/-- Negative witness: the skew-symmetric bilinear form `(x, y) ↦ x.1 * y.2 - x.2 * y.1` on
`ℝ × ℝ` fails symmetry and is not a vector semi-inner product. -/
theorem not_isVectorSemiInnerProduct_skew :
    ¬ IsVectorSemiInnerProduct (fun (x y : ℝ × ℝ) ↦ x.1 * y.2 - x.2 * y.1) := by
  intro h
  have hsym := h.symm (1, 0) (0, 1)
  norm_num at hsym

/-- Negative witness: the negative definite form `fun x y : ℝ ↦ -(x * y)` fails positive
semidefiniteness and is not a vector semi-inner product. -/
theorem not_isVectorSemiInnerProduct_neg_mul :
    ¬ IsVectorSemiInnerProduct (fun x y : ℝ ↦ -(x * y)) := by
  intro h
  have hnn := h.self_nonneg 1
  norm_num at hnn

end Witnesses

end VectorLattice
