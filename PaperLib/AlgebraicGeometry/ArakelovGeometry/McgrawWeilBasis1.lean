module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Finite-Quadratic Weil Operators and Cyclotomic Rationality of Modular Form Bases

Given a finite abelian discriminant group `D` and level `N`, the finite Weil representation of
Borcherds (1998, 1999) and McGraw (2003) acts on `D → K` via the diagonal quadratic translation
operator `T` and the finite Fourier transform `S₀` associated to a `ZMod N`-valued quadratic
refinement `(quadVal, bilinVal)`. When vector-valued modular or cusp forms `f : ℕ → D → E`
satisfy a Sturm truncation bound and stability under a `K`-automorphism family with fixed field
`K`, McGraw's rationality theorem (2003, Theorem 4.1) constructs a `K`-rational basis, reducing
Serre-duality principal-part pairings over `E` to pairings against `K`-rational basis forms.

## Main declarations

* `DiscriminantQuadModule`, `IsNondegenerateDisc`, `dualDiscMod`: finite discriminant quadratic
  modules over `ZMod N`, nondegeneracy of `bilinVal`, and contragredient dual modules.
* `DiscGroupAlg`, `deltaBasis`, `discPair`, `discPairEquiv`, `discReflectOp`: group-algebra
  carrier, delta basis, symmetric inner pairing, Riesz duality, and negation involution.
* `weilTransOp`, `weilTransEquiv`, `weilFourierOp`, `weilFourierEquiv`, `weilNormOp`,
  `weilScaledEquiv`, `galoisActVec`, `scaleDiscVec`: metaplectic `T`- and `S₀`-operators,
  Gauss-sum traces, character orthogonality, scaled order-`4` involution, and `(ZMod N)ˣ`
  cyclotomic Galois equivariance.
* `VecQSeries`, `qTruncMap`, `IsCuspSeries`, `HasSturmBound`, `extendQSeries`,
  `rationalPreimage`, `autActSeries`, `coeffPairMap`, `mcgraw_rational_span_eq`,
  `mcgraw_exists_rational_basis`, `coeffPairMap_zero_on_span_iff`: Sturm dimension bounds,
  Galois pivot descent, pairing equivalence, ground realizations, and sharpness counterexamples.

Following W. J. McGraw, *Math. Ann.* **326** (2003), 105–122,
Sections 2–4, and R. E. Borcherds, *Duke Math. J.* **97** (1999), 219–233, Section 3.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.McgrawWeilBasis1

/-! ### Section 1: Finite Discriminant Quadratic Modules and Dual Modules -/

section DiscriminantModule

/-- A finite discriminant quadratic module of level `N` on an additive abelian group `D`,
carrying an even `ZMod N`-valued quadratic form `quadVal` and symmetric bi-additive bilinear
form `bilinVal` satisfying `quadVal (x + y) = quadVal x + quadVal y + bilinVal x y`. -/
@[scoped ext]
structure DiscriminantQuadModule (D : Type*) [AddCommGroup D] (N : ℕ) where
  /-- The `ZMod N`-valued quadratic form `q : D → ZMod N`. -/
  quadVal : D → ZMod N
  /-- The associated symmetric `ZMod N`-valued bilinear form `b : D → D → ZMod N`. -/
  bilinVal : D → D → ZMod N
  /-- Vanishing of the quadratic form at zero: `q(0) = 0`. -/
  quadVal_zero : quadVal 0 = 0
  /-- Evenness of the quadratic form under negation: `q(-x) = q(x)`. -/
  quadVal_neg : ∀ x : D, quadVal (-x) = quadVal x
  /-- Quadratic refinement identity `q(x + y) = q(x) + q(y) + b(x, y)`. -/
  quadVal_add : ∀ x y : D, quadVal (x + y) = quadVal x + quadVal y + bilinVal x y
  /-- Symmetry of the associated bilinear form: `b(x, y) = b(y, x)`. -/
  bilinVal_symm : ∀ x y : D, bilinVal x y = bilinVal y x
  /-- Additivity of the associated bilinear form in its first argument. -/
  bilinVal_add_left : ∀ x y z : D, bilinVal (x + y) z = bilinVal x z + bilinVal y z

variable {D : Type*} [AddCommGroup D] {N : ℕ}

/-- Nondegeneracy of a finite discriminant quadratic module: `(∀ y, M.bilinVal x y = 0) → x = 0`. -/
def IsNondegenerateDisc (M : DiscriminantQuadModule D N) : Prop :=
  ∀ x : D, (∀ y : D, M.bilinVal x y = 0) → x = 0
/-- Polarization identity `M.bilinVal x y = M.quadVal (x + y) - M.quadVal x - M.quadVal y`. -/
theorem bilinVal_eq_sub (M : DiscriminantQuadModule D N) (x y : D) :
    M.bilinVal x y = M.quadVal (x + y) - M.quadVal x - M.quadVal y := by
  linear_combination -(M.quadVal_add x y)
/-- Additivity of `bilinVal` in its second argument. -/
theorem bilinVal_add_right (M : DiscriminantQuadModule D N) (x y z : D) :
    M.bilinVal x (y + z) = M.bilinVal x y + M.bilinVal x z := by
  rw [M.bilinVal_symm x (y + z), M.bilinVal_add_left, M.bilinVal_symm y x, M.bilinVal_symm z x]
@[scoped simp]
private theorem bilinVal_zero_left (M : DiscriminantQuadModule D N) (y : D) :
    M.bilinVal 0 y = 0 := by
  have h := M.bilinVal_add_left 0 0 y
  rw [zero_add] at h
  linear_combination -h
@[scoped simp]
private theorem bilinVal_zero_right (M : DiscriminantQuadModule D N) (x : D) :
    M.bilinVal x 0 = 0 := by rw [M.bilinVal_symm, bilinVal_zero_left]
@[scoped simp]
private theorem bilinVal_neg_left (M : DiscriminantQuadModule D N) (x y : D) :
    M.bilinVal (-x) y = -M.bilinVal x y := by
  have h := M.bilinVal_add_left (-x) x y
  rw [neg_add_cancel, bilinVal_zero_left] at h
  linear_combination -h
@[scoped simp]
private theorem bilinVal_neg_right (M : DiscriminantQuadModule D N) (x y : D) :
    M.bilinVal x (-y) = -M.bilinVal x y := by
  rw [M.bilinVal_symm, bilinVal_neg_left, M.bilinVal_symm]
/-- Zero, negation, and diagonal identities for `bilinVal` on `DiscriminantQuadModule`. -/
theorem bilinVal_self (M : DiscriminantQuadModule D N) (x y : D) :
    M.bilinVal 0 y = 0 ∧ M.bilinVal (-x) y = -M.bilinVal x y ∧
      M.bilinVal x x = 2 * M.quadVal x := by
  refine ⟨bilinVal_zero_left M y, bilinVal_neg_left M x y, ?_⟩
  have h := M.quadVal_add x (-x)
  rw [add_neg_cancel, M.quadVal_zero, M.quadVal_neg, bilinVal_neg_right] at h
  linear_combination h
private theorem bilinVal_nsmul_left (M : DiscriminantQuadModule D N) (m : ℕ) (x y : D) :
    M.bilinVal (m • x) y = (m : ZMod N) * M.bilinVal x y := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, M.bilinVal_add_left, ih, Nat.cast_add, Nat.cast_one]
    ring
private theorem bilinVal_nsmul_right (M : DiscriminantQuadModule D N) (m : ℕ) (x y : D) :
    M.bilinVal x (m • y) = (m : ZMod N) * M.bilinVal x y := by
  rw [M.bilinVal_symm, bilinVal_nsmul_left, M.bilinVal_symm]
/-- Natural-number scalar linearity of `bilinVal` and quadratic homogeneity of `quadVal`. -/
theorem quadVal_nsmul (M : DiscriminantQuadModule D N) (m : ℕ) (x y : D) :
    M.bilinVal (m • x) y = (m : ZMod N) * M.bilinVal x y ∧
      M.quadVal (m • x) = (m : ZMod N) ^ 2 * M.quadVal x := by
  refine ⟨bilinVal_nsmul_left M m x y, ?_⟩
  induction m with
  | zero => simp [M.quadVal_zero]
  | succ k ih =>
    rw [succ_nsmul, M.quadVal_add, ih, bilinVal_nsmul_left, (bilinVal_self M x x).2.2,
      Nat.cast_add, Nat.cast_one]
    ring
/-- The contragredient (sign-reversed) discriminant quadratic module `(D, -q, -b)`. -/
def dualDiscMod (M : DiscriminantQuadModule D N) : DiscriminantQuadModule D N :=
  ⟨fun x ↦ -M.quadVal x, fun x y ↦ -M.bilinVal x y, by simp [M.quadVal_zero],
    fun x ↦ by simp [M.quadVal_neg], fun x y ↦ by linear_combination -(M.quadVal_add x y),
    fun x y ↦ by rw [M.bilinVal_symm],
    fun x y z ↦ by linear_combination -(M.bilinVal_add_left x y z)⟩
/-- Double duality `dualDiscMod (dualDiscMod M) = M`. -/
@[scoped simp]
theorem dualDiscMod_involutive (M : DiscriminantQuadModule D N) :
    dualDiscMod (dualDiscMod M) = M := by
  ext x y
  · exact neg_neg (M.quadVal x)
  · exact neg_neg (M.bilinVal x y)
/-- `dualDiscMod M` is nondegenerate if and only if `M` is nondegenerate. -/
theorem isNondegenerateDisc_dual (M : DiscriminantQuadModule D N) :
    IsNondegenerateDisc (dualDiscMod M) ↔ IsNondegenerateDisc M :=
  ⟨fun h x hx ↦ h x fun y ↦ neg_eq_zero.mpr (hx y),
    fun h x hx ↦ h x fun y ↦ neg_eq_zero.mp (hx y)⟩

end DiscriminantModule

/-! ### Section 2: Discriminant Group Algebra, Delta Basis, and Inner Pairing -/

section GroupAlgebra

/-- The finite group algebra carrier `K[D]` realized as functions `D → K`. -/
def DiscGroupAlg (K D : Type*) : Type _ := D → K
/-- Standard delta basis vector `e_γ : D → K` supported at `γ : D` with value `1`. -/
def deltaBasis (K : Type*) [Semiring K] {D : Type*} [DecidableEq D] (γ : D) : D → K :=
  Pi.single γ 1
private theorem deltaBasis_apply (K : Type*) [Semiring K] {D : Type*} [DecidableEq D] (γ δ : D) :
    deltaBasis K γ δ = if δ = γ then 1 else 0 := Pi.single_apply γ (1 : K) δ
/-- Evaluation of `deltaBasis K γ` at its support point `γ`. -/
@[scoped simp]
theorem deltaBasis_same (K : Type*) [Semiring K] {D : Type*} [DecidableEq D] (γ : D) :
    deltaBasis K γ γ = 1 := by simp [deltaBasis_apply]
/-- Canonical coordinate decomposition `∑ γ : D, u γ • deltaBasis K γ = u` in `D → K`. -/
theorem sum_smul_deltaBasis {K D : Type*} [Semiring K] [Fintype D] [DecidableEq D] (u : D → K) :
    (∑ γ : D, u γ • deltaBasis K γ) = u := by
  ext δ
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, deltaBasis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Linear independence and spanning property of `(deltaBasis K γ)_{γ ∈ D}` over a ring `K`. -/
theorem deltaBasis_li_and_span (K D : Type*) [Ring K] [Finite D] [DecidableEq D] :
    LinearIndependent K (deltaBasis K : D → D → K) ∧
      Submodule.span K (Set.range (deltaBasis K : D → D → K)) = ⊤ := by
  cases nonempty_fintype D
  refine ⟨linearIndependent_iff'.mpr fun s c hc γ hγ ↦ ?_, eq_top_iff.mpr fun u _ ↦ ?_⟩
  · have hval := congrFun hc γ
    rw [Finset.sum_apply, Pi.zero_apply] at hval
    simpa only [Pi.smul_apply, deltaBasis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hγ, ↓reduceIte] using hval
  · rw [← sum_smul_deltaBasis u]
    exact Submodule.sum_mem _ fun γ _ ↦
      Submodule.smul_mem _ (u γ) (Submodule.subset_span ⟨γ, rfl⟩)
/-- Symmetric `K`-bilinear inner pairing `(u, v) ↦ ∑ γ : D, u γ * v γ` on `D → K`. -/
def discPair (K D : Type*) [CommSemiring K] [Fintype D] : (D → K) →ₗ[K] (D → K) →ₗ[K] K :=
  ⟨⟨fun u ↦ ⟨⟨fun v ↦ ∑ γ : D, u γ * v γ, fun _ _ ↦ by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩, fun _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩, fun _ _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]⟩, fun _ _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
/-- Symmetry of `discPair`: `⟨u, v⟩ = ⟨v, u⟩`. -/
theorem discPair_symm {K D : Type*} [CommSemiring K] [Fintype D] (u v : D → K) :
    discPair K D u v = discPair K D v u := Finset.sum_congr rfl fun γ _ ↦ mul_comm (u γ) (v γ)
/-- Pairing `u` against `deltaBasis K γ` on the right extracts `u γ`. -/
@[scoped simp]
theorem discPair_delta_right {K D : Type*} [CommSemiring K] [Fintype D] [DecidableEq D]
    (u : D → K) (γ : D) : discPair K D u (deltaBasis K γ) = u γ := by
  simp only [discPair, LinearMap.coe_mk, AddHom.coe_mk, deltaBasis_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Left nondegeneracy of `discPair`: if `⟨u, v⟩ = 0` for all `v`, then `u = 0`. -/
theorem discPair_eq_zero_left {K D : Type*} [CommSemiring K] [Fintype D]
    {u : D → K} (h : ∀ v : D → K, discPair K D u v = 0) : u = 0 := by
  classical
  exact funext fun γ ↦ (discPair_delta_right u γ).symm.trans (h (deltaBasis K γ))
/-- Canonical Riesz coordinate linear equivalence `(D → K) ≃ₗ[K] ((D → K) →ₗ[K] K)`. -/
def discPairEquiv (K D : Type*) [CommSemiring K] [Fintype D] [DecidableEq D] :
    (D → K) ≃ₗ[K] ((D → K) →ₗ[K] K) where
  toLinearMap := discPair K D
  invFun φ γ := φ (deltaBasis K γ)
  left_inv u := funext fun γ ↦ discPair_delta_right u γ
  right_inv φ := LinearMap.ext fun v ↦ by
    change (∑ γ : D, φ (deltaBasis K γ) * v γ) = φ v
    conv_rhs => rw [← sum_smul_deltaBasis v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
/-- Coordinate recovery `(discPairEquiv K D).symm φ γ = φ (deltaBasis K γ)`. -/
@[scoped simp]
theorem discPairEquiv_symm_apply {K D : Type*} [CommSemiring K] [Fintype D] [DecidableEq D]
    (φ : (D → K) →ₗ[K] K) (γ : D) : (discPairEquiv K D).symm φ γ = φ (deltaBasis K γ) := rfl
/-- Group-inversion reflection operator `(discReflectOp K D u) γ = u (-γ)` on `D → K`. -/
def discReflectOp (K D : Type*) [Semiring K] [AddCommGroup D] : (D → K) →ₗ[K] (D → K) :=
  ⟨⟨fun u γ ↦ u (-γ), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private theorem discReflectOp_delta (K : Type*) [Semiring K] {D : Type*} [AddCommGroup D]
    [DecidableEq D] (γ : D) : discReflectOp K D (deltaBasis K γ) = deltaBasis K (-γ) := by
  ext δ
  simp only [discReflectOp, LinearMap.coe_mk, AddHom.coe_mk, deltaBasis_apply]
  have hiff : (-δ = γ) ↔ (δ = -γ) := neg_eq_iff_eq_neg
  simp [hiff]
/-- Pointwise involutivity of `discReflectOp`. -/
@[scoped simp]
theorem discReflectOp_involutive {K D : Type*} [Semiring K] [AddCommGroup D] (u : D → K) :
    discReflectOp K D (discReflectOp K D u) = u := funext fun γ ↦ congrArg u (neg_neg γ)
/-- Action of `discReflectOp` on `deltaBasis` and orthogonal invariance of `discPair`. -/
theorem discPair_discReflectOp {K D : Type*} [CommSemiring K] [AddCommGroup D] [Fintype D]
    [DecidableEq D] (γ : D) (u v : D → K) :
    discReflectOp K D (deltaBasis K γ) = deltaBasis K (-γ) ∧
      discPair K D (discReflectOp K D u) (discReflectOp K D v) = discPair K D u v :=
  ⟨discReflectOp_delta K γ, Equiv.sum_comp (Equiv.neg D) (fun δ ↦ u δ * v δ)⟩

end GroupAlgebra

/-! ### Section 3: Metaplectic Weil Operators and Cyclotomic Galois Equivariance -/

section WeilOperators

private theorem root_pow_zmod_add {K : Type*} [CommRing K] {N : ℕ} [NeZero N] {ζ : Kˣ}
    (hζ : ζ ^ N = 1) (a b : ZMod N) :
    (ζ : K) ^ (a + b).val = (ζ : K) ^ a.val * (ζ : K) ^ b.val := by
  have hζK : (ζ : K) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) N]
  rw [pow_add, pow_mul, hζK, one_pow, one_mul]
private theorem root_pow_zmod_neg {K : Type*} [CommRing K] {N : ℕ} [NeZero N] {ζ : Kˣ}
    (hζ : ζ ^ N = 1) (a : ZMod N) : (ζ : K) ^ a.val * (ζ : K) ^ (-a).val = 1 := by
  rw [← root_pow_zmod_add hζ a (-a), add_neg_cancel, ZMod.val_zero, pow_zero]
private theorem root_pow_zmod_mul_nat {K : Type*} [CommRing K] {N : ℕ} [NeZero N] {ζ : Kˣ}
    (hζ : ζ ^ N = 1) (m : ℕ) (a : ZMod N) :
    (ζ : K) ^ ((m : ZMod N) * a).val = ((ζ : K) ^ a.val) ^ m := by
  rw [← nsmul_eq_mul]
  induction m with
  | zero => simp
  | succ k ih => rw [succ_nsmul, root_pow_zmod_add hζ, ih, pow_succ]

section TransOp

variable {K D : Type*} [CommRing K] [AddCommGroup D] {N : ℕ}

/-- Metaplectic Weil translation operator `T` acting diagonally by `(T u) γ = ζ^{q(γ)} * u γ`. -/
def weilTransOp (M : DiscriminantQuadModule D N) (ζ : Kˣ) : (D → K) →ₗ[K] (D → K) :=
  ⟨⟨fun u γ ↦ (ζ : K) ^ (M.quadVal γ).val * u γ, fun _ _ ↦ funext fun _ ↦ mul_add _ _ _⟩,
    fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring⟩
@[scoped simp]
private theorem weilTransOp_apply (M : DiscriminantQuadModule D N) (ζ : Kˣ) (u : D → K) (γ : D) :
    weilTransOp M ζ u γ = (ζ : K) ^ (M.quadVal γ).val * u γ := rfl
/-- Diagonal eigenvalue action `weilTransOp M ζ (deltaBasis K γ) = ζ^{q(γ)} • deltaBasis K γ`. -/
theorem weilTransOp_delta [DecidableEq D] (M : DiscriminantQuadModule D N) (ζ : Kˣ) (γ : D) :
    weilTransOp M ζ (deltaBasis K γ) = ((ζ : K) ^ (M.quadVal γ).val) • deltaBasis K γ := by
  ext δ
  simp only [weilTransOp_apply, Pi.smul_apply, smul_eq_mul, deltaBasis_apply, mul_ite, mul_one,
    mul_zero]
  split_ifs with h
  · exact h ▸ rfl
  · rfl
/-- Iterated power evaluation `(weilTransOp M ζ ^ k) u γ = (ζ^{q(γ)})^k * u γ`. -/
theorem weilTransOp_pow_apply (M : DiscriminantQuadModule D N) (ζ : Kˣ) (k : ℕ) (u : D → K)
    (γ : D) : (weilTransOp M ζ ^ k) u γ = ((ζ : K) ^ (M.quadVal γ).val) ^ k * u γ := by
  induction k generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change weilTransOp M ζ ((weilTransOp M ζ ^ m) u) γ = _
    rw [weilTransOp_apply, ih, pow_succ']
    ring
/-- Finite-order relation `weilTransOp M ζ ^ N = LinearMap.id` when `ζ ^ N = 1`. -/
theorem weilTransOp_pow_level (M : DiscriminantQuadModule D N) {ζ : Kˣ} (hζ : ζ ^ N = 1) :
    weilTransOp M ζ ^ N = LinearMap.id := by
  have hζK : (ζ : K) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
  exact LinearMap.ext fun u ↦ funext fun γ ↦ by
    rw [weilTransOp_pow_apply, LinearMap.id_apply, ← pow_mul, mul_comm (M.quadVal γ).val N,
      pow_mul, hζK, one_pow, one_mul]
/-- Invertible linear equivalence packaging `weilTransOp M ζ` on `D → K`. -/
def weilTransEquiv (M : DiscriminantQuadModule D N) (ζ : Kˣ) : (D → K) ≃ₗ[K] (D → K) :=
  ⟨weilTransOp M ζ, weilTransOp M ζ⁻¹, fun u ↦ funext fun γ ↦ by
    have hmul : ((ζ⁻¹ : Kˣ) : K) * (ζ : K) = 1 := by exact_mod_cast Units.inv_mul ζ
    change ((ζ⁻¹ : Kˣ) : K) ^ (M.quadVal γ).val * ((ζ : K) ^ (M.quadVal γ).val * u γ) = u γ
    rw [← mul_assoc, ← mul_pow, hmul, one_pow, one_mul], fun u ↦ funext fun γ ↦ by
    have hmul : (ζ : K) * ((ζ⁻¹ : Kˣ) : K) = 1 := by exact_mod_cast Units.mul_inv ζ
    change (ζ : K) ^ (M.quadVal γ).val * (((ζ⁻¹ : Kˣ) : K) ^ (M.quadVal γ).val * u γ) = u γ
    rw [← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]⟩
/-- Diagonal standard-basis matrix entries and Gauss-sum trace formula for `weilTransOp M ζ`. -/
theorem trace_weilTransOp [Fintype D] [DecidableEq D] (M : DiscriminantQuadModule D N) (ζ : Kˣ) :
    (∀ γ δ : D, LinearMap.toMatrix (Pi.basisFun K D) (Pi.basisFun K D) (weilTransOp M ζ) γ δ =
      if γ = δ then (ζ : K) ^ (M.quadVal γ).val else 0) ∧
    LinearMap.trace K (D → K) (weilTransOp M ζ) = ∑ γ : D, (ζ : K) ^ (M.quadVal γ).val := by
  have hmat : ∀ γ δ : D,
      LinearMap.toMatrix (Pi.basisFun K D) (Pi.basisFun K D) (weilTransOp M ζ) γ δ =
        if γ = δ then (ζ : K) ^ (M.quadVal γ).val else 0 := fun γ δ ↦ by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, weilTransOp_apply,
      Pi.single_apply]
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  refine ⟨hmat, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K D) (weilTransOp M ζ), Matrix.trace]
  exact Finset.sum_congr rfl fun γ _ ↦ by simp only [Matrix.diag_apply, hmat, ↓reduceIte]
/-- Dual-sign invariance of `discPair` under `weilTransOp` and `weilTransEquiv` when `ζ ^ N = 1`. -/
theorem discPair_weilTransOp_dual [Fintype D] [NeZero N] (M : DiscriminantQuadModule D N)
    {ζ : Kˣ} (hζ : ζ ^ N = 1) (u v : D → K) :
    discPair K D (weilTransEquiv M ζ u) (weilTransOp (dualDiscMod M) ζ v) = discPair K D u v := by
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  change (ζ : K) ^ (M.quadVal γ).val * u γ * ((ζ : K) ^ (-M.quadVal γ).val * v γ) = u γ * v γ
  calc
    (ζ : K) ^ (M.quadVal γ).val * u γ * ((ζ : K) ^ (-M.quadVal γ).val * v γ) =
        ((ζ : K) ^ (M.quadVal γ).val * (ζ : K) ^ (-M.quadVal γ).val) * (u γ * v γ) := by ring
    _ = 1 * (u γ * v γ) := by rw [root_pow_zmod_neg hζ]
    _ = u γ * v γ := one_mul _

end TransOp

section FourierOp

variable {K D : Type*} [CommRing K] [AddCommGroup D] [Fintype D] {N : ℕ}

/-- Unnormalized finite Weil Fourier transform `(S₀ u) δ = ∑ γ : D, u γ * ζ^{-b(γ, δ)}`. -/
def weilFourierOp (M : DiscriminantQuadModule D N) (ζ : Kˣ) : (D → K) →ₗ[K] (D → K) :=
  ⟨⟨fun u δ ↦ ∑ γ : D, u γ * (ζ : K) ^ (-M.bilinVal γ δ).val,
      fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩,
    fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
@[scoped simp]
private theorem weilFourierOp_apply (M : DiscriminantQuadModule D N) (ζ : Kˣ) (u : D → K)
    (δ : D) : weilFourierOp M ζ u δ = ∑ γ : D, u γ * (ζ : K) ^ (-M.bilinVal γ δ).val := rfl
/-- Action of `weilFourierOp M ζ` on a delta basis element `e_γ`. -/
theorem weilFourierOp_delta [DecidableEq D] (M : DiscriminantQuadModule D N) (ζ : Kˣ) (γ : D) :
    weilFourierOp M ζ (deltaBasis K γ) =
      ∑ δ : D, ((ζ : K) ^ (-M.bilinVal γ δ).val) • deltaBasis K δ := by
  ext β
  rw [weilFourierOp_apply, Finset.sum_apply]
  simp only [deltaBasis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
/-- Symmetry (self-transposition) of `weilFourierOp M ζ` with respect to `discPair`. -/
theorem discPair_weilFourierOp (M : DiscriminantQuadModule D N) (ζ : Kˣ) (u v : D → K) :
    discPair K D (weilFourierOp M ζ u) v = discPair K D u (weilFourierOp M ζ v) := by
  change (∑ δ, (∑ γ, u γ * _) * v δ) = ∑ γ, u γ * ∑ δ, v δ * _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [M.bilinVal_symm γ δ]
  ring
/-- Trace formula `trace(S₀) = ∑ γ : D, ζ^{-b(γ, γ)}` and commutation with `discReflectOp`. -/
theorem trace_reflect_weilFourierOp (M : DiscriminantQuadModule D N) (ζ : Kˣ) :
    LinearMap.trace K (D → K) (weilFourierOp M ζ) =
      (∑ γ : D, (ζ : K) ^ (-M.bilinVal γ γ).val) ∧
    ∀ u : D → K, weilFourierOp M ζ (discReflectOp K D u) =
      discReflectOp K D (weilFourierOp M ζ u) := by
  classical
  refine ⟨?_, fun u ↦ funext fun δ ↦ ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K D) (weilFourierOp M ζ), Matrix.trace]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
        weilFourierOp_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  · change (∑ γ : D, u (-γ) * _) = ∑ γ : D, u γ * (ζ : K) ^ (-M.bilinVal γ (-δ)).val
    rw [← Equiv.sum_comp (Equiv.neg D)]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp [Equiv.neg_apply, bilinVal_neg_left]

end FourierOp

section Orthogonality

variable {K D : Type*} [CommRing K] [IsDomain K] [AddCommGroup D] [Fintype D]
  {N : ℕ} [NeZero N]
/-- Character orthogonality `∑ δ : D, ζ^{b(δ, x)} = |D|` if `x = 0` and `0` otherwise. -/
theorem sum_bilin_char_eq [DecidableEq D] (M : DiscriminantQuadModule D N)
    (hNondeg : IsNondegenerateDisc M) {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N) (x : D) :
    (∑ δ : D, (ζ : K) ^ (M.bilinVal δ x).val) = if x = 0 then (Fintype.card D : K) else 0 := by
  have hζ : ζ ^ N = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hPrim.pow_eq_one)
  split_ifs with hx
  · subst hx
    simp
  · have hex : ∃ δ₀ : D, M.bilinVal x δ₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (hNondeg x hall)
    obtain ⟨δ₀, hδ₀⟩ := hex
    have hc_ne : M.bilinVal δ₀ x ≠ 0 := by rwa [M.bilinVal_symm]
    have hval_ne : (M.bilinVal δ₀ x).val ≠ 0 := fun hz ↦
      hc_ne (by rw [← ZMod.natCast_zmod_val (M.bilinVal δ₀ x), hz, Nat.cast_zero])
    have hpow_ne : (ζ : K) ^ (M.bilinVal δ₀ x).val ≠ 1 :=
      hPrim.pow_ne_one_of_pos_of_lt hval_ne (ZMod.val_lt _)
    set S : K := ∑ δ : D, (ζ : K) ^ (M.bilinVal δ x).val
    have hshift : S = S * (ζ : K) ^ (M.bilinVal δ₀ x).val := by
      calc
        S = ∑ δ : D, (ζ : K) ^ (M.bilinVal (δ + δ₀) x).val :=
          (Equiv.sum_comp (Equiv.addRight δ₀) (fun δ ↦ (ζ : K) ^ (M.bilinVal δ x).val)).symm
        _ = ∑ δ : D, (ζ : K) ^ (M.bilinVal δ x).val * (ζ : K) ^ (M.bilinVal δ₀ x).val :=
          Finset.sum_congr rfl fun δ _ ↦ by rw [M.bilinVal_add_left, root_pow_zmod_add hζ]
        _ = S * (ζ : K) ^ (M.bilinVal δ₀ x).val := by rw [Finset.sum_mul]
    have hmul : S * ((ζ : K) ^ (M.bilinVal δ₀ x).val - 1) = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_right fun hsub ↦ hpow_ne (sub_eq_zero.mp hsub)
/-- Double Fourier application on the delta basis: `S₀(S₀(e_γ)) = |D| • e_{-γ}`. -/
theorem weilFourierOp_sq_delta [DecidableEq D] (M : DiscriminantQuadModule D N)
    (hNondeg : IsNondegenerateDisc M) {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N) (γ : D) :
    weilFourierOp M ζ (weilFourierOp M ζ (deltaBasis K γ)) =
      (Fintype.card D : K) • deltaBasis K (-γ) := by
  have hζ : ζ ^ N = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hPrim.pow_eq_one)
  ext α
  rw [weilFourierOp_apply]
  have hterm : ∀ δ : D, weilFourierOp M ζ (deltaBasis K γ) δ * (ζ : K) ^ (-M.bilinVal δ α).val =
      (ζ : K) ^ (M.bilinVal δ (-(γ + α))).val := fun δ ↦ by
    rw [weilFourierOp_apply]
    simp only [deltaBasis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [← root_pow_zmod_add hζ, M.bilinVal_symm γ δ, bilinVal_neg_right, bilinVal_add_right M]
    congr 2
    ring
  simp_rw [hterm]
  rw [sum_bilin_char_eq M hNondeg hPrim (-(γ + α)), Pi.smul_apply, deltaBasis_apply, smul_eq_mul]
  have hcond : (-(γ + α) = 0) ↔ (α = -γ) := by rw [neg_eq_zero, add_eq_zero_iff_eq_neg']
  by_cases hα : α = -γ
  · rw [hα, add_neg_cancel, neg_zero]
    simp
  · have h0 : -(γ + α) ≠ 0 := mt hcond.mp hα
    simp only [h0, hα, ↓reduceIte, mul_zero]
/-- Double Fourier application on arbitrary vectors: `S₀(S₀(u)) = |D| • discReflectOp K D u`. -/
theorem weilFourierOp_sq_apply (M : DiscriminantQuadModule D N)
    (hNondeg : IsNondegenerateDisc M) {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N) (u : D → K) :
    weilFourierOp M ζ (weilFourierOp M ζ u) = (Fintype.card D : K) • discReflectOp K D u := by
  classical
  conv_lhs => rw [← sum_smul_deltaBasis u]
  rw [map_sum, map_sum]
  simp_rw [map_smul, weilFourierOp_sq_delta M hNondeg hPrim, ← discReflectOp_delta,
    smul_comm _ (Fintype.card D : K)]
  rw [← Finset.smul_sum]
  congr 1
  simp_rw [← map_smul]
  rw [← map_sum, sum_smul_deltaBasis]
/-- Dual-module inner pairing law `⟨S₀^M u, S₀^{M∨} v⟩ = |D| * ⟨u, v⟩`. -/
theorem discPair_weilFourierOp_dual (M : DiscriminantQuadModule D N)
    (hNondeg : IsNondegenerateDisc M) {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N)
    (u v : D → K) :
    discPair K D (weilFourierOp M ζ u) (weilFourierOp (dualDiscMod M) ζ v) =
      (Fintype.card D : K) * discPair K D u v := by
  have hrefl : weilFourierOp (dualDiscMod M) ζ v = weilFourierOp M ζ (discReflectOp K D v) := by
    ext δ
    change (∑ γ, v γ * (ζ : K) ^ (- -(M.bilinVal γ δ)).val) =
      ∑ γ, v (-γ) * (ζ : K) ^ (-M.bilinVal γ δ).val
    rw [← Equiv.sum_comp (Equiv.neg D)]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp [Equiv.neg_apply, neg_neg]
  rw [hrefl, discPair_weilFourierOp, weilFourierOp_sq_apply M hNondeg hPrim, map_smul,
    discReflectOp_involutive, smul_eq_mul]
/-- Injectivity of `weilFourierOp M ζ` when `(Fintype.card D : K) ≠ 0`. -/
theorem weilFourierOp_injective (M : DiscriminantQuadModule D N)
    (hNondeg : IsNondegenerateDisc M) {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N)
    (hCard : (Fintype.card D : K) ≠ 0) : Function.Injective (weilFourierOp M ζ) := by
  intro u v huv
  have hsq := congrArg (weilFourierOp M ζ) huv
  rw [weilFourierOp_sq_apply M hNondeg hPrim u, weilFourierOp_sq_apply M hNondeg hPrim v] at hsq
  ext γ
  have hpt := congrFun hsq (-γ)
  simp only [Pi.smul_apply, discReflectOp, LinearMap.coe_mk, AddHom.coe_mk, neg_neg,
    smul_eq_mul] at hpt
  exact mul_left_cancel₀ hCard hpt

end Orthogonality

/-- Linear equivalence packaging `weilFourierOp M ζ` over a field `K` in which `|D| ≠ 0`. -/
noncomputable def weilFourierEquiv {K D : Type*} [Field K] [AddCommGroup D] [Fintype D]
    {N : ℕ} [NeZero N] (M : DiscriminantQuadModule D N)
    (hNondeg : IsNondegenerateDisc M) {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N)
    (hCard : (Fintype.card D : K) ≠ 0) : (D → K) ≃ₗ[K] (D → K) where
  toLinearMap := weilFourierOp M ζ
  invFun u := (Fintype.card D : K)⁻¹ • discReflectOp K D (weilFourierOp M ζ u)
  left_inv u := by
    change (Fintype.card D : K)⁻¹ •
      discReflectOp K D (weilFourierOp M ζ (weilFourierOp M ζ u)) = u
    rw [weilFourierOp_sq_apply M hNondeg hPrim, map_smul, discReflectOp_involutive, smul_smul,
      inv_mul_cancel₀ hCard, one_smul]
  right_inv u := by
    change weilFourierOp M ζ
      ((Fintype.card D : K)⁻¹ • discReflectOp K D (weilFourierOp M ζ u)) = u
    rw [map_smul, (trace_reflect_weilFourierOp M ζ).2, weilFourierOp_sq_apply M hNondeg hPrim,
      map_smul, discReflectOp_involutive, smul_smul, inv_mul_cancel₀ hCard, one_smul]
/-- Normalized Weil `S`-operator `ω • S₀` scaled by a Gauss factor `ω : K`. -/
def weilNormOp {K D : Type*} [CommRing K] [AddCommGroup D] [Fintype D] {N : ℕ}
    (M : DiscriminantQuadModule D N) (ζ : Kˣ) (ω : K) : (D → K) →ₗ[K] (D → K) :=
  ω • weilFourierOp M ζ

section ScaledInvolution

variable {K D : Type*} [CommRing K] [IsDomain K] [AddCommGroup D] [Fintype D]
  {N : ℕ} [NeZero N]
/-- Metaplectic square relation `(ω • S₀)² u = discReflectOp K D u` when `ω² * |D| = 1`. -/
theorem weilNormOp_sq_apply (M : DiscriminantQuadModule D N) (hNondeg : IsNondegenerateDisc M)
    {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N) {ω : K} (hω : ω ^ 2 * (Fintype.card D : K) = 1)
    (u : D → K) : weilNormOp M ζ ω (weilNormOp M ζ ω u) = discReflectOp K D u := by
  simp only [weilNormOp, LinearMap.smul_apply, map_smul, weilFourierOp_sq_apply M hNondeg hPrim,
    smul_smul]
  have hmul : ω * (ω * (Fintype.card D : K)) = 1 := by linear_combination hω
  rw [hmul, one_smul]
/-- Metaplectic order-`4` relation `(weilNormOp M ζ ω) ^ 4 = LinearMap.id` when `ω² * |D| = 1`. -/
theorem weilNormOp_pow_four (M : DiscriminantQuadModule D N) (hNondeg : IsNondegenerateDisc M)
    {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N) {ω : K}
    (hω : ω ^ 2 * (Fintype.card D : K) = 1) : weilNormOp M ζ ω ^ 4 = LinearMap.id :=
  LinearMap.ext fun u ↦ by
    change weilNormOp M ζ ω (weilNormOp M ζ ω (weilNormOp M ζ ω (weilNormOp M ζ ω u))) = u
    rw [weilNormOp_sq_apply M hNondeg hPrim hω, weilNormOp_sq_apply M hNondeg hPrim hω,
      discReflectOp_involutive]
/-- Invertible metaplectic linear equivalence for the scaled operator `weilNormOp M ζ ω`. -/
def weilScaledEquiv (M : DiscriminantQuadModule D N) (hNondeg : IsNondegenerateDisc M)
    {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N) {ω : K}
    (hω : ω ^ 2 * (Fintype.card D : K) = 1) : (D → K) ≃ₗ[K] (D → K) :=
  ⟨weilNormOp M ζ ω, fun u ↦ weilNormOp M ζ ω (weilNormOp M ζ ω (weilNormOp M ζ ω u)),
    fun u ↦ LinearMap.congr_fun (weilNormOp_pow_four M hNondeg hPrim hω) u,
    fun u ↦ LinearMap.congr_fun (weilNormOp_pow_four M hNondeg hPrim hω) u⟩
/-- Coercion of `weilFourierEquiv` to `weilFourierOp`. -/
@[scoped simp]
theorem weilFourierEquiv_toLinearMap {F : Type*} [Field F] (M : DiscriminantQuadModule D N)
    (hNondeg : IsNondegenerateDisc M) {ξ : Fˣ} (hPrim : IsPrimitiveRoot (ξ : F) N)
    (hCard : (Fintype.card D : F) ≠ 0) :
    (weilFourierEquiv M hNondeg hPrim hCard).toLinearMap = weilFourierOp M ξ := rfl
/-- Inverse and underlying linear map of `weilScaledEquiv` via `discReflectOp`. -/
theorem weilScaledEquiv_symm (M : DiscriminantQuadModule D N) (hNondeg : IsNondegenerateDisc M)
    {ζ : Kˣ} (hPrim : IsPrimitiveRoot (ζ : K) N) {ω : K} (hω : ω ^ 2 * (Fintype.card D : K) = 1)
    (u : D → K) :
    (weilScaledEquiv M hNondeg hPrim hω).toLinearMap = weilNormOp M ζ ω ∧
    (weilScaledEquiv M hNondeg hPrim hω).symm u = discReflectOp K D (weilNormOp M ζ ω u) :=
  ⟨rfl, weilNormOp_sq_apply M hNondeg hPrim hω (weilNormOp M ζ ω u)⟩

end ScaledInvolution

/-- Coefficientwise ring-endomorphism action `(galoisActVec σ v) γ = σ (v γ)` on `D → K`. -/
def galoisActVec {K D : Type*} [Semiring K] (σ : K →+* K) (v : D → K) : D → K := fun γ ↦ σ (v γ)
/-- Discriminant-index rescaling `(scaleDiscVec m v) γ = v (m • γ)` on `D → K`. -/
def scaleDiscVec {K D : Type*} [AddCommGroup D] (m : ℕ) (v : D → K) : D → K := fun γ ↦ v (m • γ)
/-- McGraw's cyclotomic Galois and index-scaling equivariance for `weilTransOp`. -/
theorem galoisActVec_weilTransOp {K D : Type*} [CommRing K] [AddCommGroup D] {N : ℕ} [NeZero N]
    (M : DiscriminantQuadModule D N) {ζ : Kˣ} (hζ : ζ ^ N = 1) (u : (ZMod N)ˣ) (σ : K →+* K)
    (hσ : σ (ζ : K) = (ζ : K) ^ u.val.val) (v : D → K) :
    galoisActVec σ (weilTransOp M ζ v) = (weilTransOp M ζ ^ u.val.val) (galoisActVec σ v) ∧
    scaleDiscVec u.val.val (weilTransOp M ζ v) =
      (weilTransOp M ζ ^ (u.val.val ^ 2)) (scaleDiscVec u.val.val v) := by
  refine ⟨funext fun γ ↦ ?_, funext fun γ ↦ ?_⟩
  · simp only [galoisActVec, weilTransOp_apply, weilTransOp_pow_apply, map_mul, map_pow, hσ]
    rw [← pow_mul, mul_comm u.val.val, pow_mul]
  · simp only [scaleDiscVec, weilTransOp_apply, weilTransOp_pow_apply, (quadVal_nsmul M _ _ γ).2]
    rw [← Nat.cast_pow, root_pow_zmod_mul_nat hζ (u.val.val ^ 2) (M.quadVal γ)]
/-- McGraw's cyclotomic Galois equivariance for `weilFourierOp`:
`σ(S₀ v) = scaleDiscVec u (S₀(σ v))`. -/
theorem galoisActVec_weilFourierOp {K D : Type*} [CommRing K] [AddCommGroup D] [Fintype D]
    {N : ℕ} [NeZero N] (M : DiscriminantQuadModule D N) {ζ : Kˣ} (hζ : ζ ^ N = 1)
    (u : (ZMod N)ˣ) (σ : K →+* K) (hσ : σ (ζ : K) = (ζ : K) ^ u.val.val) (v : D → K) :
    galoisActVec σ (weilFourierOp M ζ v) =
      scaleDiscVec u.val.val (weilFourierOp M ζ (galoisActVec σ v)) := by
  ext δ
  simp only [galoisActVec, scaleDiscVec, weilFourierOp_apply, map_sum, map_mul, map_pow, hσ]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  congr 1
  have hexp : (u.val.val : ZMod N) * (-M.bilinVal γ δ) = -M.bilinVal γ (u.val.val • δ) := by
    rw [bilinVal_nsmul_right]
    ring
  rw [← pow_mul, mul_comm u.val.val, pow_mul,
    ← root_pow_zmod_mul_nat hζ u.val.val (-M.bilinVal γ δ), hexp]
/-- Dual permutation form of McGraw's Galois action on `weilFourierOp` for level `2 ≤ N`. -/
theorem weilFourierOp_galois_perm {K D : Type*} [CommRing K] [AddCommGroup D] [Fintype D]
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (M : DiscriminantQuadModule D N) (hExp : ∀ x : D, N • x = 0)
    {ζ : Kˣ} (hζ : ζ ^ N = 1) (u : (ZMod N)ˣ) (σ : K →+* K)
    (hσ : σ (ζ : K) = (ζ : K) ^ u.val.val) (v : D → K) :
    weilFourierOp M ζ (scaleDiscVec (u⁻¹).val.val (galoisActVec σ v)) =
      galoisActVec σ (weilFourierOp M ζ v) := by
  have hmul_mod : ((u⁻¹ : (ZMod N)ˣ).val.val * u.val.val) % N = 1 := by
    have hval := congrArg ZMod.val (Units.inv_mul u)
    rwa [ZMod.val_mul, ZMod.val_one'' (by omega)] at hval
  have hinv_smul : ∀ x : D, ((u⁻¹ : (ZMod N)ˣ).val.val * u.val.val) • x = x := fun x ↦ by
    rw [← Nat.div_add_mod ((u⁻¹ : (ZMod N)ˣ).val.val * u.val.val) N, hmul_mod, add_nsmul,
      mul_comm N, mul_nsmul', hExp x, smul_zero, zero_add, one_nsmul]
  let permU : D ≃ D := ⟨fun γ ↦ u.val.val • γ, fun γ ↦ (u⁻¹ : (ZMod N)ˣ).val.val • γ,
    fun γ ↦ by simp only [← mul_nsmul', hinv_smul],
    fun γ ↦ by simp only [← mul_nsmul', mul_comm u.val.val, hinv_smul]⟩
  rw [galoisActVec_weilFourierOp M hζ u σ hσ v]
  ext δ
  simp only [weilFourierOp_apply, scaleDiscVec]
  rw [← Equiv.sum_comp permU]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  dsimp [permU]
  rw [← mul_nsmul', hinv_smul, bilinVal_nsmul_left, ← bilinVal_nsmul_right]

end WeilOperators

/-! ### Section 4: Vector-Valued `q`-Expansions and Sturm Truncation Dimension Bounds -/

section SturmTruncation

/-- Formal vector-valued `q`-expansion space `ℕ → D → K`. -/
def VecQSeries (K D : Type*) : Type _ := ℕ → D → K
/-- Linear `q`-truncation map projecting `f : ℕ → D → K` onto `(0, …, B) × D`. -/
def qTruncMap (K D : Type*) [Semiring K] (B : ℕ) : (ℕ → D → K) →ₗ[K] (Fin (B + 1) → D → K) :=
  ⟨⟨fun f n γ ↦ f n.val γ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Cusp-vanishing predicate `f 0 = 0` for a vector-valued formal `q`-expansion. -/
def IsCuspSeries {K D : Type*} [Zero K] (f : ℕ → D → K) : Prop := f 0 = 0
/-- Sturm bound property `ker(qTruncMap E D B |_W) = ⊥` for an `E`-submodule `W`. -/
def HasSturmBound {E D : Type*} [CommRing E] (B : ℕ) (W : Submodule E (ℕ → D → E)) : Prop :=
  LinearMap.ker ((qTruncMap E D B).domRestrict W) = ⊥
/-- Pointwise characterization of `HasSturmBound B W`. -/
@[scoped simp]
theorem hasSturmBound_iff {E D : Type*} [CommRing E] (B : ℕ) (W : Submodule E (ℕ → D → E)) :
    HasSturmBound B W ↔ ∀ f ∈ W, (∀ n ≤ B, ∀ γ : D, f n γ = 0) → f = 0 := by
  rw [HasSturmBound, Submodule.eq_bot_iff]
  refine ⟨fun h f hfW hvan ↦ ?_, fun h x hx ↦ ?_⟩
  · have hker : (⟨f, hfW⟩ : W) ∈ LinearMap.ker ((qTruncMap E D B).domRestrict W) :=
      LinearMap.mem_ker.mpr (funext fun n ↦ funext fun γ ↦ hvan n.val (Nat.lt_succ_iff.mp n.isLt) γ)
    exact congrArg Subtype.val (h ⟨f, hfW⟩ hker)
  · rw [LinearMap.mem_ker] at hx
    ext n γ
    have hzero : x.1 = 0 :=
      h x.1 x.2 fun m hm δ ↦ congrFun (congrFun hx ⟨m, Nat.lt_succ_of_le hm⟩) δ
    rw [hzero]
    rfl
/-- Monotonicity of `HasSturmBound B` under submodule inclusion `W₁ ≤ W₂`. -/
theorem hasSturmBound_mono {E D : Type*} [CommRing E] {B : ℕ}
    {W₁ W₂ : Submodule E (ℕ → D → E)} (hSub : W₁ ≤ W₂) (hSturm : HasSturmBound B W₂) :
    HasSturmBound B W₁ := by
  rw [hasSturmBound_iff] at hSturm ⊢
  exact fun f hf₁ hvan ↦ hSturm f (hSub hf₁) hvan
/-- Every `E`-subspace `W` with a finite Sturm bound over finite `D` is finite-dimensional. -/
theorem finiteDimensional_of_sturm {E D : Type*} [Field E] [Finite D] {B : ℕ}
    {W : Submodule E (ℕ → D → E)} (hSturm : HasSturmBound B W) : Module.Finite E W := by
  cases nonempty_fintype D
  exact FiniteDimensional.of_injective ((qTruncMap E D B).domRestrict W)
    (LinearMap.ker_eq_bot.mp hSturm)
/-- Sturm dimension bound `Module.finrank E W ≤ (B + 1) * Fintype.card D`. -/
theorem finrank_le_of_hasSturmBound {E D : Type*} [Field E] [Fintype D] {B : ℕ}
    {W : Submodule E (ℕ → D → E)} (hSturm : HasSturmBound B W) :
    Module.finrank E W ≤ (B + 1) * Fintype.card D := by
  classical
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hSturm)
  have hcod : Module.finrank E (Fin (B + 1) → D → E) = (B + 1) * Fintype.card D := by
    rw [Module.finrank_pi_fintype E]
    simp [Module.finrank_pi E]
  rwa [hcod] at hle
private def cuspTrunc (E D : Type*) [Semiring E] (B : ℕ) : (ℕ → D → E) →ₗ[E] (Fin B → D → E) :=
  ⟨⟨fun f i γ ↦ f (i.val + 1) γ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Refined cusp Sturm dimension bound `Module.finrank E W ≤ B * Fintype.card D`. -/
theorem finrank_cusp_le_of_sturm {E D : Type*} [Field E] [Fintype D] {B : ℕ}
    {W : Submodule E (ℕ → D → E)} (hSturm : HasSturmBound B W)
    (hCusp : ∀ f ∈ W, IsCuspSeries f) : Module.finrank E W ≤ B * Fintype.card D := by
  classical
  have hinj : Function.Injective ((cuspTrunc E D B).domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    ext n γ
    have hx0 : x.1 = 0 := by
      rw [hasSturmBound_iff] at hSturm
      refine hSturm x.1 x.2 fun m hm δ ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact congrFun (hCusp x.1 x.2) δ
      · have hpt := congrFun (congrFun hx ⟨m - 1, by omega⟩) δ
        change x.1 ((m - 1) + 1) δ = 0 at hpt
        rwa [Nat.sub_add_cancel hmpos] at hpt
    rw [hx0]
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hcod : Module.finrank E (Fin B → D → E) = B * Fintype.card D := by
    rw [Module.finrank_pi_fintype E]
    simp [Module.finrank_pi E]
  rwa [hcod] at hle

end SturmTruncation

/-! ### Section 5: McGraw's Theorem 4.1 — Galois Pivot Descent and Pairing Equivalence -/

section RationalDescent

/-- Coefficient scalar-extension linear map `(ℕ → D → K) →ₗ[K] (ℕ → D → E)`. -/
def extendQSeries (K E D : Type*) [CommSemiring K] [CommSemiring E] [Algebra K E] :
    (ℕ → D → K) →ₗ[K] (ℕ → D → E) where
  toFun f n γ := algebraMap K E (f n γ)
  map_add' f g := funext fun n ↦ funext fun γ ↦ map_add (algebraMap K E) (f n γ) (g n γ)
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ by simp [Algebra.smul_def]
@[scoped simp]
private theorem extendQSeries_apply (K E D : Type*) [CommSemiring K] [CommSemiring E]
    [Algebra K E] (f : ℕ → D → K) (n : ℕ) (γ : D) :
    extendQSeries K E D f n γ = algebraMap K E (f n γ) := rfl
/-- Injectivity of `extendQSeries K E D` and preservation of `IsCuspSeries` for fields `K →+* E`. -/
theorem extendQSeries_injective (K E D : Type*) [Field K] [Field E] [Algebra K E] :
    Function.Injective (extendQSeries K E D) ∧
    ∀ (f : ℕ → D → K), IsCuspSeries (extendQSeries K E D f) ↔ IsCuspSeries f :=
  ⟨fun _ _ hfg ↦ funext fun n ↦ funext fun γ ↦
      RingHom.injective (algebraMap K E) (congrFun (congrFun hfg n) γ),
    fun _ ↦ by
      simp only [IsCuspSeries, funext_iff, extendQSeries_apply, Pi.zero_apply, map_eq_zero]⟩
/-- Scalar extension commutes with `q`-truncation at every bound `B`. -/
@[scoped simp]
theorem qTruncMap_extendQSeries (K E D : Type*) [CommSemiring K] [CommSemiring E] [Algebra K E]
    (B : ℕ) (f : ℕ → D → K) (n : Fin (B + 1)) (γ : D) :
    qTruncMap E D B (extendQSeries K E D f) n γ = algebraMap K E (qTruncMap K D B f n γ) := rfl
/-- The `K`-rational subspace `W(K) ≤ (ℕ → D → K)` of series whose extension to `E` lies in `W`. -/
def rationalPreimage (K : Type*) {E D : Type*} [CommSemiring K] [CommSemiring E] [Algebra K E]
    (W : Submodule E (ℕ → D → E)) : Submodule K (ℕ → D → K) :=
  Submodule.comap (extendQSeries K E D) (W.restrictScalars K)
@[scoped simp]
private theorem mem_rationalPreimage_iff {K E D : Type*} [CommSemiring K] [CommSemiring E]
    [Algebra K E] {W : Submodule E (ℕ → D → E)} {f : ℕ → D → K} :
    f ∈ rationalPreimage K W ↔ extendQSeries K E D f ∈ W := Iff.rfl
/-- Coefficientwise action `(autActSeries σ f) n γ = σ (f n γ)` of `σ : E ≃ₐ[K] E`. -/
def autActSeries {K E D : Type*} [CommSemiring K] [CommSemiring E] [Algebra K E]
    (σ : E ≃ₐ[K] E) (f : ℕ → D → E) : ℕ → D → E := fun n γ ↦ σ (f n γ)
/-- Every `K`-rational series in the image of `extendQSeries K E D` is fixed by `autActSeries σ`. -/
@[scoped simp]
theorem autActSeries_extendQSeries {K E D : Type*} [CommSemiring K] [CommSemiring E]
    [Algebra K E] (σ : E ≃ₐ[K] E) (g : ℕ → D → K) :
    autActSeries σ (extendQSeries K E D g) = extendQSeries K E D g :=
  funext fun n ↦ funext fun γ ↦ σ.commutes (g n γ)
private theorem subtype_span_top {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} {v : ι → S}
    (hSpan : Submodule.span R (Set.range (fun i ↦ (v i).1)) = S) :
    ⊤ ≤ Submodule.span R (Set.range v) := by
  intro x _
  have hx : x.1 ∈ Submodule.map S.subtype (Submodule.span R (Set.range v)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hSpan.symm ▸ x.2
  obtain ⟨y, hy, hyx⟩ := hx
  exact (Subtype.ext hyx) ▸ hy

section FieldDescent

variable {K E D : Type*} [Field K] [Field E] [Algebra K E]

/-- Fixed-field coefficient descent for `Γ`-invariant series `f ∈ W`. -/
theorem exists_rational_of_aut_fixed {Γ : Set (E ≃ₐ[K] E)}
    (hFix : ∀ x : E, (∀ σ ∈ Γ, σ x = x) → ∃ c : K, algebraMap K E c = x)
    {W : Submodule E (ℕ → D → E)} {f : ℕ → D → E} (hfW : f ∈ W)
    (hfFix : ∀ σ ∈ Γ, autActSeries σ f = f) :
    ∃ g ∈ rationalPreimage K W, extendQSeries K E D g = f := by
  have hpt : ∀ (n : ℕ) (γ : D), ∃ c : K, algebraMap K E c = f n γ := fun n γ ↦
    hFix (f n γ) fun σ hσ ↦ congrFun (congrFun (hfFix σ hσ) n) γ
  let g : ℕ → D → K := fun n γ ↦ Classical.choose (hpt n γ)
  have hg_eq : extendQSeries K E D g = f := funext fun n ↦ funext fun γ ↦
    Classical.choose_spec (hpt n γ)
  exact ⟨g, by rwa [mem_rationalPreimage_iff, hg_eq], hg_eq⟩
/-- Minimal-support pivot descent (McGraw 2003, Theorem 4.1, pivot step): every nonzero
`Γ`-stable `E`-subspace `W` with Sturm bound `B` over a fixed-field family `Γ` contains a
nonzero `K`-rational form `g ∈ rationalPreimage K W` normalized to `1` at a pivot `(n₀, γ₀)`. -/
theorem exists_nonzero_rational_of_sturm [Finite D] {B : ℕ}
    {W : Submodule E (ℕ → D → E)} (hSturm : HasSturmBound B W)
    {Γ : Set (E ≃ₐ[K] E)} (hStab : ∀ σ ∈ Γ, ∀ f ∈ W, autActSeries σ f ∈ W)
    (hFix : ∀ x : E, (∀ σ ∈ Γ, σ x = x) → ∃ c : K, algebraMap K E c = x)
    (hNonzero : ∃ f ∈ W, f ≠ 0) :
    ∃ g ∈ rationalPreimage K W, g ≠ 0 ∧ ∃ n ≤ B, ∃ γ : D, g n γ = 1 := by
  classical
  cases nonempty_fintype D
  let supp : (ℕ → D → E) → Finset (Fin (B + 1) × D) :=
    fun f ↦ Finset.univ.filter (fun p ↦ f p.1.val p.2 ≠ 0)
  have hsupp_ne : ∀ f ∈ W, f ≠ 0 → (supp f).Nonempty := fun f hfW hfne ↦
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hfne <| (hasSturmBound_iff B W).mp hSturm f hfW
      fun n hn γ ↦ by
        by_contra hne
        have hmem : (⟨n, Nat.lt_succ_of_le hn⟩, γ) ∈ supp f := by simp [supp, hne]
        exact Finset.notMem_empty _ (hemp ▸ hmem)
  obtain ⟨w₀, hw₀W, hw₀ne⟩ := hNonzero
  have hP : ∃ k, ∃ f ∈ W, f ≠ 0 ∧ (supp f).card = k := ⟨(supp w₀).card, w₀, hw₀W, hw₀ne, rfl⟩
  obtain ⟨f, hfW, hfne, hfcard⟩ := Nat.find_spec hP
  obtain ⟨p₀, hp₀⟩ := hsupp_ne f hfW hfne
  have hc₀ : f p₀.1.val p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀).2
  let f₁ : ℕ → D → E := (f p₀.1.val p₀.2)⁻¹ • f
  have hf₁W : f₁ ∈ W := Submodule.smul_mem W _ hfW
  have hf₁_piv : f₁ p₀.1.val p₀.2 = 1 := inv_mul_cancel₀ hc₀
  have hsupp_f₁ : supp f₁ = supp f := by
    ext p
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, f₁, Pi.smul_apply,
      smul_eq_mul, ne_eq, mul_eq_zero, inv_eq_zero, hc₀, false_or]
  have hf₁_fixed : ∀ σ ∈ Γ, autActSeries σ f₁ = f₁ := fun σ hσ ↦ by
    let d : ℕ → D → E := autActSeries σ f₁ - f₁
    have hdW : d ∈ W := Submodule.sub_mem W (hStab σ hσ f₁ hf₁W) hf₁W
    have hd_sub : supp d ⊆ (supp f₁).erase p₀ := fun p hp ↦ by
      have hdp : σ (f₁ p.1.val p.2) - f₁ p.1.val p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩
      · subst heq
        exact hdp (by rw [hf₁_piv, map_one, sub_self])
      · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun hz ↦ hdp (by rw [hz, map_zero, sub_self])
    have hlt : (supp d).card < Nat.find hP :=
      lt_of_le_of_lt (Finset.card_le_card hd_sub)
        (by rw [← hfcard, ← hsupp_f₁]
            exact Finset.card_erase_lt_of_mem (hsupp_f₁.symm ▸ hp₀))
    have hd_zero : d = 0 := by
      by_contra hd_ne
      exact Nat.find_min hP hlt ⟨d, hdW, hd_ne, rfl⟩
    exact sub_eq_zero.mp hd_zero
  obtain ⟨g, hgW, hg_ext⟩ := exists_rational_of_aut_fixed hFix hf₁W hf₁_fixed
  have hg_piv : g p₀.1.val p₀.2 = 1 :=
    RingHom.injective (algebraMap K E)
      (by rw [map_one, ← extendQSeries_apply K E D g, hg_ext, hf₁_piv])
  have hg_ne : g ≠ 0 := fun hgz ↦ one_ne_zero (hg_piv ▸ (by simp [hgz] : g p₀.1.val p₀.2 = 0))
  exact ⟨g, hgW, hg_ne, p₀.1.val, Nat.lt_succ_iff.mp p₀.1.isLt, p₀.2, hg_piv⟩
private theorem rational_basis_induction [Finite D] {B : ℕ} {Γ : Set (E ≃ₐ[K] E)}
    (hFix : ∀ x : E, (∀ σ ∈ Γ, σ x = x) → ∃ c : K, algebraMap K E c = x) :
    ∀ (d : ℕ) (W : Submodule E (ℕ → D → E)),
      Module.finrank E W = d → HasSturmBound B W →
      (∀ σ ∈ Γ, ∀ f ∈ W, autActSeries σ f ∈ W) →
      ∃ b : Fin d → (ℕ → D → K),
        (∀ i, b i ∈ rationalPreimage K W) ∧
        LinearIndependent E (fun i ↦ extendQSeries K E D (b i)) ∧
        Submodule.span E (Set.range (fun i ↦ extendQSeries K E D (b i))) = W ∧
        Submodule.span K (Set.range b) = rationalPreimage K W := by
  intro d
  refine Nat.strongRecOn d fun n ih W hdim hSturm hStab ↦ ?_
  have hFin : Module.Finite E W := finiteDimensional_of_sturm hSturm
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
    refine ⟨fun i ↦ False.elim (Nat.not_lt_zero i.val i.isLt),
      fun i ↦ False.elim (Nat.not_lt_zero i.val i.isLt), linearIndependent_empty_type, ?_, ?_⟩
    · rw [Set.range_eq_empty, Submodule.span_empty, hWbot]
    · rw [Set.range_eq_empty, Submodule.span_empty, eq_comm, Submodule.eq_bot_iff]
      intro g hg
      rw [mem_rationalPreimage_iff, hWbot, Submodule.mem_bot] at hg
      exact (extendQSeries_injective K E D).1 (by simpa using hg)
  · have hWne : W ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim
      omega
    have hex : ∃ f₀ ∈ W, f₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hWne ((Submodule.eq_bot_iff W).mpr hall)
    obtain ⟨g₁, hg₁W, _, n₀, _, γ₀, hg₁_piv⟩ :=
      exists_nonzero_rational_of_sturm hSturm hStab hFix hex
    let u₁ : ℕ → D → E := extendQSeries K E D g₁
    have hu₁W : u₁ ∈ W := hg₁W
    have hu₁_piv : u₁ n₀ γ₀ = 1 := by simp [u₁, hg₁_piv]
    let evalAt : (ℕ → D → E) →ₗ[E] E := ⟨⟨fun f ↦ f n₀ γ₀, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let W' : Submodule E (ℕ → D → E) := W ⊓ LinearMap.ker evalAt
    have hu₁_not : u₁ ∉ W' := fun hmem ↦ by
      have h0 : u₁ n₀ γ₀ = 0 := hmem.2
      exact one_ne_zero (hu₁_piv.symm.trans h0)
    let S : Submodule E W := W'.comap W.subtype
    let equivW' : W' ≃ₗ[E] S :=
      ⟨⟨⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hS_ne_top : S ≠ ⊤ := fun htop ↦ hu₁_not (htop ▸ Submodule.mem_top : (⟨u₁, hu₁W⟩ : W) ∈ S)
    have hdim_lt : Module.finrank E W' < n := by
      rw [← hdim, equivW'.finrank_eq]
      exact Submodule.finrank_lt hS_ne_top
    have hStab' : ∀ σ ∈ Γ, ∀ f ∈ W', autActSeries σ f ∈ W' := fun σ hσ f hf ↦
      ⟨hStab σ hσ f hf.1, by
        have hf0 : f n₀ γ₀ = 0 := hf.2
        change σ (f n₀ γ₀) = 0
        rw [hf0, map_zero]⟩
    set d' := Module.finrank E W'
    obtain ⟨b', hb'W, hb'LI, hb'SpanE, hb'SpanK⟩ :=
      ih d' hdim_lt W' rfl (hasSturmBound_mono inf_le_left hSturm) hStab'
    let b₀ : Fin (d' + 1) → (ℕ → D → K) := Fin.cons g₁ b'
    have hb₀W : ∀ i, b₀ i ∈ rationalPreimage K W :=
      Fin.cases hg₁W fun j ↦ (inf_le_left : W' ≤ W) (hb'W j)
    have hb₀LI : LinearIndependent E (fun i ↦ extendQSeries K E D (b₀ i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have heval : c 0 * u₁ n₀ γ₀ +
          ∑ j : Fin d', c j.succ * extendQSeries K E D (b' j) n₀ γ₀ = 0 := by
        have hpt := congrFun (congrFun hc n₀) γ₀
        simp only [b₀, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
        exact hpt
      have hsum0 : (∑ j : Fin d', c j.succ * extendQSeries K E D (b' j) n₀ γ₀) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj0 : extendQSeries K E D (b' j) n₀ γ₀ = 0 := (hb'W j).2
          rw [hj0, mul_zero]
      rw [hu₁_piv, mul_one, hsum0, add_zero] at heval
      rw [heval, zero_smul, zero_add] at hc
      exact Fin.cases heval (Fintype.linearIndependent_iff.mp hb'LI _ hc)
    have hb₀SpanE : Submodule.span E (Set.range (fun i ↦ extendQSeries K E D (b₀ i))) = W := by
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hb₀W i) fun f hfW ↦ ?_
      have hf' : f - (f n₀ γ₀) • u₁ ∈ W' :=
        ⟨Submodule.sub_mem W hfW (Submodule.smul_mem W _ hu₁W), by
          change f n₀ γ₀ - (f n₀ γ₀) * (u₁ n₀ γ₀) = 0
          rw [hu₁_piv, mul_one, sub_self]⟩
      rw [← hb'SpanE] at hf'
      have hsubE := Submodule.span_mono (R := E)
        (show Set.range (fun j ↦ extendQSeries K E D (b' j)) ⊆
            Set.range (fun i ↦ extendQSeries K E D (b₀ i)) from fun _ ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩)
      rw [show f = (f - (f n₀ γ₀) • u₁) + (f n₀ γ₀) • u₁ from (sub_add_cancel _ _).symm]
      exact Submodule.add_mem _ (hsubE hf')
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    have hb₀SpanK : Submodule.span K (Set.range b₀) = rationalPreimage K W := by
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hb₀W i) fun h hhW ↦ ?_
      have hh' : h - (h n₀ γ₀) • g₁ ∈ rationalPreimage K W' := by
        rw [mem_rationalPreimage_iff, map_sub, map_smul]
        refine ⟨Submodule.sub_mem W hhW
          (Submodule.smul_mem (W.restrictScalars K) (h n₀ γ₀) hu₁W), ?_⟩
        change algebraMap K E (h n₀ γ₀) - (h n₀ γ₀) • u₁ n₀ γ₀ = 0
        rw [Algebra.smul_def, hu₁_piv, mul_one, sub_self]
      rw [← hb'SpanK] at hh'
      have hsubK := Submodule.span_mono (R := K)
        (show Set.range b' ⊆ Set.range b₀ from fun _ ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩)
      rw [show h = (h - (h n₀ γ₀) • g₁) + (h n₀ γ₀) • g₁ from (sub_add_cancel _ _).symm]
      exact Submodule.add_mem _ (hsubK hh')
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    let vW : Fin (d' + 1) → W := fun i ↦ ⟨extendQSeries K E D (b₀ i), hb₀W i⟩
    have hvW_li : LinearIndependent E vW := Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp hb₀LI c (by simpa [vW] using congrArg Subtype.val hc)
    let basW : Module.Basis (Fin (d' + 1)) E W :=
      Module.Basis.mk hvW_li (subtype_span_top hb₀SpanE)
    have hn_eq : d' + 1 = n := by rw [← hdim, Module.finrank_eq_card_basis basW, Fintype.card_fin]
    subst hn_eq
    exact ⟨b₀, hb₀W, hb₀LI, hb₀SpanE, hb₀SpanK⟩
/-- **McGraw's Rationality Descent Theorem (Spanning Form, McGraw 2003, Theorem 4.1)**: if `W`
satisfies `HasSturmBound B W` and is stable under `Γ` with fixed field `K`, then `W` is spanned
over `E` by `extendQSeries K E D '' (rationalPreimage K W)`. -/
theorem mcgraw_rational_span_eq [Finite D] {B : ℕ} {W : Submodule E (ℕ → D → E)}
    (hSturm : HasSturmBound B W) {Γ : Set (E ≃ₐ[K] E)}
    (hStab : ∀ σ ∈ Γ, ∀ f ∈ W, autActSeries σ f ∈ W)
    (hFix : ∀ x : E, (∀ σ ∈ Γ, σ x = x) → ∃ c : K, algebraMap K E c = x) :
    Submodule.span E (extendQSeries K E D '' (rationalPreimage K W : Set (ℕ → D → K))) = W := by
  obtain ⟨b, hbW, _, hbSpanE, _⟩ :=
    rational_basis_induction hFix (Module.finrank E W) W rfl hSturm hStab
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hg, h⟩ ↦ h ▸ hg)
    (le_trans (le_of_eq hbSpanE.symm) (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨b i, hbW i, hi⟩))
/-- **McGraw's Rational Basis Existence Theorem (McGraw 2003, Theorem 4.1)**: `W` admits an
explicit `Fin (Module.finrank E W)`-indexed `E`-basis of `K`-rational `q`-series. -/
theorem mcgraw_exists_rational_basis [Finite D] {B : ℕ} {W : Submodule E (ℕ → D → E)}
    (hSturm : HasSturmBound B W) {Γ : Set (E ≃ₐ[K] E)}
    (hStab : ∀ σ ∈ Γ, ∀ f ∈ W, autActSeries σ f ∈ W)
    (hFix : ∀ x : E, (∀ σ ∈ Γ, σ x = x) → ∃ c : K, algebraMap K E c = x) :
    ∃ b : Fin (Module.finrank E W) → (ℕ → D → K),
      (∀ i, b i ∈ rationalPreimage K W) ∧
      LinearIndependent E (fun i ↦ extendQSeries K E D (b i)) ∧
      Submodule.span E (Set.range (fun i ↦ extendQSeries K E D (b i))) = W := by
  obtain ⟨b, hbW, hbLI, hbSpanE, _⟩ :=
    rational_basis_induction hFix (Module.finrank E W) W rfl hSturm hStab
  exact ⟨b, hbW, hbLI, hbSpanE⟩
/-- Dimension invariance under Galois descent: `finrank K (rationalPreimage K W) = finrank E W`. -/
theorem finrank_rationalPreimage_eq [Finite D] {B : ℕ} {W : Submodule E (ℕ → D → E)}
    (hSturm : HasSturmBound B W) {Γ : Set (E ≃ₐ[K] E)}
    (hStab : ∀ σ ∈ Γ, ∀ f ∈ W, autActSeries σ f ∈ W)
    (hFix : ∀ x : E, (∀ σ ∈ Γ, σ x = x) → ∃ c : K, algebraMap K E c = x) :
    Module.finrank K (rationalPreimage K W) = Module.finrank E W := by
  set d := Module.finrank E W
  obtain ⟨b, hbW, hbLI, _, hbSpanK⟩ := rational_basis_induction hFix d W rfl hSturm hStab
  let vK : Fin d → rationalPreimage K W := fun i ↦ ⟨b i, hbW i⟩
  have hvK_li : LinearIndependent K vK := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hc_val : ∑ i, c i • b i = 0 := by simpa [vK] using congrArg Subtype.val hc
    have hc_ext : ∑ i, (algebraMap K E (c i)) • extendQSeries K E D (b i) = 0 := by
      have hmap := congrArg (extendQSeries K E D) hc_val
      rw [map_sum, map_zero] at hmap
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmap
      ext n γ
      simp [Algebra.smul_def]
    have hall := Fintype.linearIndependent_iff.mp hbLI (fun i ↦ algebraMap K E (c i)) hc_ext
    exact fun i ↦ (map_eq_zero (algebraMap K E)).mp (hall i)
  let basK : Module.Basis (Fin d) K (rationalPreimage K W) :=
    Module.Basis.mk hvK_li (subtype_span_top hbSpanK)
  rw [Module.finrank_eq_card_basis basK, Fintype.card_fin]

end FieldDescent

/-- Finite Fourier-coefficient pairing functional `f ↦ ∑ n : Fin (M + 1), ∑ γ : D, c n γ * f n γ`.
-/
def coeffPairMap (R D : Type*) [CommSemiring R] [Fintype D] {M : ℕ}
    (c : Fin (M + 1) → D → R) : (ℕ → D → R) →ₗ[R] R where
  toFun f := ∑ n : Fin (M + 1), ∑ γ : D, c n γ * f n.val γ
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Algebraic Pairing Equivalence (Linear Functional Form)**: an `E`-linear functional `Λ`
vanishes on `W = span_E (extendQSeries ∘ b)` iff it vanishes on each `K`-rational basis element. -/
theorem functional_zero_on_span_iff {K E D ι : Type*} [CommSemiring K] [CommSemiring E]
    [Algebra K E] {W : Submodule E (ℕ → D → E)} {b : ι → (ℕ → D → K)}
    (hSpan : Submodule.span E (Set.range (fun i ↦ extendQSeries K E D (b i))) = W)
    (Λ : (ℕ → D → E) →ₗ[E] E) :
    (∀ f ∈ W, Λ f = 0) ↔ ∀ i : ι, Λ (extendQSeries K E D (b i)) = 0 := by
  refine ⟨fun hAll i ↦ hAll _ (hSpan ▸ Submodule.subset_span ⟨i, rfl⟩), fun hBasis f hfW ↦ ?_⟩
  rw [← hSpan] at hfW
  refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ hBasis i) (map_zero Λ)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hfW
/-- Compatibility of `coeffPairMap` with scalar extension `extendQSeries`. -/
@[scoped simp]
theorem coeffPairMap_extendQSeries {K E D : Type*} [CommSemiring K] [CommSemiring E] [Algebra K E]
    [Fintype D] {M : ℕ} (c : Fin (M + 1) → D → K) (f : ℕ → D → K) :
    coeffPairMap E D (fun n γ ↦ algebraMap K E (c n γ)) (extendQSeries K E D f) =
      algebraMap K E (coeffPairMap K D c f) := by
  simp [coeffPairMap, map_sum, map_mul]
/-- **Borcherds–McGraw Principal-Part Pairing Equivalence**: when `W` is spanned over `E` by
`K`-rational forms `b`, a `K`-rational principal-part array `c` pairs to zero with all of `W`
over `E` if and only if `coeffPairMap K D c (b i) = 0` in `K` for every `i`. -/
theorem coeffPairMap_zero_on_span_iff {K E D ι : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype D] {M : ℕ} {W : Submodule E (ℕ → D → E)} {b : ι → (ℕ → D → K)}
    (hSpan : Submodule.span E (Set.range (fun i ↦ extendQSeries K E D (b i))) = W)
    (c : Fin (M + 1) → D → K) :
    (∀ f ∈ W, coeffPairMap E D (fun n γ ↦ algebraMap K E (c n γ)) f = 0) ↔
      ∀ (i : ι), coeffPairMap K D c (b i) = 0 := by
  rw [functional_zero_on_span_iff hSpan]
  exact forall_congr' fun i ↦ by rw [coeffPairMap_extendQSeries, map_eq_zero]

end RationalDescent

/-! ### Section 6: Ground Realizations and Hypothesis-Sharpness Counterexamples -/

section RealizationsAndSharpness

/-- Primality instance for `3`. -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩
/-- Primality instance for `5`. -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- Primality instance for `11`. -/
scoped instance instPrimeEleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩
/-- Primality instance for `13`. -/
scoped instance instPrimeThirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩
private theorem zmod_natCast_ne {N a b : ℕ} (hne : a % N ≠ b % N) :
    (a : ZMod N) ≠ (b : ZMod N) := fun heq ↦ by
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hne hv
private theorem zmod_natCast_eq {N a q b : ℕ} (h : a = N * q + b) :
    (a : ZMod N) = (b : ZMod N) := by
  rw [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
private theorem zmod_unit_mul {N a b q : ℕ} (h : a * b = N * q + 1) :
    (a : ZMod N) * (b : ZMod N) = 1 := by
  rw [← Nat.cast_mul, zmod_natCast_eq h, Nat.cast_one]
/-- Ground discriminant quadratic module on `ZMod 5` at level `5` (`q(x) = x²`, `b(x,y) = 2xy`). -/
def discModFive : DiscriminantQuadModule (ZMod 5) 5 :=
  ⟨fun x ↦ x ^ 2, fun x y ↦ 2 * x * y, by ring, fun _ ↦ by ring, fun _ _ ↦ by ring,
    fun _ _ ↦ by ring, fun _ _ _ ↦ by ring⟩
/-- Primitive `5`-th root of unity `4 ∈ (ZMod 11)ˣ` (`4 * 3 = 12 ≡ 1` and `4 ^ 5 = 1024 ≡ 1`). -/
def zetaMod11 : (ZMod 11)ˣ :=
  ⟨4, 3, by
    rw [show (4 : ZMod 11) * 3 = ((4 * 3 : ℕ) : ZMod 11) by norm_num,
      show 4 * 3 = 11 * 1 + 1 by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one], by
    rw [show (3 : ZMod 11) * 4 = ((3 * 4 : ℕ) : ZMod 11) by norm_num,
      show 3 * 4 = 11 * 1 + 1 by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one]⟩
/-- Distinguished group-algebra basis vector `e_1 ∈ DiscGroupAlg (ZMod 11) (ZMod 5)`. -/
def modFiveBasis : DiscGroupAlg (ZMod 11) (ZMod 5) := deltaBasis (ZMod 11) 1
/-- Nondegeneracy of `discModFive` and primitivity of `zetaMod11 = 4` in `ZMod 11`. -/
theorem modFive_nondeg_and_prim :
    IsNondegenerateDisc discModFive ∧ IsPrimitiveRoot (zetaMod11 : ZMod 11) 5 := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h3 : 2 * x * 3 = 0 := hx 3
    have h6 : (2 : ZMod 5) * 3 = 1 := zmod_unit_mul (N := 5) (a := 2) (b := 3) (q := 1) (by omega)
    linear_combination (norm := ring_nf) h3 - x * h6
  · have hpow5 : (zetaMod11 : ZMod 11) ^ 5 = 1 := by
      change ((4 : ℕ) : ZMod 11) ^ 5 = 1
      rw [← Nat.cast_pow, zmod_natCast_eq (N := 11) (a := 4 ^ 5) (q := 93) (b := 1) (by omega),
        Nat.cast_one]
    refine (IsPrimitiveRoot.iff_def (zetaMod11 : ZMod 11) 5).mpr ⟨hpow5, fun l hl ↦ ?_⟩
    change ((4 : ℕ) : ZMod 11) ^ l = ((1 : ℕ) : ZMod 11) at hl
    have h4pow : ((4 : ℕ) : ZMod 11) ^ 5 = 1 := hpow5
    rw [← Nat.div_add_mod l 5, pow_add, pow_mul, h4pow, one_pow, one_mul, ← Nat.cast_pow] at hl
    have hlt : l % 5 < 5 := Nat.mod_lt l (by omega)
    interval_cases hrem : l % 5
    · exact Nat.dvd_of_mod_eq_zero hrem
    · exact absurd hl (zmod_natCast_ne (by omega))
    · exact absurd hl (zmod_natCast_ne (by omega))
    · exact absurd hl (zmod_natCast_ne (by omega))
    · exact absurd hl (zmod_natCast_ne (by omega))
/-- Closed ground verification of `T ^ 5 = id`, `S₀²(e_γ) = 5 • e_{-γ}`, and `(3 • S₀) ^ 4 = id`
for `discModFive` over `ZMod 11`. -/
theorem modFive_weil_relations :
    weilTransOp discModFive zetaMod11 ^ 5 = LinearMap.id ∧
    (∀ γ : ZMod 5, weilFourierOp discModFive zetaMod11
      (weilFourierOp discModFive zetaMod11 (deltaBasis (ZMod 11) γ)) =
        (5 : ZMod 11) • deltaBasis (ZMod 11) (-γ)) ∧
    weilNormOp discModFive zetaMod11 3 ^ 4 = LinearMap.id ∧ modFiveBasis 1 = 1 := by
  obtain ⟨hNondeg, hPrim⟩ := modFive_nondeg_and_prim
  have hζ5 : zetaMod11 ^ 5 = 1 :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val] using hPrim.pow_eq_one)
  have hω : (3 : ZMod 11) ^ 2 * (Fintype.card (ZMod 5) : ZMod 11) = 1 := by
    rw [ZMod.card 5]
    change ((3 ^ 2 * 5 : ℕ) : ZMod 11) = 1
    rw [zmod_natCast_eq (q := 4) (b := 1) (by omega), Nat.cast_one]
  refine ⟨weilTransOp_pow_level discModFive hζ5, fun γ ↦ ?_,
    weilNormOp_pow_four discModFive hNondeg hPrim hω, deltaBasis_same (ZMod 11) 1⟩
  simpa [ZMod.card 5] using weilFourierOp_sq_delta discModFive hNondeg hPrim γ
/-- Ground discriminant quadratic module on `ZMod 3` at level `3` (`q(x) = x²`, `b(x,y) = 2xy`). -/
def discModThree : DiscriminantQuadModule (ZMod 3) 3 :=
  ⟨fun x ↦ x ^ 2, fun x y ↦ 2 * x * y, by ring, fun _ ↦ by ring, fun _ _ ↦ by ring,
    fun _ _ ↦ by ring, fun _ _ _ ↦ by ring⟩
/-- Primitive `3`-rd root of unity `3 ∈ (ZMod 13)ˣ` (`3 * 9 = 27 ≡ 1` and `3 ^ 3 = 27 ≡ 1`). -/
def zetaMod13 : (ZMod 13)ˣ :=
  ⟨3, 9, by
    rw [show (3 : ZMod 13) * 9 = ((3 * 9 : ℕ) : ZMod 13) by norm_num,
      show 3 * 9 = 13 * 2 + 1 by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one], by
    rw [show (9 : ZMod 13) * 3 = ((9 * 3 : ℕ) : ZMod 13) by norm_num,
      show 9 * 3 = 13 * 2 + 1 by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one]⟩
/-- Distinguished group-algebra basis vector `e_1 ∈ DiscGroupAlg (ZMod 13) (ZMod 3)`. -/
def modThreeBasis : DiscGroupAlg (ZMod 13) (ZMod 3) := deltaBasis (ZMod 13) 1
/-- Nondegeneracy of `discModThree` and primitivity of `zetaMod13 = 3` in `ZMod 13`. -/
theorem modThree_nondeg_and_prim :
    IsNondegenerateDisc discModThree ∧ IsPrimitiveRoot (zetaMod13 : ZMod 13) 3 := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h2 : 2 * x * 2 = 0 := hx 2
    have h4 : (2 : ZMod 3) * 2 = 1 := zmod_unit_mul (N := 3) (a := 2) (b := 2) (q := 1) (by omega)
    linear_combination (norm := ring_nf) h2 - x * h4
  · have hpow3 : (zetaMod13 : ZMod 13) ^ 3 = 1 := by
      change ((3 : ℕ) : ZMod 13) ^ 3 = 1
      rw [← Nat.cast_pow, zmod_natCast_eq (N := 13) (a := 3 ^ 3) (q := 2) (b := 1) (by omega),
        Nat.cast_one]
    refine (IsPrimitiveRoot.iff_def (zetaMod13 : ZMod 13) 3).mpr ⟨hpow3, fun l hl ↦ ?_⟩
    change ((3 : ℕ) : ZMod 13) ^ l = ((1 : ℕ) : ZMod 13) at hl
    have h3pow : ((3 : ℕ) : ZMod 13) ^ 3 = 1 := hpow3
    rw [← Nat.div_add_mod l 3, pow_add, pow_mul, h3pow, one_pow, one_mul, ← Nat.cast_pow] at hl
    have hlt : l % 3 < 3 := Nat.mod_lt l (by omega)
    interval_cases hrem : l % 3
    · exact Nat.dvd_of_mod_eq_zero hrem
    · exact absurd hl (zmod_natCast_ne (by omega))
    · exact absurd hl (zmod_natCast_ne (by omega))
/-- Closed ground verification of `T ^ 3 = id`, `S₀²(e_γ) = 3 • e_{-γ}`, and `(3 • S₀) ^ 4 = id`
for `discModThree` over `ZMod 13`. -/
theorem modThree_weil_relations :
    weilTransOp discModThree zetaMod13 ^ 3 = LinearMap.id ∧
    (∀ γ : ZMod 3, weilFourierOp discModThree zetaMod13
      (weilFourierOp discModThree zetaMod13 (deltaBasis (ZMod 13) γ)) =
        (3 : ZMod 13) • deltaBasis (ZMod 13) (-γ)) ∧
    weilNormOp discModThree zetaMod13 3 ^ 4 = LinearMap.id ∧ modThreeBasis 1 = 1 := by
  obtain ⟨hNondeg, hPrim⟩ := modThree_nondeg_and_prim
  have hζ3 : zetaMod13 ^ 3 = 1 :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val] using hPrim.pow_eq_one)
  have hω : (3 : ZMod 13) ^ 2 * (Fintype.card (ZMod 3) : ZMod 13) = 1 := by
    rw [ZMod.card 3]
    change ((3 ^ 2 * 3 : ℕ) : ZMod 13) = 1
    rw [zmod_natCast_eq (q := 2) (b := 1) (by omega), Nat.cast_one]
  refine ⟨weilTransOp_pow_level discModThree hζ3, fun γ ↦ ?_,
    weilNormOp_pow_four discModThree hNondeg hPrim hω, deltaBasis_same (ZMod 13) 1⟩
  simpa [ZMod.card 3] using weilFourierOp_sq_delta discModThree hNondeg hPrim γ
/-- Constant formal `q`-series on `ZMod 5` over `ZMod 11` supported on `e_1`. -/
def modFiveSeries : VecQSeries (ZMod 11) (ZMod 5) := fun _ ↦ deltaBasis (ZMod 11) 1
/-- Constant formal `q`-series on `ZMod 3` over `ZMod 13` supported on `e_1`. -/
def modThreeSeries : VecQSeries (ZMod 13) (ZMod 3) := fun _ ↦ deltaBasis (ZMod 13) 1
/-- First real-rational Weil-symmetric cusp `q`-series on `ZMod 5` (`n = 1`, `γ = ±1`). -/
def cuspFormOne : ℕ → ZMod 5 → ℝ := fun n γ ↦ if n = 1 ∧ (γ = 1 ∨ γ = 4) then 1 else 0
/-- Second real-rational Weil-symmetric cusp `q`-series on `ZMod 5` (`n = 2`, `γ = ±2`). -/
def cuspFormTwo : ℕ → ZMod 5 → ℝ := fun n γ ↦ if n = 2 ∧ (γ = 2 ∨ γ = 3) then 1 else 0
/-- Two-dimensional complex cusp subspace on `ZMod 5` generated by `f₁ + i f₂` and `f₁ - i f₂`. -/
noncomputable def conjCuspSpan : Submodule ℂ (ℕ → ZMod 5 → ℂ) := Submodule.span ℂ
  {extendQSeries ℝ ℂ (ZMod 5) cuspFormOne + Complex.I • extendQSeries ℝ ℂ (ZMod 5) cuspFormTwo,
    extendQSeries ℝ ℂ (ZMod 5) cuspFormOne - Complex.I • extendQSeries ℝ ℂ (ZMod 5) cuspFormTwo}
/-- Verification of cusp vanishing for `cuspFormOne`/`cuspFormTwo` and ground `VecQSeries`. -/
theorem isCuspSeries_ground_forms :
    IsCuspSeries cuspFormOne ∧ IsCuspSeries cuspFormTwo ∧
    modFiveSeries 0 1 = 1 ∧ modThreeSeries 0 1 = 1 :=
  ⟨funext fun _ ↦ rfl, funext fun _ ↦ rfl, deltaBasis_same (ZMod 11) 1, deltaBasis_same (ZMod 13) 1⟩
/-- Equality of `conjCuspSpan` with the `ℂ`-span of `![cuspFormOne, cuspFormTwo]`. -/
theorem conjCuspSpan_eq_real_span :
    Submodule.span ℂ (Set.range fun i ↦
      extendQSeries ℝ ℂ (ZMod 5) (![cuspFormOne, cuspFormTwo] i)) = conjCuspSpan := by
  set e₁ := extendQSeries ℝ ℂ (ZMod 5) cuspFormOne
  set e₂ := extendQSeries ℝ ℂ (ZMod 5) cuspFormTwo
  have hmem₁ : e₁ + Complex.I • e₂ ∈ conjCuspSpan := Submodule.subset_span (by simp [e₁, e₂])
  have hmem₂ : e₁ - Complex.I • e₂ ∈ conjCuspSpan := Submodule.subset_span (by simp [e₁, e₂])
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · have hsum : (2⁻¹ : ℂ) • ((e₁ + Complex.I • e₂) + (e₁ - Complex.I • e₂)) = e₁ :=
        funext fun n ↦ funext fun γ ↦ by
          simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
          ring
      change e₁ ∈ conjCuspSpan
      exact hsum ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ hmem₁ hmem₂)
    · have hIdiff : (-(2⁻¹ * Complex.I) : ℂ) • ((e₁ + Complex.I • e₂) - (e₁ - Complex.I • e₂)) =
          e₂ := funext fun n ↦ funext fun γ ↦ by
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        linear_combination (norm := ring_nf) -e₂ n γ * Complex.I_sq
      change e₂ ∈ conjCuspSpan
      exact hIdiff ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ hmem₁ hmem₂)
  · intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf₂
    · exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Set.mem_singleton_iff.mp hf₂]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
/-- Verification that `conjCuspSpan` satisfies Sturm truncation bound `B = 2`. -/
theorem hasSturmBound_conjCuspSpan : HasSturmBound 2 conjCuspSpan := by
  have h21_ne : (2 : ZMod 5) ≠ 1 := zmod_natCast_ne (a := 2) (b := 1) (by omega)
  have h24_ne : (2 : ZMod 5) ≠ 4 := zmod_natCast_ne (a := 2) (b := 4) (by omega)
  rw [hasSturmBound_iff]
  intro f hf hvan
  rw [← conjCuspSpan_eq_real_span, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨a, rfl⟩ := hf
  have h1 := hvan 1 (by omega) 1
  have h2 := hvan 2 (by omega) 2
  rw [Fin.sum_univ_two] at h1 h2 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    extendQSeries_apply, cuspFormOne, cuspFormTwo, smul_eq_mul] at h1 h2
  have ha0 : a 0 = 0 := by simpa using h1
  have ha1 : a 1 = 0 := by simpa [h21_ne, h24_ne] using h2
  rw [ha0, ha1, zero_smul, zero_smul, add_zero]
/-- Closed ground verification of McGraw rational spanning and dimension `2` on `conjCuspSpan`. -/
theorem conjCuspSpan_mcgraw_realization :
    Submodule.span ℂ (extendQSeries ℝ ℂ (ZMod 5) '' SetLike.coe (rationalPreimage ℝ conjCuspSpan)) =
      conjCuspSpan ∧
    Module.finrank ℂ conjCuspSpan = 2 := by
  have h21_ne : (2 : ZMod 5) ≠ 1 := zmod_natCast_ne (a := 2) (b := 1) (by omega)
  have h24_ne : (2 : ZMod 5) ≠ 4 := zmod_natCast_ne (a := 2) (b := 4) (by omega)
  have hLI : LinearIndependent ℂ
      (fun i : Fin 2 ↦ extendQSeries ℝ ℂ (ZMod 5) (![cuspFormOne, cuspFormTwo] i)) :=
    Fintype.linearIndependent_iff.mpr fun a ha ↦ by
      have h1 := congrFun (congrFun ha 1) 1
      have h2 := congrFun (congrFun ha 2) 2
      rw [Fin.sum_univ_two] at h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
        extendQSeries_apply, cuspFormOne, cuspFormTwo, smul_eq_mul, Pi.zero_apply] at h1 h2
      have ha0 : a 0 = 0 := by simpa using h1
      have ha1 : a 1 = 0 := by simpa [h21_ne, h24_ne] using h2
      exact Fin.cases ha0
        (fun j ↦ Fin.cases ha1 (fun k ↦ False.elim (Nat.not_lt_zero k.val k.isLt)) j)
  have hStab : ∀ σ ∈ ({AlgEquiv.refl, Complex.conjAe} : Set (ℂ ≃ₐ[ℝ] ℂ)),
      ∀ f ∈ conjCuspSpan, autActSeries σ f ∈ conjCuspSpan := fun σ hσ f hf ↦ by
    rcases Set.mem_insert_iff.mp hσ with rfl | hconj
    · exact hf
    · rw [Set.mem_singleton_iff.mp hconj]
      rw [← conjCuspSpan_eq_real_span, Submodule.mem_span_range_iff_exists_fun] at hf ⊢
      obtain ⟨a, rfl⟩ := hf
      refine ⟨fun i ↦ Complex.conjAe (a i), funext fun n ↦ funext fun γ ↦ ?_⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, autActSeries,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, extendQSeries_apply,
        AlgEquiv.commutes]
  have hFix : ∀ z : ℂ, (∀ σ ∈ ({AlgEquiv.refl, Complex.conjAe} : Set (ℂ ≃ₐ[ℝ] ℂ)), σ z = z) →
      ∃ r : ℝ, algebraMap ℝ ℂ r = z := fun z hz ↦ by
    have him_neg : -z.im = z.im := congrArg Complex.im (hz Complex.conjAe (by simp))
    exact ⟨z.re, Complex.ext rfl (by linarith : (0 : ℝ) = z.im)⟩
  have hDim : Module.finrank ℂ conjCuspSpan = 2 := by
    rw [← conjCuspSpan_eq_real_span, finrank_span_eq_card hLI, Fintype.card_fin]
  exact ⟨mcgraw_rational_span_eq hasSturmBound_conjCuspSpan hStab hFix, hDim⟩
/-- Principal-part pairing equivalence on `conjCuspSpan` against `![cuspFormOne, cuspFormTwo]`. -/
theorem conjCuspSpan_coeffPair_iff (c : Fin 3 → ZMod 5 → ℝ) :
    (∀ f ∈ conjCuspSpan, coeffPairMap ℂ (ZMod 5) (fun n γ ↦ algebraMap ℝ ℂ (c n γ)) f = 0) ↔
      ∀ i, coeffPairMap ℝ (ZMod 5) c (![cuspFormOne, cuspFormTwo] i) = 0 :=
  coeffPairMap_zero_on_span_iff conjCuspSpan_eq_real_span c
/-- Degenerate quadratic module on `ZMod 4` at level `4` with `q(x) = x²` and `b(x, y) = 2xy`. -/
def degModFour : DiscriminantQuadModule (ZMod 4) 4 :=
  ⟨fun x ↦ x ^ 2, fun x y ↦ 2 * x * y, by ring, fun _ ↦ by ring, fun _ _ ↦ by ring,
    fun _ _ ↦ by ring, fun _ _ _ ↦ by ring⟩
/-- Primitive `4`-th root of unity `2 ∈ (ZMod 5)ˣ` (`2 * 3 = 6 ≡ 1` and `2 ^ 4 = 16 ≡ 1`). -/
def zetaMod5 : (ZMod 5)ˣ :=
  ⟨2, 3, by
    rw [show (2 : ZMod 5) * 3 = ((2 * 3 : ℕ) : ZMod 5) by norm_num,
      show 2 * 3 = 5 * 1 + 1 by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one], by
    rw [show (3 : ZMod 5) * 2 = ((3 * 2 : ℕ) : ZMod 5) by norm_num,
      show 3 * 2 = 5 * 1 + 1 by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one]⟩
/-- Order-`4` translation identity `weilTransOp degModFour zetaMod5 ^ 4 = id` on `degModFour`. -/
theorem degModFour_trans_order :
    weilTransOp degModFour zetaMod5 ^ 4 = LinearMap.id ∧ degModFour.bilinVal 1 1 = 2 := by
  refine ⟨weilTransOp_pow_level degModFour (Units.ext ?_), rfl⟩
  change ((2 : ℕ) : ZMod 5) ^ 4 = 1
  rw [← Nat.cast_pow, zmod_natCast_eq (N := 5) (a := 2 ^ 4) (q := 3) (b := 1) (by omega),
    Nat.cast_one]
/-- **Sharpness Counterexample S1 (Degenerate Bilinear Kernel)**: `degModFour` has `b(1, 1) ≠ 0`,
yet fails `IsNondegenerateDisc` and fails injectivity of `weilFourierOp`. -/
theorem sharpness_degenerate_modFour :
    degModFour.bilinVal 1 1 ≠ 0 ∧ ¬ IsNondegenerateDisc degModFour ∧
    ¬ Function.Injective (weilFourierOp degModFour zetaMod5) := by
  have h2_ne_0 : (2 : ZMod 4) ≠ 0 := zmod_natCast_ne (a := 2) (b := 0) (by omega)
  have hrad : ∀ δ : ZMod 4, degModFour.bilinVal 2 δ = 0 := fun δ ↦ by
    change (2 * 2 * δ : ZMod 4) = 0
    rw [show (2 * 2 * δ : ZMod 4) = ((4 : ℕ) : ZMod 4) * δ by ring, ZMod.natCast_self 4, zero_mul]
  refine ⟨by simpa [degModFour] using h2_ne_0,
    fun hNondeg ↦ h2_ne_0 (hNondeg 2 hrad), fun hinj ↦ ?_⟩
  have heq_img : weilFourierOp degModFour zetaMod5 (deltaBasis (ZMod 5) 2) =
      weilFourierOp degModFour zetaMod5 (deltaBasis (ZMod 5) 0) := funext fun δ ↦ by
    rw [weilFourierOp_apply, weilFourierOp_apply]
    simp only [deltaBasis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, bilinVal_zero_left, hrad δ, neg_zero, ZMod.val_zero, pow_zero]
  have hpt := congrFun (hinj heq_img) 2
  simp only [deltaBasis_same, deltaBasis_apply, h2_ne_0, ↓reduceIte] at hpt
  exact one_ne_zero hpt
/-- **Sharpness Counterexample S2 (Under-Truncated Sturm Bound `B = 0` on Cusp Forms)**:
`conjCuspSpan` consists of cusp forms and is nonzero, so `HasSturmBound 0 conjCuspSpan` fails. -/
theorem sharpness_undertruncated_cusp :
    (∀ f ∈ conjCuspSpan, IsCuspSeries f) ∧ conjCuspSpan ≠ ⊥ ∧ ¬ HasSturmBound 0 conjCuspSpan := by
  have he₁_mem : extendQSeries ℝ ℂ (ZMod 5) cuspFormOne ∈ conjCuspSpan :=
    conjCuspSpan_eq_real_span ▸ Submodule.subset_span ⟨0, rfl⟩
  have he₁_ne : extendQSeries ℝ ℂ (ZMod 5) cuspFormOne ≠ 0 := fun hz ↦ by
    have hpt := congrFun (congrFun hz 1) 1
    simp [extendQSeries_apply, cuspFormOne] at hpt
  refine ⟨fun f hf ↦ ?_, fun hbot ↦ ?_, fun hSturm0 ↦ ?_⟩
  · rw [← conjCuspSpan_eq_real_span] at hf
    refine Submodule.span_induction ?_ rfl
      (fun x y _ _ hx hy ↦ (congrArg₂ (· + ·) hx hy).trans (add_zero 0))
      (fun c x _ hx ↦ (congrArg (c • ·) hx).trans (smul_zero c)) hf
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ((extendQSeries_injective ℝ ℂ (ZMod 5)).2 cuspFormOne).mpr isCuspSeries_ground_forms.1
    · exact ((extendQSeries_injective ℝ ℂ (ZMod 5)).2 cuspFormTwo).mpr
        isCuspSeries_ground_forms.2.1
  · rw [hbot, Submodule.mem_bot] at he₁_mem
    exact he₁_ne he₁_mem
  · refine he₁_ne ((hasSturmBound_iff 0 conjCuspSpan).mp hSturm0 _ he₁_mem fun n hn γ ↦ ?_)
    have hn0 : n = 0 := by omega
    subst hn0
    simp [extendQSeries_apply, cuspFormOne]
/-- General irrational-slope counterexample: if `f₀, f₁ : ℕ → D → K` are separated at two
coordinates and `α ∉ Set.range (algebraMap K E)`, `span_E {f₀ + α • f₁}` has `rationalPreimage = ⊥`.
-/
theorem rationalPreimage_slope_eq_bot {K E D : Type*} [Field K] [Field E] [Algebra K E]
    {f₀ f₁ : ℕ → D → K} {n₀ n₁ : ℕ} {γ₀ γ₁ : D}
    (hf₀₀ : f₀ n₀ γ₀ = 1) (hf₁₀ : f₁ n₀ γ₀ = 0) (hf₀₁ : f₀ n₁ γ₁ = 0) (hf₁₁ : f₁ n₁ γ₁ = 1)
    {α : E} (hα : α ∉ Set.range (algebraMap K E)) :
    rationalPreimage K
      (Submodule.span E {extendQSeries K E D f₀ + α • extendQSeries K E D f₁}) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [mem_rationalPreimage_iff, Submodule.mem_span_singleton] at hg
  obtain ⟨c, hc⟩ := hg
  have h0 := congrFun (congrFun hc n₀) γ₀
  have h1 := congrFun (congrFun hc n₁) γ₁
  simp only [Pi.smul_apply, Pi.add_apply, extendQSeries_apply, hf₀₀, hf₁₀, hf₀₁, hf₁₁, map_one,
    map_zero, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h0 h1
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul] at hc
    exact (extendQSeries_injective K E D).1 (by simpa using hc.symm)
  · refine False.elim (hα ⟨g n₁ γ₁ / g n₀ γ₀, ?_⟩)
    rw [map_div₀, ← h0, ← h1, mul_div_cancel_left₀ α hc0]
/-- First `ℚ`-rational cusp `q`-series on `ZMod 5` for the irrational-slope counterexample. -/
def ratCuspOne : ℕ → ZMod 5 → ℚ := fun n γ ↦ if n = 1 ∧ γ = 1 then 1 else 0
/-- Second `ℚ`-rational cusp `q`-series on `ZMod 5` for the irrational-slope counterexample. -/
def ratCuspTwo : ℕ → ZMod 5 → ℚ := fun n γ ↦ if n = 2 ∧ γ = 1 then 1 else 0
/-- Non-Galois-invariant `ℝ`-line on `ZMod 5` spanned by `ratCuspOne + √2 • ratCuspTwo`. -/
noncomputable def irratSlopeSpan : Submodule ℝ (ℕ → ZMod 5 → ℝ) :=
  Submodule.span ℝ
    {extendQSeries ℚ ℝ (ZMod 5) ratCuspOne + Real.sqrt 2 • extendQSeries ℚ ℝ (ZMod 5) ratCuspTwo}
/-- **Sharpness Counterexample S3 (Non-Galois Irrational Slope Line)**: `irratSlopeSpan` on
`ZMod 5` is nonzero and satisfies `HasSturmBound 2 irratSlopeSpan`, yet its `ℚ`-rational
subspace `rationalPreimage ℚ irratSlopeSpan` is `⊥`. -/
theorem sharpness_irrational_slope_bot :
    HasSturmBound 2 irratSlopeSpan ∧ irratSlopeSpan ≠ ⊥ ∧
      rationalPreimage ℚ irratSlopeSpan = ⊥ ∧ (ratCuspOne 1 1, ratCuspTwo 2 1) = (1, 1) := by
  let gen : ℕ → ZMod 5 → ℝ :=
    extendQSeries ℚ ℝ (ZMod 5) ratCuspOne + Real.sqrt 2 • extendQSeries ℚ ℝ (ZMod 5) ratCuspTwo
  have hgen_mem : gen ∈ irratSlopeSpan := Submodule.subset_span (Set.mem_singleton gen)
  have hgen_11 : gen 1 1 = 1 := by simp [gen, extendQSeries_apply, ratCuspOne, ratCuspTwo]
  refine ⟨(hasSturmBound_iff 2 irratSlopeSpan).mpr fun f hf hvan ↦ ?_, fun hbot ↦ ?_,
    rationalPreimage_slope_eq_bot (n₀ := 1) (n₁ := 2) (γ₀ := 1) (γ₁ := 1)
      (by simp [ratCuspOne]) (by simp [ratCuspTwo])
      (by simp [ratCuspOne]) (by simp [ratCuspTwo]) irrational_sqrt_two, rfl⟩
  · rw [irratSlopeSpan, Submodule.mem_span_singleton] at hf
    obtain ⟨c, rfl⟩ := hf
    have hpt := hvan 1 (by omega) 1
    change c * gen 1 1 = 0 at hpt
    rw [hgen_11, mul_one] at hpt
    rw [hpt, zero_smul]
  · rw [hbot, Submodule.mem_bot] at hgen_mem
    exact one_ne_zero (hgen_11 ▸ (by simp [hgen_mem] : gen 1 1 = 0))

end RealizationsAndSharpness

end AlgebraicGeometry.ArakelovGeometry.McgrawWeilBasis1
