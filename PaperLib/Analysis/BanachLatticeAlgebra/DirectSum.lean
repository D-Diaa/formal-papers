module

public import PaperLib.Analysis.BanachLatticeAlgebra.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# $\ell_p$-Direct Sums of Banach Lattice Algebras

This module constructs the $\ell_p$-direct sum (`BanachLatticeAlgebra.DirectSumLp A p`,
`1 ≤ p ≤ ∞`) of an indexed family of real Banach lattices and Banach lattice algebras, and
characterizes its commutativity and multiplicative identities:

1. **Coordinatewise Banach-lattice structure (`1 ≤ p ≤ ∞`)**: `DirectSumLp A p` wraps Mathlib's
   `lp A p` with coordinatewise partial order and lattice operations
   (`BanachLatticeAlgebra.DirectSumLp.instLattice`), solid norm (`instHasSolidNorm`), completeness
   (`instCompleteSpace`), and linear isometric equivalence `linearIsometryEquivLp` with `lp A p`.
2. **Abstract `L`- and `M`-norms**: `BanachLatticeAlgebra.DirectSumLp.instOneHasALNorm` at
   `p = 1` when fibers carry `HasALNorm`, and `instTopHasAMNorm` at `p = ∞` when fibers carry
   `HasAMNorm`.
3. **Coordinatewise Banach-lattice-algebra structure (`1 ≤ p ≤ ∞`)**: non-unital normed ring and
   real normed algebra compatibility (`instNonUnitalNormedRing`, `instIsScalarTower`,
   `instSMulCommClass`), positive-cone subring multiplication (`instIsLatticeOrderedRing`), and
   commutativity iff every fiber algebra is commutative (`mul_comm_iff`).
4. **Unital $\ell_\infty$-direct sums and identity characterizations**: unital normed algebra
   instances (`instNormedRingInfty`, `instNormOneClassInfty`, `instNormedAlgebraInfty`) and
   characterizations of arbitrary, contractive, and uniformly norm-bounded identities
   (`exists_isIdentity_infty_iff`, `exists_norm_le_one_isIdentity_infty_iff`,
   `exists_isIdentity_infty_iff_of_norm_bound`).

## Main declarations

- `BanachLatticeAlgebra.DirectSumLp`, `BanachLatticeAlgebra.DirectSumLp.ofLp`,
  `BanachLatticeAlgebra.DirectSumLp.single`, `BanachLatticeAlgebra.DirectSumLp.isometryEquivLp`,
  `BanachLatticeAlgebra.DirectSumLp.linearIsometryEquivLp`
- `BanachLatticeAlgebra.DirectSumLp.instNormedAddCommGroup`,
  `BanachLatticeAlgebra.DirectSumLp.instNormedSpace`,
  `BanachLatticeAlgebra.DirectSumLp.instCompleteSpace`,
  `BanachLatticeAlgebra.DirectSumLp.instLattice`,
  `BanachLatticeAlgebra.DirectSumLp.instHasSolidNorm`,
  `BanachLatticeAlgebra.DirectSumLp.instOneHasALNorm`,
  `BanachLatticeAlgebra.DirectSumLp.instTopHasAMNorm`
- `BanachLatticeAlgebra.DirectSumLp.instNonUnitalNormedRing`,
  `BanachLatticeAlgebra.DirectSumLp.instIsLatticeOrderedRing`,
  `BanachLatticeAlgebra.DirectSumLp.mul_comm_iff`
- `BanachLatticeAlgebra.DirectSumLp.instNormedRingInfty`,
  `BanachLatticeAlgebra.DirectSumLp.instNormOneClassInfty`,
  `BanachLatticeAlgebra.DirectSumLp.instNormedAlgebraInfty`,
  `BanachLatticeAlgebra.DirectSumLp.exists_isIdentity_infty_iff`,
  `BanachLatticeAlgebra.DirectSumLp.exists_norm_le_one_isIdentity_infty_iff`,
  `BanachLatticeAlgebra.DirectSumLp.exists_isIdentity_infty_iff_of_norm_bound`
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace BanachLatticeAlgebra

/-- The $\ell_p$-direct sum $\bigl(\bigoplus_{i \in \iota} A_i\bigr)_p$ of a family of normed
additive commutative groups `A i`, wrapping Mathlib's `lp A p` to carry coordinatewise vector
lattice and Banach-lattice-algebra structure across all exponents `1 ≤ p ≤ ∞`. -/
structure DirectSumLp {ι : Type*} (A : ι → Type*) [∀ i, NormedAddCommGroup (A i)]
    (p : ℝ≥0∞) where
  /-- Underlying element of Mathlib's `lp A p`. -/
  toLp : lp A p

namespace DirectSumLp

section Basic

variable {ι : Type*} {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)] {p : ℝ≥0∞}

/-- Wrap an element of `lp A p` as a `DirectSumLp A p`. -/
def ofLp (x : lp A p) : DirectSumLp A p := ⟨x⟩

theorem ofLp_def (x : lp A p) : ofLp x = ⟨x⟩ := by rw [ofLp]

@[simp, grind =] theorem toLp_ofLp (x : lp A p) : (ofLp x).toLp = x := by rw [ofLp]

@[simp, grind =] theorem ofLp_toLp (x : DirectSumLp A p) : ofLp x.toLp = x := by rw [ofLp]

/-- `DirectSumLp.toLp` is injective. -/
theorem toLp_injective : Function.Injective (toLp (A := A) (p := p)) := by
  rintro ⟨x⟩ ⟨y⟩ h; exact congrArg mk h

/-- Dependent coordinate evaluation `x i : A i` on `DirectSumLp A p`. -/
instance instDFunLike : DFunLike (DirectSumLp A p) ι A where
  coe x := ⇑x.toLp
  coe_injective _ _ h := toLp_injective (Subtype.ext h)

@[simp, grind =] theorem coe_toLp (x : DirectSumLp A p) (i : ι) : x.toLp i = x i := by rfl

@[simp, grind =] theorem ofLp_apply (x : lp A p) (i : ι) : ofLp x i = x i := by rw [ofLp]; rfl

@[ext]
theorem ext {x y : DirectSumLp A p} (h : ∀ i, x i = y i) : x = y := DFunLike.ext x y h

/-- Single-coordinate embedding of `a : A i` into `DirectSumLp A p`, supported at `i`. -/
def single (p : ℝ≥0∞) (i : ι) (a : A i) : DirectSumLp A p :=
  have := Classical.decEq ι
  ofLp (lp.single p i a)

theorem single_def [DecidableEq ι] (p : ℝ≥0∞) (i : ι) (a : A i) :
    single p i a = ofLp (lp.single p i a) := by
  rw [single]; congr 1; ext j; simp only [lp.single_apply]; congr 1

@[simp, grind =] theorem single_apply_self (p : ℝ≥0∞) (i : ι) (a : A i) :
    single p i a i = a := by classical rw [single_def, ofLp_apply, lp.single_apply_self]

theorem single_apply_of_ne (p : ℝ≥0∞) {i j : ι} (a : A i) (hji : j ≠ i) :
    single p i a j = 0 := by classical rw [single_def, ofLp_apply, lp.single_apply_ne p i a hji]

/-- Coordinatewise partial order on `DirectSumLp A p`. -/
instance instPartialOrder [∀ i, PartialOrder (A i)] : PartialOrder (DirectSumLp A p) where
  le x y := ∀ i, x i ≤ y i
  le_refl x i := le_refl (x i)
  le_trans _ _ _ hxy hyz i := (hxy i).trans (hyz i)
  le_antisymm _ _ hxy hyx := ext fun i ↦ le_antisymm (hxy i) (hyx i)

theorem le_iff [∀ i, PartialOrder (A i)] {x y : DirectSumLp A p} : x ≤ y ↔ ∀ i, x i ≤ y i :=
  Iff.rfl

/-- Coordinatewise vector-lattice structure on `DirectSumLp A p` when each `A i` is a normed
lattice with a solid norm. -/
instance instLattice [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] : Lattice (DirectSumLp A p) where
  sup x y := ⟨⟨fun i ↦ x i ⊔ y i,
    (x.toLp.2.norm.add y.toLp.2.norm).mono fun i ↦ norm_sup_le_add (x i) (y i)⟩⟩
  le_sup_left x y i := le_sup_left (a := x i) (b := y i)
  le_sup_right x y i := le_sup_right (a := x i) (b := y i)
  sup_le _ _ _ hxz hyz i := sup_le (hxz i) (hyz i)
  inf x y := ⟨⟨fun i ↦ x i ⊓ y i,
    (x.toLp.2.norm.add y.toLp.2.norm).mono fun i ↦ norm_inf_le_add (x i) (y i)⟩⟩
  inf_le_left x y i := inf_le_left (a := x i) (b := y i)
  inf_le_right x y i := inf_le_right (a := x i) (b := y i)
  le_inf _ _ _ hzx hzy i := le_inf (hzx i) (hzy i)

@[simp, grind =] theorem sup_apply [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] (x y : DirectSumLp A p) (i : ι) : (x ⊔ y) i = x i ⊔ y i := by rfl

@[simp, grind =] theorem inf_apply [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] (x y : DirectSumLp A p) (i : ι) : (x ⊓ y) i = x i ⊓ y i := by rfl

end Basic

section Normed

variable {ι : Type*} {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `DirectSumLp A p` is a normed additive commutative group for `1 ≤ p ≤ ∞`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DirectSumLp A p) where
  zero := ⟨0⟩
  add x y := ⟨x.toLp + y.toLp⟩
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul z x := ⟨z • x.toLp⟩
  add_assoc _ _ _ := toLp_injective (add_assoc _ _ _)
  zero_add _ := toLp_injective (zero_add _)
  add_zero _ := toLp_injective (add_zero _)
  nsmul_zero _ := toLp_injective (zero_nsmul _)
  nsmul_succ _ _ := toLp_injective (succ_nsmul _ _)
  zsmul_zero' _ := toLp_injective (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := toLp_injective (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := toLp_injective (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := toLp_injective (neg_add_cancel _)
  add_comm _ _ := toLp_injective (add_comm _ _)
  sub_eq_add_neg _ _ := toLp_injective (sub_eq_add_neg _ _)
  norm x := ‖x.toLp‖
  dist x y := dist x.toLp y.toLp
  dist_self x := dist_self x.toLp
  dist_comm x y := dist_comm x.toLp y.toLp
  dist_triangle x y z := dist_triangle x.toLp y.toLp z.toLp
  dist_eq x y := by
    change dist x.toLp y.toLp = ‖-x.toLp + y.toLp‖
    rw [dist_eq_norm, show -x.toLp + y.toLp = -(x.toLp - y.toLp) by abel, norm_neg]
  eq_of_dist_eq_zero h := toLp_injective (eq_of_dist_eq_zero h)

/-- Default inhabitant `0` of `DirectSumLp A p`. -/
instance instInhabited : Inhabited (DirectSumLp A p) := ⟨0⟩

@[simp, grind =] theorem toLp_zero : (0 : DirectSumLp A p).toLp = 0 := by rfl

@[simp, grind =] theorem toLp_add (x y : DirectSumLp A p) :
    (x + y).toLp = x.toLp + y.toLp := by rfl

@[simp, grind =] theorem toLp_neg (x : DirectSumLp A p) : (-x).toLp = -x.toLp := by rfl

@[simp, grind =] theorem toLp_sub (x y : DirectSumLp A p) :
    (x - y).toLp = x.toLp - y.toLp := by rfl

@[simp, grind =] theorem zero_apply (i : ι) : (0 : DirectSumLp A p) i = 0 := by rfl

@[simp, grind =] theorem add_apply (x y : DirectSumLp A p) (i : ι) :
    (x + y) i = x i + y i := by rfl

@[simp, grind =] theorem neg_apply (x : DirectSumLp A p) (i : ι) : (-x) i = -x i := by rfl

@[simp, grind =] theorem sub_apply (x y : DirectSumLp A p) (i : ι) :
    (x - y) i = x i - y i := by rfl

@[simp, grind =] theorem nsmul_apply (n : ℕ) (x : DirectSumLp A p) (i : ι) :
    (n • x) i = n • x i := by rfl

@[simp, grind =] theorem zsmul_apply (z : ℤ) (x : DirectSumLp A p) (i : ι) :
    (z • x) i = z • x i := by rfl

theorem norm_def (x : DirectSumLp A p) : ‖x‖ = ‖x.toLp‖ := by rfl

@[simp, grind =] theorem norm_toLp (x : DirectSumLp A p) : ‖x.toLp‖ = ‖x‖ := by rfl

@[simp, grind =] theorem norm_ofLp (x : lp A p) : ‖ofLp x‖ = ‖x‖ := by rw [ofLp_def]; rfl

@[simp, grind =] theorem single_zero (i : ι) : single p i (0 : A i) = 0 := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [single_apply_of_ne p 0, *]

theorem single_add (i : ι) (a b : A i) : single p i (a + b) = single p i a + single p i b := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [single_apply_of_ne p, *]

/-- Canonical isometric equivalence between `DirectSumLp A p` and Mathlib's `lp A p`. -/
def isometryEquivLp : DirectSumLp A p ≃ᵢ lp A p where
  toFun := toLp
  invFun := ofLp
  left_inv := ofLp_toLp
  right_inv := toLp_ofLp
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

@[simp, grind =] theorem isometryEquivLp_apply (x : DirectSumLp A p) :
    isometryEquivLp x = x.toLp := by rw [isometryEquivLp]; rfl

@[simp, grind =] theorem isometryEquivLp_symm_apply (x : lp A p) :
    isometryEquivLp.symm x = ofLp x := by rw [isometryEquivLp]; rfl

/-- `DirectSumLp A p` is complete whenever every fiber `A i` is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (A i)] : CompleteSpace (DirectSumLp A p) :=
  (isometryEquivLp (A := A) (p := p)).completeSpace

/-- Every coordinate is bounded in norm by the $\ell_p$ norm (`1 ≤ p`). -/
theorem norm_apply_le_norm (x : DirectSumLp A p) (i : ι) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' x.toLp i

@[simp] theorem norm_single (i : ι) (a : A i) : ‖single p i a‖ = ‖a‖ := by
  classical rw [single_def, norm_ofLp, lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]

/-- Coordinatewise real normed-space structure on `DirectSumLp A p`. -/
instance instNormedSpace [∀ i, NormedSpace ℝ (A i)] : NormedSpace ℝ (DirectSumLp A p) where
  smul c x := ⟨c • x.toLp⟩
  one_smul x := toLp_injective (one_smul ℝ x.toLp)
  mul_smul a b x := toLp_injective (mul_smul a b x.toLp)
  smul_zero a := toLp_injective (by change a • (0 : lp A p) = 0; exact smul_zero a)
  smul_add a x y := toLp_injective (smul_add a x.toLp y.toLp)
  add_smul a b x := toLp_injective (add_smul a b x.toLp)
  zero_smul x := toLp_injective (zero_smul ℝ x.toLp)
  norm_smul_le c x := norm_smul_le c x.toLp

@[simp, grind =] theorem toLp_smul [∀ i, NormedSpace ℝ (A i)] (c : ℝ) (x : DirectSumLp A p) :
    (c • x).toLp = c • x.toLp := by rfl

@[simp, grind =] theorem smul_apply [∀ i, NormedSpace ℝ (A i)] (c : ℝ) (x : DirectSumLp A p)
    (i : ι) : (c • x) i = c • x i := by rfl

/-- Canonical `ℝ`-linear isometric equivalence between `DirectSumLp A p` and `lp A p`. -/
def linearIsometryEquivLp [∀ i, NormedSpace ℝ (A i)] : DirectSumLp A p ≃ₗᵢ[ℝ] lp A p where
  toFun := toLp
  invFun := ofLp
  left_inv := ofLp_toLp
  right_inv := toLp_ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem linearIsometryEquivLp_apply [∀ i, NormedSpace ℝ (A i)]
    (x : DirectSumLp A p) : linearIsometryEquivLp x = x.toLp := by rw [linearIsometryEquivLp]; rfl

@[simp, grind =] theorem linearIsometryEquivLp_symm_apply [∀ i, NormedSpace ℝ (A i)]
    (x : lp A p) : linearIsometryEquivLp.symm x = ofLp x := by rw [linearIsometryEquivLp]; rfl

theorem nonneg_iff [∀ i, PartialOrder (A i)] {x : DirectSumLp A p} :
    0 ≤ x ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Translation-invariant ordered additive monoid structure on `DirectSumLp A p`. -/
instance instIsOrderedAddMonoid [∀ i, PartialOrder (A i)] [∀ i, IsOrderedAddMonoid (A i)] :
    IsOrderedAddMonoid (DirectSumLp A p) where
  add_le_add_left _ _ hxy z i := add_le_add_left (hxy i) (z i)

/-- Monotonicity of nonnegative scalar multiplication on `DirectSumLp A p`. -/
instance instPosSMulMono [∀ i, NormedSpace ℝ (A i)] [∀ i, PartialOrder (A i)]
    [∀ i, PosSMulMono ℝ (A i)] : PosSMulMono ℝ (DirectSumLp A p) where
  smul_le_smul_of_nonneg_left _ hc _ _ hxy i := smul_le_smul_of_nonneg_left (hxy i) hc

@[simp, grind =] theorem abs_apply [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] (x : DirectSumLp A p) (i : ι) : |x| i = |x i| := by rfl

@[simp, grind =] theorem posPart_apply [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] (x : DirectSumLp A p) (i : ι) : x⁺ i = (x i)⁺ := by rfl

@[simp, grind =] theorem negPart_apply [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] (x : DirectSumLp A p) (i : ι) : x⁻ i = (x i)⁻ := by rfl

/-- The $\ell_p$ norm on `DirectSumLp A p` (`1 ≤ p`) is solid when each fiber norm is solid. -/
instance instHasSolidNorm [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] : HasSolidNorm (DirectSumLp A p) where
  solid x y h := lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    fun i ↦ HasSolidNorm.solid (by simpa using h i)

end Normed

section SpecialNorms

variable {ι : Type*} {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)]

/-- The $\ell_\infty$-direct sum of `AM`-normed Banach lattices carries an abstract `M`-norm. -/
instance instTopHasAMNorm [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] [∀ i, HasAMNorm (A i)] : HasAMNorm (DirectSumLp A ∞) where
  norm_sup_eq_max x y hx hy := by
    refine le_antisymm ?_ (max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right))
    refine lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg x)) fun i ↦ ?_
    rw [coe_toLp, sup_apply, HasAMNorm.norm_sup_eq_max (hx i) (hy i)]
    exact max_le_max (norm_apply_le_norm x i) (norm_apply_le_norm y i)

/-- The $\ell_1$-direct sum of `AL`-normed ordered Banach spaces carries an abstract `L`-norm. -/
instance instOneHasALNorm [∀ i, PartialOrder (A i)] [∀ i, HasALNorm (A i)] :
    HasALNorm (DirectSumLp A 1) where
  norm_add_eq_add x y hx hy := by
    have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    have hsum_x : Summable fun i ↦ ‖x i‖ := by simpa using x.toLp.2.summable hp
    have hsum_y : Summable fun i ↦ ‖y i‖ := by simpa using y.toLp.2.summable hp
    calc ‖x + y‖ = ∑' i, ‖x i + y i‖ := by
          rw [norm_def]; simpa using lp.norm_eq_tsum_rpow hp (x + y).toLp
      _ = ∑' i, (‖x i‖ + ‖y i‖) := tsum_congr fun i ↦ HasALNorm.norm_add_eq_add (hx i) (hy i)
      _ = (∑' i, ‖x i‖) + ∑' i, ‖y i‖ := hsum_x.tsum_add hsum_y
      _ = ‖x‖ + ‖y‖ := by
          rw [show (∑' i, ‖x i‖) = ‖x.toLp‖ by simpa using (lp.norm_eq_tsum_rpow hp x.toLp).symm,
            show (∑' i, ‖y i‖) = ‖y.toLp‖ by simpa using (lp.norm_eq_tsum_rpow hp y.toLp).symm,
            norm_toLp, norm_toLp]

end SpecialNorms

section Algebra

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalNormedRing (A i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinatewise multiplication `(x * y) i = x i * y i` on `DirectSumLp A p` (`1 ≤ p ≤ ∞`). -/
instance instMul : Mul (DirectSumLp A p) where
  mul x y := ⟨⟨fun i ↦ x i * y i, (x.toLp.2.norm.const_smul ‖y‖).mono fun i ↦ by
    calc ‖x i * y i‖ ≤ ‖x i‖ * ‖y i‖ := norm_mul_le (x i) (y i)
      _ ≤ ‖x i‖ * ‖y‖ := _root_.mul_le_mul_of_nonneg_left (norm_apply_le_norm y i) (norm_nonneg _)
      _ = ‖y‖ * ‖x i‖ := _root_.mul_comm _ _⟩⟩

@[simp, grind =] theorem mul_apply (x y : DirectSumLp A p) (i : ι) : (x * y) i = x i * y i := by
  rfl

theorem single_mul_single_self (i : ι) (a b : A i) :
    single p i a * single p i b = single p i (a * b) := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [single_apply_of_ne p, *]

theorem single_mul_single_of_ne {i j : ι} (hij : i ≠ j) (a : A i) (b : A j) :
    single p i a * single p j b = 0 := by
  ext k; by_cases hki : k = i
  · subst hki; simp [single_apply_of_ne p b hij]
  · simp [single_apply_of_ne p a hki]

private theorem norm_mul_le_aux (x y : DirectSumLp A p) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (_root_.mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun i ↦
      (norm_mul_le (x i) (y i)).trans (mul_le_mul (norm_apply_le_norm x i)
        (norm_apply_le_norm y i) (norm_nonneg _) (norm_nonneg x))
  · have hp : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    refine lp.norm_le_of_forall_sum_le hp (_root_.mul_nonneg (norm_nonneg x) (norm_nonneg y))
      fun s ↦ ?_
    calc ∑ i ∈ s, ‖(x * y).toLp i‖ ^ p.toReal
        ≤ ∑ i ∈ s, (‖x i‖ * ‖y‖) ^ p.toReal := by
          gcongr with i
          exact (norm_mul_le (x i) (y i)).trans
            (_root_.mul_le_mul_of_nonneg_left (norm_apply_le_norm y i) (norm_nonneg _))
      _ = (∑ i ∈ s, ‖x i‖ ^ p.toReal) * ‖y‖ ^ p.toReal := by
          simp_rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg y), Finset.sum_mul]
      _ ≤ ‖x‖ ^ p.toReal * ‖y‖ ^ p.toReal :=
          _root_.mul_le_mul_of_nonneg_right (lp.sum_rpow_le_norm_rpow hp x.toLp s) (by positivity)
      _ = (‖x‖ * ‖y‖) ^ p.toReal := (Real.mul_rpow (norm_nonneg x) (norm_nonneg y)).symm

/-- `DirectSumLp A p` (`1 ≤ p ≤ ∞`) is a non-unital normed ring under coordinatewise product. -/
instance instNonUnitalNormedRing : NonUnitalNormedRing (DirectSumLp A p) :=
  { instNormedAddCommGroup with
    mul := (· * ·)
    mul_assoc := fun _ _ _ ↦ ext fun _ ↦ mul_assoc _ _ _
    zero_mul := fun _ ↦ ext fun _ ↦ zero_mul _
    mul_zero := fun _ ↦ ext fun _ ↦ mul_zero _
    left_distrib := fun _ _ _ ↦ ext fun _ ↦ left_distrib _ _ _
    right_distrib := fun _ _ _ ↦ ext fun _ ↦ right_distrib _ _ _
    norm_mul_le := by intro x y; exact norm_mul_le_aux x y }

/-- Associativity of real scalar multiplication with multiplication on `DirectSumLp A p`. -/
instance instIsScalarTower [∀ i, NormedSpace ℝ (A i)] [∀ i, IsScalarTower ℝ (A i) (A i)] :
    IsScalarTower ℝ (DirectSumLp A p) (DirectSumLp A p) where
  smul_assoc c x y := ext fun i ↦ smul_mul_assoc c (x i) (y i)

/-- Commutativity of real scalar multiplication with right multiplication on `DirectSumLp A p`. -/
instance instSMulCommClass [∀ i, NormedSpace ℝ (A i)] [∀ i, SMulCommClass ℝ (A i) (A i)] :
    SMulCommClass ℝ (DirectSumLp A p) (DirectSumLp A p) where
  smul_comm c x y := ext fun i ↦ (mul_smul_comm c (x i) (y i)).symm

/-- `DirectSumLp A p` (`1 ≤ p ≤ ∞`) is a lattice-ordered ring whenever every fiber `A i` is a
lattice-ordered normed ring with a solid norm. -/
instance instIsLatticeOrderedRing [∀ i, Lattice (A i)] [∀ i, IsOrderedAddMonoid (A i)]
    [∀ i, HasSolidNorm (A i)] [∀ i, IsLatticeOrderedRing (A i)] :
    IsLatticeOrderedRing (DirectSumLp A p) where
  mul_nonneg _ _ hx hy i := IsLatticeOrderedRing.mul_nonneg (hx i) (hy i)

/-- **Commutativity of $\ell_p$-direct sums**: `DirectSumLp A p` (`1 ≤ p ≤ ∞`) is commutative if
and only if every coordinate algebra `A i` is commutative. -/
theorem mul_comm_iff :
    (∀ x y : DirectSumLp A p, x * y = y * x) ↔ ∀ i, ∀ a b : A i, a * b = b * a := by
  refine ⟨fun h i a b ↦ ?_, fun h x y ↦ ext fun i ↦ h i (x i) (y i)⟩
  simpa only [single_mul_single_self, single_apply_self] using
    congrArg (fun z : DirectSumLp A p ↦ z i) (h (single p i a) (single p i b))

end Algebra

section InftyUnital

/-- Coordinatewise identity `(1 : DirectSumLp A ∞) i = 1` when each fiber has norm-one unit. -/
instance instOneInfty {ι : Type*} {A : ι → Type*} [∀ i, NormedRing (A i)]
    [∀ i, NormOneClass (A i)] : One (DirectSumLp A ∞) := ⟨⟨1⟩⟩

@[simp, grind =] theorem toLp_one {ι : Type*} {A : ι → Type*} [∀ i, NormedRing (A i)]
    [∀ i, NormOneClass (A i)] : (1 : DirectSumLp A ∞).toLp = 1 := by rfl

@[simp, grind =] theorem one_apply {ι : Type*} {A : ι → Type*} [∀ i, NormedRing (A i)]
    [∀ i, NormOneClass (A i)] (i : ι) : (1 : DirectSumLp A ∞) i = 1 := by rfl

/-- Unital normed ring structure on `DirectSumLp A ∞` when each fiber has `NormOneClass`. -/
instance instNormedRingInfty {ι : Type*} {A : ι → Type*} [∀ i, NormedRing (A i)]
    [∀ i, NormOneClass (A i)] : NormedRing (DirectSumLp A ∞) :=
  { instNonUnitalNormedRing (A := A) (p := ∞) with
    one := 1, npow := fun n x ↦ ⟨x.toLp ^ n⟩, natCast := fun n ↦ ⟨n⟩, intCast := fun z ↦ ⟨z⟩
    one_mul := fun x ↦ ext fun i ↦ one_mul (x i)
    mul_one := fun x ↦ ext fun i ↦ mul_one (x i)
    npow_zero := fun _ ↦ ext fun _ ↦ pow_zero _
    npow_succ := fun n x ↦ ext fun i ↦ pow_succ (x i) n
    natCast_zero := ext fun _ ↦ Nat.cast_zero
    natCast_succ := fun n ↦ ext fun _ ↦ Nat.cast_succ n
    intCast_ofNat := fun n ↦ ext fun _ ↦ Int.cast_natCast n
    intCast_negSucc := fun n ↦ ext fun _ ↦ Int.cast_negSucc n }

/-- `DirectSumLp A ∞` satisfies `‖(1 : DirectSumLp A ∞)‖ = 1` over a nonempty index set. -/
instance instNormOneClassInfty {ι : Type*} [Nonempty ι] {A : ι → Type*} [∀ i, NormedRing (A i)]
    [∀ i, NormOneClass (A i)] : NormOneClass (DirectSumLp A ∞) where
  norm_one := norm_one (α := lp A ∞)

/-- Unital real normed algebra structure on `DirectSumLp A ∞`. -/
instance instNormedAlgebraInfty {ι : Type*} {A : ι → Type*} [∀ i, NormedRing (A i)]
    [∀ i, NormOneClass (A i)] [∀ i, NormedAlgebra ℝ (A i)] :
    NormedAlgebra ℝ (DirectSumLp A ∞) :=
  { Algebra.ofModule smul_mul_assoc mul_smul_comm with norm_smul_le := norm_smul_le }

/-- **Existence of an identity in `DirectSumLp A ∞`**: the $\ell_\infty$-direct sum admits a
two-sided multiplicative identity if and only if each `A i` admits a two-sided multiplicative
identity `e_i` with uniformly bounded norms `‖e_i‖ ≤ C`. -/
theorem exists_isIdentity_infty_iff {ι : Type*} {A : ι → Type*}
    [∀ i, NonUnitalNormedRing (A i)] :
    (∃ e : DirectSumLp A ∞, ∀ x : DirectSumLp A ∞, e * x = x ∧ x * e = x) ↔
      ∃ C : ℝ, ∀ i, ∃ e_i : A i, ‖e_i‖ ≤ C ∧ ∀ a : A i, e_i * a = a ∧ a * e_i = a := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨‖e‖, fun i ↦ ⟨e i, norm_apply_le_norm e i, fun a ↦ ?_⟩⟩, ?_⟩
  · obtain ⟨hl, hr⟩ := he (single ∞ i a)
    exact ⟨by simpa using congrArg (fun z : DirectSumLp A ∞ ↦ z i) hl,
      by simpa using congrArg (fun z : DirectSumLp A ∞ ↦ z i) hr⟩
  · rintro ⟨C, hC⟩; choose e_fn he_norm he_id using hC
    refine ⟨⟨⟨e_fn, memℓp_infty ⟨max C 0, ?_⟩⟩⟩, fun x ↦ ⟨ext fun i ↦ (he_id i (x i)).1,
      ext fun i ↦ (he_id i (x i)).2⟩⟩
    rintro _ ⟨i, rfl⟩; exact (he_norm i).trans (le_max_left C 0)

/-- **Contractive identity characterization in `DirectSumLp A ∞`**: `DirectSumLp A ∞` admits a
two-sided identity `e` with `‖e‖ ≤ 1` if and only if every `A i` admits a two-sided identity
`e_i` with `‖e_i‖ ≤ 1`. -/
theorem exists_norm_le_one_isIdentity_infty_iff {ι : Type*} {A : ι → Type*}
    [∀ i, NonUnitalNormedRing (A i)] :
    (∃ e : DirectSumLp A ∞, ‖e‖ ≤ 1 ∧ ∀ x : DirectSumLp A ∞, e * x = x ∧ x * e = x) ↔
      ∀ i, ∃ e_i : A i, ‖e_i‖ ≤ 1 ∧ ∀ a : A i, e_i * a = a ∧ a * e_i = a := by
  refine ⟨fun ⟨e, hnorm, he⟩ i ↦ ⟨e i, (norm_apply_le_norm e i).trans hnorm, fun a ↦ ?_⟩,
    fun h ↦ ?_⟩
  · obtain ⟨hl, hr⟩ := he (single ∞ i a)
    exact ⟨by simpa using congrArg (fun z : DirectSumLp A ∞ ↦ z i) hl,
      by simpa using congrArg (fun z : DirectSumLp A ∞ ↦ z i) hr⟩
  · choose e_fn he_norm he_id using h
    exact ⟨⟨⟨e_fn, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; exact he_norm i⟩⟩⟩,
      lp.norm_le_of_forall_le zero_le_one he_norm,
      fun x ↦ ⟨ext fun i ↦ (he_id i (x i)).1, ext fun i ↦ (he_id i (x i)).2⟩⟩

/-- When fiber identities have uniformly bounded norms (e.g. `‖e_i‖ = 1`), `DirectSumLp A ∞` has
a two-sided identity if and only if every `A i` has a two-sided identity. -/
theorem exists_isIdentity_infty_iff_of_norm_bound {ι : Type*} {A : ι → Type*}
    [∀ i, NonUnitalNormedRing (A i)]
    (hbound : ∃ C : ℝ, ∀ i (e_i : A i), (∀ a : A i, e_i * a = a ∧ a * e_i = a) → ‖e_i‖ ≤ C) :
    (∃ e : DirectSumLp A ∞, ∀ x : DirectSumLp A ∞, e * x = x ∧ x * e = x) ↔
      ∀ i, ∃ e_i : A i, ∀ a : A i, e_i * a = a ∧ a * e_i = a := by
  rw [exists_isIdentity_infty_iff]; obtain ⟨C, hC⟩ := hbound
  exact ⟨fun ⟨_, h⟩ i ↦ let ⟨e_i, _, he⟩ := h i; ⟨e_i, he⟩,
    fun h ↦ ⟨C, fun i ↦ let ⟨e_i, he⟩ := h i; ⟨e_i, hC i e_i he, he⟩⟩⟩

end InftyUnital

section Witnesses

open scoped Instances

/-- Concrete infinite-dimensional witness: $\ell_1(\mathbb{N}, \mathbb{R})$ as `DirectSumLp` is an
`AL`-normed Banach lattice algebra. -/
theorem hasALNorm_seq_real :
    HasALNorm (DirectSumLp (fun _ : ℕ ↦ ℝ) 1) ∧
      IsLatticeOrderedRing (DirectSumLp (fun _ : ℕ ↦ ℝ) 1) :=
  ⟨inferInstance, inferInstance⟩

/-- Concrete infinite-dimensional witness: $\ell_\infty(\mathbb{N}, C(\mathrm{Bool}, \mathbb{R}))$
as `DirectSumLp` is a unital `AM`-normed Banach lattice algebra with unit of norm `1`. -/
theorem hasAMNorm_seq_continuousMap_bool :
    HasAMNorm (DirectSumLp (fun _ : ℕ ↦ C(Bool, ℝ)) ∞) ∧
      IsLatticeOrderedRing (DirectSumLp (fun _ : ℕ ↦ C(Bool, ℝ)) ∞) ∧
      ‖(1 : DirectSumLp (fun _ : ℕ ↦ C(Bool, ℝ)) ∞)‖ = 1 := by
  have _ : PosSMulMono ℝ C(Bool, ℝ) :=
    ⟨fun _ hc _ _ hfg b ↦ _root_.mul_le_mul_of_nonneg_left (hfg b) hc⟩
  have _ : ∀ _ : ℕ, HasAMNorm C(Bool, ℝ) :=
    fun _ ↦ hasAMNorm_of_isAMAlgebraWithUnit
  exact ⟨inferInstance, inferInstance, norm_one⟩

end Witnesses

end DirectSumLp
end BanachLatticeAlgebra

end
