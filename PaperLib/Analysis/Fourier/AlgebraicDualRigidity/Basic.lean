module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.RingTheory.Algebraic.Integral
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational

/-!
# The Algebraic Plane, Its Pontryagin Dual, and the Continuous Character Subgroup

This module constructs the algebraic planar framework for Haar rigidity on the Euclidean plane:
1. `euclideanPlaneEquivComplex` and `volumePreserving_euclideanPlaneEquivComplex`: volume-preserving
   real linear isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending `x ↦ ⟨x 0, x 1⟩`.
2. `AlgebraicPlane`: the countable discrete subfield $\overline{\mathbb{Q}} \subset \mathbb{C}$,
   equipped with discrete topology `⊥`, discrete Borel structure, injective ring homomorphism
   `AlgebraicPlane.toComplex`, and dense range `AlgebraicPlane.denseRange_toComplex`.
3. `AlgUnitCircle`: the countable discrete multiplicative subgroup
   `{u : AlgebraicPlane // ‖(u : ℂ)‖ = 1}` with inclusion `AlgUnitCircle.toCircle` and density
   `AlgUnitCircle.denseRange_toCircle` via the rational Cayley parameterization.
4. `AlgPlaneDual`: `PontryaginDual (Multiplicative AlgebraicPlane)` with continuous evaluation
   characters `AlgebraicPlane.evalChar` (orthogonal under `TauCeti.haarProb`) and Haar-preserving
   rotation action `AlgUnitCircle.dualAct`.
5. `AlgebraicPlane.contChar` / `AlgebraicPlane.contCharHom` and `AlgebraicPlane.contCharSubgroup`:
   the continuous injective embedding of `ℂ` into `AlgPlaneDual`, whose image subgroup is
   $\sigma$-compact, Borel measurable, `AlgUnitCircle.dualAct`-invariant, and Haar-null.

## Main declarations

* `euclideanPlaneEquivComplex`, `volumePreserving_euclideanPlaneEquivComplex`
* `AlgebraicPlane`, `AlgebraicPlane.toComplex`, `AlgebraicPlane.denseRange_toComplex`
* `AlgUnitCircle`, `AlgUnitCircle.toCircle`, `AlgUnitCircle.denseRange_toCircle`
* `AlgPlaneDual`, `AlgebraicPlane.evalChar`, `AlgebraicPlane.integral_evalChar_haarProb`,
  `AlgUnitCircle.dualAct`, `AlgUnitCircle.measurePreserving_dualAct`
* `AlgebraicPlane.contChar`, `AlgebraicPlane.contCharHom`, `AlgebraicPlane.contCharSubgroup`,
  `AlgebraicPlane.isSigmaCompact_contCharSubgroup`,
  `AlgebraicPlane.measurableSet_contCharSubgroup`,
  `AlgebraicPlane.haarProb_contCharSubgroup_eq_zero`
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Euclidean Plane Identification -/

section PlanarIdentification

/-- Canonical real linear isometry identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ` by
`x ↦ ⟨x 0, x 1⟩`. -/
def euclideanPlaneEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' _ _ := Complex.ext (by simp) (by simp)
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := Complex.ext rfl rfl
  norm_map' x :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      change ‖({ re := x 0, im := x 1 } : ℂ)‖ ^ 2 = ‖x‖ ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Fin.sum_univ_two, sq]

/-- Definitional characterization of `euclideanPlaneEquivComplex`. -/
theorem euclideanPlaneEquivComplex_def (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneEquivComplex x = ⟨x 0, x 1⟩ := rfl

@[simp, grind =] theorem euclideanPlaneEquivComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneEquivComplex x = ⟨x 0, x 1⟩ := rfl

@[simp, grind =] theorem euclideanPlaneEquivComplex_symm_apply (z : ℂ) :
    euclideanPlaneEquivComplex.symm z = !₂[z.re, z.im] := rfl

/-- `euclideanPlaneEquivComplex` coincides with `Complex.orthonormalBasisOneI.repr.symm`. -/
theorem euclideanPlaneEquivComplex_eq_repr_symm :
    euclideanPlaneEquivComplex = Complex.orthonormalBasisOneI.repr.symm := by
  ext x
  apply Complex.ext <;> simp [Complex.orthonormalBasisOneI_repr_symm_apply]

/-- `euclideanPlaneEquivComplex` preserves Lebesgue volume between `EuclideanSpace ℝ (Fin 2)` and
`ℂ`. -/
theorem volumePreserving_euclideanPlaneEquivComplex :
    MeasurePreserving euclideanPlaneEquivComplex :=
  euclideanPlaneEquivComplex.measurePreserving

/-- The inverse equivalence `euclideanPlaneEquivComplex.symm` preserves Lebesgue volume. -/
theorem volumePreserving_euclideanPlaneEquivComplex_symm :
    MeasurePreserving euclideanPlaneEquivComplex.symm :=
  euclideanPlaneEquivComplex.symm.measurePreserving

end PlanarIdentification

/-! ### 2. The Algebraic Plane $\overline{\mathbb{Q}} \subset \mathbb{C}$ -/

/-- The field of algebraic numbers $\overline{\mathbb{Q}} \subset \mathbb{C}$ in the complex
plane, equipped with the discrete topology and discrete Borel $\sigma$-algebra. -/
@[ext]
structure AlgebraicPlane where
  /-- The underlying complex number. -/
  val : ℂ
  /-- Algebraicity of the underlying complex number over `ℚ`. -/
  isAlgebraic_val : IsAlgebraic ℚ val

namespace AlgebraicPlane

attribute [coe] AlgebraicPlane.val

/-- Canonical coercion from `AlgebraicPlane` to `ℂ`. -/
instance instCoeOutComplex : CoeOut AlgebraicPlane ℂ := ⟨AlgebraicPlane.val⟩

/-- Coercion to `ℂ` is injective. -/
theorem coe_injective : Function.Injective (fun z : AlgebraicPlane ↦ (z : ℂ)) :=
  fun _ _ h ↦ AlgebraicPlane.ext h

/-- Equality in `AlgebraicPlane` is equivalent to equality in `ℂ`. -/
theorem coe_inj {z w : AlgebraicPlane} : (z : ℂ) = (w : ℂ) ↔ z = w :=
  coe_injective.eq_iff

/-- Additive identity on `AlgebraicPlane`. -/
instance instZero : Zero AlgebraicPlane := ⟨⟨0, isAlgebraic_zero⟩⟩

/-- Multiplicative identity on `AlgebraicPlane`. -/
instance instOne : One AlgebraicPlane := ⟨⟨1, isAlgebraic_one⟩⟩

/-- Addition on `AlgebraicPlane`. -/
instance instAdd : Add AlgebraicPlane :=
  ⟨fun z w ↦ ⟨z.val + w.val, IsAlgebraic.add z.isAlgebraic_val w.isAlgebraic_val⟩⟩

/-- Negation on `AlgebraicPlane`. -/
instance instNeg : Neg AlgebraicPlane := ⟨fun z ↦ ⟨-z.val, IsAlgebraic.neg z.isAlgebraic_val⟩⟩

/-- Subtraction on `AlgebraicPlane`. -/
instance instSub : Sub AlgebraicPlane :=
  ⟨fun z w ↦ ⟨z.val - w.val, IsAlgebraic.sub z.isAlgebraic_val w.isAlgebraic_val⟩⟩

/-- Multiplication on `AlgebraicPlane`. -/
instance instMul : Mul AlgebraicPlane :=
  ⟨fun z w ↦ ⟨z.val * w.val, IsAlgebraic.mul z.isAlgebraic_val w.isAlgebraic_val⟩⟩

/-- Inversion on `AlgebraicPlane`. -/
instance instInv : Inv AlgebraicPlane := ⟨fun z ↦ ⟨z.val⁻¹, IsAlgebraic.inv z.isAlgebraic_val⟩⟩

/-- Division on `AlgebraicPlane`. -/
instance instDiv : Div AlgebraicPlane :=
  ⟨fun z w ↦ ⟨z.val / w.val, div_eq_mul_inv z.val w.val ▸
    IsAlgebraic.mul z.isAlgebraic_val (IsAlgebraic.inv w.isAlgebraic_val)⟩⟩

/-- Natural scalar multiplication on `AlgebraicPlane`. -/
instance instSMulNat : SMul ℕ AlgebraicPlane :=
  ⟨fun n z ↦ ⟨n • z.val, IsAlgebraic.nsmul z.isAlgebraic_val n⟩⟩

/-- Integer scalar multiplication on `AlgebraicPlane`. -/
instance instSMulInt : SMul ℤ AlgebraicPlane :=
  ⟨fun n z ↦ ⟨n • z.val, IsAlgebraic.zsmul z.isAlgebraic_val n⟩⟩

/-- Nonnegative rational scalar multiplication on `AlgebraicPlane`. -/
instance instSMulNNRat : SMul ℚ≥0 AlgebraicPlane :=
  ⟨fun q z ↦ ⟨q • z.val, NNRat.smul_def q z.val ▸ IsAlgebraic.mul
    (by simpa using isAlgebraic_ratCast ℚ (A := ℂ) (q : ℚ)) z.isAlgebraic_val⟩⟩

/-- Rational scalar multiplication on `AlgebraicPlane`. -/
instance instSMulRat : SMul ℚ AlgebraicPlane :=
  ⟨fun q z ↦ ⟨q • z.val, Rat.smul_def q z.val ▸
    IsAlgebraic.mul (isAlgebraic_ratCast ℚ (A := ℂ) q) z.isAlgebraic_val⟩⟩

/-- Natural power on `AlgebraicPlane`. -/
instance instPowNat : Pow AlgebraicPlane ℕ :=
  ⟨fun z n ↦ ⟨z.val ^ n, IsAlgebraic.pow z.isAlgebraic_val n⟩⟩

/-- Integer power on `AlgebraicPlane`. -/
instance instPowInt : Pow AlgebraicPlane ℤ :=
  ⟨fun z n ↦ ⟨z.val ^ n, by
    cases n with
    | ofNat k =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using IsAlgebraic.pow z.isAlgebraic_val k
    | negSucc k =>
      simpa only [zpow_negSucc] using IsAlgebraic.inv (IsAlgebraic.pow z.isAlgebraic_val (k + 1))⟩⟩

/-- Canonical coercion `ℕ → AlgebraicPlane`. -/
instance instNatCast : NatCast AlgebraicPlane := ⟨fun n ↦ ⟨n, isAlgebraic_natCast n⟩⟩

/-- Canonical coercion `ℤ → AlgebraicPlane`. -/
instance instIntCast : IntCast AlgebraicPlane := ⟨fun n ↦ ⟨n, isAlgebraic_intCast n⟩⟩

/-- Canonical coercion `ℚ≥0 → AlgebraicPlane`. -/
instance instNNRatCast : NNRatCast AlgebraicPlane :=
  ⟨fun q ↦ ⟨q, by simpa using isAlgebraic_ratCast ℚ (A := ℂ) (q : ℚ)⟩⟩

/-- Canonical coercion `ℚ → AlgebraicPlane`. -/
instance instRatCast : RatCast AlgebraicPlane := ⟨fun q ↦ ⟨q, isAlgebraic_ratCast ℚ q⟩⟩

/-- Field structure on `AlgebraicPlane`, pulled back from `ℂ` via `AlgebraicPlane.val`. -/
instance instField : Field AlgebraicPlane :=
  coe_injective.field (fun z : AlgebraicPlane ↦ (z : ℂ))
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `AlgebraicPlane` has characteristic zero. -/
instance instCharZero : CharZero AlgebraicPlane :=
  ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (congrArg AlgebraicPlane.val h)⟩

/-- `AlgebraicPlane` is countable, as every algebraic number is a root of a nonzero polynomial in
`ℚ[X]`. -/
instance instCountable : Countable AlgebraicPlane := by
  have hpoly : Countable (Polynomial ℚ) := by
    refine Function.Injective.countable (f := fun p : Polynomial ℚ ↦
      List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i) fun p q h ↦ ?_
    have hlen : p.natDegree = q.natDegree := by simpa using congrArg List.length h
    ext n
    by_cases hn : n ≤ p.natDegree
    · have hget := congrArg (fun l : List ℚ ↦ l[n]?) h
      have hnp : n < p.natDegree + 1 := Nat.lt_succ_of_le hn
      have hnq : n < q.natDegree + 1 := Nat.lt_succ_of_le (hlen ▸ hn)
      simpa only [List.getElem?_ofFn, hnp, hnq, ↓reduceDIte, Option.some.injEq] using hget
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have himg : Function.Injective (fun z : AlgebraicPlane ↦
      let p := Classical.choose z.isAlgebraic_val
      have hp : p ≠ 0 ∧ Polynomial.aeval z.val p = 0 := Classical.choose_spec z.isAlgebraic_val
      (⟨p, ⟨z.val, by
        have hmap : p.map (algebraMap ℚ ℂ) ≠ 0 :=
          (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp.1
        rw [Polynomial.mem_roots hmap, Polynomial.IsRoot, Polynomial.eval_map,
          ← Polynomial.aeval_def, hp.2]⟩⟩ :
        Σ p : Polynomial ℚ, { x : ℂ // x ∈ p.aroots ℂ })) :=
    fun _ _ h ↦ AlgebraicPlane.ext (congrArg (fun s ↦ s.2.1) h)
  exact himg.countable

/-- Discrete topology on `AlgebraicPlane`, avoiding any diamond with the Euclidean topology on
`ℂ`. -/
instance instTopologicalSpace : TopologicalSpace AlgebraicPlane := ⊥

/-- `AlgebraicPlane` has the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology AlgebraicPlane := ⟨rfl⟩

/-- `AlgebraicPlane` is a topological additive group for its discrete topology. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup AlgebraicPlane where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- `AlgebraicPlane` is a topological ring for its discrete topology. -/
instance instIsTopologicalRing : IsTopologicalRing AlgebraicPlane where
  continuous_add := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- Discrete Borel measurable space on `AlgebraicPlane`. -/
instance instMeasurableSpace : MeasurableSpace AlgebraicPlane := ⊤

/-- `AlgebraicPlane` is a Borel space with respect to its discrete topology. -/
instance instBorelSpace : BorelSpace AlgebraicPlane := ⟨borel_eq_top_of_discrete.symm⟩

@[simp, norm_cast] theorem coe_zero : ((0 : AlgebraicPlane) : ℂ) = 0 := rfl

@[simp, norm_cast] theorem coe_one : ((1 : AlgebraicPlane) : ℂ) = 1 := rfl

@[simp, norm_cast] theorem coe_add (z w : AlgebraicPlane) :
    ((z + w : AlgebraicPlane) : ℂ) = z + w := rfl

@[simp, norm_cast] theorem coe_neg (z : AlgebraicPlane) : ((-z : AlgebraicPlane) : ℂ) = -z := rfl

@[simp, norm_cast] theorem coe_sub (z w : AlgebraicPlane) :
    ((z - w : AlgebraicPlane) : ℂ) = z - w := rfl

@[simp, norm_cast] theorem coe_mul (z w : AlgebraicPlane) :
    ((z * w : AlgebraicPlane) : ℂ) = z * w := rfl

@[simp, norm_cast] theorem coe_inv (z : AlgebraicPlane) :
    ((z⁻¹ : AlgebraicPlane) : ℂ) = (z : ℂ)⁻¹ := rfl

@[simp, norm_cast] theorem coe_div (z w : AlgebraicPlane) :
    ((z / w : AlgebraicPlane) : ℂ) = z / w := rfl

@[simp, norm_cast] theorem coe_pow (z : AlgebraicPlane) (n : ℕ) :
    ((z ^ n : AlgebraicPlane) : ℂ) = (z : ℂ) ^ n := rfl

@[simp, norm_cast] theorem coe_zpow (z : AlgebraicPlane) (n : ℤ) :
    ((z ^ n : AlgebraicPlane) : ℂ) = (z : ℂ) ^ n := rfl

@[simp, norm_cast] theorem coe_natCast (n : ℕ) : ((n : AlgebraicPlane) : ℂ) = n := rfl

@[simp, norm_cast] theorem coe_intCast (n : ℤ) : ((n : AlgebraicPlane) : ℂ) = n := rfl

@[simp, norm_cast] theorem coe_ratCast (q : ℚ) : ((q : AlgebraicPlane) : ℂ) = q := rfl

/-- Canonical injective ring homomorphism from `AlgebraicPlane` into `ℂ`. -/
def toComplex : AlgebraicPlane →+* ℂ where
  toFun z := (z : ℂ)
  map_one' := coe_one
  map_mul' := coe_mul
  map_zero' := coe_zero
  map_add' := coe_add

/-- Definitional unfolding of `AlgebraicPlane.toComplex`. -/
theorem toComplex_def : (toComplex : AlgebraicPlane → ℂ) = AlgebraicPlane.val := rfl

@[simp, grind =]
theorem toComplex_apply (z : AlgebraicPlane) : toComplex z = (z : ℂ) := rfl

/-- `AlgebraicPlane.toComplex` is injective. -/
theorem toComplex_injective : Function.Injective toComplex := coe_injective

/-- The imaginary unit `i` as an element of `AlgebraicPlane`. -/
def I : AlgebraicPlane :=
  ⟨Complex.I, ⟨Polynomial.X ^ 2 + 1,
    fun h ↦ by have h0 := congrArg (Polynomial.eval 0) h; norm_num at h0, by simp⟩⟩

/-- Definitional unfolding of `AlgebraicPlane.I`. -/
theorem I_def : (I : AlgebraicPlane).val = Complex.I := rfl

@[simp, grind =]
theorem coe_I : ((I : AlgebraicPlane) : ℂ) = Complex.I := rfl

@[simp]
theorem I_sq : I ^ 2 = -1 := coe_injective <| by simp

/-- The real number `√2` as an element of `AlgebraicPlane`. -/
def sqrtTwo : AlgebraicPlane :=
  ⟨(Real.sqrt 2 : ℂ), ⟨Polynomial.X ^ 2 - Polynomial.C 2,
    fun h ↦ by have h0 := congrArg (Polynomial.eval 0) h; norm_num at h0,
    by
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast,
        Rat.cast_ofNat]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num⟩⟩

/-- Definitional unfolding of `AlgebraicPlane.sqrtTwo`. -/
theorem sqrtTwo_def : sqrtTwo.val = (Real.sqrt 2 : ℂ) := rfl

@[simp, grind =]
theorem coe_sqrtTwo : (sqrtTwo : ℂ) = (Real.sqrt 2 : ℂ) := rfl

/-- `AlgebraicPlane` has dense image in `ℂ` (already via the Gaussian rationals `ℚ + iℚ`). -/
theorem denseRange_toComplex : DenseRange (fun z : AlgebraicPlane ↦ (z : ℂ)) := by
  have hrat2 : DenseRange (fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hdense : DenseRange (fun p : ℚ × ℚ ↦ (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ)) := by
    have hcomp : (fun p : ℚ × ℚ ↦ (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ)) =
        Complex.equivRealProdCLM.symm ∘ fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ)) := by
      ext p; rfl
    rw [hcomp]
    exact Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp
      hrat2 Complex.equivRealProdCLM.symm.continuous
  refine hdense.mono ?_
  rintro _ ⟨⟨q, r⟩, rfl⟩
  refine ⟨(q : AlgebraicPlane) + (r : AlgebraicPlane) * I, ?_⟩
  apply Complex.ext <;> simp

end AlgebraicPlane

/-! ### 3. The Algebraic Unit Circle -/

/-- The algebraic unit circle `{u : AlgebraicPlane // ‖(u : ℂ)‖ = 1}` equipped with the discrete
topology. -/
abbrev AlgUnitCircle : Type := { u : AlgebraicPlane // ‖(u : ℂ)‖ = 1 }

namespace AlgUnitCircle

/-- Extensionality for `AlgUnitCircle`. -/
@[ext]
theorem ext {u v : AlgUnitCircle} (h : (u : AlgebraicPlane) = (v : AlgebraicPlane)) : u = v :=
  Subtype.ext h

/-- Coercion `AlgUnitCircle → AlgebraicPlane` is injective. -/
theorem coe_injective : Function.Injective (fun u : AlgUnitCircle ↦ (u : AlgebraicPlane)) :=
  Subtype.val_injective

/-- Every element of `AlgUnitCircle` has complex modulus `1`. -/
@[simp, grind =]
theorem norm_coe (u : AlgUnitCircle) : ‖((u : AlgebraicPlane) : ℂ)‖ = 1 := u.2

/-- Every element of `AlgUnitCircle` is nonzero in `AlgebraicPlane`. -/
theorem coe_ne_zero (u : AlgUnitCircle) : (u : AlgebraicPlane) ≠ 0 := by
  intro h
  have hn := u.norm_coe
  rw [h, AlgebraicPlane.coe_zero, norm_zero] at hn
  exact absurd hn (by norm_num)

/-- Multiplicative identity on `AlgUnitCircle`. -/
instance instOne : One AlgUnitCircle := { one := ⟨1, by rw [AlgebraicPlane.coe_one, norm_one]⟩ }

/-- Multiplication on `AlgUnitCircle`. -/
instance instMul : Mul AlgUnitCircle :=
  ⟨fun u v ↦ ⟨(u : AlgebraicPlane) * (v : AlgebraicPlane), by simp [u.2, v.2]⟩⟩

/-- Inversion on `AlgUnitCircle`. -/
instance instInv : Inv AlgUnitCircle :=
  ⟨fun u ↦ ⟨(u : AlgebraicPlane)⁻¹, by rw [AlgebraicPlane.coe_inv, norm_inv, u.2, inv_one]⟩⟩

/-- Division on `AlgUnitCircle`. -/
instance instDiv : Div AlgUnitCircle :=
  ⟨fun u v ↦ ⟨(u : AlgebraicPlane) / (v : AlgebraicPlane), by
    rw [AlgebraicPlane.coe_div, norm_div, u.2, v.2, div_one]⟩⟩

/-- Natural power on `AlgUnitCircle`. -/
instance instPowNat : Pow AlgUnitCircle ℕ :=
  ⟨fun u n ↦ ⟨(u : AlgebraicPlane) ^ n, by
    rw [AlgebraicPlane.coe_pow, norm_pow, u.2, one_pow]⟩⟩

/-- Integer power on `AlgUnitCircle`. -/
instance instPowInt : Pow AlgUnitCircle ℤ :=
  ⟨fun u n ↦ ⟨(u : AlgebraicPlane) ^ n, by
    rw [AlgebraicPlane.coe_zpow, norm_zpow, u.2, one_zpow]⟩⟩

/-- Negation on `AlgUnitCircle`. -/
instance instNeg : Neg AlgUnitCircle := ⟨fun u ↦ ⟨-(u : AlgebraicPlane), by simp [u.2]⟩⟩

/-- Commutative multiplicative group structure on `AlgUnitCircle`. -/
instance instCommGroup : CommGroup AlgUnitCircle :=
  Function.Injective.commGroup (M₁ := AlgUnitCircle) (M₂ := Circle)
    (fun u ↦ ⟨((u : AlgebraicPlane) : ℂ), mem_sphere_zero_iff_norm.mpr u.norm_coe⟩)
    (fun _ _ h ↦ ext (AlgebraicPlane.coe_injective (congrArg Subtype.val h)))
    (Circle.ext rfl) (fun _ _ ↦ Circle.ext rfl) (fun _ ↦ Circle.ext rfl)
    (fun _ _ ↦ Circle.ext rfl) (fun _ _ ↦ Circle.ext rfl) (fun _ _ ↦ Circle.ext rfl)

/-- `AlgUnitCircle` is a discrete topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup AlgUnitCircle where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

@[simp, norm_cast] theorem coe_one : ((1 : AlgUnitCircle) : AlgebraicPlane) = 1 := rfl

@[simp, norm_cast] theorem coe_neg (u : AlgUnitCircle) :
    ((-u : AlgUnitCircle) : AlgebraicPlane) = -(u : AlgebraicPlane) := rfl

@[simp, norm_cast] theorem coe_mul (u v : AlgUnitCircle) :
    ((u * v : AlgUnitCircle) : AlgebraicPlane) = u * v := rfl

@[simp, norm_cast] theorem coe_inv (u : AlgUnitCircle) :
    ((u⁻¹ : AlgUnitCircle) : AlgebraicPlane) = (u : AlgebraicPlane)⁻¹ := rfl

@[simp, norm_cast] theorem coe_div (u v : AlgUnitCircle) :
    ((u / v : AlgUnitCircle) : AlgebraicPlane) = u / v := rfl

@[simp, norm_cast] theorem coe_pow (u : AlgUnitCircle) (n : ℕ) :
    ((u ^ n : AlgUnitCircle) : AlgebraicPlane) = (u : AlgebraicPlane) ^ n := rfl

@[simp, norm_cast] theorem coe_zpow (u : AlgUnitCircle) (n : ℤ) :
    ((u ^ n : AlgUnitCircle) : AlgebraicPlane) = (u : AlgebraicPlane) ^ n := rfl

/-- Canonical injective group homomorphism `AlgUnitCircle →* Circle`. -/
def toCircle : AlgUnitCircle →* Circle where
  toFun u := ⟨((u : AlgebraicPlane) : ℂ), mem_sphere_zero_iff_norm.mpr u.norm_coe⟩
  map_one' := Circle.ext rfl
  map_mul' _ _ := Circle.ext rfl

/-- Definitional characterization of `AlgUnitCircle.toCircle` in `ℂ`. -/
theorem toCircle_def (u : AlgUnitCircle) : (toCircle u : ℂ) = ((u : AlgebraicPlane) : ℂ) := rfl

@[simp, grind =] theorem coe_toCircle (u : AlgUnitCircle) :
    (toCircle u : ℂ) = ((u : AlgebraicPlane) : ℂ) := rfl

/-- `AlgUnitCircle.toCircle` is injective. -/
theorem toCircle_injective : Function.Injective toCircle := fun _ _ h ↦
  ext (AlgebraicPlane.coe_injective (congrArg Subtype.val h))

private lemma cayley_norm_eq_one (t : ℝ) :
    ‖(((1 - t ^ 2 : ℂ) + 2 * Complex.I * t) / (1 + t ^ 2))‖ = 1 := by
  rw [norm_div]
  have hnum : ‖(1 - (t : ℂ) ^ 2) + 2 * Complex.I * (t : ℂ)‖ = 1 + t ^ 2 := by
    have hre : ((1 - (t : ℂ) ^ 2) + 2 * Complex.I * (t : ℂ)).re = 1 - t ^ 2 := by simp [sq]
    have him : ((1 - (t : ℂ) ^ 2) + 2 * Complex.I * (t : ℂ)).im = 2 * t := by simp [sq]
    rw [Complex.norm_def, Complex.normSq_apply, hre, him,
      show (1 - t ^ 2) * (1 - t ^ 2) + 2 * t * (2 * t) = (1 + t ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hden : ‖(1 + (t : ℂ) ^ 2)‖ = 1 + t ^ 2 := by
    rw [show (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnum, hden, div_self (by positivity)]

/-- Rational Cayley parameterization `t ↦ ((1 - t²) + 2it) / (1 + t²)` landing in
`AlgUnitCircle`. -/
def cayley (t : ℚ) : AlgUnitCircle :=
  ⟨((1 - (t : AlgebraicPlane) ^ 2) + 2 * AlgebraicPlane.I * (t : AlgebraicPlane)) /
      (1 + (t : AlgebraicPlane) ^ 2), by
    have h : (((((1 - (t : AlgebraicPlane) ^ 2) + 2 * AlgebraicPlane.I * (t : AlgebraicPlane)) /
        (1 + (t : AlgebraicPlane) ^ 2) : AlgebraicPlane) : ℂ)) =
        ((1 - ((t : ℝ) : ℂ) ^ 2) + 2 * Complex.I * ((t : ℝ) : ℂ)) /
          (1 + ((t : ℝ) : ℂ) ^ 2) := by
      simp only [AlgebraicPlane.coe_div, AlgebraicPlane.coe_add, AlgebraicPlane.coe_sub,
        AlgebraicPlane.coe_mul, AlgebraicPlane.coe_pow, AlgebraicPlane.coe_one,
        AlgebraicPlane.coe_I, AlgebraicPlane.coe_ratCast]
      norm_cast
    rw [h]; exact cayley_norm_eq_one (t : ℝ)⟩

/-- Definitional unfolding of `AlgUnitCircle.cayley`. -/
theorem cayley_def (t : ℚ) :
    (cayley t : AlgebraicPlane) =
      ((1 - (t : AlgebraicPlane) ^ 2) + 2 * AlgebraicPlane.I * (t : AlgebraicPlane)) /
        (1 + (t : AlgebraicPlane) ^ 2) :=
  rfl

@[simp, grind =]
theorem coe_cayley (t : ℚ) : ((cayley t : AlgebraicPlane) : ℂ) =
    ((1 - (t : ℂ) ^ 2) + 2 * Complex.I * (t : ℂ)) / (1 + (t : ℂ) ^ 2) := by
  change (((((1 - (t : AlgebraicPlane) ^ 2) + 2 * AlgebraicPlane.I * (t : AlgebraicPlane)) /
      (1 + (t : AlgebraicPlane) ^ 2) : AlgebraicPlane) : ℂ)) = _
  simp only [AlgebraicPlane.coe_div, AlgebraicPlane.coe_add, AlgebraicPlane.coe_sub,
    AlgebraicPlane.coe_mul, AlgebraicPlane.coe_pow, AlgebraicPlane.coe_one,
    AlgebraicPlane.coe_I, AlgebraicPlane.coe_ratCast]
  norm_cast

/-- `AlgUnitCircle` has dense image in `Circle` via the rational Cayley parameterization together
with `-1`. -/
theorem denseRange_toCircle : DenseRange toCircle := by
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro z
  by_cases hz : z = -1
  · subst hz; exact subset_closure ⟨-1, Circle.ext (by simp)⟩
  · let f : ℝ → Circle := fun t ↦
      ⟨((1 - (t : ℂ) ^ 2) + 2 * Complex.I * (t : ℂ)) / (1 + (t : ℂ) ^ 2),
        mem_sphere_zero_iff_norm.mpr (cayley_norm_eq_one t)⟩
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun t h0 ↦ ?_) _
      have hre' : 1 + t ^ 2 = 0 := by simpa [sq] using congrArg Complex.re h0
      linarith [sq_nonneg t]
    let x : ℝ := (z : ℂ).re
    let y : ℝ := (z : ℂ).im
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have hn := z.normSq_coe; rw [Complex.normSq_apply] at hn; simpa [x, y, sq] using hn
    have h1x : 1 + x ≠ 0 := by
      intro hx; have hx' : x = -1 := by linarith
      have hy0 : y = 0 := by nlinarith
      exact hz (Circle.ext (Complex.ext (by simp [x, hx']) (by simp [y, hy0])))
    let t : ℝ := y / (1 + x)
    have hsq : (1 + x) ^ 2 + y ^ 2 = 2 * (1 + x) := by linear_combination hxy
    have hre_eq : (1 - t ^ 2) / (1 + t ^ 2) = x := by dsimp [t]; field_simp [h1x]; nlinarith [hxy]
    have him_eq : (2 * t) / (1 + t ^ 2) = y := by
      dsimp [t]; field_simp [h1x]; linear_combination -y * hsq
    have hfz : f t = z := Circle.ext <| by
      have hdenR : 1 + t ^ 2 ≠ 0 := by positivity
      change ((1 - (t : ℂ) ^ 2) + 2 * Complex.I * (t : ℂ)) / (1 + (t : ℂ) ^ 2) = (z : ℂ)
      rw [show ((1 - (t : ℂ) ^ 2) + 2 * Complex.I * (t : ℂ)) =
          (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        show (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        add_div, mul_div_right_comm]
      norm_cast; rw [hre_eq, him_eq]; exact Complex.re_add_im (z : ℂ)
    have himg : f '' closure (Set.range ((↑) : ℚ → ℝ)) ⊆
        closure (f '' Set.range ((↑) : ℚ → ℝ)) := image_closure_subset_closure_image hf_cont
    rw [← hfz]
    refine closure_mono ?_
      (himg ⟨t, (Rat.denseRange_cast (𝕜 := ℝ)).closure_range.symm ▸ mem_univ _, rfl⟩)
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨cayley q, Circle.ext (by rw [coe_toCircle, coe_cayley]; simp [f])⟩

end AlgUnitCircle

/-! ### 4. Pontryagin Dual, Evaluation Characters, and Rotation Action -/

/-- `Multiplicative AlgebraicPlane` is countable since `AlgebraicPlane` is countable. -/
instance instCountableMultiplicativeAlgebraicPlane :
    Countable (Multiplicative AlgebraicPlane) :=
  Multiplicative.toAdd.injective.countable

/-- The compact Hausdorff second-countable Pontryagin dual of the discrete additive group
`AlgebraicPlane`. -/
abbrev AlgPlaneDual : Type := PontryaginDual (Multiplicative AlgebraicPlane)

/-- Borel measurable space on `AlgPlaneDual`. -/
noncomputable instance instMeasurableSpaceAlgPlaneDual : MeasurableSpace AlgPlaneDual :=
  borel AlgPlaneDual

/-- `AlgPlaneDual` is a Borel space with respect to its compact-open topology. -/
instance instBorelSpaceAlgPlaneDual : BorelSpace AlgPlaneDual := ⟨rfl⟩

namespace AlgebraicPlane

/-- Evaluation character at `z : AlgebraicPlane` on `AlgPlaneDual`:
`evalChar z d = d (Multiplicative.ofAdd z)`. -/
def evalChar (z : AlgebraicPlane) : AlgPlaneDual →* Circle where
  toFun d := d (Multiplicative.ofAdd z)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `AlgebraicPlane.evalChar`. -/
theorem evalChar_def (z : AlgebraicPlane) (d : AlgPlaneDual) :
    evalChar z d = d (Multiplicative.ofAdd z) := rfl

@[simp, grind =] theorem evalChar_apply (z : AlgebraicPlane) (d : AlgPlaneDual) :
    evalChar z d = d (Multiplicative.ofAdd z) := rfl

/-- The evaluation character at `0 : AlgebraicPlane` is `1`. -/
@[grind =] theorem evalChar_zero : evalChar 0 = 1 := MonoidHom.ext fun d ↦ map_one d

/-- Multiplicative additivity of `evalChar` in the frequency parameter. -/
@[grind =] theorem evalChar_add (z w : AlgebraicPlane) :
    evalChar (z + w) = evalChar z * evalChar w := MonoidHom.ext fun d ↦ by simp [ofAdd_add]

/-- Inversion property of `evalChar` under negation. -/
@[grind =] theorem evalChar_neg (z : AlgebraicPlane) : evalChar (-z) = (evalChar z)⁻¹ :=
  MonoidHom.ext fun d ↦ by simp [ofAdd_neg]

/-- Evaluation at a fixed `z : AlgebraicPlane` is continuous on `AlgPlaneDual`. -/
@[continuity, fun_prop]
theorem continuous_evalChar (z : AlgebraicPlane) : Continuous (evalChar z) :=
  continuous_eval_const (F := Multiplicative AlgebraicPlane →ₜ* Circle) (Multiplicative.ofAdd z)

/-- Complex-valued evaluation at a fixed `z : AlgebraicPlane` is continuous on `AlgPlaneDual`. -/
@[continuity, fun_prop]
theorem continuous_coe_evalChar (z : AlgebraicPlane) :
    Continuous (fun d : AlgPlaneDual ↦ (evalChar z d : ℂ)) :=
  continuous_subtype_val.comp (continuous_evalChar z)

/-- Complex-valued evaluation at `z` is integrable against every finite measure on
`AlgPlaneDual`. -/
theorem integrable_coe_evalChar (z : AlgebraicPlane) (μ : Measure AlgPlaneDual)
    [IsFiniteMeasure μ] : Integrable (fun d : AlgPlaneDual ↦ (evalChar z d : ℂ)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_coe_evalChar z).aestronglyMeasurable
    (.of_forall fun d ↦ by simp)

end AlgebraicPlane

namespace AlgUnitCircle

/-- Multiplicative rotation action of `u : AlgUnitCircle` on `AlgPlaneDual` by precomposing
characters with multiplication by `u`. -/
def dualAct (u : AlgUnitCircle) : AlgPlaneDual ≃ₜ* AlgPlaneDual :=
  let m : AlgUnitCircle → (Multiplicative AlgebraicPlane →ₜ* Multiplicative AlgebraicPlane) :=
    fun v ↦
      { toFun z := Multiplicative.ofAdd ((v : AlgebraicPlane) * z.toAdd)
        map_one' := by simp
        map_mul' a b := by simp [mul_add, ofAdd_add]
        continuous_toFun := continuous_of_discreteTopology }
  { toFun := PontryaginDual.map (m u)
    invFun := PontryaginDual.map (m u⁻¹)
    left_inv d := PontryaginDual.ext fun z ↦ by
      dsimp only [PontryaginDual.map_apply, m]
      have hmul : (u : AlgebraicPlane) * ((u⁻¹ : AlgUnitCircle) : AlgebraicPlane) = 1 := by
        rw [← coe_mul, mul_inv_cancel, coe_one]
      change d (Multiplicative.ofAdd
        ((u : AlgebraicPlane) * (((u⁻¹ : AlgUnitCircle) : AlgebraicPlane) * z.toAdd))) = d z
      rw [← mul_assoc, hmul, one_mul, ofAdd_toAdd]
    right_inv d := PontryaginDual.ext fun z ↦ by
      dsimp only [PontryaginDual.map_apply, m]
      have hmul : ((u⁻¹ : AlgUnitCircle) : AlgebraicPlane) * (u : AlgebraicPlane) = 1 := by
        rw [← coe_mul, inv_mul_cancel, coe_one]
      change d (Multiplicative.ofAdd
        (((u⁻¹ : AlgUnitCircle) : AlgebraicPlane) * ((u : AlgebraicPlane) * z.toAdd))) = d z
      rw [← mul_assoc, hmul, one_mul, ofAdd_toAdd]
    map_mul' d₁ d₂ := (PontryaginDual.map (m u)).map_mul d₁ d₂
    continuous_toFun := (PontryaginDual.map (m u)).continuous
    continuous_invFun := (PontryaginDual.map (m u⁻¹)).continuous }

/-- Definitional unfolding of `AlgUnitCircle.dualAct`. -/
theorem dualAct_def (u : AlgUnitCircle) (d : AlgPlaneDual) (z : AlgebraicPlane) :
    dualAct u d (Multiplicative.ofAdd z) = d (Multiplicative.ofAdd ((u : AlgebraicPlane) * z)) :=
  rfl

@[simp, grind =] theorem dualAct_apply_apply (u : AlgUnitCircle) (d : AlgPlaneDual)
    (z : AlgebraicPlane) :
    dualAct u d (Multiplicative.ofAdd z) = d (Multiplicative.ofAdd ((u : AlgebraicPlane) * z)) :=
  rfl

/-- `dualAct 1` is the identity automorphism of `AlgPlaneDual`. -/
@[grind =] theorem dualAct_one : dualAct 1 = ContinuousMulEquiv.refl AlgPlaneDual := by
  ext d z
  have hz : z = Multiplicative.ofAdd z.toAdd := (ofAdd_toAdd z).symm
  rw [hz, ContinuousMulEquiv.coe_refl, id_eq, dualAct_apply_apply, coe_one, one_mul]

@[simp, grind =] theorem dualAct_one_apply (d : AlgPlaneDual) : dualAct 1 d = d :=
  DFunLike.congr_fun dualAct_one d

@[simp, grind =] theorem dualAct_mul (u v : AlgUnitCircle) (d : AlgPlaneDual) :
    dualAct (u * v) d = dualAct u (dualAct v d) := by
  refine PontryaginDual.ext fun z ↦ ?_
  have hz : z = Multiplicative.ofAdd z.toAdd := (ofAdd_toAdd z).symm
  rw [hz, dualAct_apply_apply, dualAct_apply_apply, dualAct_apply_apply]
  congr 2; rw [coe_mul]; ring

@[simp, grind =] theorem dualAct_symm (u : AlgUnitCircle) : (dualAct u).symm = dualAct u⁻¹ := by
  ext d z; rfl

@[simp, grind =] theorem evalChar_dualAct (z : AlgebraicPlane) (u : AlgUnitCircle)
    (d : AlgPlaneDual) :
    AlgebraicPlane.evalChar z (dualAct u d) =
      AlgebraicPlane.evalChar ((u : AlgebraicPlane) * z) d := rfl

/-- Continuity of `AlgUnitCircle.dualAct u` on `AlgPlaneDual`. -/
@[continuity, fun_prop] theorem continuous_dualAct (u : AlgUnitCircle) : Continuous (dualAct u) :=
  (dualAct u).continuous

/-- Borel measurability of `AlgUnitCircle.dualAct u` on `AlgPlaneDual`. -/
@[fun_prop] theorem measurable_dualAct (u : AlgUnitCircle) : Measurable (dualAct u) :=
  (continuous_dualAct u).measurable

/-- Each `AlgUnitCircle.dualAct u` preserves the normalized Haar probability measure on
`AlgPlaneDual`. -/
theorem measurePreserving_dualAct (u : AlgUnitCircle) :
    MeasurePreserving (dualAct u)
      (TauCeti.haarProb AlgPlaneDual) (TauCeti.haarProb AlgPlaneDual) := by
  refine ⟨measurable_dualAct u, ?_⟩
  let μ : Measure AlgPlaneDual := TauCeti.haarProb AlgPlaneDual
  have hleft : (μ.map (dualAct u)).IsMulLeftInvariant := by
    refine ⟨fun d₀ ↦ ?_⟩
    rw [Measure.map_map (measurable_const_mul d₀) (measurable_dualAct u)]
    have hcomp : (fun d : AlgPlaneDual ↦ d₀ * d) ∘ (dualAct u) =
        (dualAct u) ∘ fun d : AlgPlaneDual ↦ (dualAct u).symm d₀ * d := by
      ext d z
      simp only [Function.comp_apply, PontryaginDual.mul_apply, map_mul]
      rw [(dualAct u).apply_symm_apply d₀]
    rw [hcomp, ← Measure.map_map (measurable_dualAct u) (measurable_const_mul _),
      MeasureTheory.map_mul_left_eq_self]
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq (μ.map (dualAct u)) μ <| by
    rw [Measure.map_apply (measurable_dualAct u) MeasurableSet.univ, preimage_univ]

end AlgUnitCircle

/-! ### 5. Continuous Character Embedding, Orthogonality, and Haar Nullity -/

namespace AlgebraicPlane

/-- Continuous character of `AlgebraicPlane` associated to a frequency `ξ : ℂ`:
`z ↦ exp (i * ⟪ξ, (z : ℂ)⟫_ℝ)`. -/
def contChar (ξ : ℂ) : AlgPlaneDual where
  toFun z := Circle.exp (inner ℝ ξ (z.toAdd : ℂ))
  map_one' := by simp
  map_mul' a b := by simp [inner_add_right, Circle.exp_add]
  continuous_toFun := continuous_of_discreteTopology

/-- Definitional unfolding of `AlgebraicPlane.contChar`. -/
theorem contChar_def (ξ : ℂ) (z : AlgebraicPlane) :
    contChar ξ (Multiplicative.ofAdd z) = Circle.exp (inner ℝ ξ (z : ℂ)) := rfl

@[simp, grind =] theorem contChar_apply (ξ : ℂ) (z : AlgebraicPlane) :
    contChar ξ (Multiplicative.ofAdd z) = Circle.exp (inner ℝ ξ (z : ℂ)) := rfl

/-- The continuous character at frequency `0 : ℂ` is the trivial character `1`. -/
@[grind =] theorem contChar_zero : contChar 0 = 1 := PontryaginDual.ext fun z ↦ by
  have hz : z = Multiplicative.ofAdd z.toAdd := (ofAdd_toAdd z).symm
  rw [hz, contChar_apply, inner_zero_left, Circle.exp_zero, PontryaginDual.one_apply]

/-- Additivity of `contChar` in frequency: `contChar (ξ + η) = contChar ξ * contChar η`. -/
@[grind =] theorem contChar_add (ξ η : ℂ) :
    contChar (ξ + η) = contChar ξ * contChar η := PontryaginDual.ext fun z ↦ by
  have hz : z = Multiplicative.ofAdd z.toAdd := (ofAdd_toAdd z).symm
  rw [hz, contChar_apply, PontryaginDual.mul_apply, contChar_apply, contChar_apply,
    inner_add_left, Circle.exp_add]

/-- Negation of frequency corresponds to group inversion: `contChar (-ξ) = (contChar ξ)⁻¹`. -/
@[grind =] theorem contChar_neg (ξ : ℂ) : contChar (-ξ) = (contChar ξ)⁻¹ :=
  PontryaginDual.ext fun z ↦ by
    have hz : z = Multiplicative.ofAdd z.toAdd := (ofAdd_toAdd z).symm
    rw [hz, contChar_apply, PontryaginDual.inv_apply, contChar_apply, inner_neg_left,
      Circle.exp_neg]

/-- Difference of frequencies gives quotient: `contChar (ξ - η) = contChar ξ / contChar η`. -/
@[grind =] theorem contChar_sub (ξ η : ℂ) : contChar (ξ - η) = contChar ξ / contChar η := by
  rw [sub_eq_add_neg, contChar_add, contChar_neg, div_eq_mul_inv]

/-- Bundled group homomorphism `Multiplicative ℂ →* AlgPlaneDual` of Euclidean-continuous
characters. -/
def contCharHom : Multiplicative ℂ →* AlgPlaneDual where
  toFun ξ := contChar (Multiplicative.toAdd ξ)
  map_one' := contChar_zero
  map_mul' ξ η := contChar_add (Multiplicative.toAdd ξ) (Multiplicative.toAdd η)

/-- Definitional unfolding of `AlgebraicPlane.contCharHom`. -/
theorem contCharHom_def (ξ : Multiplicative ℂ) :
    contCharHom ξ = contChar (Multiplicative.toAdd ξ) := rfl

@[simp, grind =] theorem contCharHom_apply (ξ : Multiplicative ℂ) :
    contCharHom ξ = contChar (Multiplicative.toAdd ξ) := rfl

/-- `AlgebraicPlane.contChar` is continuous from `ℂ` to `AlgPlaneDual`. -/
@[continuity, fun_prop] theorem continuous_contChar : Continuous contChar := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  refine continuous_prod_of_discrete_right.mpr fun z ↦ ?_
  change Continuous fun ξ : ℂ ↦ Circle.exp (inner ℝ ξ (z.toAdd : ℂ))
  exact Circle.exp.continuous.comp (continuous_id.inner continuous_const)

/-- `AlgebraicPlane.contCharHom` is continuous from `Multiplicative ℂ` to `AlgPlaneDual`. -/
@[continuity, fun_prop] theorem continuous_contCharHom : Continuous contCharHom :=
  continuous_contChar.comp continuous_toAdd

private lemma real_eq_zero_of_forall_rat_circleExp_eq_one {r : ℝ}
    (hr : ∀ q : ℚ, Circle.exp ((q : ℝ) * r) = 1) : r = 0 := by
  have hreal : ∀ t : ℝ, Circle.exp (t * r) = 1 := fun t ↦
    congrFun ((Rat.denseRange_cast (𝕜 := ℝ)).equalizer
      (Circle.exp.continuous.comp (continuous_id.mul continuous_const)) continuous_const
      (funext hr)) t
  by_contra hne
  have hpi := hreal (Real.pi / r)
  rw [div_mul_cancel₀ _ hne] at hpi
  have hc := congrArg Subtype.val hpi
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hc
  norm_num at hc

private lemma eq_zero_of_forall_rat_contChar_eq_one {ξ : ℂ}
    (hq : ∀ q : ℚ, contChar ξ (Multiplicative.ofAdd (q : AlgebraicPlane)) = 1)
    (hiq : ∀ q : ℚ, contChar ξ (Multiplicative.ofAdd ((q : AlgebraicPlane) * I)) = 1) :
    ξ = 0 := by
  refine Complex.ext ?_ ?_
  · refine real_eq_zero_of_forall_rat_circleExp_eq_one fun q ↦ ?_
    have h := hq q
    rw [contChar_apply] at h
    simpa [Complex.inner, mul_comm] using h
  · refine real_eq_zero_of_forall_rat_circleExp_eq_one fun q ↦ ?_
    have h := hiq q
    rw [contChar_apply] at h
    simpa [Complex.inner, mul_comm] using h

/-- `AlgebraicPlane.contChar` is injective (detected already on `ℚ ∪ iℚ`). -/
theorem injective_contChar : Function.Injective contChar := by
  intro ξ η h
  have hsub : contChar (ξ - η) = 1 := by rw [contChar_sub, h, div_self']
  exact sub_eq_zero.mp <| eq_zero_of_forall_rat_contChar_eq_one
    (fun q ↦ by simpa using DFunLike.congr_fun hsub (Multiplicative.ofAdd (q : AlgebraicPlane)))
    (fun q ↦ by
      simpa using DFunLike.congr_fun hsub (Multiplicative.ofAdd ((q : AlgebraicPlane) * I)))

/-- `AlgebraicPlane.contCharHom` is injective. -/
theorem injective_contCharHom : Function.Injective contCharHom :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (injective_contChar h)

@[simp, grind =]
theorem contChar_eq_one_iff {ξ : ℂ} : contChar ξ = 1 ↔ ξ = 0 := by
  rw [← contChar_zero]; exact injective_contChar.eq_iff

/-- **Haar orthogonality of evaluation characters**: the normalized Haar integral of `evalChar z`
on `AlgPlaneDual` is `1` when `z = 0` and `0` otherwise. -/
theorem integral_evalChar_haarProb (z : AlgebraicPlane) :
    ∫ d : AlgPlaneDual, (evalChar z d : ℂ) ∂(TauCeti.haarProb AlgPlaneDual) =
      by classical exact if z = 0 then 1 else 0 := by
  classical
  split_ifs with hz
  · subst hz; simp
  · have hzC : (z : ℂ) ≠ 0 := fun h ↦ hz (coe_injective h)
    let ξ : ℂ := (Real.pi / ‖(z : ℂ)‖ ^ 2) • (z : ℂ)
    have hd₀ : evalChar z (contChar ξ) = -1 := by
      rw [evalChar_apply, contChar_apply]
      have hinner : inner ℝ ξ (z : ℂ) = Real.pi := by
        simp only [ξ, real_inner_smul_left, real_inner_self_eq_norm_sq]
        exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzC))
      rw [hinner]
      exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
    refine MeasureTheory.integral_eq_zero_of_mul_left_eq_neg (g := contChar ξ) fun d ↦ ?_
    rw [evalChar_apply, PontryaginDual.mul_apply, Circle.coe_mul, ← evalChar_apply, hd₀,
      Circle.coe_neg, Circle.coe_one, neg_one_mul]
    rfl

/-- **Orthonormality of evaluation characters**: `∫ evalChar z * star (evalChar w)` equals `1` if
`z = w` and `0` otherwise. -/
theorem integral_evalChar_mul_star_haarProb (z w : AlgebraicPlane) :
    ∫ d : AlgPlaneDual, (evalChar z d : ℂ) * star (evalChar w d : ℂ)
      ∂(TauCeti.haarProb AlgPlaneDual) =
      by classical exact if z = w then 1 else 0 := by
  classical
  have hfun : (fun d : AlgPlaneDual ↦ (evalChar z d : ℂ) * star (evalChar w d : ℂ)) =
      fun d : AlgPlaneDual ↦ (evalChar (z - w) d : ℂ) := by
    ext d
    rw [sub_eq_add_neg, evalChar_add, evalChar_neg, MonoidHom.mul_apply, MonoidHom.inv_apply,
      Circle.coe_mul, Circle.coe_inv_eq_conj]
    rfl
  rw [hfun, integral_evalChar_haarProb (z - w), sub_eq_zero]

/-- The subgroup `contCharSubgroup ≤ AlgPlaneDual` of Euclidean-continuous characters. -/
def contCharSubgroup : Subgroup AlgPlaneDual := contCharHom.range

/-- Definitional unfolding of `AlgebraicPlane.contCharSubgroup`. -/
theorem contCharSubgroup_def : contCharSubgroup = contCharHom.range := rfl

@[simp, grind =]
theorem mem_contCharSubgroup_iff {d : AlgPlaneDual} :
    d ∈ contCharSubgroup ↔ ∃ ξ : ℂ, contChar ξ = d := by
  simp only [contCharSubgroup, MonoidHom.mem_range, contCharHom_apply]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨Multiplicative.toAdd ξ, hξ⟩,
    fun ⟨ξ, hξ⟩ ↦ ⟨Multiplicative.ofAdd ξ, hξ⟩⟩

/-- `contCharSubgroup` is $\sigma$-compact as `⋃ m : ℕ, contChar '' Metric.closedBall 0 m`. -/
theorem isSigmaCompact_contCharSubgroup :
    IsSigmaCompact (contCharSubgroup : Set AlgPlaneDual) := by
  have heq : (contCharSubgroup : Set AlgPlaneDual) =
      ⋃ m : ℕ, contChar '' Metric.closedBall (0 : ℂ) (m : ℝ) := by
    ext d
    simp only [SetLike.mem_coe, mem_contCharSubgroup_iff, mem_iUnion, mem_image,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ let ⟨m, hm⟩ := exists_nat_ge ‖ξ‖; ⟨m, ξ, hm, hξ⟩,
      fun ⟨_, ξ, _, hξ⟩ ↦ ⟨ξ, hξ⟩⟩
  rw [heq]
  exact ⟨fun m ↦ contChar '' Metric.closedBall (0 : ℂ) (m : ℝ),
    fun m ↦ (isCompact_closedBall (0 : ℂ) (m : ℝ)).image continuous_contChar, rfl⟩

/-- `contCharSubgroup` is a Borel measurable subset of `AlgPlaneDual`. -/
theorem measurableSet_contCharSubgroup :
    MeasurableSet (contCharSubgroup : Set AlgPlaneDual) := by
  obtain ⟨K, hKc, hKu⟩ := isSigmaCompact_contCharSubgroup
  rw [← hKu]
  exact MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet

/-- Action of `AlgUnitCircle.dualAct u` on the continuous character `contChar ξ`. -/
@[simp, grind =]
theorem dualAct_contChar (u : AlgUnitCircle) (ξ : ℂ) :
    AlgUnitCircle.dualAct u (contChar ξ) = contChar (star ((u : AlgebraicPlane) : ℂ) * ξ) := by
  refine PontryaginDual.ext fun z ↦ ?_
  have hz : z = Multiplicative.ofAdd z.toAdd := (ofAdd_toAdd z).symm
  rw [hz, AlgUnitCircle.dualAct_apply_apply, contChar_apply, contChar_apply,
    Complex.inner, Complex.inner]
  simp only [coe_mul, RCLike.star_def, map_mul, Complex.conj_conj]
  congr 2; ring

/-- `AlgUnitCircle.dualAct u` preserves membership in `contCharSubgroup`. -/
theorem dualAct_mem_contCharSubgroup_iff (u : AlgUnitCircle) {d : AlgPlaneDual} :
    AlgUnitCircle.dualAct u d ∈ contCharSubgroup ↔ d ∈ contCharSubgroup := by
  constructor
  · intro hd
    obtain ⟨ξ, hξ⟩ := mem_contCharSubgroup_iff.mp hd
    refine mem_contCharSubgroup_iff.mpr ⟨((u : AlgebraicPlane) : ℂ) * ξ, ?_⟩
    have hmul : star ((u : AlgebraicPlane) : ℂ) * (((u : AlgebraicPlane) : ℂ) * ξ) = ξ := by
      have hu : star ((u : AlgebraicPlane) : ℂ) * ((u : AlgebraicPlane) : ℂ) = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', u.norm_coe]; norm_num
      rw [← mul_assoc, hu, one_mul]
    apply (AlgUnitCircle.dualAct u).injective
    rw [dualAct_contChar, hmul, hξ]
  · intro hd
    obtain ⟨ξ, rfl⟩ := mem_contCharSubgroup_iff.mp hd
    rw [dualAct_contChar]
    exact mem_contCharSubgroup_iff.mpr ⟨_, rfl⟩

@[simp]
theorem image_dualAct_contCharSubgroup (u : AlgUnitCircle) :
    AlgUnitCircle.dualAct u '' (contCharSubgroup : Set AlgPlaneDual) =
      (contCharSubgroup : Set AlgPlaneDual) := by
  ext d
  refine ⟨fun ⟨_, hd₀, hd⟩ ↦ hd ▸ (dualAct_mem_contCharSubgroup_iff u).mpr hd₀, fun hd ↦
    ⟨AlgUnitCircle.dualAct u⁻¹ d, (dualAct_mem_contCharSubgroup_iff u⁻¹).mpr hd, ?_⟩⟩
  rw [← AlgUnitCircle.dualAct_mul, mul_inv_cancel u, AlgUnitCircle.dualAct_one,
    ContinuousMulEquiv.coe_refl, id_eq]

@[simp]
theorem preimage_dualAct_contCharSubgroup (u : AlgUnitCircle) :
    AlgUnitCircle.dualAct u ⁻¹' (contCharSubgroup : Set AlgPlaneDual) =
      (contCharSubgroup : Set AlgPlaneDual) := by
  ext d; exact dualAct_mem_contCharSubgroup_iff u

private lemma linearIndependent_one_I_sqrtTwo : LinearIndependent ℚ ![1, I, sqrtTwo] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : (c 0 : AlgebraicPlane) + (c 1 : AlgebraicPlane) * I +
      (c 2 : AlgebraicPlane) * sqrtTwo = 0 := by
    simpa [Fin.sum_univ_three, Algebra.smul_def] using hc
  have hC : ((c 0 : ℚ) : ℂ) + ((c 1 : ℚ) : ℂ) * Complex.I +
      ((c 2 : ℚ) : ℂ) * (Real.sqrt 2 : ℂ) = 0 := by
    have hv := congrArg (fun z : AlgebraicPlane ↦ (z : ℂ)) hc'
    simpa only [coe_add, coe_mul, coe_ratCast, coe_I, coe_sqrtTwo, coe_zero] using hv
  have him : (c 1 : ℝ) = 0 := by simpa using congrArg Complex.im hC
  have hc1 : c 1 = 0 := by simpa using him
  have hre : (c 0 : ℝ) + (c 2 : ℝ) * Real.sqrt 2 = 0 := by
    simpa [him] using congrArg Complex.re hC
  have hc2 : c 2 = 0 := by
    by_contra hne
    have hrat : Real.sqrt 2 = ((-c 0 / c 2 : ℚ) : ℝ) := by
      push_cast
      have hneR : (c 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      field_simp [hneR]; linarith
    exact irrational_sqrt_two ⟨-c 0 / c 2, hrat.symm⟩
  have hc0 : c 0 = 0 := by simpa [hc2] using hre
  intro i; fin_cases i <;> assumption

private lemma exists_ratLinear_one_I_sqrtTwo :
    ∃ L : AlgebraicPlane →ₗ[ℚ] ℚ, L 1 = 0 ∧ L I = 0 ∧ L sqrtTwo = 1 := by
  let v : Fin 3 → AlgebraicPlane := ![1, I, sqrtTwo]
  have hv : LinearIndependent ℚ v := linearIndependent_one_I_sqrtTwo
  let S : Submodule ℚ AlgebraicPlane := Submodule.span ℚ (Set.range v)
  let b : Module.Basis (Fin 3) ℚ S := Module.Basis.span hv
  let f₀ : S →ₗ[ℚ] ℚ := b.constr ℚ ![0, 0, 1]
  obtain ⟨L, hL⟩ := f₀.exists_extend
  have hval : ∀ i : Fin 3, L (v i) = (![0, 0, 1] : Fin 3 → ℚ) i := fun i ↦ by
    have hi := congrArg (fun g : S →ₗ[ℚ] ℚ ↦ g (b i)) hL
    have hbi : ((b i : S) : AlgebraicPlane) = v i := by rw [Module.Basis.span_apply]
    simpa [hbi, f₀, Module.Basis.constr_basis] using hi
  exact ⟨L, hval 0, hval 1, hval 2⟩

/-- **Haar nullity of the continuous character subgroup**: `contCharSubgroup` has
`TauCeti.haarProb`-measure zero in `AlgPlaneDual`. -/
theorem haarProb_contCharSubgroup_eq_zero :
    TauCeti.haarProb AlgPlaneDual (contCharSubgroup : Set AlgPlaneDual) = 0 := by
  obtain ⟨L, hL1, hLI, hLsqrt⟩ := exists_ratLinear_one_I_sqrtTwo
  let χ : ℝ → AlgPlaneDual := fun t ↦
    { toFun z := Circle.exp (t * (L z.toAdd : ℝ))
      map_one' := by simp
      map_mul' a b := by simp [map_add, mul_add, Circle.exp_add]
      continuous_toFun := continuous_of_discreteTopology }
  have hχ_sub : ∀ s t : ℝ, χ s * (χ t)⁻¹ = χ (s - t) := fun s t ↦
    PontryaginDual.ext fun z ↦ by
      change Circle.exp (s * (L z.toAdd : ℝ)) * (Circle.exp (t * (L z.toAdd : ℝ)))⁻¹ =
        Circle.exp ((s - t) * (L z.toAdd : ℝ))
      rw [← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
  have hχ_not_mem : ∀ {s : ℝ}, 0 < |s| → |s| < 2 * Real.pi → χ s ∉ contCharSubgroup := by
    intro s hs_pos hs_lt hmem
    obtain ⟨ξ, hξ⟩ := mem_contCharSubgroup_iff.mp hmem
    have hq : ∀ q : ℚ, contChar ξ (Multiplicative.ofAdd (q : AlgebraicPlane)) = 1 := fun q ↦ by
      have hLq : L (q : AlgebraicPlane) = 0 := by
        rw [show (q : AlgebraicPlane) = q • (1 : AlgebraicPlane) by simp, map_smul, hL1, smul_zero]
      have hval := DFunLike.congr_fun hξ (Multiplicative.ofAdd (q : AlgebraicPlane))
      change contChar ξ (Multiplicative.ofAdd (q : AlgebraicPlane)) =
        Circle.exp (s * (L (q : AlgebraicPlane) : ℝ)) at hval
      simpa [hLq] using hval
    have hiq : ∀ q : ℚ,
        contChar ξ (Multiplicative.ofAdd ((q : AlgebraicPlane) * I)) = 1 := fun q ↦ by
      have hLq : L ((q : AlgebraicPlane) * I) = 0 := by
        rw [show (q : AlgebraicPlane) * I = q • I by simp [Algebra.smul_def],
          map_smul, hLI, smul_zero]
      have hval := DFunLike.congr_fun hξ (Multiplicative.ofAdd ((q : AlgebraicPlane) * I))
      change contChar ξ (Multiplicative.ofAdd ((q : AlgebraicPlane) * I)) =
        Circle.exp (s * (L ((q : AlgebraicPlane) * I) : ℝ)) at hval
      simpa [hLq] using hval
    rw [eq_zero_of_forall_rat_contChar_eq_one hq hiq, contChar_zero] at hξ
    have hsqrt := DFunLike.congr_fun hξ (Multiplicative.ofAdd sqrtTwo)
    change (1 : Circle) = Circle.exp (s * (L sqrtTwo : ℝ)) at hsqrt
    rw [hLsqrt, Rat.cast_one, mul_one] at hsqrt
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hsqrt.symm
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hs_pos hs_lt
    have hk_int : (0 : ℤ) < |k| ∧ |k| < 1 :=
      ⟨by exact_mod_cast (by nlinarith [Real.two_pi_pos] : (0 : ℝ) < |(k : ℝ)|),
        by exact_mod_cast (by nlinarith [Real.two_pi_pos] : |(k : ℝ)| < 1)⟩
    omega
  let t : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  let S : ℕ → Set AlgPlaneDual := fun n ↦
    (fun d ↦ χ (t n) * d) '' (contCharSubgroup : Set AlgPlaneDual)
  have hS_pre : ∀ n : ℕ,
      S n = (fun d ↦ (χ (t n))⁻¹ * d) ⁻¹' (contCharSubgroup : Set AlgPlaneDual) := fun n ↦ by
    ext d
    simp only [S, mem_image, SetLike.mem_coe, mem_preimage]
    exact ⟨fun ⟨_, hd₀, hd⟩ ↦ by simpa [← hd, mul_assoc] using hd₀,
      fun hd ↦ ⟨(χ (t n))⁻¹ * d, hd, by simp [← mul_assoc]⟩⟩
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (hS_pre n).symm ▸ measurableSet_contCharSubgroup.preimage (measurable_const_mul _)
  have hS_meas_eq : ∀ n : ℕ,
      TauCeti.haarProb AlgPlaneDual (S n) =
        TauCeti.haarProb AlgPlaneDual (contCharSubgroup : Set AlgPlaneDual) := fun n ↦ by
    rw [hS_pre n]; exact MeasureTheory.measure_preimage_mul _ (χ (t n))⁻¹ _
  have hS_disj : Pairwise (fun m n ↦ Disjoint (S m) (S n)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro d ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, hd₂_eq⟩
    dsimp only at hd₂_eq
    have hmem : χ (t m - t n) ∈ contCharSubgroup := by
      rw [← hχ_sub, show χ (t m) * (χ (t n))⁻¹ = d₂ * d₁⁻¹ by
        calc χ (t m) * (χ (t n))⁻¹ = (χ (t m) * d₁) * d₁⁻¹ * (χ (t n))⁻¹ := by simp [mul_assoc]
          _ = (χ (t n) * d₂) * d₁⁻¹ * (χ (t n))⁻¹ := by rw [hd₂_eq]
          _ = d₂ * d₁⁻¹ := by
            rw [mul_assoc (χ (t n)) d₂, mul_comm (χ (t n)), mul_assoc _ (χ (t n)),
              mul_inv_cancel, mul_one]]
      exact contCharSubgroup.mul_mem hd₂ (contCharSubgroup.inv_mem hd₁)
    have hdiff_ne : t m - t n ≠ 0 := fun h0 ↦
      hmn (Nat.succ_injective (by exact_mod_cast inv_injective (sub_eq_zero.mp h0)))
    have htle : ∀ k : ℕ, (0 : ℝ) ≤ t k ∧ t k ≤ 1 := fun k ↦
      ⟨by positivity, inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
    have hdiff_lt : |t m - t n| < 2 * Real.pi := by
      linarith [abs_sub_le_of_nonneg_of_le (htle m).1 (htle m).2 (htle n).1 (htle n).2,
        Real.pi_gt_three]
    exact hχ_not_mem (abs_pos.mpr hdiff_ne) hdiff_lt hmem
  have hbound : ∀ N : ℕ,
      (N : ENNReal) * TauCeti.haarProb AlgPlaneDual (contCharSubgroup : Set AlgPlaneDual) ≤ 1 := by
    intro N
    calc (N : ENNReal) * TauCeti.haarProb AlgPlaneDual (contCharSubgroup : Set AlgPlaneDual)
        = ∑ n ∈ Finset.range N, TauCeti.haarProb AlgPlaneDual (S n) := by simp [hS_meas_eq]
      _ = TauCeti.haarProb AlgPlaneDual (⋃ n ∈ Finset.range N, S n) :=
            (MeasureTheory.measure_biUnion_finset (fun m _ n _ hmn ↦ hS_disj hmn)
              (fun n _ ↦ hS_meas n)).symm
      _ ≤ TauCeti.haarProb AlgPlaneDual Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  by_contra hne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (pos_iff_ne_zero.mpr hne).ne'
    (by norm_num : (1 : ENNReal) ≠ ⊤)
  exact (not_le_of_gt hN) (hbound N)

end AlgebraicPlane
