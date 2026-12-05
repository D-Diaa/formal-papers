module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import Mathlib.Topology.Algebra.LinearTopology
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Ring

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Multiplication
import TauCeti.RingTheory.LaurentSeries.PowerSubSelf
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Bounded Laurent Series and Artin–Schreier Principal Parts

Formalizes the formal boundary ring `R⟦T⟧{T⁻¹}` (`TauCeti.Huber.BoundedLaurentSeries R`) over a
complete Hausdorff linearly topologized commutative ring `R` (without compactness), its Cauchy
convolution ring and `R`-algebra structures, canonical embeddings from `R⟦X⟧`, `R⟨X, X⁻¹⟩`, and
`R[T;T⁻¹]`, reduction modulo open ideals to `LaurentSeries (R ⧸ J)`, and the Artin–Schreier
principal-part decomposition and infinite-rank cokernel on `LaurentSeries k` in characteristic `p`.

## Main declarations

* `TauCeti.Huber.BoundedLaurentSeries`: `ℤ`-indexed series whose negative-degree coefficients tend
  to `0` as the degree goes to `-∞`.
* `TauCeti.Huber.BoundedLaurentSeries.instCommRing`, `instAlgebra`, `monomial`, `X`, `XInv`,
  `isUnit_X`: Cauchy convolution ring, `R`-algebra, monomials, and invertibility of `T`.
* `TauCeti.Huber.BoundedLaurentSeries.ofPowerSeries`, `ofTwoSided`, `ofLaurentPolynomial`:
  injective embeddings from `R⟦X⟧`, `R⟨X, X⁻¹⟩`, and `R[T;T⁻¹]`.
* `TauCeti.Huber.BoundedLaurentSeries.reductionHom`, `reductionHom_surjective`,
  `mem_ker_reductionHom_iff`, `equivLaurentSeriesOfDiscrete`, `XInv_notMem_range_ofPowerSeries`:
  reduction modulo open ideals to `(R ⧸ J)⸨X⸩`, discrete comparison, and `ZMod 2` witness.
* `TauCeti.LaurentSeries.exists_powerSeries_pow_sub_self_eq`,
  `exists_artinSchreier_principalPart`, `exists_artinSchreier_polynomial_inv`: Artin–Schreier
  principal-part decomposition on `k⸨X⸩`.
* `TauCeti.LaurentSeries.artinSchreierMap`, `linearIndependent_artinSchreierCokernel`,
  `aleph0_le_rank_artinSchreierCokernel`, `not_moduleFinite_artinSchreierCokernel`,
  `single_neg_notMem_range_pow_sub_self`: infinite `𝔽_p`-rank of `k⸨X⸩ / ℘(k⸨X⸩)` and `ZMod p`
  witness.
-/

@[expose] public section

open Filter Topology
open scoped DiscreteConvolution LaurentSeries PowerSeries

namespace TauCeti.Huber

/-! ### Bounded Laurent series `R⟦T⟧{T⁻¹}`: definition and additive structure -/

/-- A **bounded Laurent series** over a topological type `R` with zero is a `ℤ`-indexed family of
coefficients `f : ℤ → R` whose negative-degree coefficients converge to `0` as the degree tends
to `-∞`. -/
structure BoundedLaurentSeries (R : Type*) [Zero R] [TopologicalSpace R] where
  /-- The `ℤ`-indexed coefficient family of a bounded Laurent series. -/
  coeff : ℤ → R
  /-- Coefficients at negative degrees converge to `0` as the degree tends to `-∞`. -/
  tendsto_neg_coeff : Tendsto (fun n : ℕ ↦ coeff (-(n : ℤ))) atTop (𝓝 0)

namespace BoundedLaurentSeries

section Basic

variable {R : Type*} [Zero R] [TopologicalSpace R]

/-- Coefficientwise extensionality for bounded Laurent series. -/
@[ext] theorem ext {f g : BoundedLaurentSeries R} (h : ∀ n : ℤ, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; congr; exact funext h

/-- The coefficient function `BoundedLaurentSeries.coeff` is injective. -/
theorem coeff_injective : Function.Injective (coeff (R := R)) := fun _ _ h ↦ ext (congrFun h)

/-- Convergence of negative-degree coefficients to `0` is equivalent to every neighbourhood of `0`
containing all coefficients below a threshold degree. -/
theorem tendsto_neg_coeff_iff {c : ℤ → R} :
    Tendsto (fun n : ℕ ↦ c (-(n : ℤ))) atTop (𝓝 0) ↔
      ∀ U ∈ 𝓝 (0 : R), ∃ N : ℤ, ∀ k ≤ N, c k ∈ U := by
  constructor
  · intro hc U hU; obtain ⟨M, hM⟩ := eventually_atTop.mp (hc hU)
    exact ⟨-(M : ℤ), fun k hk ↦ by
      simpa only [show -(((-k).toNat : ℕ) : ℤ) = k by omega] using hM (-k).toNat (by omega)⟩
  · intro h U hU; obtain ⟨N, hN⟩ := h U hU
    exact eventually_atTop.mpr ⟨(-N).toNat, fun n hn ↦ hN (-(n : ℤ)) (by omega)⟩

/-- Every neighbourhood of `0` contains all sufficiently negative coefficients of a bounded Laurent
series. -/
theorem eventually_coeff_mem_nhds (f : BoundedLaurentSeries R) {U : Set R} (hU : U ∈ 𝓝 (0 : R)) :
    ∃ N : ℤ, ∀ k ≤ N, f.coeff k ∈ U := tendsto_neg_coeff_iff.mp f.tendsto_neg_coeff U hU

/-- The zero bounded Laurent series has all coefficients equal to `0`. -/
instance instZero : Zero (BoundedLaurentSeries R) where zero := ⟨0, tendsto_const_nhds⟩

@[simp] theorem coeff_zero (n : ℤ) : (0 : BoundedLaurentSeries R).coeff n = 0 := rfl

/-- The monomial `a · Tⁿ` as a bounded Laurent series, supported at degree `n`. -/
noncomputable def monomial (n : ℤ) (a : R) : BoundedLaurentSeries R where
  coeff := by classical exact Pi.single n a
  tendsto_neg_coeff := by
    classical refine tendsto_neg_coeff_iff.mpr fun U hU ↦ ⟨n - 1, fun k hk ↦ ?_⟩
    simpa only [Pi.single_eq_of_ne (by omega : k ≠ n)] using mem_of_mem_nhds hU

@[simp] theorem coeff_monomial (n : ℤ) (a : R) (k : ℤ) :
    (monomial n a).coeff k = if k = n then a else 0 := by classical simp [monomial, Pi.single_apply]

@[simp] theorem monomial_zero_right (n : ℤ) : monomial n (0 : R) = 0 := by ext k; simp

end Basic

section Additive

variable {R : Type*} [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]

/-- Coefficientwise addition of bounded Laurent series. -/
instance instAdd : Add (BoundedLaurentSeries R) where
  add f g := ⟨fun n ↦ f.coeff n + g.coeff n,
    (by simpa only [add_zero] using f.tendsto_neg_coeff.add g.tendsto_neg_coeff)⟩

@[simp] theorem coeff_add (f g : BoundedLaurentSeries R) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

/-- Additive commutative monoid structure on `BoundedLaurentSeries R`. -/
instance instAddCommMonoid : AddCommMonoid (BoundedLaurentSeries R) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul m f := ⟨fun n ↦ m • f.coeff n, by
    induction m with
    | zero => simp [tendsto_const_nhds]
    | succ m ih => simpa only [succ_nsmul, add_zero] using ih.add f.tendsto_neg_coeff⟩
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

@[simp] theorem coeff_nsmul (m : ℕ) (f : BoundedLaurentSeries R) (n : ℤ) :
    (m • f).coeff n = m • f.coeff n := rfl

@[simp] theorem monomial_add (n : ℤ) (a b : R) :
    monomial n (a + b) = monomial n a + monomial n b := by ext k; by_cases hk : k = n <;> simp [hk]

end Additive

section AddGroup

variable {R : Type*} [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R]

/-- Coefficientwise negation of bounded Laurent series. -/
instance instNeg : Neg (BoundedLaurentSeries R) where
  neg f := ⟨fun n ↦ -f.coeff n, (by simpa only [neg_zero] using f.tendsto_neg_coeff.neg)⟩

/-- Coefficientwise subtraction of bounded Laurent series. -/
instance instSub : Sub (BoundedLaurentSeries R) where
  sub f g := ⟨fun n ↦ f.coeff n - g.coeff n,
    (by simpa only [sub_zero] using f.tendsto_neg_coeff.sub g.tendsto_neg_coeff)⟩

@[simp] theorem coeff_neg (f : BoundedLaurentSeries R) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl

@[simp] theorem coeff_sub (f g : BoundedLaurentSeries R) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

/-- Additive commutative group structure on `BoundedLaurentSeries R`. -/
instance instAddCommGroup : AddCommGroup (BoundedLaurentSeries R) where
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  zsmul m f := ⟨fun n ↦ m • f.coeff n, by
    cases m with
    | ofNat k =>
      simpa only [Int.ofNat_eq_natCast, natCast_zsmul, ← coeff_nsmul] using
        (k • f).tendsto_neg_coeff
    | negSucc k =>
      simpa only [negSucc_zsmul, neg_zero, ← coeff_nsmul] using
        ((k + 1) • f).tendsto_neg_coeff.neg⟩
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n f := ext fun k ↦ SubNegMonoid.zsmul_succ' n (f.coeff k)
  zsmul_neg' n f := ext fun k ↦ SubNegMonoid.zsmul_neg' n (f.coeff k)
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _

@[simp] theorem coeff_zsmul (m : ℤ) (f : BoundedLaurentSeries R) (n : ℤ) :
    (m • f).coeff n = m • f.coeff n := rfl

@[simp] theorem monomial_neg (n : ℤ) (a : R) : monomial n (-a) = -monomial n a := by
  ext k; by_cases hk : k = n <;> simp [hk]

end AddGroup

section LinearModule

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsLinearTopology R R]

/-- Scalar multiplication on `BoundedLaurentSeries R` by elements of a linearly topologized ring
`R`, acting coefficientwise. -/
instance instSMul : SMul R (BoundedLaurentSeries R) where
  smul r f := ⟨fun n ↦ r * f.coeff n,
    IsLinearTopology.tendsto_mul_zero_of_right (fun _ ↦ r) (fun n : ℕ ↦ f.coeff (-(n : ℤ)))
      f.tendsto_neg_coeff⟩

@[simp] theorem coeff_smul (r : R) (f : BoundedLaurentSeries R) (n : ℤ) :
    (r • f).coeff n = r * f.coeff n := rfl

@[simp] theorem smul_monomial (r : R) (n : ℤ) (a : R) : r • monomial n a = monomial n (r * a) := by
  ext k; by_cases hk : k = n <;> simp [hk]

/-- Left `R`-module structure on `BoundedLaurentSeries R` over a linearly topologized ring `R`. -/
instance instModule [ContinuousAdd R] : Module R (BoundedLaurentSeries R) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

end LinearModule

/-! ### Unit `1` and Laurent coordinates `X` and `XInv` -/

section MonomialOne

variable {R : Type*} [Semiring R] [TopologicalSpace R]

/-- The multiplicative unit `1 = 1 · T⁰` of `BoundedLaurentSeries R`. -/
noncomputable instance instOne : One (BoundedLaurentSeries R) where one := monomial 0 1

@[simp] theorem coeff_one (k : ℤ) : (1 : BoundedLaurentSeries R).coeff k = if k = 0 then 1 else 0 :=
  coeff_monomial 0 1 k

@[simp] theorem monomial_zero_one : monomial 0 (1 : R) = 1 := rfl

variable (R)

/-- The Laurent coordinate `T = 1 · T¹` in `BoundedLaurentSeries R`. -/
noncomputable def X : BoundedLaurentSeries R := monomial 1 1

/-- The inverse Laurent coordinate `T⁻¹ = 1 · T⁻¹` in `BoundedLaurentSeries R`. -/
noncomputable def XInv : BoundedLaurentSeries R := monomial (-1) 1

/-- Unfolding equation for `BoundedLaurentSeries.X`. -/
theorem X_def : X R = monomial 1 1 := rfl

/-- Unfolding equation for `BoundedLaurentSeries.XInv`. -/
theorem XInv_def : XInv R = monomial (-1) 1 := rfl

@[simp] theorem coeff_X (k : ℤ) : (X R).coeff k = if k = 1 then 1 else 0 := coeff_monomial 1 1 k

@[simp] theorem coeff_XInv (k : ℤ) : (XInv R).coeff k = if k = -1 then 1 else 0 :=
  coeff_monomial (-1) 1 k

end MonomialOne

/-! ### Cauchy convolution, `CommRing`, and `Algebra R` -/

section Convolution

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Every open ideal of `R` contains all sufficiently negative coefficients of a bounded Laurent
series. -/
theorem eventually_coeff_mem_of_isOpen (f : BoundedLaurentSeries R) {J : Ideal R}
    (hJ : IsOpen (J : Set R)) : ∃ N : ℤ, ∀ k ≤ N, f.coeff k ∈ J :=
  f.eventually_coeff_mem_nhds (hJ.mem_nhds J.zero_mem)

/-- In a linearly topologized commutative ring with continuous addition, for any fixed degree `k`,
the terms `f.coeff i * g.coeff (k - i)` tend to `0` along the cofinite filter on `ℤ`. -/
theorem tendsto_mul_coeff_cofinite [ContinuousAdd R] [IsLinearTopology R R]
    (f g : BoundedLaurentSeries R) (k : ℤ) :
    Tendsto (fun i : ℤ ↦ f.coeff i * g.coeff (k - i)) cofinite (𝓝 0) := by
  rw [(IsLinearTopology.hasBasis_open_submodule R).tendsto_right_iff]; intro J hJ
  obtain ⟨M, hM⟩ := f.eventually_coeff_mem_of_isOpen (J := J) hJ
  obtain ⟨N, hN⟩ := g.eventually_coeff_mem_of_isOpen (J := J) hJ
  rw [Filter.eventually_cofinite]
  refine ((Finset.Icc (M + 1) (k - N - 1) : Set ℤ).toFinite).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hi ⊢
  exact ⟨by by_contra h; exact hi (Ideal.mul_mem_right _ J (hM i (by omega))),
    by by_contra h; exact hi (Ideal.mul_mem_left J _ (hN (k - i) (by omega)))⟩

/-- Additive ring convolution preserves the bounded-Laurent convergence condition in a linearly
topologized commutative topological additive group `R`. -/
theorem tendsto_neg_coeff_addRingConvolution [IsTopologicalAddGroup R] [IsLinearTopology R R]
    (f g : BoundedLaurentSeries R) :
    Tendsto (fun n : ℕ ↦ (f.coeff ⋆ᵣ₊ g.coeff) (-(n : ℤ))) atTop (𝓝 0) := by
  refine tendsto_neg_coeff_iff.mpr fun U hU ↦ ?_
  obtain ⟨J, hJ, hJU⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.mp hU
  obtain ⟨M, hM⟩ := f.eventually_coeff_mem_of_isOpen (J := J) hJ
  obtain ⟨N, hN⟩ := g.eventually_coeff_mem_of_isOpen (J := J) hJ
  refine ⟨M + N, fun k hk ↦ hJU ?_⟩
  rw [DiscreteConvolution.addRingConvolution_apply]
  refine tsum_mem (S := Ideal R) (s := J) (J.toAddSubgroup.isClosed_of_isOpen hJ) fun p ↦ ?_
  have hp : p.1.1 + p.1.2 = k := DiscreteConvolution.mem_addFiber.mp p.2
  by_cases hi : p.1.1 ≤ M
  · exact Ideal.mul_mem_right _ J (hM p.1.1 hi)
  · exact Ideal.mul_mem_left J _ (hN p.1.2 (by omega))

variable [IsTopologicalAddGroup R] [IsLinearTopology R R]

/-- Cauchy convolution multiplication on `BoundedLaurentSeries R`. -/
noncomputable instance instMul : Mul (BoundedLaurentSeries R) where
  mul f g := ⟨f.coeff ⋆ᵣ₊ g.coeff, tendsto_neg_coeff_addRingConvolution f g⟩

/-- The coefficient family of a product is the discrete additive ring convolution. -/
theorem coeff_mul_eq_addRingConvolution (f g : BoundedLaurentSeries R) :
    (f * g).coeff = f.coeff ⋆ᵣ₊ g.coeff := rfl

/-- The `k`-th coefficient of a product of bounded Laurent series is the Cauchy convolution sum. -/
theorem coeff_mul (f g : BoundedLaurentSeries R) (k : ℤ) :
    (f * g).coeff k = ∑' i : ℤ, f.coeff i * g.coeff (k - i) := by
  rw [coeff_mul_eq_addRingConvolution, DiscreteConvolution.addRingConvolution_eq_tsum_neg_add]
  exact tsum_congr fun i ↦ by rw [neg_add_eq_sub]

/-- Monomials in `BoundedLaurentSeries R` multiply by adding degrees. -/
@[simp] theorem monomial_mul_monomial (m n : ℤ) (a b : R) :
    monomial m a * monomial n b = monomial (m + n) (a * b) := by
  classical ext k
  change ((Pi.single m a : ℤ → R) ⋆ᵣ₊ (Pi.single n b : ℤ → R)) k =
    (Pi.single (m + n) (a * b) : ℤ → R) k
  rw [DiscreteConvolution.single_addRingConvolution_single]

@[simp] theorem X_mul_XInv : X R * XInv R = 1 := by
  rw [X_def, XInv_def, monomial_mul_monomial, add_neg_cancel, mul_one, monomial_zero_one]

@[simp] theorem XInv_mul_X : XInv R * X R = 1 := by
  rw [X_def, XInv_def, monomial_mul_monomial, neg_add_cancel, mul_one, monomial_zero_one]

@[simp] theorem coeff_X_mul (f : BoundedLaurentSeries R) (k : ℤ) :
    (X R * f).coeff k = f.coeff (k - 1) := by rw [coeff_mul, tsum_eq_single (1 : ℤ)] <;> simp_all

@[simp] theorem coeff_mul_X (f : BoundedLaurentSeries R) (k : ℤ) :
    (f * X R).coeff k = f.coeff (k - 1) := by
  rw [coeff_mul, tsum_eq_single (k - 1)] <;>
    [simp; exact fun i hi ↦ by simp [show k - i ≠ 1 by omega]]

@[simp] theorem coeff_XInv_mul (f : BoundedLaurentSeries R) (k : ℤ) :
    (XInv R * f).coeff k = f.coeff (k + 1) := by
  rw [coeff_mul, tsum_eq_single (-1 : ℤ)] <;> [simp [sub_neg_eq_add]; exact fun i hi ↦ by simp [hi]]

@[simp] theorem coeff_mul_XInv (f : BoundedLaurentSeries R) (k : ℤ) :
    (f * XInv R).coeff k = f.coeff (k + 1) := by
  rw [coeff_mul, tsum_eq_single (k + 1)] <;>
    [simp; exact fun i hi ↦ by simp [show k - i ≠ -1 by omega]]

end Convolution

section CommRing

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [IsLinearTopology R R] [CompleteSpace R]

/-- In a complete linearly topologized commutative ring, the Cauchy convolution series for the
`k`-th coefficient of a product of two bounded Laurent series is unconditionally summable. -/
theorem summable_mul_coeff (f g : BoundedLaurentSeries R) (k : ℤ) :
    Summable (fun i : ℤ ↦ f.coeff i * g.coeff (k - i)) := by
  have : NonarchimedeanAddGroup R := IsLinearTopology.nonarchimedeanAddGroup R
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_mul_coeff_cofinite f g k)

/-- In a complete linearly topologized commutative ring, the discrete additive convolution of two
bounded Laurent series exists at every degree. -/
theorem addConvolutionExists (f g : BoundedLaurentSeries R) :
    DiscreteConvolution.AddConvolutionExists (.mul ℕ R) f.coeff g.coeff := by
  intro k
  have hsum : Summable (fun i : ℤ ↦ f.coeff (k - i) * g.coeff i) := by
    simpa only [sub_sub_cancel, mul_comm] using summable_mul_coeff g f k
  rw [DiscreteConvolution.AddConvolutionExistsAt,
    ← (DiscreteConvolution.addFiberEquivSub k).summable_iff]
  simpa only [Function.comp_def, DiscreteConvolution.coe_addFiberEquivSub_apply,
    LinearMap.mul_apply'] using hsum

private theorem summable_sigma_addFiber_mul_mul (f g h : BoundedLaurentSeries R) (k : ℤ) :
    Summable fun σ : Σ p : DiscreteConvolution.addFiber k, DiscreteConvolution.addFiber p.1.1 ↦
      f.coeff σ.2.1.1 * g.coeff σ.2.1.2 * h.coeff σ.1.1.2 := by
  have : NonarchimedeanAddGroup R := IsLinearTopology.nonarchimedeanAddGroup R
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [(IsLinearTopology.hasBasis_open_submodule R).tendsto_right_iff]; intro J hJ
  obtain ⟨M, hM⟩ := f.eventually_coeff_mem_of_isOpen (J := J) hJ
  obtain ⟨N, hN⟩ := g.eventually_coeff_mem_of_isOpen (J := J) hJ
  obtain ⟨L, hL⟩ := h.eventually_coeff_mem_of_isOpen (J := J) hJ
  rw [Filter.eventually_cofinite]
  let φ : (Σ p : DiscreteConvolution.addFiber k, DiscreteConvolution.addFiber p.1.1) →
      ℤ × ℤ × ℤ := fun σ ↦ (σ.2.1.1, σ.2.1.2, σ.1.1.2)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨⟨m₁, c₁⟩, hm₁⟩, ⟨⟨a₁, b₁⟩, hab₁⟩⟩ ⟨⟨⟨m₂, c₂⟩, hm₂⟩, ⟨⟨a₂, b₂⟩, hab₂⟩⟩ hEq
    simp only [φ, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
    have hm : m₁ = m₂ := (DiscreteConvolution.mem_addFiber.mp hab₁).symm.trans
      (DiscreteConvolution.mem_addFiber.mp hab₂)
    subst hm; rfl
  let box := Finset.Icc (M + 1) (k - N - L - 1) ×ˢ
    (Finset.Icc (N + 1) (k - M - L - 1) ×ˢ Finset.Icc (L + 1) (k - M - N - 1))
  refine (box.finite_toSet.preimage hφ.injOn).subset fun σ hσ ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, box, Finset.mem_product,
    Finset.mem_Icc, φ] at hσ ⊢
  have hsum : σ.2.1.1 + σ.2.1.2 + σ.1.1.2 = k := by
    rw [DiscreteConvolution.mem_addFiber.mp σ.2.2, DiscreteConvolution.mem_addFiber.mp σ.1.2]
  have ha : M < σ.2.1.1 := by
    by_contra hle; exact hσ (Ideal.mul_mem_right _ J (Ideal.mul_mem_right _ J (hM _ (by omega))))
  have hb : N < σ.2.1.2 := by
    by_contra hle; exact hσ (Ideal.mul_mem_right _ J (Ideal.mul_mem_left J _ (hN _ (by omega))))
  have hc : L < σ.1.1.2 := by
    by_contra hle; exact hσ (Ideal.mul_mem_left J _ (hL _ (by omega)))
  omega

variable [T0Space R]

/-- Commutative ring structure on `BoundedLaurentSeries R` over a complete Hausdorff linearly
topologized commutative ring `R`. -/
noncomputable instance instCommRing : CommRing (BoundedLaurentSeries R) where
  mul_assoc f g h := by
    have : IsTopologicalRing R := IsLinearTopology.isTopologicalRing
    exact ext <| congrFun <| DiscreteConvolution.addRingConvolution_assoc
      (addConvolutionExists f g) (addConvolutionExists g h) (summable_sigma_addFiber_mul_mul f g h)
  one_mul f := by
    classical exact ext <| congrFun <| by change Pi.single 0 (1 : R) ⋆ᵣ₊ f.coeff = f.coeff; simp
  mul_one f := by
    classical exact ext <| congrFun <| by change f.coeff ⋆ᵣ₊ Pi.single 0 (1 : R) = f.coeff; simp
  left_distrib f g h := ext fun k ↦ congrFun (DiscreteConvolution.addRingConvolution_add
    f.coeff g.coeff h.coeff (addConvolutionExists f g) (addConvolutionExists f h)) k
  right_distrib f g h := ext fun k ↦ congrFun (DiscreteConvolution.add_addRingConvolution
    f.coeff g.coeff h.coeff (addConvolutionExists f h) (addConvolutionExists g h)) k
  zero_mul f := ext fun k ↦ congrFun (DiscreteConvolution.zero_addRingConvolution f.coeff) k
  mul_zero f := ext fun k ↦ congrFun (DiscreteConvolution.addRingConvolution_zero f.coeff) k
  mul_comm f g := ext <| congrFun <| DiscreteConvolution.addRingConvolution_comm f.coeff g.coeff

/-- Commutative `R`-algebra structure on `BoundedLaurentSeries R`. -/
noncomputable instance instAlgebra : Algebra R (BoundedLaurentSeries R) :=
  .ofModule
    (fun r f g ↦ by
      have : IsTopologicalRing R := IsLinearTopology.isTopologicalRing
      exact ext fun k ↦ congrFun (DiscreteConvolution.smul_addRingConvolution r f.coeff g.coeff
        (addConvolutionExists f g)) k)
    (fun r f g ↦ by
      have : IsTopologicalRing R := IsLinearTopology.isTopologicalRing
      exact ext fun k ↦ congrFun (DiscreteConvolution.addRingConvolution_smul r f.coeff g.coeff
        (addConvolutionExists f g)) k)

@[simp] theorem coeff_algebraMap (r : R) (k : ℤ) :
    (algebraMap R (BoundedLaurentSeries R) r).coeff k = if k = 0 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]; split_ifs <;> simp

@[simp] theorem monomial_zero_left (r : R) :
    monomial 0 r = algebraMap R (BoundedLaurentSeries R) r := by ext k; simp

/-- A monomial with a unit coefficient is a unit in `BoundedLaurentSeries R`. -/
theorem isUnit_monomial (n : ℤ) {a : R} (ha : IsUnit a) : IsUnit (monomial n a) := by
  obtain ⟨u, rfl⟩ := ha
  exact isUnit_iff_exists.mpr ⟨monomial (-n) (u⁻¹ : Rˣ),
    by rw [monomial_mul_monomial, add_neg_cancel, Units.mul_inv, monomial_zero_one],
    by rw [monomial_mul_monomial, neg_add_cancel, Units.inv_mul, monomial_zero_one]⟩

/-- The Laurent coordinate `T` is a unit in `BoundedLaurentSeries R`. -/
theorem isUnit_X : IsUnit (X R) := isUnit_monomial 1 isUnit_one

/-- The inverse Laurent coordinate `T⁻¹` is a unit in `BoundedLaurentSeries R`. -/
theorem isUnit_XInv : IsUnit (XInv R) := isUnit_monomial (-1) isUnit_one

/-! ### Canonical embeddings from `PowerSeries`, `twoSidedRestrictedSubmodule`, and
`LaurentPolynomial` -/

/-- The canonical ring homomorphism `R⟦X⟧ →+* R⟦T⟧{T⁻¹}` embedding formal power series as
bounded Laurent series supported in nonnegative degrees. -/
noncomputable def ofPowerSeries : PowerSeries R →+* BoundedLaurentSeries R where
  toFun f :=
    { coeff := fun n ↦ if 0 ≤ n then PowerSeries.coeff n.toNat f else 0
      tendsto_neg_coeff := by
        refine (tendsto_neg_coeff_iff (c := fun n ↦
          if 0 ≤ n then PowerSeries.coeff n.toNat f else 0)).mpr fun U hU ↦ ⟨-1, fun k hk ↦ ?_⟩
        simpa only [show ¬ (0 ≤ k) by omega, ↓reduceIte] using mem_of_mem_nhds hU }
  map_one' := by
    ext k; by_cases hk : k = 0
    · subst hk; simp
    · by_cases h0 : 0 ≤ k
      · simp [hk, h0, PowerSeries.coeff_one, show k.toNat ≠ 0 by omega]
      · simp [hk, h0]
  map_zero' := by ext k; simp
  map_add' f g := by ext k; by_cases hk : 0 ≤ k <;> simp [hk]
  map_mul' f g := by
    ext k; rw [coeff_mul]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, PowerSeries.coeff_mul]
      rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) k)]
      · refine Finset.sum_bij (fun (ab : ℕ × ℕ) _ ↦ (ab.1 : ℤ))
          (fun ab hab ↦ Finset.mem_Icc.mpr (by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab; omega))
          (fun a₁ ha₁ a₂ ha₂ hEq ↦ by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha₁ ha₂; ext <;> omega)
          (fun i hi ↦ ⟨(i.toNat, (k - i).toNat),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.mem_Icc.mp hi; omega),
            Int.toNat_of_nonneg (Finset.mem_Icc.mp hi).1⟩)
          (fun ab hab ↦ by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
            simp [Int.natCast_nonneg ab.1, show (ab.1 : ℤ) ≤ k by omega,
              show (k - ab.1).toNat = ab.2 by omega])
      · intro i hi; rw [Finset.mem_Icc] at hi
        by_cases hi0 : 0 ≤ i <;> [simp [hi0, show ¬ (i ≤ k) by omega]; simp [hi0]]
    · simp only [hk, ↓reduceIte]
      refine ((tsum_congr fun i ↦ ?_).trans tsum_zero).symm
      by_cases hi : 0 ≤ i <;> [simp [hi, show ¬ (i ≤ k) by omega]; simp [hi]]

@[simp] theorem coeff_ofPowerSeries (f : PowerSeries R) (k : ℤ) :
    (ofPowerSeries f).coeff k = if 0 ≤ k then PowerSeries.coeff k.toNat f else 0 := rfl

theorem coeff_ofPowerSeries_natCast (f : PowerSeries R) (n : ℕ) :
    (ofPowerSeries f).coeff n = PowerSeries.coeff n f := by simp

theorem coeff_ofPowerSeries_of_neg (f : PowerSeries R) {k : ℤ} (hk : k < 0) :
    (ofPowerSeries f).coeff k = 0 := by simp [show ¬ (0 ≤ k) by omega]

@[simp] theorem ofPowerSeries_C (r : R) :
    ofPowerSeries (PowerSeries.C r) = algebraMap R (BoundedLaurentSeries R) r := by
  ext k; by_cases hk : k = 0
  · subst hk; simp
  · by_cases h0 : 0 ≤ k
    · simp [hk, h0, PowerSeries.coeff_C, show k.toNat ≠ 0 by omega]
    · simp [hk, h0]

@[simp] theorem ofPowerSeries_X : ofPowerSeries (PowerSeries.X (R := R)) = X R := by
  ext k; by_cases hk : k = 1
  · subst hk; simp
  · by_cases h0 : 0 ≤ k
    · simp [hk, h0, PowerSeries.coeff_X, show k.toNat ≠ 1 by omega]
    · simp [hk, h0]

/-- The embedding `R⟦X⟧ →+* R⟦T⟧{T⁻¹}` is injective. -/
theorem ofPowerSeries_injective : Function.Injective (ofPowerSeries (R := R)) := fun _ _ hfg ↦ by
  ext n; simpa using congrArg (fun s : BoundedLaurentSeries R ↦ s.coeff n) hfg

/-- The canonical ring homomorphism `R⟨X, X⁻¹⟩ →+* R⟦T⟧{T⁻¹}` embedding two-sided restricted
series into bounded Laurent series. -/
noncomputable def ofTwoSided [NonarchimedeanRing R] :
    twoSidedRestrictedSubmodule R R →+* BoundedLaurentSeries R where
  toFun f :=
    { coeff := (f : ℤ → R)
      tendsto_neg_coeff := by
        have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) :=
          fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)
        rw [← Nat.cofinite_eq_atTop]
        exact Tendsto.comp (mem_twoSidedRestrictedSubmodule.mp f.2) hinj.tendsto_cofinite }
  map_one' := by
    classical ext k
    change (1 : twoSidedRestrictedSubmodule R R).1 k = (1 : BoundedLaurentSeries R).coeff k
    rw [coe_one_twoSidedRestrictedSubmodule, coeff_one, Pi.single_apply]
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl

@[simp] theorem coeff_ofTwoSided [NonarchimedeanRing R]
    (f : twoSidedRestrictedSubmodule R R) (k : ℤ) : (ofTwoSided f).coeff k = (f : ℤ → R) k := rfl

@[simp] theorem ofTwoSided_twoSidedMonomial [NonarchimedeanRing R] (n : ℤ) (a : R) :
    ofTwoSided (twoSidedMonomial n a) = monomial n a := by classical ext k; simp [Pi.single_apply]

/-- The embedding `R⟨X, X⁻¹⟩ →+* R⟦T⟧{T⁻¹}` is injective. -/
theorem ofTwoSided_injective [NonarchimedeanRing R] : Function.Injective (ofTwoSided (R := R)) :=
  fun _ _ hfg ↦ Subtype.ext <| funext fun k ↦
    congrArg (fun s : BoundedLaurentSeries R ↦ s.coeff k) hfg

/-- The canonical ring homomorphism `R[T;T⁻¹] →+* R⟦T⟧{T⁻¹}` embedding Laurent polynomials into
bounded Laurent series. -/
noncomputable def ofLaurentPolynomial : LaurentPolynomial R →+* BoundedLaurentSeries R where
  toFun p :=
    { coeff := fun k ↦ p.coeff k
      tendsto_neg_coeff := tendsto_neg_coeff_iff.mpr fun U hU ↦ by
        by_cases hne : p.coeff.support.Nonempty
        · refine ⟨p.coeff.support.min' hne - 1, fun k hk ↦ ?_⟩
          have hnot : k ∉ p.coeff.support := fun hm ↦ by have := Finset.min'_le _ _ hm; omega
          rw [Finsupp.notMem_support_iff.mp hnot]; exact mem_of_mem_nhds hU
        · refine ⟨0, fun k _ ↦ ?_⟩
          have h0 : p.coeff = 0 :=
            Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
          simpa only [h0, Finsupp.zero_apply] using mem_of_mem_nhds hU }
  map_one' := by
    ext k; change (1 : LaurentPolynomial R).coeff k = (1 : BoundedLaurentSeries R).coeff k
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, coeff_one]
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' p q := by
    ext k; rw [coeff_mul]
    change (p * q).coeff k = ∑' i : ℤ, p.coeff i * q.coeff (k - i)
    rw [tsum_eq_sum (s := p.coeff.support)]
    · rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum]
      by_cases hq : k - i ∈ q.coeff.support
      · rw [Finset.sum_eq_single (k - i) (fun j _ hj ↦ by simp [show i + j ≠ k by omega])
          (fun hnot ↦ (hnot hq).elim)]; simp [add_sub_cancel]
      · rw [Finsupp.notMem_support_iff.mp hq, mul_zero]
        exact Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun heq ↦ hq (by rwa [show k - i = j by omega])
    · intro i hi; rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

@[simp] theorem coeff_ofLaurentPolynomial (p : LaurentPolynomial R) (k : ℤ) :
    (ofLaurentPolynomial p).coeff k = p.coeff k := rfl

@[simp] theorem ofLaurentPolynomial_C (r : R) :
    ofLaurentPolynomial (LaurentPolynomial.C r) = algebraMap R (BoundedLaurentSeries R) r := by
  ext k; simp

@[simp] theorem ofLaurentPolynomial_T (n : ℤ) :
    ofLaurentPolynomial (LaurentPolynomial.T n) = monomial n (1 : R) := by
  ext k; simp [LaurentPolynomial.T_apply, eq_comm]

/-- The embedding `R[T;T⁻¹] →+* R⟦T⟧{T⁻¹}` is injective. -/
theorem ofLaurentPolynomial_injective : Function.Injective (ofLaurentPolynomial (R := R)) :=
  fun _ _ hpq ↦ LaurentPolynomial.ext fun k ↦
    congrArg (fun s : BoundedLaurentSeries R ↦ s.coeff k) hpq

/-! ### Reduction modulo an open ideal `J` -/

/-- Reduction modulo an open ideal `J ⊆ R`, yielding the canonical ring homomorphism
`R⟦T⟧{T⁻¹} →+* (R ⧸ J)⸨X⸩`. -/
noncomputable def reductionHom (J : Ideal R) (hJ : IsOpen (J : Set R)) :
    BoundedLaurentSeries R →+* LaurentSeries (R ⧸ J) where
  toFun f :=
    HahnSeries.ofSuppBddBelow (fun k : ℤ ↦ Ideal.Quotient.mk J (f.coeff k)) <| by
      obtain ⟨N, hN⟩ := f.eventually_coeff_mem_of_isOpen hJ
      exact ⟨N + 1, fun k hk ↦ by
        by_contra hlt; exact hk ((Ideal.Quotient.eq_zero_iff_mem).mpr (hN k (by omega)))⟩
  map_one' := by
    ext k; change Ideal.Quotient.mk J ((1 : BoundedLaurentSeries R).coeff k) =
      (1 : LaurentSeries (R ⧸ J)).coeff k
    by_cases hk : k = 0 <;> simp [hk, HahnSeries.coeff_one]
  map_zero' := by ext k; simp [HahnSeries.ofSuppBddBelow]
  map_add' f g := by ext k; simp [HahnSeries.ofSuppBddBelow]
  map_mul' f g := by
    ext k
    obtain ⟨M, hM⟩ := f.eventually_coeff_mem_of_isOpen hJ
    obtain ⟨N, hN⟩ := g.eventually_coeff_mem_of_isOpen hJ
    let rf : LaurentSeries (R ⧸ J) := HahnSeries.ofSuppBddBelow
      (fun i ↦ Ideal.Quotient.mk J (f.coeff i)) ⟨M + 1, fun i hi ↦ by
        by_contra hlt; exact hi ((Ideal.Quotient.eq_zero_iff_mem).mpr (hM i (by omega)))⟩
    let rg : LaurentSeries (R ⧸ J) := HahnSeries.ofSuppBddBelow
      (fun j ↦ Ideal.Quotient.mk J (g.coeff j)) ⟨N + 1, fun j hj ↦ by
        by_contra hlt; exact hj ((Ideal.Quotient.eq_zero_iff_mem).mpr (hN j (by omega)))⟩
    have hrf : ((M + 1 : ℤ) : WithTop ℤ) ≤ rf.orderTop := HahnSeries.le_orderTop_iff_forall.mpr
      fun i hi ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
        (hM i (by have := WithTop.coe_lt_coe.mp hi; omega))
    have hrg : ((N + 1 : ℤ) : WithTop ℤ) ≤ rg.orderTop := HahnSeries.le_orderTop_iff_forall.mpr
      fun j hj ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
        (hN j (by have := WithTop.coe_lt_coe.mp hj; omega))
    change Ideal.Quotient.mk J ((f * g).coeff k) = (rf * rg).coeff k
    rw [LaurentSeries.coeff_mul_eq_sum hrf hrg k, coeff_mul]
    let S : Finset ℤ := Finset.Icc (M + 1) (k - (N + 1))
    have hsplit := ((S.hasSum_iff_compl.mp (summable_mul_coeff f g k).hasSum).tsum_eq).symm
    have htail : (∑' i : {i : ℤ // i ∉ S}, f.coeff i * g.coeff (k - i)) ∈ J := by
      refine tsum_mem (S := Ideal R) (s := J) (J.toAddSubgroup.isClosed_of_isOpen hJ)
        fun ⟨i, hi⟩ ↦ ?_
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hi
      rcases hi with hlt | hgt
      · exact J.mul_mem_right _ (hM i (by omega))
      · exact J.mul_mem_left _ (hN (k - i) (by omega))
    have hdiff : Ideal.Quotient.mk J ((∑' i : ℤ, f.coeff i * g.coeff (k - i)) -
        ∑ i ∈ S, f.coeff i * g.coeff (k - i)) = 0 := by
      rw [hsplit]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr htail
    rw [map_sub, sub_eq_zero] at hdiff; rw [hdiff, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; rfl

@[simp] theorem coeff_reductionHom (J : Ideal R) (hJ : IsOpen (J : Set R))
    (f : BoundedLaurentSeries R) (k : ℤ) :
    (reductionHom J hJ f).coeff k = Ideal.Quotient.mk J (f.coeff k) := rfl

@[simp] theorem reductionHom_monomial (J : Ideal R) (hJ : IsOpen (J : Set R)) (n : ℤ) (a : R) :
    reductionHom J hJ (monomial n a) = HahnSeries.single n (Ideal.Quotient.mk J a) := by
  ext k; by_cases hk : k = n <;> simp [hk, HahnSeries.coeff_single_of_ne]

@[simp] theorem reductionHom_X (J : Ideal R) (hJ : IsOpen (J : Set R)) :
    reductionHom J hJ (X R) = HahnSeries.single 1 1 := by
  simpa only [X_def, map_one] using reductionHom_monomial J hJ 1 (1 : R)

@[simp] theorem reductionHom_XInv (J : Ideal R) (hJ : IsOpen (J : Set R)) :
    reductionHom J hJ (XInv R) = HahnSeries.single (-1) 1 := by
  simpa only [XInv_def, map_one] using reductionHom_monomial J hJ (-1) (1 : R)

/-- Reduction modulo an open ideal `J ⊆ R` is surjective onto `LaurentSeries (R ⧸ J)`. -/
theorem reductionHom_surjective (J : Ideal R) (hJ : IsOpen (J : Set R)) :
    Function.Surjective (reductionHom J hJ) := by
  classical intro g
  let liftCoeff : ℤ → R := fun k ↦
    if k < g.order then 0 else (Ideal.Quotient.mk_surjective (g.coeff k)).choose
  refine ⟨⟨liftCoeff, tendsto_neg_coeff_iff.mpr fun U hU ↦ ⟨g.order - 1, fun k hk ↦ by
    simpa only [liftCoeff, show k < g.order by omega, ↓reduceIte] using mem_of_mem_nhds hU⟩⟩, ?_⟩
  ext k; rw [coeff_reductionHom]; dsimp only [liftCoeff]
  split_ifs with hk
  · rw [map_zero, HahnSeries.coeff_eq_zero_of_lt_order hk]
  · exact (Ideal.Quotient.mk_surjective (g.coeff k)).choose_spec

/-- The kernel of reduction modulo an open ideal `J ⊆ R` consists precisely of bounded Laurent
series whose coefficients all belong to `J`. -/
theorem mem_ker_reductionHom_iff (J : Ideal R) (hJ : IsOpen (J : Set R))
    (f : BoundedLaurentSeries R) :
    f ∈ RingHom.ker (reductionHom J hJ) ↔ ∀ k : ℤ, f.coeff k ∈ J := by
  rw [RingHom.mem_ker, HahnSeries.ext_iff, funext_iff]
  simp only [coeff_reductionHom, HahnSeries.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]

end CommRing

/-! ### Discrete base rings and nontriviality witnesses -/

section Discrete

variable (R : Type*) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [DiscreteTopology R] [CompleteSpace R]

/-- Over a discrete commutative ring `R`, `BoundedLaurentSeries R` is canonically ring-isomorphic
to `LaurentSeries R`. -/
noncomputable def equivLaurentSeriesOfDiscrete : BoundedLaurentSeries R ≃+* LaurentSeries R :=
  let φ : BoundedLaurentSeries R →+* LaurentSeries R :=
    (HahnSeries.mapRingHom (RingEquiv.quotientBot R).toRingHom).comp
      (reductionHom (⊥ : Ideal R) (isOpen_discrete _))
  { toFun := φ
    invFun := fun g ↦
      { coeff := g.coeff
        tendsto_neg_coeff := tendsto_neg_coeff_iff.mpr fun U hU ↦ ⟨g.order - 1, fun k hk ↦ by
          rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]; exact mem_of_mem_nhds hU⟩ }
    left_inv := fun f ↦ ext fun k ↦ by
      simp [φ, HahnSeries.mapRingHom_apply, RingEquiv.quotientBot_mk]
    right_inv := fun g ↦ by
      ext k; simp [φ, HahnSeries.mapRingHom_apply, RingEquiv.quotientBot_mk]
    map_add' := φ.map_add, map_mul' := φ.map_mul }

@[simp] theorem coeff_equivLaurentSeriesOfDiscrete (f : BoundedLaurentSeries R) (k : ℤ) :
    (equivLaurentSeriesOfDiscrete R f).coeff k = f.coeff k := by
  simp [equivLaurentSeriesOfDiscrete, HahnSeries.mapRingHom_apply, RingEquiv.quotientBot_mk]

@[simp] theorem coeff_equivLaurentSeriesOfDiscrete_symm (g : LaurentSeries R) (k : ℤ) :
    ((equivLaurentSeriesOfDiscrete R).symm g).coeff k = g.coeff k := rfl

end Discrete

/-- Over any nontrivial complete Hausdorff linearly topologized commutative ring `R`, the element
`T⁻¹` does not lie in the image of `R⟦X⟧ →+* R⟦T⟧{T⁻¹}`. -/
theorem XInv_notMem_range_ofPowerSeries {R : Type*} [CommRing R] [Nontrivial R]
    [UniformSpace R] [IsUniformAddGroup R] [IsLinearTopology R R] [CompleteSpace R] [T0Space R] :
    XInv R ∉ Set.range (ofPowerSeries (R := R)) := by
  rintro ⟨p, hp⟩
  have h := congrArg (fun f : BoundedLaurentSeries R ↦ f.coeff (-1)) hp; simp at h

/-- Nontrivial witness over the discrete ring `ZMod 2`: `BoundedLaurentSeries (ZMod 2)` is
ring-isomorphic to `LaurentSeries (ZMod 2)` and strictly contains the image of
`PowerSeries (ZMod 2)`. -/
theorem exists_equiv_laurentSeries_and_XInv_notMem_range_zmodTwo :
    let _ : UniformSpace (ZMod 2) := ⊥
    have : DiscreteUniformity (ZMod 2) := ⟨rfl⟩
    have : IsUniformAddGroup (ZMod 2) :=
      { uniformContinuous_sub :=
          DiscreteUniformity.uniformContinuous (ZMod 2 × ZMod 2) (fun p ↦ p.1 - p.2) }
    Nonempty (BoundedLaurentSeries (ZMod 2) ≃+* LaurentSeries (ZMod 2)) ∧
      XInv (ZMod 2) ∉ Set.range (ofPowerSeries (R := ZMod 2)) := by
  let _ : UniformSpace (ZMod 2) := ⊥
  have : DiscreteUniformity (ZMod 2) := ⟨rfl⟩
  have : IsUniformAddGroup (ZMod 2) :=
    { uniformContinuous_sub :=
        DiscreteUniformity.uniformContinuous (ZMod 2 × ZMod 2) (fun p ↦ p.1 - p.2) }
  exact ⟨⟨equivLaurentSeriesOfDiscrete (ZMod 2)⟩, XInv_notMem_range_ofPowerSeries⟩

end BoundedLaurentSeries
end TauCeti.Huber

/-! ### Artin–Schreier principal-part decomposition and infinite-rank cokernel on `k⸨X⸩` -/

namespace TauCeti.LaurentSeries

section ArtinSchreierCoeff

variable {k : Type*} [Ring k]

/-- Recursive coefficient sequence solving `h ^ p - h = r` in `T k⟦T⟧` for `1 < p`. -/
def artinSchreierPosCoeff (p : ℕ) (hp : 1 < p) (r : ℕ → k) : ℕ → k
  | 0 => 0
  | n + 1 =>
    if p ∣ n + 1 then
      have : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) hp
      (artinSchreierPosCoeff p hp r ((n + 1) / p)) ^ p - r (n + 1)
    else -r (n + 1)

@[simp] theorem artinSchreierPosCoeff_zero (p : ℕ) (hp : 1 < p) (r : ℕ → k) :
    artinSchreierPosCoeff p hp r 0 = 0 := by rw [artinSchreierPosCoeff]

theorem artinSchreierPosCoeff_succ (p : ℕ) (hp : 1 < p) (r : ℕ → k) (n : ℕ) :
    artinSchreierPosCoeff p hp r (n + 1) =
      if p ∣ n + 1 then (artinSchreierPosCoeff p hp r ((n + 1) / p)) ^ p - r (n + 1)
      else -r (n + 1) := by rw [artinSchreierPosCoeff]

end ArtinSchreierCoeff

section PrincipalPart

variable {k : Type*} [CommRing k] {p : ℕ} [CharP k p]

private theorem coeff_pow_char_powerSeries (hp : p.Prime) (h : k⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (h ^ p) = if p ∣ n then (PowerSeries.coeff (n / p) h) ^ p else 0 := by
  have : ExpChar k p := ExpChar.prime hp
  rw [← PowerSeries.map_frobenius_expand p hp.ne_zero, PowerSeries.coeff_map,
    PowerSeries.coeff_expand p hp.ne_zero, frobenius_def]
  split_ifs with hdvd <;> [rfl; exact zero_pow hp.ne_zero]

/-- Every formal power series `r ∈ T k⟦T⟧` (with zero constant coefficient) in prime characteristic
`p` is of the form `h ^ p - h` for some `h ∈ T k⟦T⟧`. -/
theorem exists_powerSeries_pow_sub_self_eq (hp : p.Prime) {r : k⟦X⟧}
    (hr : PowerSeries.constantCoeff r = 0) :
    ∃ h : k⟦X⟧, PowerSeries.constantCoeff h = 0 ∧ h ^ p - h = r := by
  let h : k⟦X⟧ := PowerSeries.mk (artinSchreierPosCoeff p hp.one_lt (fun n ↦ PowerSeries.coeff n r))
  refine ⟨h, by simp [h, ← PowerSeries.coeff_zero_eq_constantCoeff_apply], ?_⟩
  ext n; rw [map_sub, coeff_pow_char_powerSeries hp]
  cases n with
  | zero => simp [h, zero_pow hp.ne_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hr]
  | succ n => simp only [h, PowerSeries.coeff_mk, artinSchreierPosCoeff_succ]; split_ifs <;> ring

/-- **Artin–Schreier principal-part decomposition**: over any commutative ring `k` of prime
characteristic `p`, every Laurent series `f ∈ k⸨X⸩` is Artin–Schreier equivalent via an element
`h ∈ T k⟦T⟧` (`f - g = h ^ p - h`) to a series `g ∈ k⸨X⸩` supported in nonpositive degrees. -/
theorem exists_artinSchreier_principalPart (hp : p.Prime) (f : k⸨X⸩) :
    ∃ (g : k⸨X⸩) (h : k⟦X⟧),
      (∀ n : ℤ, 0 < n → g.coeff n = 0) ∧
        PowerSeries.constantCoeff h = 0 ∧ f - g = (h : k⸨X⸩) ^ p - (h : k⸨X⸩) := by
  let r : k⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else f.coeff (n : ℤ)
  have hr0 : PowerSeries.constantCoeff r = 0 := by
    simp [r, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  obtain ⟨h, hh0, hh⟩ := exists_powerSeries_pow_sub_self_eq hp hr0
  refine ⟨f - (r : k⸨X⸩), h, fun n hn ↦ ?_, hh0, by rw [sub_sub_cancel, ← hh, map_sub, map_pow]⟩
  have hnonneg : 0 ≤ n := by omega
  simp only [HahnSeries.coeff_sub, PowerSeries.coeff_coe, not_lt.mpr hnonneg, ↓reduceIte]
  rw [show n.natAbs = n.toNat by omega]
  simp [r, show n.toNat ≠ 0 by omega, Int.toNat_of_nonneg hnonneg]

/-- Every Laurent series `f ∈ k⸨X⸩` in prime characteristic `p` is Artin–Schreier equivalent via
an element `h ∈ T k⟦T⟧` to a polynomial `P(T⁻¹) ∈ k[T⁻¹]`. -/
theorem exists_artinSchreier_polynomial_inv (hp : p.Prime) (f : k⸨X⸩) :
    ∃ (P : Polynomial k) (h : k⟦X⟧),
      PowerSeries.constantCoeff h = 0 ∧
        f - Polynomial.aeval (HahnSeries.single (-1) (1 : k) : k⸨X⸩) P =
          (h : k⸨X⸩) ^ p - (h : k⸨X⸩) := by
  obtain ⟨g, h, hg, hh0, hfg⟩ := exists_artinSchreier_principalPart hp f
  let M : ℕ := (-g.order).toNat
  let P : Polynomial k := ∑ i ∈ Finset.range (M + 1), Polynomial.monomial i (g.coeff (-(i : ℤ)))
  have hpow : ∀ i : ℕ,
      (HahnSeries.single (-1) (1 : k) : k⸨X⸩) ^ i = HahnSeries.single (-(i : ℤ)) (1 : k) := by
    intro i; induction i with
    | zero => ext n; by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
    | succ i ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul,
        show -(i : ℤ) + -1 = -((i + 1 : ℕ) : ℤ) by omega]
  have hP : Polynomial.aeval (HahnSeries.single (-1) (1 : k) : k⸨X⸩) P = g := by
    ext n; simp only [P, map_sum, Polynomial.aeval_monomial, hpow, HahnSeries.coeff_sum]
    by_cases hpos : 0 < n
    · rw [hg n hpos]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [coeff_algebraMap_mul, HahnSeries.coeff_single_of_ne (by omega), mul_zero]
    · by_cases hord : n < g.order
      · rw [HahnSeries.coeff_eq_zero_of_lt_order hord]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases heq : n = -(i : ℤ)
        · rw [coeff_algebraMap_mul, ← heq, HahnSeries.coeff_eq_zero_of_lt_order hord, zero_mul]
        · rw [coeff_algebraMap_mul, HahnSeries.coeff_single_of_ne heq, mul_zero]
      · rw [Finset.sum_eq_single (-n).toNat (fun i _ hne ↦ by
            rw [coeff_algebraMap_mul, HahnSeries.coeff_single_of_ne (by omega), mul_zero])
          (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim),
          coeff_algebraMap_mul, show -(((-n).toNat : ℕ) : ℤ) = n by omega,
          HahnSeries.coeff_single_same, mul_one]
  exact ⟨P, h, hh0, by rwa [hP]⟩

end PrincipalPart

/-! ### Artin–Schreier operator and infinite `𝔽_p`-rank of `k⸨X⸩ / ℘(k⸨X⸩)` -/

section PowerSubSelfWitness

private theorem not_mem_range_pow_sub_self_of_orderTop_eq_neg {k : Type*} [Ring k] [IsDomain k]
    {p : ℕ} (hp : 1 < p) {g : k⸨X⸩} {m : ℕ} (hm : 0 < m) (hndvd : ¬ p ∣ m)
    (hg : g.orderTop = (-(m : ℤ) : WithTop ℤ)) :
    g ∉ Set.range (fun w : k⸨X⸩ ↦ w ^ p - w) := by
  rintro ⟨w, hw⟩; dsimp only at hw
  have hg_ne : g ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (HahnSeries.coeff_orderTop_ne hg)
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [zero_pow (by omega), sub_zero] at hw; exact hg_ne hw.symm
  · by_cases hneg : w.order < 0
    · have htop := TauCeti.laurentSeries_orderTop_pow_sub_self_of_order_neg hp hneg
      rw [hw, hg] at htop
      have hEq : -(m : ℤ) = (p : ℤ) * w.order := WithTop.coe_injective htop
      exact hndvd (Int.natCast_dvd_natCast.mp ⟨-w.order, by linarith⟩)
    · have hpow : ((0 : ℤ) : WithTop ℤ) ≤ (w ^ p).orderTop := by
        rw [TauCeti.laurentSeries_orderTop_pow_of_ne_zero p hw0]
        exact_mod_cast (by nlinarith : (0 : ℤ) ≤ (p : ℤ) * w.order)
      have hw' : ((0 : ℤ) : WithTop ℤ) ≤ w.orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw0]
        exact_mod_cast (by omega : (0 : ℤ) ≤ w.order)
      have hle := (le_min hpow hw').trans HahnSeries.min_orderTop_le_orderTop_sub
      rw [hw, hg] at hle; have h0 : (0 : ℤ) ≤ -(m : ℤ) := WithTop.coe_le_coe.mp hle; omega

/-- Over any integral domain `k` and any `p > 1`, a pure pole `T⁻ᵐ` with `m > 0` and `p ∤ m` does
not lie in the image of `w ↦ w ^ p - w` on `k⸨X⸩`. -/
theorem single_neg_notMem_range_pow_sub_self {k : Type*} [Ring k] [IsDomain k]
    {p : ℕ} (hp : 1 < p) {m : ℕ} (hm : 0 < m) (hndvd : ¬ p ∣ m) :
    (HahnSeries.single (-(m : ℤ)) (1 : k) : k⸨X⸩) ∉ Set.range (fun w : k⸨X⸩ ↦ w ^ p - w) :=
  not_mem_range_pow_sub_self_of_orderTop_eq_neg hp hm hndvd (HahnSeries.orderTop_single one_ne_zero)

/-- Concrete witness over `ZMod p` for any prime `p`: `T⁻¹` is not of the form `w ^ p - w` in
`(ZMod p)⸨X⸩`. -/
theorem single_neg_one_notMem_range_pow_sub_self_zmod {p : ℕ} (hp : p.Prime) :
    (HahnSeries.single (-1) (1 : ZMod p) : (ZMod p)⸨X⸩) ∉
      Set.range (fun w : (ZMod p)⸨X⸩ ↦ w ^ p - w) := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.cast_one] using single_neg_notMem_range_pow_sub_self (k := ZMod p) hp.one_lt
    Nat.one_pos (Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt)

end PowerSubSelfWitness

section Cokernel

variable (k : Type*) [CommRing k] (p : ℕ) [CharP k p] [Algebra (ZMod p) k]

/-- The Artin–Schreier `𝔽_p`-linear operator `℘(w) = w ^ p - w` on `k⸨X⸩`. -/
noncomputable def artinSchreierMap (hp : p.Prime) : k⸨X⸩ →ₗ[ZMod p] k⸨X⸩ where
  toFun w := w ^ p - w
  map_add' u v := by
    have : Fact p.Prime := ⟨hp⟩
    have : CharP k⸨X⸩ p := charP_of_injective_ringHom (HahnSeries.C_injective (R := k) (Γ := ℤ)) p
    rw [add_pow_char]; abel
  map_smul' c w := by
    have : Fact p.Prime := ⟨hp⟩
    simp only [RingHom.id_apply]; rw [smul_pow, ZMod.pow_card, smul_sub]

omit [CharP k p] in
@[simp] theorem artinSchreierMap_apply [CharP k p] (hp : p.Prime) (w : k⸨X⸩) :
    artinSchreierMap k p hp w = w ^ p - w := rfl

end Cokernel

section InfiniteRank

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [Algebra (ZMod p) k]

/-- **Linear independence in the Artin–Schreier cokernel**: for any field `k` of prime
characteristic `p`, the classes of `T⁻ᵐ` with `m ≥ 1` and `p ∤ m` are `𝔽_p`-linearly independent
in `k⸨X⸩ / ℘(k⸨X⸩)`. -/
theorem linearIndependent_artinSchreierCokernel (hp : p.Prime) :
    LinearIndependent (ZMod p)
      (fun m : {m : ℕ // 0 < m ∧ ¬ p ∣ m} ↦
        Submodule.Quotient.mk (p := LinearMap.range (artinSchreierMap k p hp))
          (HahnSeries.single (-(m.1 : ℤ)) (1 : k))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [linearIndependent_iff']; intro s c hsum
  simp_rw [← Submodule.mkQ_apply, ← map_smul, ← map_sum, Submodule.mkQ_apply] at hsum
  rw [Submodule.Quotient.mk_eq_zero] at hsum
  obtain ⟨w, hw⟩ := hsum; rw [artinSchreierMap_apply] at hw
  by_contra hne; push Not at hne
  let t := s.filter fun m ↦ c m ≠ 0
  have ht : t.Nonempty := by obtain ⟨m, hm, hcm⟩ := hne; exact ⟨m, Finset.mem_filter.mpr ⟨hm, hcm⟩⟩
  let degs := t.image Subtype.val
  have hdegs : degs.Nonempty := ht.image _
  let m₀ := degs.max' hdegs
  obtain ⟨mstar, hmstar_mem, hmstar_eq⟩ := Finset.mem_image.mp (Finset.max'_mem degs hdegs)
  have hm0_eq : mstar.1 = m₀ := hmstar_eq
  let g : k⸨X⸩ := ∑ m ∈ s, c m • (HahnSeries.single (-(m.1 : ℤ)) (1 : k) : k⸨X⸩)
  have hcs : ∀ (a : ZMod p) (n z : ℤ),
      (a • (HahnSeries.single n (1 : k) : k⸨X⸩)).coeff z =
        if z = n then algebraMap (ZMod p) k a else 0 := fun a n z ↦ by
    rw [HahnSeries.coeff_smul, Algebra.smul_def, mul_comm]
    by_cases hz : z = n <;> simp [hz, HahnSeries.coeff_single_of_ne]
  have hg_m0 : g.coeff (-(m₀ : ℤ)) ≠ 0 := by
    have hval : g.coeff (-(m₀ : ℤ)) = algebraMap (ZMod p) k (c mstar) := by
      simp only [g, HahnSeries.coeff_sum]
      rw [Finset.sum_eq_single mstar
        (fun m _ hmne ↦ by rw [hcs, ite_eq_right fun heq ↦ hmne (Subtype.ext (by omega))])
        (fun hnot ↦ (hnot (Finset.mem_filter.mp hmstar_mem).1).elim)]
      simp [hcs, hmstar_eq, m₀]
    rw [hval]
    exact (map_ne_zero_iff _ (RingHom.injective (algebraMap (ZMod p) k))).mpr
      (Finset.mem_filter.mp hmstar_mem).2
  have hg_top : g.orderTop = (-(m₀ : ℤ) : WithTop ℤ) :=
    HahnSeries.orderTop_eq_of_le hg_m0 fun z hz ↦ by
      by_contra hlt; have hzlt : z < -(m₀ : ℤ) := not_le.mp hlt
      apply hz; simp only [g, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      by_cases hcm : c m = 0
      · simp [hcm]
      · have hmle : m.1 ≤ m₀ := Finset.le_max' degs m.1
          (Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨hm, hcm⟩))
        rw [hcs, ite_eq_right (by omega)]
  exact not_mem_range_pow_sub_self_of_orderTop_eq_neg hp.one_lt
    (hm0_eq ▸ mstar.2.1) (hm0_eq ▸ mstar.2.2) hg_top ⟨w, hw⟩

/-- The Artin–Schreier cokernel `k⸨X⸩ / ℘(k⸨X⸩)` has infinite `𝔽_p`-rank (`≥ ℵ₀`). -/
theorem aleph0_le_rank_artinSchreierCokernel (hp : p.Prime) :
    Cardinal.aleph0 ≤
      Module.rank (ZMod p) (k⸨X⸩ ⧸ LinearMap.range (artinSchreierMap k p hp)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hli := linearIndependent_artinSchreierCokernel (k := k) hp
  have hinf : Infinite {m : ℕ // 0 < m ∧ ¬ p ∣ m} :=
    Infinite.of_injective (fun n : ℕ ↦ ⟨p * n + 1, Nat.succ_pos _, fun hdvd ↦
      hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p n)).mp hdvd)⟩) fun a b hEq ↦
      Nat.eq_of_mul_eq_mul_left hp.pos (Nat.succ.inj (congrArg Subtype.val hEq))
  exact Cardinal.aleph0_le_lift.mp <|
    (Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk _)).trans hli.cardinal_lift_le_rank

/-- The Artin–Schreier cokernel `k⸨X⸩ / ℘(k⸨X⸩)` is not finite-dimensional over `𝔽_p`. -/
theorem not_moduleFinite_artinSchreierCokernel (hp : p.Prime) :
    ¬ Module.Finite (ZMod p) (k⸨X⸩ ⧸ LinearMap.range (artinSchreierMap k p hp)) := by
  have : Fact p.Prime := ⟨hp⟩; intro hfin
  exact not_le_of_gt
    (Module.rank_lt_aleph0 (ZMod p) (k⸨X⸩ ⧸ LinearMap.range (artinSchreierMap k p hp)))
    (aleph0_le_rank_artinSchreierCokernel (k := k) hp)

end InfiniteRank
end TauCeti.LaurentSeries
