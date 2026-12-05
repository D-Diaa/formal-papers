module

public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import PaperLib.RingTheory.MvPowerSeries.DifferentialOperator
public import PaperLib.RingTheory.Poisson.AssociatedGraded.DifferentialOperator
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic

import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import PaperLib.RingTheory.WeylAlgebra.Simplicity
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Partial-Derivative PBW Basis and Simplicity of Formal Differential Operators

Building on the characteristic-free Hasse PBW basis on `MvPowerSeries σ R`, this module develops
the characteristic-zero partial-derivative PBW calculus (`pderivMonomial`, `weylDiffOp`,
`weylDiffOpEquiv`), proves `derivationMulSubalgebra = endSubalgebra` over commutative `ℚ`-algebras
and characteristic-zero fields on finite variable sets `σ`, and establishes simplicity
(`IsSimpleRing`) over characteristic-zero fields together with positive-characteristic (`ZMod 2`)
and integral (`ℤ`) sharpness counterexamples.

## Main declarations

- `MvPowerSeries.commute_pderiv`, `MvPowerSeries.pderivMonomial`, `MvPowerSeries.weylDiffOp`,
  `MvPowerSeries.smulCommutator_X_weylDiffOp`, `MvPowerSeries.weylDiffOp_injective`,
  `MvPowerSeries.range_weylDiffOp`, `MvPowerSeries.symbolFactorialMap`,
  `MvPowerSeries.symbolFactorialEquiv`,
  `MvPowerSeries.existsUnique_weylDiffOp_of_mem_differentialOperators`,
  `MvPowerSeries.mem_differentialOperators_iff_exists_weylDiffOp`, `MvPowerSeries.weylDiffOpEquiv`,
  `MvPowerSeries.derivationMulSubalgebra_eq_endSubalgebra_of_ratAlgebra`,
  `MvPowerSeries.derivationMulSubalgebra_eq_endSubalgebra`.
- `MvPowerSeries.instIsSimpleRingEndSubalgebra`,
  `MvPowerSeries.instIsSimpleRingDerivationMulSubalgebra`,
  `MvPowerSeries.derivationMulSubalgebra_lt_endSubalgebra_zmod_two`,
  `MvPowerSeries.not_isSimpleRing_derivationMulSubalgebra_zmod_two`,
  `MvPowerSeries.not_isSimpleRing_endSubalgebra_int`,
  `MvPowerSeries.not_isSimpleRing_derivationMulSubalgebra_int`.
-/

public section
noncomputable section

namespace MvPowerSeries

open Finsupp

private lemma degree_eq_sum {σ : Type*} (d : σ →₀ ℕ) : d.degree = d.sum fun _ e ↦ e := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun _ _ ↦ mul_one _

private lemma lsum_coeffLinearEquiv_monomial {σ A M : Type*} [CommSemiring A] [AddCommMonoid M]
    [Module A M] (φ : (σ →₀ ℕ) → M) (d : σ →₀ ℕ) (g : A) :
    ((Finsupp.lsum A fun e : σ →₀ ℕ ↦ LinearMap.toSpanSingleton A M (φ e)).comp
      (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap) (MvPolynomial.monomial d g) = g • φ d := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (Finsupp.lsum A fun e : σ →₀ ℕ ↦ LinearMap.toSpanSingleton A M (φ e)) (single d g) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

private theorem noncommProd_pow_subset {M ι : Type*} [Monoid M] {g : ι → M}
    (hg : ∀ i j : ι, Commute (g i) (g j)) {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℕ)
    (hf : ∀ i ∈ t, i ∉ s → f i = 0) :
    s.noncommProd (fun i ↦ g i ^ f i) (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (f i) (f j)) =
      t.noncommProd (fun i ↦ g i ^ f i)
        (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (f i) (f j)) := by
  classical
  have hcomm_u : ((s ∪ t \ s : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun i ↦ g i ^ f i) :=
    fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (f i) (f j)
  calc s.noncommProd (fun i ↦ g i ^ f i) _
      = s.noncommProd (fun i ↦ g i ^ f i)
          (hcomm_u.mono (Finset.coe_subset.2 Finset.subset_union_left)) *
        (t \ s).noncommProd (fun i ↦ g i ^ f i)
          (hcomm_u.mono (Finset.coe_subset.2 Finset.subset_union_right)) := by
        rw [Finset.noncommProd_eq_pow_card (t \ s) _ _ 1, one_pow, mul_one]
        intro i hi; rw [Finset.mem_sdiff] at hi; simp [hf i hi.1 hi.2]
    _ = (s ∪ t \ s).noncommProd (fun i ↦ g i ^ f i) hcomm_u :=
        (Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff _ hcomm_u).symm
    _ = t.noncommProd (fun i ↦ g i ^ f i) _ :=
        Finset.noncommProd_congr (Finset.union_sdiff_of_subset hst) (fun _ _ ↦ rfl) _

private theorem noncommProd_pow_add {M ι : Type*} [Monoid M] {g : ι → M}
    (hg : ∀ i j : ι, Commute (g i) (g j)) (α β : ι →₀ ℕ) :
    (α + β).support.noncommProd (fun i ↦ g i ^ (α + β) i)
        (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) ((α + β) i) ((α + β) j)) =
      α.support.noncommProd (fun i ↦ g i ^ α i)
        (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (α i) (α j)) *
      β.support.noncommProd (fun i ↦ g i ^ β i)
        (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (β i) (β j)) := by
  classical
  let s : Finset ι := α.support ∪ β.support
  have hαβ := noncommProd_pow_subset hg (t := s) Finsupp.support_add (fun i ↦ (α + β) i)
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  have hα := noncommProd_pow_subset hg (t := s) Finset.subset_union_left α
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  have hβ := noncommProd_pow_subset hg (t := s) Finset.subset_union_right β
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  rw [hαβ, hα, hβ, ← Finset.noncommProd_mul_distrib _ _
    (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (α i) (α j))
    (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (β i) (β j))
    (fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (β i) (α j))]
  exact Finset.noncommProd_congr rfl (fun _ _ ↦ by simp [pow_add]) _

/-! ### 1. Multi-index partial derivatives and characteristic-zero PBW basis -/

section WeylPBW

variable {σ R : Type*}

/-- Coordinate partial derivatives commute as `R`-linear endomorphisms of `MvPowerSeries σ R`. -/
theorem commute_pderiv [CommSemiring R] (i j : σ) :
    Commute (pderiv (R := R) i).toLinearMap (pderiv (R := R) j).toLinearMap := by
  have heq : ∀ s : σ, (pderiv (R := R) s).toLinearMap = hasseDeriv (single s 1) :=
    fun s ↦ LinearMap.ext fun f ↦ (hasseDeriv_single_one s f).symm
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, heq i, heq j]
  exact hasseDeriv_comm (single i 1) (single j 1)

/-- Multi-index coordinate partial derivative operator `∏_{i ∈ supp(d)} (pderiv i)^{d_i}`. -/
def pderivMonomial (R : Type*) [CommSemiring R] {σ : Type*} (d : σ →₀ ℕ) :
    Module.End R (MvPowerSeries σ R) :=
  d.support.noncommProd (fun i : σ ↦ (pderiv (R := R) i).toLinearMap ^ d i)
    (fun i _ j _ _ ↦ Commute.pow_pow (commute_pderiv i j) (d i) (d j))

/-- Defining equation for `MvPowerSeries.pderivMonomial`. -/
theorem pderivMonomial_def (R : Type*) [CommSemiring R] {σ : Type*} (d : σ →₀ ℕ) :
    pderivMonomial R d = d.support.noncommProd (fun i : σ ↦ (pderiv (R := R) i).toLinearMap ^ d i)
      (fun i _ j _ _ ↦ Commute.pow_pow (commute_pderiv i j) (d i) (d j)) := by rfl

/-- At multi-index `0`, `pderivMonomial` is `1`. -/
@[simp, grind =]
theorem pderivMonomial_zero (R : Type*) [CommSemiring R] {σ : Type*} :
    pderivMonomial R (0 : σ →₀ ℕ) = 1 :=
  (Finset.noncommProd_congr Finsupp.support_zero (fun _ _ ↦ rfl) _).trans
    (Finset.noncommProd_empty _ _)

/-- `pderivMonomial` converts multi-index addition into operator multiplication. -/
theorem pderivMonomial_add (R : Type*) [CommSemiring R] {σ : Type*} (d e : σ →₀ ℕ) :
    pderivMonomial R (d + e) = pderivMonomial R d * pderivMonomial R e :=
  noncommProd_pow_add commute_pderiv d e

/-- On `single i k`, `pderivMonomial` is `(pderiv i).toLinearMap ^ k`. -/
@[simp, grind =]
theorem pderivMonomial_single (R : Type*) [CommSemiring R] {σ : Type*} (i : σ) (k : ℕ) :
    pderivMonomial R (single i k) = (pderiv (R := R) i).toLinearMap ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [pderivMonomial_def]
    refine (Finset.noncommProd_congr (Finsupp.support_single i hk) (fun _ _ ↦ rfl) _).trans ?_
    rw [Finset.noncommProd_singleton, single_eq_same]

/-- On `single i 1`, `pderivMonomial` is `(pderiv i).toLinearMap`. -/
theorem pderivMonomial_single_one (R : Type*) [CommSemiring R] {σ : Type*} (i : σ) :
    pderivMonomial R (single i 1) = (pderiv (R := R) i).toLinearMap := by
  rw [pderivMonomial_single, pow_one]

private lemma pderiv_toLinearMap_pow [CommSemiring R] (i : σ) (k : ℕ) :
    (pderiv (R := R) i).toLinearMap ^ k = k.factorial • hasseDeriv (single i k) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.smul_apply, factorial_smul_hasseDeriv_single]
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; rfl

/-- Exact factorial relation `pderivMonomial R d = (∏ i ∈ d.support, (d i)!) • hasseDeriv d`. -/
theorem pderivMonomial_eq_factorial_smul_hasseDeriv [CommSemiring R] (d : σ →₀ ℕ) :
    pderivMonomial R d = (∏ i ∈ d.support, (d i).factorial) • hasseDeriv d := by
  classical
  induction d using Finsupp.induction with
  | zero =>
    rw [pderivMonomial_zero, support_zero, Finset.prod_empty, one_smul, hasseDeriv_zero]; rfl
  | single_add i k d hi hk ih =>
    have hdi : d i = 0 := notMem_support_iff.mp hi
    have hcomp : (hasseDeriv (single i k) : Module.End R (MvPowerSeries σ R)) * hasseDeriv d =
        hasseDeriv (single i k + d) := by
      rw [Module.End.mul_eq_comp, hasseDeriv_comp, prod_single_index (by simp), hdi, add_zero,
        Nat.choose_self, one_smul]
    have hsupp : (single i k + d).support = insert i d.support := by
      ext j; simp only [mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      rcases eq_or_ne j i with rfl | hji
      · simp [hdi, hk]
      · simp [single_eq_of_ne hji, hji]
    have hprod_eq : (∏ j ∈ d.support, ((single i k + d) j).factorial) =
        ∏ j ∈ d.support, (d j).factorial :=
      Finset.prod_congr rfl fun j hj ↦ by simp [single_eq_of_ne (fun h : j = i ↦ hi (h ▸ hj))]
    rw [pderivMonomial_add, pderivMonomial_single, pderiv_toLinearMap_pow, ih, smul_mul_smul,
      hcomp, hsupp, Finset.prod_insert hi, Finsupp.add_apply, single_eq_same, hdi, add_zero,
      hprod_eq]

/-- Every coordinate partial derivative belongs to `derivationMulSubalgebra`. -/
@[grind ←]
theorem pderiv_mem_derivationMulSubalgebra [CommRing R] (i : σ) :
    (pderiv (R := R) i).toLinearMap ∈
      DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R) :=
  DifferentialOperator.derivation_mem_derivationMulSubalgebra (pderiv (R := R) i)

/-- Every `pderivMonomial R d` belongs to `derivationMulSubalgebra`. -/
@[simp, grind ←]
theorem pderivMonomial_mem_derivationMulSubalgebra [CommRing R] (d : σ →₀ ℕ) :
    pderivMonomial R d ∈ DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R) :=
  Finset.noncommProd_induction d.support _ _
    (· ∈ DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R))
    (fun _ _ ↦ (DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R)).mul_mem)
    (DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R)).one_mem
    fun i _ ↦ (DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R)).pow_mem
      (pderiv_mem_derivationMulSubalgebra i) (d i)

/-- Every `pderivMonomial R d` has differential order at most `d.degree`. -/
theorem pderivMonomial_mem_differentialOperators [CommRing R] (d : σ →₀ ℕ) :
    pderivMonomial R d ∈ TauCeti.differentialOperators R (MvPowerSeries σ R) (MvPowerSeries σ R)
      (MvPowerSeries σ R) d.degree := by
  rw [pderivMonomial_eq_factorial_smul_hasseDeriv]
  exact nsmul_mem (hasseDeriv_mem_differentialOperators d) _

/-- The normally ordered partial-derivative PBW operator map `∑ d, c_d ξ^d ↦ ∑ d, c_d • ∂^d`. -/
def weylDiffOp (R σ : Type*) [CommSemiring R] :
    MvPolynomial σ (MvPowerSeries σ R) →ₗ[MvPowerSeries σ R] Module.End R (MvPowerSeries σ R) :=
  (Finsupp.lsum (MvPowerSeries σ R) fun d : σ →₀ ℕ ↦
      LinearMap.toSpanSingleton (MvPowerSeries σ R) (Module.End R (MvPowerSeries σ R))
        (pderivMonomial R d)).comp
    (AddMonoidAlgebra.coeffLinearEquiv (MvPowerSeries σ R)).toLinearMap

/-- Defining equation for `MvPowerSeries.weylDiffOp`. -/
theorem weylDiffOp_def (R σ : Type*) [CommSemiring R] :
    weylDiffOp R σ = (Finsupp.lsum (MvPowerSeries σ R) fun d : σ →₀ ℕ ↦
        LinearMap.toSpanSingleton (MvPowerSeries σ R) (Module.End R (MvPowerSeries σ R))
          (pderivMonomial R d)).comp
      (AddMonoidAlgebra.coeffLinearEquiv (MvPowerSeries σ R)).toLinearMap := by rfl

/-- `weylDiffOp` sends `MvPolynomial.monomial d g` to `g • pderivMonomial R d`. -/
@[simp, grind =]
theorem weylDiffOp_monomial [CommSemiring R] (d : σ →₀ ℕ) (g : MvPowerSeries σ R) :
    weylDiffOp R σ (MvPolynomial.monomial d g) = g • pderivMonomial R d :=
  lsum_coeffLinearEquiv_monomial (pderivMonomial R) d g

/-- `weylDiffOp` sends `MvPolynomial.C g` to left multiplication `Algebra.lsmul R R _ g`. -/
@[simp, grind =]
theorem weylDiffOp_C [CommSemiring R] (g : MvPowerSeries σ R) :
    weylDiffOp R σ (MvPolynomial.C g) = Algebra.lsmul R R (MvPowerSeries σ R) g := by
  rw [MvPolynomial.C_apply, weylDiffOp_monomial, pderivMonomial_zero]
  exact LinearMap.ext fun _ ↦ rfl

/-- `weylDiffOp` sends `MvPolynomial.X i` to `(pderiv i).toLinearMap`. -/
@[simp, grind =]
theorem weylDiffOp_X [CommSemiring R] (i : σ) :
    weylDiffOp R σ (MvPolynomial.X i) = (pderiv (R := R) i).toLinearMap := by
  rw [MvPolynomial.X, weylDiffOp_monomial, one_smul, pderivMonomial_single_one]

/-- `weylDiffOp` sends `1` to `1`. -/
@[simp, grind =]
theorem weylDiffOp_one [CommSemiring R] : weylDiffOp R σ 1 = 1 := by
  rw [← MvPolynomial.C_1, weylDiffOp_C, map_one]

/-- Support-sum expansion of `MvPowerSeries.weylDiffOp`. -/
theorem weylDiffOp_eq_sum [CommSemiring R] (c : MvPolynomial σ (MvPowerSeries σ R)) :
    weylDiffOp R σ c = ∑ d ∈ c.support, c.coeff d • pderivMonomial R d := by
  conv_lhs => rw [← c.support_sum_monomial_coeff, map_sum]
  simp_rw [weylDiffOp_monomial]

/-- Every operator in the image of `weylDiffOp R σ` belongs to `derivationMulSubalgebra`. -/
theorem weylDiffOp_mem_derivationMulSubalgebra [CommRing R]
    (c : MvPolynomial σ (MvPowerSeries σ R)) :
    weylDiffOp R σ c ∈ DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R) := by
  rw [weylDiffOp_eq_sum]
  exact (DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R)).sum_mem fun d _ ↦
    (DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R)).mul_mem
      (DifferentialOperator.lsmul_mem_derivationMulSubalgebra (c.coeff d))
      (pderivMonomial_mem_derivationMulSubalgebra d)

/-- If `c` has total degree at most `m`, then `weylDiffOp R σ c` has differential order at most
`m`. -/
theorem weylDiffOp_mem_differentialOperators_of_totalDegree_le [CommRing R]
    {c : MvPolynomial σ (MvPowerSeries σ R)} {m : ℕ} (hm : c.totalDegree ≤ m) :
    weylDiffOp R σ c ∈ TauCeti.differentialOperators R (MvPowerSeries σ R) (MvPowerSeries σ R)
      (MvPowerSeries σ R) m := by
  rw [weylDiffOp_eq_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hdeg : d.degree ≤ m := by rw [degree_eq_sum]; exact (MvPolynomial.le_totalDegree hd).trans hm
  exact TauCeti.differentialOperators_mono hdeg
    (TauCeti.smul_mem_differentialOperators (c.coeff d)
      (pderivMonomial_mem_differentialOperators d))

/-- Every operator in the image of `weylDiffOp R σ` belongs to `endSubalgebra`. -/
theorem weylDiffOp_mem_endSubalgebra [CommRing R] (c : MvPolynomial σ (MvPowerSeries σ R)) :
    weylDiffOp R σ c ∈ DifferentialOperator.endSubalgebra R (MvPowerSeries σ R) :=
  (DifferentialOperator.mem_endSubalgebra_iff R (MvPowerSeries σ R)).mpr
    ⟨c.totalDegree, weylDiffOp_mem_differentialOperators_of_totalDegree_le le_rfl⟩

/-- `MvPowerSeries σ R`-linear symbol map scaling `c.coeff d` by `∏ i ∈ d.support, (d i)!`. -/
def symbolFactorialMap (R σ : Type*) [CommSemiring R] :
    MvPolynomial σ (MvPowerSeries σ R) →ₗ[MvPowerSeries σ R] MvPolynomial σ (MvPowerSeries σ R) :=
  (Finsupp.lsum (MvPowerSeries σ R) fun d : σ →₀ ℕ ↦
      LinearMap.toSpanSingleton (MvPowerSeries σ R) (MvPolynomial σ (MvPowerSeries σ R))
        (MvPolynomial.monomial d ((∏ i ∈ d.support, (d i).factorial : ℕ) •
          (1 : MvPowerSeries σ R)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv (MvPowerSeries σ R)).toLinearMap

/-- `symbolFactorialMap` scales `MvPolynomial.monomial d g` by `∏ i ∈ d.support, (d i)!`. -/
@[simp, grind =]
theorem symbolFactorialMap_monomial [CommSemiring R] (d : σ →₀ ℕ) (g : MvPowerSeries σ R) :
    symbolFactorialMap R σ (MvPolynomial.monomial d g) =
      MvPolynomial.monomial d ((∏ i ∈ d.support, (d i).factorial) • g) := by
  rw [symbolFactorialMap, lsum_coeffLinearEquiv_monomial, MvPolynomial.smul_monomial,
    smul_eq_mul, mul_smul_comm, mul_one]

/-- Coefficient formula for `MvPowerSeries.symbolFactorialMap`. -/
@[simp, grind =]
theorem coeff_symbolFactorialMap [CommSemiring R] (c : MvPolynomial σ (MvPowerSeries σ R))
    (d : σ →₀ ℕ) :
    (symbolFactorialMap R σ c).coeff d = (∏ i ∈ d.support, (d i).factorial) • c.coeff d := by
  induction c using MvPolynomial.induction_on' with
  | monomial e g =>
    classical
    rw [symbolFactorialMap_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add]
    change (AddMonoidAlgebra.coeff (symbolFactorialMap R σ c₁ + symbolFactorialMap R σ c₂)) d =
      (∏ i ∈ d.support, (d i).factorial) • (AddMonoidAlgebra.coeff (c₁ + c₂) d)
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, smul_add]
    exact congrArg₂ (· + ·) ih₁ ih₂

private lemma lhom_ext_monomial {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
    {f g : MvPolynomial σ A →ₗ[A] M}
    (h : ∀ (d : σ →₀ ℕ) (a : A), f (MvPolynomial.monomial d a) = g (MvPolynomial.monomial d a)) :
    f = g :=
  LinearMap.ext fun c ↦ by
    induction c using MvPolynomial.induction_on' with
    | monomial d a => exact h d a
    | add c₁ c₂ ih₁ ih₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂

/-- `weylDiffOp` factors as `hasseDiffOp` composed with `symbolFactorialMap`. -/
theorem hasseDiffOp_comp_symbolFactorialMap (R σ : Type*) [CommSemiring R] :
    (hasseDiffOp R σ).comp (symbolFactorialMap R σ) = weylDiffOp R σ :=
  lhom_ext_monomial fun d g ↦ by
    rw [LinearMap.comp_apply, symbolFactorialMap_monomial, hasseDiffOp_monomial,
      weylDiffOp_monomial, pderivMonomial_eq_factorial_smul_hasseDeriv, smul_assoc, smul_comm]

private lemma factorial_prod_eq_mul_sub_single (d : σ →₀ ℕ) (i : σ) (hdi : 1 ≤ d i) :
    (∏ j ∈ d.support, (d j).factorial) =
      d i * ∏ j ∈ (d - single i (1 : ℕ)).support, ((d - single i (1 : ℕ)) j).factorial := by
  classical
  have hi : i ∈ d.support := mem_support_iff.mpr (by omega)
  have hsub : ∏ j ∈ (d - single i (1 : ℕ)).support, ((d - single i (1 : ℕ)) j).factorial =
      ∏ j ∈ d.support, ((d - single i (1 : ℕ)) j).factorial :=
    Finset.prod_subset support_tsub fun j _ hj ↦ by simp [notMem_support_iff.mp hj]
  rw [hsub, ← Finset.mul_prod_erase d.support _ hi, ← Finset.mul_prod_erase d.support _ hi]
  have hp : d i = (d i - 1) + 1 := by omega
  conv_lhs => rw [hp, Nat.factorial_succ, ← hp]
  simp only [tsub_apply, single_eq_same, mul_assoc]; congr 2
  exact Finset.prod_congr rfl fun j hj ↦ by simp [single_eq_of_ne (Finset.ne_of_mem_erase hj)]

/-- Scalar commutator of `weylDiffOp R σ c` with `X i` differentiates `c` along `X_i`. -/
theorem smulCommutator_X_weylDiffOp [CommRing R] (i : σ) (c : MvPolynomial σ (MvPowerSeries σ R)) :
    TauCeti.smulCommutator R (X i : MvPowerSeries σ R) (weylDiffOp R σ c) =
      weylDiffOp R σ (MvPolynomial.pderiv i c) := by
  classical
  induction c using MvPolynomial.induction_on' with
  | monomial d g =>
    rw [weylDiffOp_monomial, TauCeti.smulCommutator_apply_smul,
      pderivMonomial_eq_factorial_smul_hasseDeriv, map_nsmul, smulCommutator_X_hasseDeriv,
      MvPolynomial.pderiv_monomial, weylDiffOp_monomial]
    by_cases hdi : 1 ≤ d i
    · have hmul : g * (d i : MvPowerSeries σ R) = d i • g := by rw [mul_comm, ← nsmul_eq_mul]
      rw [ite_eq_left hdi, factorial_prod_eq_mul_sub_single d i hdi, mul_smul,
        ← pderivMonomial_eq_factorial_smul_hasseDeriv (R := R), smul_comm, hmul, smul_assoc]
    · have h0 : d i = 0 := by omega
      simp [h0]
  | add c₁ c₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

/-- Over any additively torsion-free commutative ring `R`, `weylDiffOp R σ` is injective. -/
theorem weylDiffOp_injective (R σ : Type*) [CommRing R] [IsAddTorsionFree R] :
    Function.Injective (weylDiffOp R σ) := by
  rw [← hasseDiffOp_comp_symbolFactorialMap R σ, LinearMap.coe_comp]
  refine (hasseDiffOp_injective R σ).comp fun c₁ c₂ h ↦ ?_
  ext d m
  have hfac : (∏ i ∈ d.support, (d i).factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (d i)
  have hd := congrArg (fun c : MvPolynomial σ (MvPowerSeries σ R) ↦ coeff m (c.coeff d)) h
  simp only [coeff_symbolFactorialMap, map_nsmul] at hd
  have hsub : (∏ i ∈ d.support, (d i).factorial) • (coeff m (c₁.coeff d) - coeff m (c₂.coeff d)) =
      0 := by rw [smul_sub, sub_eq_zero]; exact hd
  exact sub_eq_zero.mp ((nsmul_eq_zero_iff.mp hsub).resolve_right hfac)

private def symbolMapPDeriv (R σ : Type*) [CommSemiring R] (i : σ) :
    MvPolynomial σ (MvPowerSeries σ R) →ₗ[R] MvPolynomial σ (MvPowerSeries σ R) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap.comp <|
    (Finsupp.mapRange.linearMap (pderiv (R := R) i).toLinearMap).comp
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma symbolMapPDeriv_monomial [CommSemiring R] (i : σ) (d : σ →₀ ℕ)
    (g : MvPowerSeries σ R) :
    symbolMapPDeriv R σ i (MvPolynomial.monomial d g) = MvPolynomial.monomial d (pderiv i g) := by
  classical ext e; simp [symbolMapPDeriv, MvPolynomial.coeff_monomial, apply_ite (pderiv i)]

private lemma pderiv_mul_weylDiffOp [CommSemiring R] (i : σ)
    (c : MvPolynomial σ (MvPowerSeries σ R)) :
    (pderiv (R := R) i).toLinearMap * weylDiffOp R σ c =
      weylDiffOp R σ (MvPolynomial.X i * c + symbolMapPDeriv R σ i c) := by
  induction c using MvPolynomial.induction_on' with
  | monomial d g =>
    have hleib : (pderiv (R := R) i).toLinearMap * Algebra.lsmul R R (MvPowerSeries σ R) g =
        Algebra.lsmul R R (MvPowerSeries σ R) g * (pderiv (R := R) i).toLinearMap +
          Algebra.lsmul R R (MvPowerSeries σ R) (pderiv i g) :=
      LinearMap.ext fun f ↦ by
        simp only [mul_apply_eq_comp, Derivation.coeFn_coe, Algebra.lsmul_coe, smul_eq_mul,
          LinearMap.add_apply]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm f]
    have hsmul : ∀ (h : MvPowerSeries σ R) (P : Module.End R (MvPowerSeries σ R)),
        h • P = Algebra.lsmul R R (MvPowerSeries σ R) h * P := fun _ _ ↦ rfl
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, symbolMapPDeriv_monomial,
      map_add, weylDiffOp_monomial, weylDiffOp_monomial, weylDiffOp_monomial, hsmul, hsmul, hsmul,
      ← mul_assoc, hleib, add_mul, mul_assoc, ← pderivMonomial_single_one R i, ← pderivMonomial_add]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add (weylDiffOp R σ), mul_add, ih₁, ih₂, ← map_add (weylDiffOp R σ)]
    congr 1; rw [mul_add, map_add (symbolMapPDeriv R σ i)]; abel

/-- On a finite variable set `σ` over any commutative ring `R`, the `R`-linear range of
`weylDiffOp R σ` is `DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R)`. -/
theorem range_weylDiffOp (R σ : Type*) [CommRing R] [Finite σ] :
    LinearMap.range ((weylDiffOp R σ).restrictScalars R) =
      (DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R)).toSubmodule := by
  cases nonempty_fintype σ
  refine le_antisymm (by rintro _ ⟨c, rfl⟩; exact weylDiffOp_mem_derivationMulSubalgebra c) ?_
  have hclosed : ∀ P ∈ DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R),
      ∀ c : MvPolynomial σ (MvPowerSeries σ R),
        P * weylDiffOp R σ c ∈ LinearMap.range ((weylDiffOp R σ).restrictScalars R) := by
    intro P hP; rw [DifferentialOperator.derivationMulSubalgebra_def] at hP
    induction hP using Algebra.adjoin_induction with
    | mem Q hQ =>
      rcases hQ with ⟨a, rfl⟩ | ⟨D, rfl⟩
      · exact fun c ↦ ⟨a • c, map_smul (weylDiffOp R σ) a c⟩
      · intro c
        have hD : (D : Module.End R (MvPowerSeries σ R)) =
            ∑ i : σ, D (X i) • (pderiv (R := R) i).toLinearMap :=
          LinearMap.ext fun f ↦ by
            rw [Derivation.coeFn_coe, derivation_apply_eq_sum_pderiv_smul D f, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul, smul_eq_mul, mul_comm]
        dsimp only; rw [hD, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        refine ⟨D (X i) • (MvPolynomial.X i * c + symbolMapPDeriv R σ i c), ?_⟩
        change weylDiffOp R σ (D (X i) • _) =
          (D (X i) • (pderiv (R := R) i).toLinearMap) * weylDiffOp R σ c
        rw [map_smul, ← pderiv_mul_weylDiffOp]
        exact LinearMap.ext fun f ↦ by simp [smul_eq_mul]
    | algebraMap r =>
      intro c; refine ⟨r • c, ?_⟩
      change weylDiffOp R σ (r • c) = algebraMap R _ r * weylDiffOp R σ c
      rw [← algebraMap_smul (MvPowerSeries σ R) r c, map_smul, Algebra.algebraMap_eq_smul_one]
      exact LinearMap.ext fun f ↦ by simp [Algebra.smul_def]
    | add _ _ _ _ ihx ihy => intro c; rw [add_mul]; exact add_mem (ihx c) (ihy c)
    | mul x y _ _ ihx ihy =>
      intro c; obtain ⟨c', hc'⟩ := ihy c
      change x * (y * weylDiffOp R σ c) ∈ _; rw [← hc']; exact ihx c'
  exact fun P hP ↦ by simpa [weylDiffOp_one] using hclosed P hP 1

end WeylPBW

/-! ### 2. Characteristic-zero `ℚ`-algebras: PBW equivalence and subalgebra equality -/

section RatAlgebra

variable {σ R : Type*}

/-- Over a commutative `ℚ`-algebra `R`, `hasseDeriv d = (∏ i, (d i)!)⁻¹ • pderivMonomial R d`. -/
theorem hasseDeriv_eq_inv_factorial_smul_pderivMonomial [CommRing R] [Algebra ℚ R] (d : σ →₀ ℕ) :
    (hasseDeriv d : Module.End R (MvPowerSeries σ R)) =
      ((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ)⁻¹ • pderivMonomial R d := by
  have hq : ((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (d i))
  rw [pderivMonomial_eq_factorial_smul_hasseDeriv, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ hq, one_smul]

/-- Over a commutative `ℚ`-algebra `R`, every Hasse derivative belongs to `derivationMulSubalgebra`.
-/
theorem hasseDeriv_mem_derivationMulSubalgebra [CommRing R] [Algebra ℚ R] (d : σ →₀ ℕ) :
    (hasseDeriv d : Module.End R (MvPowerSeries σ R)) ∈
      DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R) := by
  rw [hasseDeriv_eq_inv_factorial_smul_pderivMonomial, ← algebraMap_smul R]
  exact Subalgebra.smul_mem _ (pderivMonomial_mem_derivationMulSubalgebra d) _

private def symbolFactorialInvMap (R σ : Type*) [CommRing R] [Algebra ℚ R] :
    MvPolynomial σ (MvPowerSeries σ R) →ₗ[MvPowerSeries σ R] MvPolynomial σ (MvPowerSeries σ R) :=
  (Finsupp.lsum (MvPowerSeries σ R) fun d : σ →₀ ℕ ↦
      LinearMap.toSpanSingleton (MvPowerSeries σ R) (MvPolynomial σ (MvPowerSeries σ R))
        (MvPolynomial.monomial d (((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ)⁻¹ •
          (1 : MvPowerSeries σ R)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv (MvPowerSeries σ R)).toLinearMap

private lemma symbolFactorialInvMap_monomial [CommRing R] [Algebra ℚ R] (d : σ →₀ ℕ)
    (g : MvPowerSeries σ R) :
    symbolFactorialInvMap R σ (MvPolynomial.monomial d g) =
      MvPolynomial.monomial d (((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ)⁻¹ • g) := by
  rw [symbolFactorialInvMap, lsum_coeffLinearEquiv_monomial, MvPolynomial.smul_monomial,
    smul_eq_mul, mul_smul_comm, mul_one]

/-- Over a commutative `ℚ`-algebra `R`, `symbolFactorialMap R σ` upgrades to an
`MvPowerSeries σ R`-linear automorphism of `MvPolynomial σ (MvPowerSeries σ R)`. -/
def symbolFactorialEquiv (R σ : Type*) [CommRing R] [Algebra ℚ R] :
    MvPolynomial σ (MvPowerSeries σ R) ≃ₗ[MvPowerSeries σ R] MvPolynomial σ (MvPowerSeries σ R) :=
  LinearEquiv.ofLinearMap (symbolFactorialMap R σ) (symbolFactorialInvMap R σ)
    (lhom_ext_monomial fun d g ↦ by
      have hq : ((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (d i))
      rw [LinearMap.comp_apply, symbolFactorialInvMap_monomial, symbolFactorialMap_monomial,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hq, one_smul, LinearMap.id_apply])
    (lhom_ext_monomial fun d g ↦ by
      have hq : ((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (d i))
      rw [LinearMap.comp_apply, symbolFactorialMap_monomial, symbolFactorialInvMap_monomial,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hq, one_smul, LinearMap.id_apply])

/-- Applying `symbolFactorialEquiv R σ` agrees with `symbolFactorialMap R σ`. -/
@[simp, grind =]
theorem symbolFactorialEquiv_apply [CommRing R] [Algebra ℚ R]
    (c : MvPolynomial σ (MvPowerSeries σ R)) :
    symbolFactorialEquiv R σ c = symbolFactorialMap R σ c := by rfl

/-- Over a commutative `ℚ`-algebra `R`, `symbolFactorialMap R σ` preserves `totalDegree`. -/
@[simp]
theorem totalDegree_symbolFactorialMap [CommRing R] [Algebra ℚ R]
    (c : MvPolynomial σ (MvPowerSeries σ R)) :
    (symbolFactorialMap R σ c).totalDegree = c.totalDegree := by
  have hsupp : (symbolFactorialMap R σ c).support = c.support := by
    ext d
    simp only [MvPolynomial.mem_support_iff, coeff_symbolFactorialMap]
    have hq : ((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (d i))
    refine ⟨fun h hc0 ↦ h (by rw [hc0, smul_zero]), fun hc h0 ↦ hc ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ] at h0
    have hinv := congrArg (((∏ i ∈ d.support, (d i).factorial : ℕ) : ℚ)⁻¹ • ·) h0
    rwa [smul_smul, inv_mul_cancel₀ hq, one_smul, smul_zero] at hinv
  simp only [MvPolynomial.totalDegree, hsupp]

/-- Over a commutative `ℚ`-algebra `R`, `symbolFactorialEquiv R σ` preserves `totalDegree`. -/
theorem totalDegree_symbolFactorialEquiv [CommRing R] [Algebra ℚ R]
    (c : MvPolynomial σ (MvPowerSeries σ R)) :
    (symbolFactorialEquiv R σ c).totalDegree = c.totalDegree := by
  rw [symbolFactorialEquiv_apply, totalDegree_symbolFactorialMap]

/-- Also `(symbolFactorialEquiv R σ).symm` preserves `totalDegree`. -/
@[simp]
theorem totalDegree_symbolFactorialEquiv_symm [CommRing R] [Algebra ℚ R]
    (c : MvPolynomial σ (MvPowerSeries σ R)) :
    ((symbolFactorialEquiv R σ).symm c).totalDegree = c.totalDegree := by
  conv_rhs => rw [← (symbolFactorialEquiv R σ).apply_symm_apply c, totalDegree_symbolFactorialEquiv]

/-- **Characteristic-zero partial-derivative PBW expansion (existence and uniqueness).** -/
theorem existsUnique_weylDiffOp_of_mem_differentialOperators [CommRing R] [Algebra ℚ R] [Finite σ]
    {P : Module.End R (MvPowerSeries σ R)} {m : ℕ}
    (hP : P ∈ TauCeti.differentialOperators R (MvPowerSeries σ R) (MvPowerSeries σ R)
      (MvPowerSeries σ R) m) :
    ∃! c : MvPolynomial σ (MvPowerSeries σ R), c.totalDegree ≤ m ∧ weylDiffOp R σ c = P := by
  obtain ⟨c₀, ⟨hdeg₀, heq₀⟩, huniq₀⟩ := existsUnique_hasseDiffOp_of_mem_differentialOperators hP
  refine ⟨(symbolFactorialEquiv R σ).symm c₀, ⟨by simpa using hdeg₀, ?_⟩, ?_⟩
  · rw [← hasseDiffOp_comp_symbolFactorialMap, LinearMap.comp_apply,
      ← symbolFactorialEquiv_apply, (symbolFactorialEquiv R σ).apply_symm_apply, heq₀]
  · rintro c' ⟨hdeg', hc'⟩
    refine (symbolFactorialEquiv R σ).eq_symm_apply.mpr (huniq₀ (symbolFactorialEquiv R σ c')
      ⟨by rwa [totalDegree_symbolFactorialEquiv], ?_⟩)
    rwa [symbolFactorialEquiv_apply, ← LinearMap.comp_apply, hasseDiffOp_comp_symbolFactorialMap]

/-- **Characteristic-zero partial-derivative PBW characterization.** -/
theorem mem_differentialOperators_iff_exists_weylDiffOp [CommRing R] [Algebra ℚ R] [Finite σ]
    {P : Module.End R (MvPowerSeries σ R)} {m : ℕ} :
    P ∈ TauCeti.differentialOperators R (MvPowerSeries σ R) (MvPowerSeries σ R)
        (MvPowerSeries σ R) m ↔
      ∃ c : MvPolynomial σ (MvPowerSeries σ R), c.totalDegree ≤ m ∧ weylDiffOp R σ c = P :=
  ⟨fun hP ↦ let ⟨c, hc, _⟩ := existsUnique_weylDiffOp_of_mem_differentialOperators hP; ⟨c, hc⟩,
    by rintro ⟨c, hm, rfl⟩; exact weylDiffOp_mem_differentialOperators_of_totalDegree_le hm⟩

/-- **Characteristic-zero partial-derivative PBW `R`-linear isomorphism.** -/
def weylDiffOpEquiv (R σ : Type*) [CommRing R] [Algebra ℚ R] [Finite σ] :
    MvPolynomial σ (MvPowerSeries σ R) ≃ₗ[R]
      DifferentialOperator.endSubalgebra R (MvPowerSeries σ R) :=
  ((symbolFactorialEquiv R σ).restrictScalars R).trans (hasseDiffOpEquiv R σ)

/-- Defining equation for `MvPowerSeries.weylDiffOpEquiv`. -/
theorem weylDiffOpEquiv_def (R σ : Type*) [CommRing R] [Algebra ℚ R] [Finite σ] :
    weylDiffOpEquiv R σ =
      ((symbolFactorialEquiv R σ).restrictScalars R).trans (hasseDiffOpEquiv R σ) := by rfl

/-- Coercing `weylDiffOpEquiv R σ c` to `Module.End R _` gives `weylDiffOp R σ c`. -/
@[simp, grind =]
theorem coe_weylDiffOpEquiv_apply [CommRing R] [Algebra ℚ R] [Finite σ]
    (c : MvPolynomial σ (MvPowerSeries σ R)) :
    (weylDiffOpEquiv R σ c : Module.End R (MvPowerSeries σ R)) = weylDiffOp R σ c := by
  rw [weylDiffOpEquiv_def, LinearEquiv.trans_apply, coe_hasseDiffOpEquiv_apply,
    LinearEquiv.restrictScalars_apply, symbolFactorialEquiv_apply,
    ← LinearMap.comp_apply, hasseDiffOp_comp_symbolFactorialMap]

/-- Applying `weylDiffOp R σ` to `(weylDiffOpEquiv R σ).symm T` recovers `(T : Module.End R _)`. -/
@[simp, grind =]
theorem weylDiffOp_weylDiffOpEquiv_symm_apply [CommRing R] [Algebra ℚ R] [Finite σ]
    (T : DifferentialOperator.endSubalgebra R (MvPowerSeries σ R)) :
    weylDiffOp R σ ((weylDiffOpEquiv R σ).symm T) = (T : Module.End R (MvPowerSeries σ R)) := by
  rw [← coe_weylDiffOpEquiv_apply]
  exact congrArg Subtype.val ((weylDiffOpEquiv R σ).apply_symm_apply T)

/-- Over any commutative `ℚ`-algebra `R` and finite variable set `σ`, `derivationMulSubalgebra`
coincides with Grothendieck's full `endSubalgebra` on `MvPowerSeries σ R`. -/
theorem derivationMulSubalgebra_eq_endSubalgebra_of_ratAlgebra (R σ : Type*) [CommRing R]
    [Algebra ℚ R] [Finite σ] :
    DifferentialOperator.derivationMulSubalgebra R (MvPowerSeries σ R) =
      DifferentialOperator.endSubalgebra R (MvPowerSeries σ R) := by
  refine le_antisymm
    (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra R (MvPowerSeries σ R))
    fun P hP ↦ ?_
  obtain ⟨m, hm⟩ := (DifferentialOperator.mem_endSubalgebra_iff R (MvPowerSeries σ R)).mp hP
  obtain ⟨c, _, rfl⟩ := mem_differentialOperators_iff_exists_weylDiffOp.mp hm
  exact weylDiffOp_mem_derivationMulSubalgebra c

/-- Over any field `k` of characteristic zero and finite variable set `σ`,
`derivationMulSubalgebra k (MvPowerSeries σ k) = endSubalgebra k (MvPowerSeries σ k)`. -/
theorem derivationMulSubalgebra_eq_endSubalgebra (k σ : Type*) [Field k] [CharZero k] [Finite σ] :
    DifferentialOperator.derivationMulSubalgebra k (MvPowerSeries σ k) =
      DifferentialOperator.endSubalgebra k (MvPowerSeries σ k) :=
  derivationMulSubalgebra_eq_endSubalgebra_of_ratAlgebra k σ

end RatAlgebra

/-! ### 3. Simplicity over characteristic-zero fields -/

section Simplicity

private lemma exists_pderiv_ne_zero_of_totalDegree_pos {σ R : Type*} [CommRing R] [Algebra ℚ R]
    {c : MvPolynomial σ (MvPowerSeries σ R)} (hd : 0 < c.totalDegree) :
    ∃ i : σ, MvPolynomial.pderiv i c ≠ 0 := by
  classical
  have hex : ∃ β ∈ c.support, 0 < β.degree := by
    by_contra! hall
    have h0 : c.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero <| Finset.sup_le fun β hβ ↦ by rw [← degree_eq_sum]; exact hall β hβ
    omega
  obtain ⟨β, hβ, hβpos⟩ := hex
  obtain ⟨i, hi⟩ := support_nonempty_iff.mpr (mt (degree_eq_zero_iff β).mpr hβpos.ne')
  have hpos : 0 < β i := Nat.pos_of_ne_zero (mem_support_iff.mp hi)
  refine ⟨i, fun hp0 ↦ ?_⟩
  let γ := β - single i 1
  have hsub : γ + single i 1 = β := sub_add_single_one_cancel hpos.ne'
  have hcγ := congrArg (fun q : MvPolynomial σ (MvPowerSeries σ R) ↦ q.coeff γ) hp0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv, hsub] at hcγ
  have hunit : IsUnit ((γ i + 1 : ℕ) : MvPowerSeries σ R) :=
    TauCeti.isUnit_natCast_of_ne_zero (Nat.succ_ne_zero (γ i))
  have hcβ : c.coeff β = 0 := by
    rw [Nat.cast_add, Nat.cast_one] at hunit
    exact hunit.mul_left_eq_zero.mp (by simpa [mul_comm] using hcγ)
  exact (MvPolynomial.mem_support_iff.mp hβ) hcβ

private lemma exists_ne_zero_lsmul_mem_ideal {k σ : Type*} [Field k] [CharZero k]
    {I : TwoSidedIdeal (DifferentialOperator.endSubalgebra k (MvPowerSeries σ k))} (d : ℕ) :
    ∀ {c : MvPolynomial σ (MvPowerSeries σ k)}, c ≠ 0 → c.totalDegree = d →
      (⟨weylDiffOp k σ c, weylDiffOp_mem_endSubalgebra c⟩ :
        DifferentialOperator.endSubalgebra k (MvPowerSeries σ k)) ∈ I →
      ∃ f : MvPowerSeries σ k, f ≠ 0 ∧
        DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) f ∈ I := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro c hc0 hdeg hcI; rcases eq_or_ne d 0 with rfl | hd
    · have hcC : c = MvPolynomial.C (c.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
      refine ⟨c.coeff 0, fun h0 ↦ hc0 (by rw [hcC, h0, map_zero]), ?_⟩
      have heq : DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) (c.coeff 0) =
          ⟨weylDiffOp k σ c, weylDiffOp_mem_endSubalgebra c⟩ := by
        apply Subtype.ext
        rw [DifferentialOperator.coe_lsmulEndSubalgebraAlgHom_apply]
        dsimp only
        conv_rhs => rw [hcC, weylDiffOp_C]
      rwa [heq]
    · obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_totalDegree_pos (hdeg ▸ Nat.pos_of_ne_zero hd)
      have hlt : (MvPolynomial.pderiv i c).totalDegree < d :=
        hdeg ▸ MvPolynomial.totalDegree_pderiv_lt hi
      let xi := DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) (X i)
      let Tc : DifferentialOperator.endSubalgebra k (MvPowerSeries σ k) :=
        ⟨weylDiffOp k σ c, weylDiffOp_mem_endSubalgebra c⟩
      have hcomm_mem : Tc * xi - xi * Tc ∈ I :=
        I.sub_mem (I.mul_mem_right Tc xi hcI) (I.mul_mem_left xi Tc hcI)
      have hcomm_eq : (⟨weylDiffOp k σ (MvPolynomial.pderiv i c),
          weylDiffOp_mem_endSubalgebra (MvPolynomial.pderiv i c)⟩ :
          DifferentialOperator.endSubalgebra k (MvPowerSeries σ k)) = Tc * xi - xi * Tc := by
        apply Subtype.ext
        change weylDiffOp k σ (MvPolynomial.pderiv i c) = Tc.1 * xi.1 - xi.1 * Tc.1
        rw [← smulCommutator_X_weylDiffOp]
        exact LinearMap.ext fun g ↦ by simp [Tc, xi, smul_eq_mul]
      rw [← hcomm_eq] at hcomm_mem; exact ih _ hlt hi rfl hcomm_mem

private lemma one_mem_ideal_of_coeff_ne_zero {k σ : Type*} [Field k] [CharZero k]
    {I : TwoSidedIdeal (DifferentialOperator.endSubalgebra k (MvPowerSeries σ k))} (w : ℕ) :
    ∀ {f : MvPowerSeries σ k} {m : σ →₀ ℕ}, m.degree = w → coeff m f ≠ 0 →
      DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) f ∈ I →
      (1 : DifferentialOperator.endSubalgebra k (MvPowerSeries σ k)) ∈ I := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro f m hw hmf hfI; rcases eq_or_ne w 0 with rfl | hw0
    · obtain rfl := (degree_eq_zero_iff m).mp hw
      rw [coeff_zero_eq_constantCoeff] at hmf
      obtain ⟨u, rfl⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hmf)
      have hmul := I.mul_mem_right
        (DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) ↑u)
        (DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) ↑u⁻¹) hfI
      rwa [← map_mul, Units.mul_inv, map_one] at hmul
    · obtain ⟨i, hi⟩ := support_nonempty_iff.mpr (mt (degree_eq_zero_iff m).mpr (by rwa [hw]))
      have hpos : 0 < m i := Nat.pos_of_ne_zero (mem_support_iff.mp hi)
      let m' := m - single i 1
      have hsub : m' + single i 1 = m := sub_add_single_one_cancel hpos.ne'
      have hdeg' : m'.degree < w := by
        have h := congrArg degree hsub; rw [map_add, degree_single, hw] at h; omega
      let Di : DifferentialOperator.endSubalgebra k (MvPowerSeries σ k) :=
        ⟨(pderiv (R := k) i).toLinearMap, DifferentialOperator.derivation_mem_endSubalgebra _⟩
      let Lf := DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) f
      have hcomm_mem : Di * Lf - Lf * Di ∈ I :=
        I.sub_mem (I.mul_mem_left Di Lf hfI) (I.mul_mem_right Lf Di hfI)
      have hcomm_eq :
          DifferentialOperator.lsmulEndSubalgebraAlgHom k (MvPowerSeries σ k) (pderiv i f) =
            Di * Lf - Lf * Di := by
        apply Subtype.ext; refine LinearMap.ext fun g ↦ ?_
        simp only [DifferentialOperator.coe_lsmulEndSubalgebraAlgHom_apply, Algebra.lsmul_coe,
          smul_eq_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, LinearMap.sub_apply,
          mul_apply_eq_comp, Di, Lf, Derivation.coeFn_coe]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [← hcomm_eq] at hcomm_mem
      have hcoeff' : coeff m' (pderiv i f) ≠ 0 := by
        rw [coeff_pderiv, hsub]
        exact mul_ne_zero hmf
          (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m' i)))
      exact ih m'.degree hdeg' rfl hcoeff' hcomm_mem

/-- **Simplicity of Grothendieck differential operators on formal power series.** -/
instance instIsSimpleRingEndSubalgebra (k σ : Type*) [Field k] [CharZero k] [Finite σ] :
    IsSimpleRing (DifferentialOperator.endSubalgebra k (MvPowerSeries σ k)) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]; intro hI
  obtain ⟨T, hTI, hT0 : T ≠ 0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  let c : MvPolynomial σ (MvPowerSeries σ k) := (weylDiffOpEquiv k σ).symm T
  have hc0 : c ≠ 0 := fun h0 ↦
    hT0 ((weylDiffOpEquiv k σ).symm.injective (h0.trans (map_zero _).symm))
  have hcT : (⟨weylDiffOp k σ c, weylDiffOp_mem_endSubalgebra c⟩ :
      DifferentialOperator.endSubalgebra k (MvPowerSeries σ k)) = T :=
    Subtype.ext (weylDiffOp_weylDiffOpEquiv_symm_apply T)
  rw [← hcT] at hTI
  obtain ⟨f, hf0, hfI⟩ := exists_ne_zero_lsmul_mem_ideal c.totalDegree hc0 rfl hTI
  obtain ⟨m, hm⟩ : ∃ m : σ →₀ ℕ, coeff m f ≠ 0 := by
    by_contra! hall; exact hf0 (MvPowerSeries.ext hall)
  exact one_mem_ideal_of_coeff_ne_zero m.degree rfl hm hfI

/-- **Simplicity of the derivation–multiplication differential operator subalgebra.** -/
instance instIsSimpleRingDerivationMulSubalgebra (k σ : Type*) [Field k] [CharZero k] [Finite σ] :
    IsSimpleRing (DifferentialOperator.derivationMulSubalgebra k (MvPowerSeries σ k)) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]; intro hI
  obtain ⟨w, hwI, hw0 : w ≠ 0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  let e := Subalgebra.equivOfEq _ _ (derivationMulSubalgebra_eq_endSubalgebra k σ)
  let J : TwoSidedIdeal (DifferentialOperator.endSubalgebra k (MvPowerSeries σ k)) :=
    I.comap e.symm.toRingHom
  have hewI : e w ∈ J := by
    rw [TwoSidedIdeal.mem_comap]; change e.symm (e w) ∈ I; rwa [e.symm_apply_apply]
  have hew0 : e w ≠ 0 := fun h0 ↦ hw0 (e.injective (h0.trans (map_zero e).symm))
  have h1J := IsSimpleRing.one_mem_of_ne_zero_mem J hew0 hewI
  rwa [TwoSidedIdeal.mem_comap, map_one] at h1J

end Simplicity

/-! ### 4. Positive-characteristic and non-field sharpness counterexamples -/

section Counterexamples

private lemma constantCoeff_eq_zero_of_mem_span_X_sq {f : MvPowerSeries (Fin 1) (ZMod 2)}
    (hf : f ∈ Ideal.span {(X 0 : MvPowerSeries (Fin 1) (ZMod 2)) ^ 2}) : constantCoeff f = 0 := by
  have hle : Ideal.span {(X 0 : MvPowerSeries (Fin 1) (ZMod 2)) ^ 2} ≤
      varsIdeal (Fin 1) (ZMod 2) := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (by rw [sq]; exact Ideal.mul_mem_right _ _ (X_mem_varsIdeal 0)))
  rw [← coeff_zero_eq_constantCoeff]
  exact coeff_eq_zero_of_mem_varsIdeal_pow (by simpa using hle hf : f ∈ varsIdeal _ _ ^ 1) 0
    (by simp)

private lemma apply_mem_span_X_sq_of_mem_derivationMulSubalgebra_zmod_two
    {P : Module.End (ZMod 2) (MvPowerSeries (Fin 1) (ZMod 2))}
    (hP : P ∈ DifferentialOperator.derivationMulSubalgebra (ZMod 2)
      (MvPowerSeries (Fin 1) (ZMod 2)))
    {f : MvPowerSeries (Fin 1) (ZMod 2)}
    (hf : f ∈ Ideal.span {(X 0 : MvPowerSeries (Fin 1) (ZMod 2)) ^ 2}) :
    P f ∈ Ideal.span {(X 0 : MvPowerSeries (Fin 1) (ZMod 2)) ^ 2} := by
  let I := Ideal.span {(X 0 : MvPowerSeries (Fin 1) (ZMod 2)) ^ 2}
  change f ∈ I at hf; change P f ∈ I
  rw [DifferentialOperator.derivationMulSubalgebra_def] at hP
  induction hP using Algebra.adjoin_induction generalizing f with
  | mem Q hQ =>
    rcases hQ with ⟨a, rfl⟩ | ⟨D, rfl⟩
    · exact I.mul_mem_left a hf
    · change D f ∈ I
      induction hf using Submodule.span_induction with
      | mem g hg =>
        rcases Set.mem_singleton_iff.mp hg with rfl
        have hsq : D ((X 0 : MvPowerSeries (Fin 1) (ZMod 2)) ^ 2) = 0 := by
          rw [sq, D.leibniz, smul_eq_mul, ← two_smul (ZMod 2)]
          have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_smul]
        rw [hsq]; exact I.zero_mem
      | zero => rw [map_zero]; exact I.zero_mem
      | add _ _ _ _ hg₁ hg₂ => rw [map_add]; exact I.add_mem hg₁ hg₂
      | smul a g hg ihg =>
        rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
        exact I.add_mem (I.mul_mem_left a ihg) (I.mul_mem_right (D a) hg)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      ← algebraMap_smul (MvPowerSeries (Fin 1) (ZMod 2))]
    exact I.smul_mem _ hf
  | add _ _ _ _ ihx ihy => rw [LinearMap.add_apply]; exact I.add_mem (ihx hf) (ihy hf)
  | mul _ _ _ _ ihx ihy => exact ihx (ihy hf)

/-- **Positive-characteristic strictness of `derivationMulSubalgebra ≤ endSubalgebra`.** -/
theorem derivationMulSubalgebra_lt_endSubalgebra_zmod_two :
    DifferentialOperator.derivationMulSubalgebra (ZMod 2) (MvPowerSeries (Fin 1) (ZMod 2)) <
      DifferentialOperator.endSubalgebra (ZMod 2) (MvPowerSeries (Fin 1) (ZMod 2)) := by
  refine lt_of_le_of_ne
    (DifferentialOperator.derivationMulSubalgebra_le_endSubalgebra (ZMod 2)
      (MvPowerSeries (Fin 1) (ZMod 2))) fun heq ↦ ?_
  have hmem : (hasseDeriv (single (0 : Fin 1) 2) :
      Module.End (ZMod 2) (MvPowerSeries (Fin 1) (ZMod 2))) ∈
      DifferentialOperator.derivationMulSubalgebra (ZMod 2) (MvPowerSeries (Fin 1) (ZMod 2)) :=
    heq.symm ▸ hasseDeriv_mem_endSubalgebra (single 0 2)
  have himg := apply_mem_span_X_sq_of_mem_derivationMulSubalgebra_zmod_two hmem
    (Ideal.subset_span (Set.mem_singleton _))
  have hval : hasseDeriv (single (0 : Fin 1) 2)
      ((X 0 : MvPowerSeries (Fin 1) (ZMod 2)) ^ 2) = 1 := by
    rw [X_pow_eq, hasseDeriv_monomial, tsub_self]; simp [prod_single_index]
  rw [hval] at himg
  have h0 := constantCoeff_eq_zero_of_mem_span_X_sq himg
  rw [map_one] at h0; exact one_ne_zero h0

/-- **Positive-characteristic non-simplicity of `derivationMulSubalgebra`.** -/
theorem not_isSimpleRing_derivationMulSubalgebra_zmod_two :
    ¬ IsSimpleRing
      (DifferentialOperator.derivationMulSubalgebra (ZMod 2) (MvPowerSeries (Fin 1) (ZMod 2))) := by
  intro hsimple
  let A := MvPowerSeries (Fin 1) (ZMod 2)
  let I := Ideal.span {(X 0 : A) ^ 2}
  let J : TwoSidedIdeal (DifferentialOperator.derivationMulSubalgebra (ZMod 2) A) :=
    TwoSidedIdeal.mk' {P | ∀ f : A, P.1 f ∈ I} (fun _ ↦ I.zero_mem)
      (fun h₁ h₂ f ↦ I.add_mem (h₁ f) (h₂ f)) (fun h f ↦ I.neg_mem (h f))
      (fun {Q P} hP f ↦ apply_mem_span_X_sq_of_mem_derivationMulSubalgebra_zmod_two Q.2 (hP f))
      (fun {P Q} hP f ↦ hP (Q.1 f))
  have hx2_mem : DifferentialOperator.lsmulAlgHom (ZMod 2) A ((X 0 : A) ^ 2) ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    intro f
    rw [DifferentialOperator.lsmulAlgHom_apply_apply]
    exact I.mul_mem_right f (Ideal.subset_span (Set.mem_singleton _))
  have hx2_ne : DifferentialOperator.lsmulAlgHom (ZMod 2) A ((X 0 : A) ^ 2) ≠ 0 := fun h0 ↦ by
    have heq := DifferentialOperator.lsmulAlgHom_injective (ZMod 2) A (h0.trans (map_zero _).symm)
    have hcoeff := congrArg (coeff (single (0 : Fin 1) 2)) heq
    rw [X_pow_eq, coeff_monomial_same, coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have h1J := IsSimpleRing.one_mem_of_ne_zero_mem J hx2_ne hx2_mem
  rw [TwoSidedIdeal.mem_mk'] at h1J
  have h0 := constantCoeff_eq_zero_of_mem_span_X_sq (h1J 1)
  change constantCoeff ((1 : Module.End (ZMod 2) A) 1) = 0 at h0
  rw [one_apply_eq_self, map_one] at h0; exact one_ne_zero h0

private lemma not_isSimpleRing_subalgebra_int (σ : Type*)
    (S : Subalgebra ℤ (Module.End ℤ (MvPowerSeries σ ℤ))) : ¬ IsSimpleRing S := by
  intro hsimple
  let A := MvPowerSeries σ ℤ
  let I : Ideal A := Ideal.span {(2 : A)}
  have hstab : ∀ (Q : Module.End ℤ A) {f : A}, f ∈ I → Q f ∈ I := by
    intro Q f hf; rw [Ideal.mem_span_singleton] at hf ⊢
    obtain ⟨g, rfl⟩ := hf
    have h2 : ∀ h : A, (2 : A) * h = (2 : ℕ) • h := fun h ↦ by rw [nsmul_eq_mul, Nat.cast_ofNat]
    exact ⟨Q g, by rw [h2 g, map_nsmul, h2 (Q g)]⟩
  let J : TwoSidedIdeal S := TwoSidedIdeal.mk' {P : S | ∀ f : A, P.1 f ∈ I} (fun _ ↦ I.zero_mem)
    (fun h₁ h₂ f ↦ I.add_mem (h₁ f) (h₂ f)) (fun h f ↦ I.neg_mem (h f))
    (fun {Q P} hP f ↦ hstab Q.1 (hP f)) (fun {P Q} hP f ↦ hP (Q.1 f))
  have h2_mem : (1 + 1 : S) ∈ J := by
    rw [TwoSidedIdeal.mem_mk']; intro f
    rw [Subalgebra.coe_add, OneMemClass.coe_one, LinearMap.add_apply, one_apply_eq_self, ← two_mul]
    exact I.mul_mem_right f (Ideal.subset_span (Set.mem_singleton _))
  have h2_ne : (1 + 1 : S) ≠ 0 := fun h0 ↦ by
    have heval := LinearMap.congr_fun (congrArg Subtype.val h0) 1
    rw [Subalgebra.coe_add, OneMemClass.coe_one, Subalgebra.coe_zero, LinearMap.add_apply,
      one_apply_eq_self, LinearMap.zero_apply] at heval
    have hc := congrArg (constantCoeff (σ := σ) (R := ℤ)) heval
    simp only [map_add, map_one, map_zero] at hc; omega
  have h1J := IsSimpleRing.one_mem_of_ne_zero_mem J h2_ne h2_mem
  rw [TwoSidedIdeal.mem_mk'] at h1J
  have h1I : (1 : A) ∈ I := by simpa [one_apply_eq_self] using h1J 1
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h1I
  have hc := congrArg (constantCoeff (σ := σ) (R := ℤ)) hg
  simp only [map_one, map_mul, map_ofNat] at hc; omega

/-- **Non-field sharpness for `endSubalgebra`.** -/
theorem not_isSimpleRing_endSubalgebra_int (σ : Type*) :
    ¬ IsSimpleRing (DifferentialOperator.endSubalgebra ℤ (MvPowerSeries σ ℤ)) :=
  not_isSimpleRing_subalgebra_int σ _

/-- **Non-field sharpness for `derivationMulSubalgebra`.** -/
theorem not_isSimpleRing_derivationMulSubalgebra_int (σ : Type*) :
    ¬ IsSimpleRing (DifferentialOperator.derivationMulSubalgebra ℤ (MvPowerSeries σ ℤ)) :=
  not_isSimpleRing_subalgebra_int σ _

end Counterexamples

end MvPowerSeries
