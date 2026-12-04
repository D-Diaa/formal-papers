/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.PowerSeries.AdicComplete
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.Normal
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.PowerSeries

/-!
# Two-Variable Weight Iwasawa Algebra, Weight Specializations, and Finite-Monoid Stabilization

This foundational module constructs the two-variable weight Iwasawa algebra
$\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$, its arithmetic weight specialization
homomorphisms and exact kernel ideals $P_{k_1, k_2} = (T_1 - \alpha_1, T_2 - \alpha_2)$, and the
finite-monoid factorial stabilization and Artinian quotient finiteness lemmas needed for Hida's
ordinary projector $e_{\mathrm{ord}} = \lim_{n \to \infty} U_p^{n!}$.

1. **Two-variable weight Iwasawa algebra**:
   We realize $\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$ as
   `WeightIwasawaAlg 𝒪 := PowerSeries (PowerSeries 𝒪)`, establish its canonical
   $\mathcal{O}$-algebra isomorphism `weightIwasawaAlgEquivMv` with `MvPowerSeries (Fin 2) 𝒪`, and
   prove that over any discrete valuation ring $\mathcal{O}$ it is a three-dimensional regular
   local ring, integrally closed, $\mathfrak{m}_\Lambda$-adically complete (when $\mathcal{O}$ is
   complete), with maximal ideal $(\varpi, T_1, T_2)$ and discrete valuation rings at every
   height-one prime.
2. **Adic evaluation homomorphisms and weight specialization primes**:
   Over any complete local ring $(R, \mathfrak{m}_R)$, we construct the one-variable adic evaluation
   homomorphism `adicEvalRingHom` at any $\alpha \in \mathfrak{m}_R$ with exact kernel
   $(X - \alpha)$, iterate it to construct `weightSpecHom : WeightIwasawaAlg R →ₐ[R] R` with exact
   kernel $P_{\alpha_1, \alpha_2} = (T_1 - \alpha_1, T_2 - \alpha_2)$, prove it is a local
   homomorphism inducing $\Lambda / P_{\alpha_1, \alpha_2} \simeq_R R$, and specialize to genus-2
   Siegel weights $w = (k_1, k_2)$ with regularity predicate $k_1 > k_2 \ge 3$.
3. **Finite-monoid factorial stabilization and Artinian quotient finiteness**:
   We prove unconditionally that every element $u$ of a finite monoid stabilizes to a unique
   idempotent $e = \lim_{n \to \infty} u^{n!}$, establish functoriality and commutativity, and prove
   that $R / \mathfrak{m}_R^m$ is finite for every Noetherian local ring $R$ with finite residue
   field.

## Main declarations

* `WeightIwasawaAlg`, `weightVar1`, `weightVar2`, `constantCoeff_weightVar1`,
  `constantCoeff_weightVar2`, `weightVar1_mem_maximalIdeal`, `weightVar2_mem_maximalIdeal`,
  `weightAlgMap_apply`, `weightIwasawaAlgEquivMv`, `weightIwasawaAlg_isRegularLocalRing`,
  `weightIwasawaAlg_isIntegrallyClosed`, `weightIwasawaAlg_isAdicComplete`,
  `weightIwasawaAlg_ringKrullDim`, `weightIwasawaAlg_maximalIdeal_eq_span`,
  `weightIwasawaAlg_atPrime_isDVR`
* `SiegelWeight`, `IsRegularSiegelWeight`, `isRegularSiegelWeight_iff`, `weightCoord`,
  `weightCoord_mem_maximalIdeal`
* `adicEvalRingHom`, `ker_adicEvalRingHom_eq_span`, `weightSpecHom`, `weightSpecPrime`,
  `weightSpecHom_isLocalHom`, `ker_weightSpecHom_eq`, `weightSpecQuotEquiv`,
  `weightSpecPrime_isPrime`, `arithWeightSpecHom`, `arithWeightPrime`, `ker_arithWeightSpecHom`
* `exists_idempotent_factorial_stabilize`, `finiteIdem`, `isIdempotentElem_finiteIdem`,
  `exists_factorial_eq_finiteIdem`, `map_finiteIdem`, `commute_finiteIdem`,
  `finite_quotient_maximalIdeal_pow`

## References

* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. Éc. Norm. Supér.
  **19** (1986), 231–273.
* H. Hida, *Control theorems of coherent sheaves on Shimura varieties of PEL type*, J. Inst. Math.
  Jussieu **1** (2002), 1–76.
* J. Tilouine and E. Urban, *Several-variable $p$-adic families of Siegel–Hilbert cusp eigenforms
  and their Galois representations*, Ann. Sci. Éc. Norm. Supér. **32** (1999), 499–574.
-/

public noncomputable section

open scoped BigOperators Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenHidaBase

/-! ### 1. Two-Variable Weight Iwasawa Algebra $\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$
-/

section WeightIwasawaAlgebra

/-- The two-variable weight Iwasawa algebra $\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$,
realized as the iterated formal power-series ring `PowerSeries (PowerSeries 𝒪)`. -/
abbrev WeightIwasawaAlg (𝒪 : Type*) : Type _ :=
  PowerSeries (PowerSeries 𝒪)

/-- First weight variable $T_1 \in \Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$. -/
@[expose]
def weightVar1 {𝒪 : Type*} [CommRing 𝒪] : WeightIwasawaAlg 𝒪 :=
  PowerSeries.C PowerSeries.X

/-- Second weight variable $T_2 \in \Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$. -/
@[expose]
def weightVar2 {𝒪 : Type*} [CommRing 𝒪] : WeightIwasawaAlg 𝒪 :=
  PowerSeries.X

/-- Constant term of $T_1$ in the outer $T_2$-variable is the inner indeterminate $T_1$. -/
@[simp]
theorem constantCoeff_weightVar1 {𝒪 : Type*} [CommRing 𝒪] :
    PowerSeries.constantCoeff (weightVar1 : WeightIwasawaAlg 𝒪) = PowerSeries.X :=
  PowerSeries.constantCoeff_C PowerSeries.X

/-- Constant term of $T_2$ in the outer $T_2$-variable is $0$. -/
@[simp]
theorem constantCoeff_weightVar2 {𝒪 : Type*} [CommRing 𝒪] :
    PowerSeries.constantCoeff (weightVar2 : WeightIwasawaAlg 𝒪) = 0 :=
  PowerSeries.constantCoeff_X

/-- The first weight variable $T_1$ lies in the maximal ideal $\mathfrak{m}_\Lambda$. -/
theorem weightVar1_mem_maximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] :
    (weightVar1 : WeightIwasawaAlg 𝒪) ∈ IsLocalRing.maximalIdeal (WeightIwasawaAlg 𝒪) := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
    constantCoeff_weightVar1]
  exact TauCeti.PowerSeries.X_mem_maximalIdeal

/-- The second weight variable $T_2$ lies in the maximal ideal $\mathfrak{m}_\Lambda$. -/
theorem weightVar2_mem_maximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] :
    (weightVar2 : WeightIwasawaAlg 𝒪) ∈ IsLocalRing.maximalIdeal (WeightIwasawaAlg 𝒪) :=
  TauCeti.PowerSeries.X_mem_maximalIdeal

/-- The structure map $\mathcal{O} \to \Lambda$ coincides with iterated constant power series
$c \mapsto C(C(c))$. -/
theorem weightAlgMap_apply {𝒪 : Type*} [CommRing 𝒪] (c : 𝒪) :
    algebraMap 𝒪 (WeightIwasawaAlg 𝒪) c = PowerSeries.C (PowerSeries.C c) := by
  simp [PowerSeries.algebraMap_apply]

/-- Bijection `Unit ⊕ Unit ≃ Fin 2` matching `(inl (), inr ())` with `(1, 0)`. -/
@[expose]
def unitSumUnitEquivFinTwo : Unit ⊕ Unit ≃ Fin 2 where
  toFun
    | Sum.inl () => 1
    | Sum.inr () => 0
  invFun i := if i = 0 then Sum.inr () else Sum.inl ()
  left_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical $\mathcal{O}$-algebra isomorphism
$\mathcal{O}\llbracket T_1 \rrbracket\llbracket T_2 \rrbracket \simeq_{\mathcal{O}}
\mathcal{O}\llbracket T_1, T_2 \rrbracket$ sending `weightVar1 ↦ X 0` and
`weightVar2 ↦ X 1`. -/
def weightIwasawaAlgEquivMv (𝒪 : Type*) [CommRing 𝒪] :
    WeightIwasawaAlg 𝒪 ≃ₐ[𝒪] MvPowerSeries (Fin 2) 𝒪 :=
  (MvPowerSeries.sumAlgEquiv 𝒪 Unit Unit).symm.trans
    (MvPowerSeries.renameEquiv 𝒪 unitSumUnitEquivFinTwo)

theorem weightIwasawaAlgEquivMv_weightVar1 (𝒪 : Type*) [CommRing 𝒪] :
    weightIwasawaAlgEquivMv 𝒪 weightVar1 = MvPowerSeries.X (0 : Fin 2) := by
  unfold weightIwasawaAlgEquivMv weightVar1
  rw [AlgEquiv.trans_apply]
  have h1 : (MvPowerSeries.sumAlgEquiv 𝒪 Unit Unit).symm
      (PowerSeries.C (PowerSeries.X : PowerSeries 𝒪)) =
      MvPowerSeries.X (Sum.inr () : Unit ⊕ Unit) :=
    MvPowerSeries.sumAlgEquiv_symm_C_X ()
  rw [h1]
  change MvPowerSeries.rename unitSumUnitEquivFinTwo (MvPowerSeries.X (Sum.inr ())) =
    MvPowerSeries.X 0
  rw [MvPowerSeries.rename_X]
  rfl

theorem weightIwasawaAlgEquivMv_weightVar2 (𝒪 : Type*) [CommRing 𝒪] :
    weightIwasawaAlgEquivMv 𝒪 weightVar2 = MvPowerSeries.X (1 : Fin 2) := by
  unfold weightIwasawaAlgEquivMv weightVar2
  rw [AlgEquiv.trans_apply]
  have h2 : (MvPowerSeries.sumAlgEquiv 𝒪 Unit Unit).symm
      (PowerSeries.X : WeightIwasawaAlg 𝒪) =
      MvPowerSeries.X (Sum.inl () : Unit ⊕ Unit) :=
    MvPowerSeries.sumAlgEquiv_symm_X ()
  rw [h2]
  change MvPowerSeries.rename unitSumUnitEquivFinTwo (MvPowerSeries.X (Sum.inl ())) =
    MvPowerSeries.X 1
  rw [MvPowerSeries.rename_X]
  rfl

/-- Every discrete valuation ring is a regular local ring. -/
theorem dvr_isRegularLocalRing (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] : IsRegularLocalRing 𝒪 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  exact TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) hϖ.maximalIdeal_eq

/-- Over any discrete valuation ring $\mathcal{O}$, $\Lambda = \mathcal{O}\llbracket T_1,
T_2 \rrbracket$ is a regular local ring. -/
theorem weightIwasawaAlg_isRegularLocalRing (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] : IsRegularLocalRing (WeightIwasawaAlg 𝒪) := by
  let _ : IsRegularLocalRing 𝒪 := dvr_isRegularLocalRing 𝒪
  exact TauCeti.PowerSeries.isRegularLocalRing

/-- Over any discrete valuation ring $\mathcal{O}$, $\Lambda = \mathcal{O}\llbracket T_1,
T_2 \rrbracket$ is integrally closed. -/
theorem weightIwasawaAlg_isIntegrallyClosed (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] : IsIntegrallyClosed (WeightIwasawaAlg 𝒪) := by
  let _ : IsRegularLocalRing (WeightIwasawaAlg 𝒪) := weightIwasawaAlg_isRegularLocalRing 𝒪
  let _ : IsRegularRing (WeightIwasawaAlg 𝒪) := TauCeti.isRegularRing_of_isRegularLocalRing
  exact TauCeti.IsRegularRing.isIntegrallyClosed (WeightIwasawaAlg 𝒪)

/-- Over any local ring $\mathcal{O}$ complete for its maximal ideal,
$\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$ is complete for its maximal ideal. -/
theorem weightIwasawaAlg_isAdicComplete (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] :
    IsAdicComplete (IsLocalRing.maximalIdeal (WeightIwasawaAlg 𝒪)) (WeightIwasawaAlg 𝒪) := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries 𝒪)) (PowerSeries 𝒪) :=
    PowerSeries.isAdicComplete_maximalIdeal
  exact PowerSeries.isAdicComplete_maximalIdeal

/-- Over any local ring $\mathcal{O}$ with finite residue field, $\Lambda =
\mathcal{O}\llbracket T_1, T_2 \rrbracket$ has finite residue field. -/
theorem weightIwasawaAlg_finiteResidue (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    [Finite (IsLocalRing.ResidueField 𝒪)] :
    Finite (IsLocalRing.ResidueField (WeightIwasawaAlg 𝒪)) := by
  let _ : Finite (IsLocalRing.ResidueField (PowerSeries 𝒪)) := inferInstance
  exact inferInstance

/-- Over a discrete valuation ring $\mathcal{O}$, $\Lambda = \mathcal{O}\llbracket T_1,
T_2 \rrbracket$ has Krull dimension $3$. -/
theorem weightIwasawaAlg_ringKrullDim (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] : ringKrullDim (WeightIwasawaAlg 𝒪) = 3 := by
  rw [PowerSeries.ringKrullDim_of_isNoetherianRing,
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing]
  norm_num

/-- Over a discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$, the maximal ideal of
$\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$ is generated by $(\varpi, T_1, T_2)$. -/
theorem weightIwasawaAlg_maximalIdeal_eq_span {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    IsLocalRing.maximalIdeal (WeightIwasawaAlg 𝒪) =
      Ideal.span {algebraMap 𝒪 (WeightIwasawaAlg 𝒪) ϖ, weightVar1, weightVar2} := by
  have h1 : IsLocalRing.maximalIdeal (PowerSeries 𝒪) =
      Ideal.span {PowerSeries.C ϖ, PowerSeries.X} :=
    TauCeti.PowerSeries.maximalIdeal_eq_span_C_X hϖ
  rw [TauCeti.PowerSeries.maximalIdeal_eq_span_insert_X h1.symm, Set.image_insert_eq,
    Set.image_singleton]
  congr 1
  ext f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, weightVar1, weightVar2, weightAlgMap_apply]
  tauto

/-- At every height-one prime $P$ of $\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$ over a
discrete valuation ring $\mathcal{O}$, the localization $\Lambda_P$ is a discrete valuation ring. -/
theorem weightIwasawaAlg_atPrime_isDVR {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (P : Ideal (WeightIwasawaAlg 𝒪)) [P.IsPrime]
    (hP : P.height = 1) : IsDiscreteValuationRing (Localization.AtPrime P) := by
  let _ : IsIntegrallyClosed (WeightIwasawaAlg 𝒪) := weightIwasawaAlg_isIntegrallyClosed 𝒪
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hP (Localization.AtPrime P)

/-- Pure-data genus-2 Siegel modular weight $(k_1, k_2) \in \mathbb{N}^2$. -/
@[ext]
structure SiegelWeight where
  /-- First (larger) Siegel weight entry $k_1$. -/
  k₁ : ℕ
  /-- Second (smaller) Siegel weight entry $k_2$. -/
  k₂ : ℕ
  deriving DecidableEq

/-- Regularity predicate $k_1 > k_2 \ge 3$ for a genus-2 Siegel weight $(k_1, k_2)$. -/
@[expose]
def IsRegularSiegelWeight (w : SiegelWeight) : Prop :=
  3 ≤ w.k₂ ∧ w.k₂ < w.k₁

/-- Characterization of genus-2 Siegel weight regularity: $3 \le k_2 < k_1$. -/
theorem isRegularSiegelWeight_iff (w : SiegelWeight) :
    IsRegularSiegelWeight w ↔ 3 ≤ w.k₂ ∧ w.k₂ < w.k₁ :=
  Iff.rfl

/-- Arithmetic weight coordinate $\alpha(u, k) := (1 + u)^{k - 3} - 1 \in \mathcal{O}$ attached to a
topological generator parameter $u \in \mathfrak{m}_{\mathcal{O}}$ and weight integer $k$. -/
@[expose]
def weightCoord {𝒪 : Type*} [CommRing 𝒪] (u : 𝒪) (k : ℕ) : 𝒪 :=
  (1 + u) ^ (k - 3) - 1

/-- Whenever $u \in \mathfrak{m}_{\mathcal{O}}$, every arithmetic weight coordinate
$\alpha(u, k) = (1 + u)^{k - 3} - 1$ lies in $\mathfrak{m}_{\mathcal{O}}$. -/
theorem weightCoord_mem_maximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {u : 𝒪} (hu : u ∈ IsLocalRing.maximalIdeal 𝒪) (k : ℕ) :
    weightCoord u k ∈ IsLocalRing.maximalIdeal 𝒪 := by
  unfold weightCoord
  have hfac : (1 + u) ^ (k - 3) - 1 = (∑ i ∈ Finset.range (k - 3), (1 + u) ^ i) * u := by
    have hg := geom_sum_mul (1 + u) (k - 3)
    rw [add_sub_cancel_left] at hg
    exact hg.symm
  rw [hfac]
  exact Ideal.mul_mem_left _ _ hu

end WeightIwasawaAlgebra

/-! ### 2. Adic Power-Series Evaluation Homomorphisms and Exact Weight Specialization Primes -/

section AdicEvaluation

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Hausdorffness equality criterion in an $\mathfrak{m}_R$-adically complete local ring. -/
theorem adic_eq_of_sub_mem (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {x y : R} (h : ∀ m : ℕ, x - y ∈ IsLocalRing.maximalIdeal R ^ m) : x = y :=
  sub_eq_zero.mp <| hcomp.haus (x - y) fun m ↦ by
    rw [SModEq.sub_mem, sub_zero, Ideal.smul_top_eq_map]
    simpa using h m

private lemma adic_cauchy_partialSum {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R)
    (c : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    (∑ j ∈ Finset.range m, c j * α ^ j) - (∑ j ∈ Finset.range n, c j * α ^ j) ∈
      IsLocalRing.maximalIdeal R ^ m := by
  have hdiff : (∑ j ∈ Finset.range m, c j * α ^ j) - (∑ j ∈ Finset.range n, c j * α ^ j) =
      -(∑ j ∈ Finset.Ico m n, c j * α ^ j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hmn]
    ring
  rw [hdiff]
  refine (IsLocalRing.maximalIdeal R ^ m).neg_mem (Submodule.sum_mem _ fun j hj ↦ ?_)
  exact Ideal.mul_mem_left _ (c j)
    (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hj).1 (Ideal.pow_mem_pow hα j))

private def adicSeriesLimit (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (c : ℕ → R) : R :=
  (hcomp.prec (f := fun N ↦ ∑ j ∈ Finset.range N, c j * α ^ j) fun {m n} hmn ↦ by
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
    simpa using adic_cauchy_partialSum hα c hmn).choose

private lemma adicSeriesLimit_sub_mem (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (c : ℕ → R) (m : ℕ) :
    (∑ j ∈ Finset.range m, c j * α ^ j) - adicSeriesLimit hcomp hα c ∈
      IsLocalRing.maximalIdeal R ^ m := by
  have hm := SModEq.sub_mem.mp ((hcomp.prec (f := fun N ↦ ∑ j ∈ Finset.range N, c j * α ^ j)
    fun {a b} hab ↦ by
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
      simpa using adic_cauchy_partialSum hα c hab).choose_spec m)
  rw [Ideal.smul_top_eq_map] at hm
  simpa [adicSeriesLimit] using hm

private lemma adicSeriesLimit_eq_of_sub_mem (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (c : ℕ → R) {x : R}
    (hx : ∀ m : ℕ, (∑ j ∈ Finset.range m, c j * α ^ j) - x ∈ IsLocalRing.maximalIdeal R ^ m) :
    adicSeriesLimit hcomp hα c = x := by
  refine adic_eq_of_sub_mem hcomp fun m ↦ ?_
  have heq : adicSeriesLimit hcomp hα c - x =
      ((∑ j ∈ Finset.range m, c j * α ^ j) - x) -
        ((∑ j ∈ Finset.range m, c j * α ^ j) - adicSeriesLimit hcomp hα c) := by ring
  rw [heq]
  exact (IsLocalRing.maximalIdeal R ^ m).sub_mem (hx m) (adicSeriesLimit_sub_mem hcomp hα c m)

private lemma adicSeriesLimit_shift (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (c : ℕ → R) :
    adicSeriesLimit hcomp hα c =
      c 0 + α * adicSeriesLimit hcomp hα (fun j ↦ c (j + 1)) := by
  refine adicSeriesLimit_eq_of_sub_mem hcomp hα c fun m ↦ ?_
  have hstep : (∑ j ∈ Finset.range (m + 1), c j * α ^ j) -
      (c 0 + α * adicSeriesLimit hcomp hα (fun j ↦ c (j + 1))) =
      α * ((∑ j ∈ Finset.range m, c (j + 1) * α ^ j) -
        adicSeriesLimit hcomp hα (fun j ↦ c (j + 1))) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ']
    have hmul : ∑ x ∈ Finset.range m, c (x + 1) * (α * α ^ x) =
        ∑ x ∈ Finset.range m, α * (c (x + 1) * α ^ x) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, ← Finset.mul_sum]
    ring
  have htail : (∑ j ∈ Finset.range m, c j * α ^ j) -
      (c 0 + α * adicSeriesLimit hcomp hα (fun j ↦ c (j + 1))) =
      ((∑ j ∈ Finset.range (m + 1), c j * α ^ j) -
        (c 0 + α * adicSeriesLimit hcomp hα (fun j ↦ c (j + 1)))) - c m * α ^ m := by
    rw [Finset.sum_range_succ]
    ring
  rw [htail, hstep]
  exact (IsLocalRing.maximalIdeal R ^ m).sub_mem
    (Ideal.mul_mem_left _ α (adicSeriesLimit_sub_mem hcomp hα (fun j ↦ c (j + 1)) m))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hα m))

private lemma adicSeriesLimit_add (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (c d : ℕ → R) :
    adicSeriesLimit hcomp hα (fun j ↦ c j + d j) =
      adicSeriesLimit hcomp hα c + adicSeriesLimit hcomp hα d := by
  refine adicSeriesLimit_eq_of_sub_mem hcomp hα (fun j ↦ c j + d j) fun m ↦ ?_
  have h1 : ∑ j ∈ Finset.range m, (c j + d j) * α ^ j =
      (∑ j ∈ Finset.range m, c j * α ^ j) + (∑ j ∈ Finset.range m, d j * α ^ j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  have hsum : (∑ j ∈ Finset.range m, (c j + d j) * α ^ j) -
      (adicSeriesLimit hcomp hα c + adicSeriesLimit hcomp hα d) =
      ((∑ j ∈ Finset.range m, c j * α ^ j) - adicSeriesLimit hcomp hα c) +
        ((∑ j ∈ Finset.range m, d j * α ^ j) - adicSeriesLimit hcomp hα d) := by
    rw [h1]
    ring
  rw [hsum]
  exact (IsLocalRing.maximalIdeal R ^ m).add_mem
    (adicSeriesLimit_sub_mem hcomp hα c m) (adicSeriesLimit_sub_mem hcomp hα d m)

private lemma adicSeriesLimit_cauchy_mul (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (f g : PowerSeries R) :
    adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j (f * g)) =
      adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j f) *
        adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j g) := by
  refine adicSeriesLimit_eq_of_sub_mem hcomp hα (fun j ↦ PowerSeries.coeff j (f * g)) fun m ↦ ?_
  set Sf := ∑ j ∈ Finset.range m, PowerSeries.coeff j f * α ^ j
  set Sg := ∑ j ∈ Finset.range m, PowerSeries.coeff j g * α ^ j
  set Lf := adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j f)
  set Lg := adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j g)
  have hprod_mem : Sf * Sg - Lf * Lg ∈ IsLocalRing.maximalIdeal R ^ m := by
    have hrew : Sf * Sg - Lf * Lg = (Sf - Lf) * Sg + Lf * (Sg - Lg) := by ring
    rw [hrew]
    exact (IsLocalRing.maximalIdeal R ^ m).add_mem
      (Ideal.mul_mem_right Sg _ (adicSeriesLimit_sub_mem hcomp hα _ m))
      (Ideal.mul_mem_left _ Lf (adicSeriesLimit_sub_mem hcomp hα _ m))
  have htrunc_mem : (∑ j ∈ Finset.range m, PowerSeries.coeff j (f * g) * α ^ j) - Sf * Sg ∈
      IsLocalRing.maximalIdeal R ^ m := by
    have hexp : ∑ j ∈ Finset.range m, PowerSeries.coeff j (f * g) * α ^ j =
        ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 < m),
          (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2) := by
      calc ∑ j ∈ Finset.range m, PowerSeries.coeff j (f * g) * α ^ j
          = ∑ j ∈ Finset.range m, ∑ p ∈ Finset.antidiagonal j,
              (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * α ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_mul, Finset.sum_mul]
        _ = ∑ x ∈ (Finset.range m).sigma Finset.antidiagonal,
              (PowerSeries.coeff x.2.1 f * PowerSeries.coeff x.2.2 g) * α ^ x.1 := by
            rw [Finset.sum_sigma]
        _ = ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 < m),
              (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2) := by
            refine Finset.sum_nbij' (fun x ↦ x.2) (fun p ↦ ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
              exact ⟨hp.2, trivial⟩
            · intro x hx
              simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
              exact Sigma.ext hx.2 (by simp)
            · intro _ _; rfl
            · intro x hx
              simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
              rw [← hx.2, pow_add]
              ring
    have hSfSg : Sf * Sg = ∑ p ∈ Finset.range m ×ˢ Finset.range m,
        (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2) := by
      simp only [Sf, Sg, Finset.sum_mul_sum, Finset.sum_product]
    rw [hexp, hSfSg]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range m ×ˢ Finset.range m)
      (fun p : ℕ × ℕ ↦ p.1 + p.2 < m)
      (fun p ↦ (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2))
    have hdiff : (∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 < m),
          (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2)) -
        (∑ p ∈ Finset.range m ×ˢ Finset.range m,
          (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2)) =
        -(∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ ¬ p.1 + p.2 < m),
          (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2)) := by
      rw [← hsplit]; ring
    rw [hdiff]
    refine (IsLocalRing.maximalIdeal R ^ m).neg_mem (Submodule.sum_mem _ fun p hp ↦ ?_)
    have hge : m ≤ p.1 + p.2 := not_lt.mp (Finset.mem_filter.mp hp).2
    have hterm : (PowerSeries.coeff p.1 f * α ^ p.1) * (PowerSeries.coeff p.2 g * α ^ p.2) =
        (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * α ^ (p.1 + p.2) := by
      rw [pow_add]; ring
    rw [hterm]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge (Ideal.pow_mem_pow hα (p.1 + p.2)))
  have hcomb : (∑ j ∈ Finset.range m, PowerSeries.coeff j (f * g) * α ^ j) - Lf * Lg =
      ((∑ j ∈ Finset.range m, PowerSeries.coeff j (f * g) * α ^ j) - Sf * Sg) +
        (Sf * Sg - Lf * Lg) := by ring
  rw [hcomb]
  exact (IsLocalRing.maximalIdeal R ^ m).add_mem htrunc_mem hprod_mem

/-- One-variable adic evaluation ring homomorphism `adicEvalRingHom : PowerSeries R →+* R`
sending $f = \sum c_j X^j$ to $\sum_{j \ge 0} c_j \alpha^j$ for $\alpha \in \mathfrak{m}_R$. -/
def adicEvalRingHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) : PowerSeries R →+* R where
  toFun f := adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j f)
  map_one' := by
    refine adicSeriesLimit_eq_of_sub_mem hcomp hα _ fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      have h0 : ∑ x ∈ Finset.range k, PowerSeries.coeff (x + 1) (1 : PowerSeries R) *
          α ^ (x + 1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          simp [PowerSeries.coeff_one]
      rw [h0, zero_add]
      simp [PowerSeries.coeff_one]
  map_mul' f g := adicSeriesLimit_cauchy_mul hcomp hα f g
  map_zero' := by
    refine adicSeriesLimit_eq_of_sub_mem hcomp hα _ fun m ↦ ?_
    simp
  map_add' f g := by
    simpa only [map_add] using adicSeriesLimit_add hcomp hα
      (fun j ↦ PowerSeries.coeff j f) (fun j ↦ PowerSeries.coeff j g)

@[simp]
theorem adicEvalRingHom_C (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (c : R) :
    adicEvalRingHom hcomp hα (PowerSeries.C c) = c := by
  change adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j (PowerSeries.C c)) = c
  refine adicSeriesLimit_eq_of_sub_mem hcomp hα _ fun m ↦ ?_
  cases m with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    have h0 : ∑ x ∈ Finset.range k, PowerSeries.coeff (x + 1) (PowerSeries.C c) *
        α ^ (x + 1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp
    rw [h0, zero_add]
    simp

@[simp]
theorem adicEvalRingHom_X (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) :
    adicEvalRingHom hcomp hα PowerSeries.X = α := by
  change adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j (PowerSeries.X : PowerSeries R)) = α
  refine adicSeriesLimit_eq_of_sub_mem hcomp hα _ fun m ↦ ?_
  cases m with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      simpa [Finset.sum_range_one, PowerSeries.coeff_X] using
        (IsLocalRing.maximalIdeal R).neg_mem hα
    | succ k' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ∑ x ∈ Finset.range k',
          PowerSeries.coeff (x + 1 + 1) (PowerSeries.X : PowerSeries R) * α ^ (x + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          simp [PowerSeries.coeff_X]
      rw [h0, zero_add]
      simp [PowerSeries.coeff_X]

theorem adicEvalRingHom_sub_constantCoeff_mem
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) (f : PowerSeries R) :
    PowerSeries.constantCoeff f - adicEvalRingHom hcomp hα f ∈ IsLocalRing.maximalIdeal R := by
  have h1 := adicSeriesLimit_sub_mem hcomp hα (fun j ↦ PowerSeries.coeff j f) 1
  simpa [adicEvalRingHom] using h1

/-- **Exact Kernel Theorem for 1-Variable Adic Evaluation**: for any $\alpha \in \mathfrak{m}_R$
in a complete local ring $(R, \mathfrak{m}_R)$,
$\ker(\mathrm{ev}_\alpha : R\llbracket X \rrbracket \to R) = (X - \alpha)$. -/
theorem ker_adicEvalRingHom_eq_span (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α : R} (hα : α ∈ IsLocalRing.maximalIdeal R) :
    RingHom.ker (adicEvalRingHom hcomp hα) = Ideal.span {PowerSeries.X - PowerSeries.C α} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    change adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff j f) = 0 at hf
    let g : PowerSeries R := PowerSeries.mk fun n ↦
      adicSeriesLimit hcomp hα (fun j ↦ PowerSeries.coeff (n + 1 + j) f)
    have hfac : f = (PowerSeries.X - PowerSeries.C α) * g := by
      ext n
      rw [sub_mul]
      cases n with
      | zero =>
        rw [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
        have hshift := adicSeriesLimit_shift hcomp hα (fun j ↦ PowerSeries.coeff j f)
        rw [hf] at hshift
        have h0 : (fun j ↦ PowerSeries.coeff (j + 1) f) =
            (fun j ↦ PowerSeries.coeff (0 + 1 + j) f) :=
          funext fun j ↦ congrArg (fun t ↦ PowerSeries.coeff t f) (by omega)
        rw [h0] at hshift
        linear_combination -hshift
      | succ k =>
        rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hshift := adicSeriesLimit_shift hcomp hα (fun j ↦ PowerSeries.coeff (k + 1 + j) f)
        have h1 : (fun j ↦ PowerSeries.coeff (k + 1 + (j + 1)) f) =
            (fun j ↦ PowerSeries.coeff (k + 1 + 1 + j) f) :=
          funext fun j ↦ congrArg (fun t ↦ PowerSeries.coeff t f) (by omega)
        rw [h1] at hshift
        simpa only [add_zero] using eq_sub_of_add_eq hshift.symm
    rw [hfac]
    exact Ideal.mul_mem_right g _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, adicEvalRingHom_X,
      adicEvalRingHom_C, sub_self]

/-- Two-variable weight specialization homomorphism
$\mathrm{sp}_{\alpha_1, \alpha_2} : \Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket
\to_{\mathcal{O}} \mathcal{O}$ sending $T_1 \mapsto \alpha_1$ and $T_2 \mapsto \alpha_2$. -/
def weightSpecHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) : WeightIwasawaAlg R →ₐ[R] R :=
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hcomp
  let hcomp1 : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) :=
    PowerSeries.isAdicComplete_maximalIdeal
  have hCα₂ : PowerSeries.C α₂ ∈ IsLocalRing.maximalIdeal (PowerSeries R) := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C]
    exact hα₂
  { (adicEvalRingHom hcomp hα₁).comp (adicEvalRingHom hcomp1 hCα₂) with
    commutes' := fun c ↦ by
      change adicEvalRingHom hcomp hα₁
        (adicEvalRingHom hcomp1 hCα₂ (algebraMap R (WeightIwasawaAlg R) c)) = c
      rw [weightAlgMap_apply, adicEvalRingHom_C, adicEvalRingHom_C] }

/-- Specialization ideal $P_{\alpha_1, \alpha_2} = (T_1 - \alpha_1, T_2 - \alpha_2) \trianglelefteq
\Lambda = \mathcal{O}\llbracket T_1, T_2 \rrbracket$. -/
@[expose]
def weightSpecPrime {𝒪 : Type*} [CommRing 𝒪] (α₁ α₂ : 𝒪) : Ideal (WeightIwasawaAlg 𝒪) :=
  Ideal.span {weightVar1 - algebraMap 𝒪 (WeightIwasawaAlg 𝒪) α₁,
    weightVar2 - algebraMap 𝒪 (WeightIwasawaAlg 𝒪) α₂}

@[simp]
theorem weightSpecHom_weightVar1 (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) :
    weightSpecHom hcomp hα₁ hα₂ weightVar1 = α₁ := by
  unfold weightSpecHom weightVar1
  simp

@[simp]
theorem weightSpecHom_weightVar2 (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) :
    weightSpecHom hcomp hα₁ hα₂ weightVar2 = α₂ := by
  unfold weightSpecHom weightVar2
  simp

theorem weightSpecHom_surjective (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) :
    Function.Surjective (weightSpecHom hcomp hα₁ hα₂) :=
  fun c ↦ ⟨algebraMap R (WeightIwasawaAlg R) c, (weightSpecHom hcomp hα₁ hα₂).commutes c⟩

/-- Every weight specialization homomorphism $\mathrm{sp}_{\alpha_1, \alpha_2} : \Lambda \to
\mathcal{O}$ is a local ring homomorphism. -/
theorem weightSpecHom_isLocalHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) :
    IsLocalHom (weightSpecHom hcomp hα₁ hα₂).toRingHom := by
  constructor
  intro f hf
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hcomp
  let hcomp1 : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) :=
    PowerSeries.isAdicComplete_maximalIdeal
  have hCα₂ : PowerSeries.C α₂ ∈ IsLocalRing.maximalIdeal (PowerSeries R) := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C]
    exact hα₂
  set g := adicEvalRingHom hcomp1 hCα₂ f
  have hfg_sub : PowerSeries.constantCoeff (PowerSeries.constantCoeff f) -
      PowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal R := by
    have hg_sub := adicEvalRingHom_sub_constantCoeff_mem hcomp1 hCα₂ f
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap, map_sub] at hg_sub
    exact hg_sub
  have htot : PowerSeries.constantCoeff (PowerSeries.constantCoeff f) -
      weightSpecHom hcomp hα₁ hα₂ f ∈ IsLocalRing.maximalIdeal R := by
    have hrew : PowerSeries.constantCoeff (PowerSeries.constantCoeff f) -
        weightSpecHom hcomp hα₁ hα₂ f =
        (PowerSeries.constantCoeff (PowerSeries.constantCoeff f) - PowerSeries.constantCoeff g) +
          (PowerSeries.constantCoeff g - adicEvalRingHom hcomp hα₁ g) := by
      change _ = _ + (PowerSeries.constantCoeff g - weightSpecHom hcomp hα₁ hα₂ f)
      ring
    rw [hrew]
    exact (IsLocalRing.maximalIdeal R).add_mem hfg_sub
      (adicEvalRingHom_sub_constantCoeff_mem hcomp hα₁ g)
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  by_contra hnu
  have hmem : PowerSeries.constantCoeff (PowerSeries.constantCoeff f) ∈
      IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
  have hval_mem : weightSpecHom hcomp hα₁ hα₂ f ∈ IsLocalRing.maximalIdeal R := by
    have hrew : weightSpecHom hcomp hα₁ hα₂ f =
        PowerSeries.constantCoeff (PowerSeries.constantCoeff f) -
          (PowerSeries.constantCoeff (PowerSeries.constantCoeff f) -
            weightSpecHom hcomp hα₁ hα₂ f) := by ring
    rw [hrew]
    exact (IsLocalRing.maximalIdeal R).sub_mem hmem htot
  exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hval_mem) hf

/-- **Exact Kernel Theorem for 2-Variable Weight Specialization**:
$\ker(\mathrm{sp}_{\alpha_1, \alpha_2}) = P_{\alpha_1, \alpha_2} =
(T_1 - \alpha_1, T_2 - \alpha_2)$. -/
theorem ker_weightSpecHom_eq (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) :
    RingHom.ker (weightSpecHom hcomp hα₁ hα₂).toRingHom = weightSpecPrime α₁ α₂ := by
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hcomp
  let hcomp1 : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) :=
    PowerSeries.isAdicComplete_maximalIdeal
  have hCα₂ : PowerSeries.C α₂ ∈ IsLocalRing.maximalIdeal (PowerSeries R) := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C]
    exact hα₂
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hker1 : adicEvalRingHom hcomp1 hCα₂ f ∈ RingHom.ker (adicEvalRingHom hcomp hα₁) := hf
    rw [ker_adicEvalRingHom_eq_span hcomp hα₁, Ideal.mem_span_singleton] at hker1
    obtain ⟨q, hq⟩ := hker1
    let rem : WeightIwasawaAlg R :=
      f - (weightVar1 - algebraMap R (WeightIwasawaAlg R) α₁) * PowerSeries.C q
    have hr_ker : rem ∈ RingHom.ker (adicEvalRingHom hcomp1 hCα₂) := by
      rw [RingHom.mem_ker]
      simp only [rem, map_sub, map_mul, weightVar1, weightAlgMap_apply, adicEvalRingHom_C, hq,
        sub_self]
    rw [ker_adicEvalRingHom_eq_span hcomp1 hCα₂, Ideal.mem_span_singleton] at hr_ker
    obtain ⟨s, hs⟩ := hr_ker
    have hf_eq : f = (weightVar1 - algebraMap R (WeightIwasawaAlg R) α₁) * PowerSeries.C q +
        (weightVar2 - algebraMap R (WeightIwasawaAlg R) α₂) * s := by
      rw [weightAlgMap_apply α₂, weightVar2, ← hs]
      simp [rem]
    rw [hf_eq]
    exact (weightSpecPrime α₁ α₂).add_mem
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rw [weightSpecPrime, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change weightSpecHom hcomp hα₁ hα₂ (weightVar1 - algebraMap R _ α₁) = 0
      rw [map_sub, weightSpecHom_weightVar1, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change weightSpecHom hcomp hα₁ hα₂ (weightVar2 - algebraMap R _ α₂) = 0
      rw [map_sub, weightSpecHom_weightVar2, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self]

/-- Canonical $\mathcal{O}$-algebra isomorphism
$\Lambda / P_{\alpha_1, \alpha_2} \simeq_{\mathcal{O}} \mathcal{O}$. -/
def weightSpecQuotEquiv (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) :
    (WeightIwasawaAlg R ⧸ weightSpecPrime α₁ α₂) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (ker_weightSpecHom_eq hcomp hα₁ hα₂).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (weightSpecHom_surjective hcomp hα₁ hα₂))

/-- When $R$ is a complete local domain, every weight specialization ideal $P_{\alpha_1, \alpha_2}$
is a prime ideal of $\Lambda = R\llbracket T_1, T_2 \rrbracket$. -/
theorem weightSpecPrime_isPrime [IsDomain R]
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {α₁ α₂ : R} (hα₁ : α₁ ∈ IsLocalRing.maximalIdeal R)
    (hα₂ : α₂ ∈ IsLocalRing.maximalIdeal R) :
    (weightSpecPrime α₁ α₂).IsPrime := by
  rw [← ker_weightSpecHom_eq hcomp hα₁ hα₂]
  exact RingHom.ker_isPrime (weightSpecHom hcomp hα₁ hα₂).toRingHom

/-- Arithmetic weight specialization homomorphism
$\mathrm{sp}_{k_1, k_2} : \Lambda \to_{\mathcal{O}} \mathcal{O}$ at Siegel weight $w = (k_1, k_2)$
with parameter $u \in \mathfrak{m}_{\mathcal{O}}$. -/
def arithWeightSpecHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {u : R} (hu : u ∈ IsLocalRing.maximalIdeal R) (w : SiegelWeight) :
    WeightIwasawaAlg R →ₐ[R] R :=
  weightSpecHom hcomp (weightCoord_mem_maximalIdeal hu w.k₁)
    (weightCoord_mem_maximalIdeal hu w.k₂)

/-- Arithmetic weight specialization prime $P_{k_1, k_2} \trianglelefteq \Lambda$ at Siegel weight
$w = (k_1, k_2)$. -/
@[expose]
def arithWeightPrime {𝒪 : Type*} [CommRing 𝒪] (u : 𝒪) (w : SiegelWeight) :
    Ideal (WeightIwasawaAlg 𝒪) :=
  weightSpecPrime (weightCoord u w.k₁) (weightCoord u w.k₂)

@[simp]
theorem arithWeightSpecHom_weightVar1 (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {u : R} (hu : u ∈ IsLocalRing.maximalIdeal R) (w : SiegelWeight) :
    arithWeightSpecHom hcomp hu w weightVar1 = weightCoord u w.k₁ :=
  weightSpecHom_weightVar1 hcomp _ _

@[simp]
theorem arithWeightSpecHom_weightVar2 (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {u : R} (hu : u ∈ IsLocalRing.maximalIdeal R) (w : SiegelWeight) :
    arithWeightSpecHom hcomp hu w weightVar2 = weightCoord u w.k₂ :=
  weightSpecHom_weightVar2 hcomp _ _

theorem arithWeightSpecHom_surjective (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {u : R} (hu : u ∈ IsLocalRing.maximalIdeal R) (w : SiegelWeight) :
    Function.Surjective (arithWeightSpecHom hcomp hu w) :=
  weightSpecHom_surjective hcomp _ _

theorem arithWeightSpecHom_isLocalHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {u : R} (hu : u ∈ IsLocalRing.maximalIdeal R) (w : SiegelWeight) :
    IsLocalHom (arithWeightSpecHom hcomp hu w).toRingHom :=
  weightSpecHom_isLocalHom hcomp _ _

theorem ker_arithWeightSpecHom (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    {u : R} (hu : u ∈ IsLocalRing.maximalIdeal R) (w : SiegelWeight) :
    RingHom.ker (arithWeightSpecHom hcomp hu w).toRingHom = arithWeightPrime u w :=
  ker_weightSpecHom_eq hcomp _ _

end AdicEvaluation

/-! ### 3. Finite-Monoid Factorial Stabilization and Artinian Quotient Finiteness -/

section FiniteMonoidStabilization

/-- **Finite-Monoid Factorial Stabilization**: in any finite monoid $S$, every element $u \in S$
has a unique idempotent limit $e = \lim_{n \to \infty} u^{n!}$ with $u^{n!} = e$ for all
sufficiently large $n \in \mathbb{N}$. -/
theorem exists_idempotent_factorial_stabilize {S : Type*} [Monoid S] [Finite S] (u : S) :
    ∃ e : S, IsIdempotentElem e ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u ^ n.factorial = e := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ u ^ k)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  set d := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hstep : u ^ (a + d) = u ^ a := by rw [Nat.add_sub_of_le hlt.le]; exact heq.symm
  have hshift : ∀ t : ℕ, a ≤ t → u ^ (t + d) = u ^ t := by
    intro t ht
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
    calc u ^ (a + c + d) = u ^ ((a + d) + c) := by congr 1; omega
      _ = u ^ (a + d) * u ^ c := pow_add u (a + d) c
      _ = u ^ a * u ^ c := by rw [hstep]
      _ = u ^ (a + c) := (pow_add u a c).symm
  have hmul_shift : ∀ t q : ℕ, a ≤ t → u ^ (t + q * d) = u ^ t := by
    intro t q ht
    induction q with
    | zero => simp
    | succ q ih =>
      calc u ^ (t + (q + 1) * d) = u ^ ((t + q * d) + d) := by congr 1; ring
        _ = u ^ (t + q * d) := hshift (t + q * d) (le_trans ht (Nat.le_add_right t (q * d)))
        _ = u ^ t := ih
  set N := max a d
  set m := N.factorial
  have hdm : d ∣ m := Nat.dvd_factorial hd_pos (le_max_right a d)
  have ham : a ≤ m := le_trans (le_max_left a d) (Nat.self_le_factorial N)
  refine ⟨u ^ m, ?_, N, ?_⟩
  · obtain ⟨q, hq⟩ := hdm
    change u ^ m * u ^ m = u ^ m
    rw [← pow_add, show m + m = m + q * d by rw [hq]; ring]
    exact hmul_shift m q ham
  · intro n hn
    have hmn : m ∣ n.factorial := Nat.factorial_dvd_factorial hn
    have hle : m ≤ n.factorial := Nat.factorial_le hn
    have hdiff_dvd : d ∣ n.factorial - m := Nat.dvd_sub (hdm.trans hmn) hdm
    obtain ⟨q, hq⟩ := hdiff_dvd
    have hrew : n.factorial = m + q * d := by
      have := Nat.add_sub_of_le hle
      rw [← this, hq, mul_comm]
    rw [hrew]
    exact hmul_shift m q ham

/-- The unique factorial-stabilized idempotent $e(u) = \lim_{n \to \infty} u^{n!}$ of an element
$u$ in a finite monoid $S$. -/
def finiteIdem {S : Type*} [Monoid S] [Finite S] (u : S) : S :=
  (exists_idempotent_factorial_stabilize u).choose

theorem isIdempotentElem_finiteIdem {S : Type*} [Monoid S] [Finite S] (u : S) :
    IsIdempotentElem (finiteIdem u) :=
  (exists_idempotent_factorial_stabilize u).choose_spec.1

theorem exists_factorial_eq_finiteIdem {S : Type*} [Monoid S] [Finite S] (u : S) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u ^ n.factorial = finiteIdem u :=
  (exists_idempotent_factorial_stabilize u).choose_spec.2

theorem finiteIdem_eq_of_eventually {S : Type*} [Monoid S] [Finite S] {u e : S}
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u ^ n.factorial = e) : finiteIdem u = e := by
  obtain ⟨N₁, h₁⟩ := exists_factorial_eq_finiteIdem u
  obtain ⟨N₂, h₂⟩ := h
  exact (h₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (h₂ (max N₁ N₂) (le_max_right _ _))

theorem map_finiteIdem {S T : Type*} [Monoid S] [Finite S] [Monoid T] [Finite T]
    (φ : S →* T) (u : S) : φ (finiteIdem u) = finiteIdem (φ u) := by
  obtain ⟨N, hN⟩ := exists_factorial_eq_finiteIdem u
  refine (finiteIdem_eq_of_eventually ⟨N, fun n hn ↦ ?_⟩).symm
  rw [← map_pow, hN n hn]

theorem commute_finiteIdem {S : Type*} [Monoid S] [Finite S] {u v : S} (huv : Commute u v) :
    Commute (finiteIdem u) v := by
  obtain ⟨N, hN⟩ := exists_factorial_eq_finiteIdem u
  rw [← hN N le_rfl]
  exact huv.pow_left N.factorial

theorem finiteIdem_mul_pow_pred {S : Type*} [Monoid S] [Finite S] (u : S) :
    ∃ m : ℕ, 1 ≤ m ∧ u ^ m = finiteIdem u ∧ finiteIdem u * u ^ m = finiteIdem u := by
  obtain ⟨N, hN⟩ := exists_factorial_eq_finiteIdem u
  refine ⟨N.factorial, Nat.factorial_pos N, hN N le_rfl, ?_⟩
  rw [hN N le_rfl]
  exact isIdempotentElem_finiteIdem u

/-- Every Artinian quotient $R / \mathfrak{m}_R^m$ of a Noetherian local ring $(R, \mathfrak{m}_R)$
with finite residue field is finite. -/
theorem finite_quotient_maximalIdeal_pow (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)] (m : ℕ) :
    Finite (R ⧸ IsLocalRing.maximalIdeal R ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | succ m ih =>
    let I := IsLocalRing.maximalIdeal R
    let π : (R ⧸ I ^ (m + 1)) →ₗ[R] (R ⧸ I ^ m) :=
      Submodule.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
    have hπ : Function.Surjective π := Submodule.factor_surjective _
    let K := LinearMap.ker π
    have hK_fin : Finite K := by
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I ^ m)
      have hmemK : ∀ a ∈ s, Ideal.Quotient.mk (I ^ (m + 1)) a ∈ K := by
        intro a ha
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk (I ^ m) a = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hs]
        exact Submodule.subset_span ha
      let liftRes : IsLocalRing.ResidueField R → R := fun c ↦
        (IsLocalRing.residue_surjective c).choose
      have hliftRes : ∀ c, IsLocalRing.residue R (liftRes c) = c := fun c ↦
        (IsLocalRing.residue_surjective c).choose_spec
      let g : (s → IsLocalRing.ResidueField R) → K := fun c ↦
        ⟨∑ a : s, Ideal.Quotient.mk (I ^ (m + 1)) (liftRes (c a) * a.1),
          Submodule.sum_mem K fun a _ ↦ by
            have h1 : Ideal.Quotient.mk (I ^ (m + 1)) (liftRes (c a) * a.1) =
                (liftRes (c a)) • Ideal.Quotient.mk (I ^ (m + 1)) a.1 := by
              rw [map_mul, Algebra.smul_def]; rfl
            rw [h1]
            exact K.smul_mem _ (hmemK a.1 a.2)⟩
      have hg : Function.Surjective g := by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx : x ∈ I ^ m := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hy)
        rw [← hs, Submodule.mem_span_finset] at hx
        obtain ⟨f, -, hf⟩ := hx
        refine ⟨fun a ↦ IsLocalRing.residue R (f a.1), Subtype.ext ?_⟩
        change ∑ a : s, Ideal.Quotient.mk (I ^ (m + 1))
            (liftRes (IsLocalRing.residue R (f a.1)) * a.1) =
          Ideal.Quotient.mk (I ^ (m + 1)) x
        rw [← hf, map_sum, ← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_eq_mul, Ideal.Quotient.eq]
        have hdiff : liftRes (IsLocalRing.residue R (f a.1)) - f a.1 ∈ I := by
          have hr : liftRes (IsLocalRing.residue R (f a.1)) - f a.1 ∈
              RingHom.ker (IsLocalRing.residue R) := by
            rw [RingHom.mem_ker, map_sub, hliftRes, sub_self]
          rwa [IsLocalRing.ker_residue] at hr
        have ha_mem : a.1 ∈ I ^ m := hs ▸ Submodule.subset_span a.2
        have hrew : liftRes (IsLocalRing.residue R (f a.1)) * a.1 - f a.1 * a.1 =
            (liftRes (IsLocalRing.residue R (f a.1)) - f a.1) * a.1 := by ring
        rw [hrew, pow_succ']
        exact Ideal.mul_mem_mul hdiff ha_mem
      exact Finite.of_surjective g hg
    let sec : (R ⧸ I ^ m) → (R ⧸ I ^ (m + 1)) := fun z ↦ (hπ z).choose
    have hsec : ∀ z, π (sec z) = z := fun z ↦ (hπ z).choose_spec
    let emb : (R ⧸ I ^ (m + 1)) → K × (R ⧸ I ^ m) := fun x ↦
      (⟨x - sec (π x), by rw [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩, π x)
    have hemb : Function.Injective emb := by
      intro x y hxy
      have h1 : x - sec (π x) = y - sec (π y) := congrArg (fun p ↦ p.1.1) hxy
      have h2 : π x = π y := congrArg Prod.snd hxy
      rw [h2] at h1
      exact sub_left_inj.mp h1
    exact Finite.of_injective emb hemb

end FiniteMonoidStabilization

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenHidaBase
