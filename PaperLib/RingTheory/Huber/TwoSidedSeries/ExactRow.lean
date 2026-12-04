module

public import PaperLib.RingTheory.Huber.TwoSidedSeries.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic

import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Two-Sided Restricted Laurent Series: One-Sided Embeddings and Exact Degree-Splitting Row

Over any nonarchimedean commutative ring `A`, this module constructs the injective `A`-linear
one-sided embeddings `j_+ : A⟨ζ⟩ →ₗ[A] A⟨X, X⁻¹⟩` and `j_- = σ ∘ j_+ : A⟨η⟩ →ₗ[A] A⟨X, X⁻¹⟩`,
the nonnegative and shifted-negative degree truncations `twoSidedPosPart` and
`twoSidedNegShiftPart`, and proves exactness of the degree-splitting row
`0 → A → A⟨ζ⟩ × A⟨η⟩ → A⟨X, X⁻¹⟩ → 0`. When `A` is moreover complete and Hausdorff, `j_+` and
`j_-` are upgraded to injective `A`-algebra homomorphisms sending `ζ ↦ X` and `η ↦ X⁻¹`.

## Main declarations

* `TauCeti.Huber.twoSidedIncludeNonnegLinearMap`, `TauCeti.Huber.twoSidedIncludeNonposLinearMap`,
  `TauCeti.Huber.twoSidedIncludeNonnegLinearMap_injective`,
  `TauCeti.Huber.twoSidedIncludeNonposLinearMap_injective`: injective `A`-linear one-sided
  embeddings over arbitrary nonarchimedean commutative rings.
* `TauCeti.Huber.twoSidedPosPart`, `TauCeti.Huber.twoSidedNegShiftPart`: nonnegative and
  shifted-negative degree truncations `A⟨X, X⁻¹⟩ → A⟨ζ⟩`.
* `TauCeti.Huber.twoSidedDiffLinearMap`, `TauCeti.Huber.twoSidedDiffLinearMap_surjective`,
  `TauCeti.Huber.exact_algebraMap_twoSidedDiffLinearMap`: the difference map
  `μ(g, h) = j_+(g) - j_-(h)` and exactness of `0 → A → A⟨ζ⟩ × A⟨η⟩ → A⟨X, X⁻¹⟩ → 0`.
* `TauCeti.Huber.twoSidedIncludeNonneg`, `TauCeti.Huber.twoSidedIncludeNonpos`,
  `TauCeti.Huber.twoSidedIncludeNonneg_injective`,
  `TauCeti.Huber.twoSidedIncludeNonpos_injective`: injective `A`-algebra embeddings over complete
  Hausdorff nonarchimedean commutative rings.
-/

public section

open Filter Topology
open scoped DiscreteConvolution

namespace TauCeti.Huber

/-! ### One-sided embeddings and exact degree-splitting row -/

section OneSidedEmbeddingsAndExactRow

section Helpers

variable {A : Type*} [CommRing A]

private theorem finupp_fin_one_eq_single (ν : Fin 1 →₀ ℕ) :
    ν = Finsupp.single 0 (ν 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private noncomputable def twoSidedIncludeNonnegFun (g : MvPowerSeries (Fin 1) A) : ℤ → A :=
  fun n ↦ if 0 ≤ n then MvPowerSeries.coeff (Finsupp.single 0 n.toNat) g else 0

private theorem twoSidedIncludeNonnegFun_natCast (g : MvPowerSeries (Fin 1) A) (k : ℕ) :
    twoSidedIncludeNonnegFun g (k : ℤ) = MvPowerSeries.coeff (Finsupp.single 0 k) g := by
  simp [twoSidedIncludeNonnegFun]

private theorem twoSidedIncludeNonnegFun_of_lt_zero (g : MvPowerSeries (Fin 1) A) {n : ℤ}
    (hn : n < 0) : twoSidedIncludeNonnegFun g n = 0 :=
  ite_eq_right (not_le.mpr hn)

private theorem finOne_single_antidiagonal (k : ℕ) :
    Finset.antidiagonal (Finsupp.single (0 : Fin 1) k) =
      (Finset.range (k + 1)).map
        ⟨fun j ↦ (Finsupp.single 0 (k - j), Finsupp.single 0 j), fun i j hij ↦ by
          simpa using congrArg (fun p ↦ p.2 0) hij⟩ := by
  ext ⟨u, v⟩
  simp only [Finset.mem_antidiagonal, Finset.mem_map, Finset.mem_range]
  constructor
  · intro huv
    have h0 : u 0 + v 0 = k := by
      simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) huv
    refine ⟨v 0, by omega, Prod.ext ?_ (finupp_fin_one_eq_single v).symm⟩
    refine Finsupp.ext fun i ↦ ?_
    fin_cases i
    simp
    omega
  · rintro ⟨j, hj, huv⟩
    have hu : Finsupp.single 0 (k - j) = u := congrArg Prod.fst huv
    have hv : Finsupp.single 0 j = v := congrArg Prod.snd huv
    subst hu hv
    refine Finsupp.ext fun i ↦ ?_
    fin_cases i
    simp
    omega

private theorem twoSidedIncludeNonnegFun_mul [TopologicalSpace A] (f g : MvPowerSeries (Fin 1) A) :
    twoSidedIncludeNonnegFun (f * g) =
      twoSidedIncludeNonnegFun f ⋆ᵣ₊ twoSidedIncludeNonnegFun g := by
  classical
  ext n
  rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    rw [twoSidedIncludeNonnegFun_natCast, MvPowerSeries.coeff_mul]
    rw [tsum_eq_sum (s := (Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩)]
    · rw [Finset.sum_map, finOne_single_antidiagonal, Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := (Int.ofNat_sub hjk).symm
      simp [hsub, twoSidedIncludeNonnegFun_natCast]
    · intro y hy
      by_cases hy0 : 0 ≤ y
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = (j : ℤ) := ⟨y.toNat, (Int.toNat_of_nonneg hy0).symm⟩
        have hjk : k < j := by
          by_contra hle
          exact hy (Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
        rw [twoSidedIncludeNonnegFun_of_lt_zero _ (by omega : (k : ℤ) - (j : ℤ) < 0), zero_mul]
      · rw [twoSidedIncludeNonnegFun_of_lt_zero _ (not_le.mp hy0), mul_zero]
  · rw [twoSidedIncludeNonnegFun_of_lt_zero _ (not_le.mp hn)]
    symm
    refine (tsum_congr fun y ↦ ?_).trans tsum_zero
    by_cases hy0 : 0 ≤ y
    · rw [twoSidedIncludeNonnegFun_of_lt_zero _ (by omega : n - y < 0), zero_mul]
    · rw [twoSidedIncludeNonnegFun_of_lt_zero _ (not_le.mp hy0), mul_zero]

end Helpers

section NonarchimedeanRow

variable (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

private theorem mem_twoSidedRestrictedSubmodule_twoSidedIncludeNonnegFun
    (g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedIncludeNonnegFun (g : MvPowerSeries (Fin 1) A) ∈
      twoSidedRestrictedSubmodule A A := by
  rw [mem_twoSidedRestrictedSubmodule_iff_finite_notMem]
  intro W
  have hg : Tendsto (fun ν : Fin 1 →₀ ℕ ↦ MvPowerSeries.coeff ν (g : MvPowerSeries (Fin 1) A))
      cofinite (𝓝 0) :=
    isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp g.2)
  have hgk : Tendsto (fun k : ℕ ↦ MvPowerSeries.coeff (Finsupp.single 0 k)
      (g : MvPowerSeries (Fin 1) A)) cofinite (𝓝 0) :=
    hg.comp (Finsupp.single_injective (0 : Fin 1)).tendsto_cofinite
  have hfin : {k : ℕ | MvPowerSeries.coeff (Finsupp.single 0 k)
      (g : MvPowerSeries (Fin 1) A) ∉ (W : Set A)}.Finite :=
    eventually_cofinite.mp (hgk (W.isOpen.mem_nhds W.zero_mem))
  refine (hfin.image (Nat.cast : ℕ → ℤ)).subset fun n hn ↦ ?_
  by_cases hn0 : 0 ≤ n
  · refine ⟨n.toNat, ?_, Int.toNat_of_nonneg hn0⟩
    intro hmem
    apply hn
    simp only [twoSidedIncludeNonnegFun, hn0, ↓reduceIte]
    exact hmem
  · exfalso
    apply hn
    rw [Set.mem_ofPred_eq, twoSidedIncludeNonnegFun_of_lt_zero _ (not_le.mp hn0)]
    exact W.zero_mem

/-- The `A`-linear one-sided embedding `j_+ : A⟨ζ⟩ →ₗ[A] A⟨X, X⁻¹⟩` extending a restricted
power series to `ℤ` by zero in negative degrees, defined over any nonarchimedean commutative
ring `A` without completeness or separatedness assumptions. -/
noncomputable def twoSidedIncludeNonnegLinearMap :
    weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight →ₗ[A]
      twoSidedRestrictedSubmodule A A where
  toFun g := ⟨twoSidedIncludeNonnegFun (g : MvPowerSeries (Fin 1) A),
    mem_twoSidedRestrictedSubmodule_twoSidedIncludeNonnegFun A g⟩
  map_add' f g := by
    ext n
    simp only [Submodule.coe_add, Pi.add_apply, twoSidedIncludeNonnegFun, Subring.coe_add, map_add]
    split_ifs <;> simp
  map_smul' a g := by
    ext n
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      twoSidedIncludeNonnegFun, Algebra.smul_def, algebraMap_weightedRestrictedSubring,
      Subring.coe_mul, coe_weightedC, MvPowerSeries.coeff_C_mul]
    split_ifs <;> simp

/-- The `A`-linear nonpositive-degree embedding `j_- = σ ∘ j_+ : A⟨η⟩ →ₗ[A] A⟨X, X⁻¹⟩`,
sending `∑ h_k η^k` to the two-sided series with `(-k)`-th coefficient `h_k` (`k ≥ 0`). -/
noncomputable def twoSidedIncludeNonposLinearMap :
    weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight →ₗ[A]
      twoSidedRestrictedSubmodule A A :=
  (twoSidedInvolution A A).comp (twoSidedIncludeNonnegLinearMap A)

/-- Unfolding equation for `twoSidedIncludeNonposLinearMap`. -/
theorem twoSidedIncludeNonposLinearMap_def :
    twoSidedIncludeNonposLinearMap A =
      (twoSidedInvolution A A).comp (twoSidedIncludeNonnegLinearMap A) := (rfl)

variable {A}

/-- In nonnegative degree `k : ℕ`, the `k`-th coefficient of `j_+(g)` is the coefficient of `ζ^k`
in `g`. -/
@[simp]
theorem coe_twoSidedIncludeNonnegLinearMap_natCast
    (g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight)
    (k : ℕ) :
    (twoSidedIncludeNonnegLinearMap A g : ℤ → A) (k : ℤ) =
      MvPowerSeries.coeff (Finsupp.single 0 k) (g : MvPowerSeries (Fin 1) A) :=
  twoSidedIncludeNonnegFun_natCast _ k

/-- The constant coefficient of `j_+(g)` is the constant term of `g`. -/
@[simp]
theorem coe_twoSidedIncludeNonnegLinearMap_zero
    (g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    (twoSidedIncludeNonnegLinearMap A g : ℤ → A) 0 =
      MvPowerSeries.coeff 0 (g : MvPowerSeries (Fin 1) A) := by
  simpa using coe_twoSidedIncludeNonnegLinearMap_natCast g 0

/-- Every negative-degree coefficient of `j_+(g)` vanishes. -/
theorem coe_twoSidedIncludeNonnegLinearMap_of_lt_zero
    (g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight)
    {n : ℤ} (hn : n < 0) :
    (twoSidedIncludeNonnegLinearMap A g : ℤ → A) n = 0 :=
  twoSidedIncludeNonnegFun_of_lt_zero _ hn

/-- Pointwise evaluation of `j_-(h)` as `σ(j_+(h))`. -/
@[simp]
theorem twoSidedIncludeNonposLinearMap_apply
    (h : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedIncludeNonposLinearMap A h =
      twoSidedInvolution A A (twoSidedIncludeNonnegLinearMap A h) := (rfl)

/-- `j_+` maps a constant series `weightedC a` to the degree-`0` monomial `a · X⁰`. -/
@[simp]
theorem twoSidedIncludeNonnegLinearMap_weightedC (a : A) :
    twoSidedIncludeNonnegLinearMap A (weightedC _ isWeightFamily_one_weight a) =
      twoSidedMonomial 0 a := by
  classical
  ext n
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    rw [coe_twoSidedIncludeNonnegLinearMap_natCast, coe_weightedC, MvPowerSeries.coeff_C,
      coe_twoSidedMonomial, Pi.single_apply]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hne : Finsupp.single (0 : Fin 1) k ≠ 0 := by
        intro h0
        exact hk (by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h0)
      have hkne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
      rw [ite_eq_right hne, ite_eq_right hkne]
  · have hne : n ≠ 0 := ne_of_lt (not_le.mp hn)
    rw [coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ (not_le.mp hn), coe_twoSidedMonomial,
      Pi.single_eq_of_ne hne]

/-- `j_+` sends `1` to `1`. -/
@[simp]
theorem twoSidedIncludeNonnegLinearMap_one :
    twoSidedIncludeNonnegLinearMap A 1 = 1 := by
  have h1 : (1 : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A))
      isWeightFamily_one_weight) = weightedC _ isWeightFamily_one_weight 1 := map_one _ |>.symm
  rw [h1, twoSidedIncludeNonnegLinearMap_weightedC, twoSidedMonomial_zero_one]

/-- `j_+` sends the indeterminate `ζ` (`weightedX 0`) to `X` (`twoSidedX A`). -/
@[simp]
theorem twoSidedIncludeNonnegLinearMap_weightedX :
    twoSidedIncludeNonnegLinearMap A (weightedX _ isWeightFamily_one_weight 0) = twoSidedX A := by
  classical
  ext n
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    rw [coe_twoSidedIncludeNonnegLinearMap_natCast, coe_weightedX, MvPowerSeries.coeff_X,
      coe_twoSidedX, Pi.single_apply]
    rcases eq_or_ne k 1 with rfl | hk
    · simp
    · have hne : Finsupp.single (0 : Fin 1) k ≠ Finsupp.single 0 1 := by
        intro h1
        exact hk (by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h1)
      have hkne : (k : ℤ) ≠ 1 := by omega
      rw [ite_eq_right hne, ite_eq_right hkne]
  · have hne : n ≠ 1 := by omega
    rw [coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ (not_le.mp hn), coe_twoSidedX,
      Pi.single_eq_of_ne hne]

/-- `j_+` is multiplicative with respect to discrete additive convolution. -/
@[simp]
theorem twoSidedIncludeNonnegLinearMap_mul
    (f g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedIncludeNonnegLinearMap A (f * g) =
      twoSidedIncludeNonnegLinearMap A f * twoSidedIncludeNonnegLinearMap A g :=
  Subtype.ext <| twoSidedIncludeNonnegFun_mul (f : MvPowerSeries (Fin 1) A) g

/-- The one-sided inclusion `j_+` is injective. -/
theorem twoSidedIncludeNonnegLinearMap_injective :
    Function.Injective (twoSidedIncludeNonnegLinearMap A) := by
  intro f g hfg
  refine Subtype.ext (MvPowerSeries.ext fun ν ↦ ?_)
  rw [finupp_fin_one_eq_single ν, ← coe_twoSidedIncludeNonnegLinearMap_natCast,
    ← coe_twoSidedIncludeNonnegLinearMap_natCast, hfg]

/-- The nonpositive inclusion `j_-` is injective. -/
theorem twoSidedIncludeNonposLinearMap_injective :
    Function.Injective (twoSidedIncludeNonposLinearMap A) := by
  intro f g hfg
  exact twoSidedIncludeNonnegLinearMap_injective <|
    (twoSidedInvolutionLinearEquiv A A).injective (by simpa using hfg)

/-- The nonnegative-degree truncation `∑_{k=0}^∞ f_k ζ^k ∈ A⟨ζ⟩` of a two-sided restricted series
`f ∈ A⟨X, X⁻¹⟩`. -/
noncomputable def twoSidedPosPart (f : twoSidedRestrictedSubmodule A A) :
    weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight :=
  ⟨(fun ν ↦ (f : ℤ → A) (ν 0 : ℤ) : MvPowerSeries (Fin 1) A),
    mem_weightedRestrictedSubring.mpr <| isWeightedRestricted_one_weight_iff.mpr <|
      Tendsto.comp (mem_twoSidedRestrictedSubmodule.mp f.2) <|
        Function.Injective.tendsto_cofinite fun u v huv ↦
          Finsupp.ext fun i ↦ by fin_cases i; exact Int.ofNat.inj huv⟩

/-- Unfolding equation for `twoSidedPosPart`. -/
theorem twoSidedPosPart_def (f : twoSidedRestrictedSubmodule A A) :
    (twoSidedPosPart f : MvPowerSeries (Fin 1) A) = fun ν ↦ (f : ℤ → A) (ν 0 : ℤ) := (rfl)

/-- The shifted negative-degree truncation `∑_{k=0}^∞ f_{-(k+1)} η^k ∈ A⟨η⟩` of a two-sided
restricted series `f ∈ A⟨X, X⁻¹⟩`. -/
noncomputable def twoSidedNegShiftPart (f : twoSidedRestrictedSubmodule A A) :
    weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight :=
  ⟨(fun ν ↦ (f : ℤ → A) (-((ν 0 + 1 : ℕ) : ℤ)) : MvPowerSeries (Fin 1) A),
    mem_weightedRestrictedSubring.mpr <| isWeightedRestricted_one_weight_iff.mpr <|
      Tendsto.comp (mem_twoSidedRestrictedSubmodule.mp f.2) <|
        Function.Injective.tendsto_cofinite fun u v huv ↦ by
          have h0 : u 0 = v 0 := Nat.succ.inj (Int.ofNat.inj (neg_inj.mp huv))
          exact Finsupp.ext fun i ↦ by fin_cases i; exact h0⟩

/-- Unfolding equation for `twoSidedNegShiftPart`. -/
theorem twoSidedNegShiftPart_def (f : twoSidedRestrictedSubmodule A A) :
    (twoSidedNegShiftPart f : MvPowerSeries (Fin 1) A) =
      fun ν ↦ (f : ℤ → A) (-((ν 0 + 1 : ℕ) : ℤ)) := (rfl)

/-- The `ν`-th coefficient of `twoSidedPosPart f` is the `(ν 0)`-th coefficient of `f`. -/
@[simp]
theorem coeff_twoSidedPosPart (f : twoSidedRestrictedSubmodule A A) (ν : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff ν (twoSidedPosPart f : MvPowerSeries (Fin 1) A) =
      (f : ℤ → A) (ν 0 : ℤ) :=
  MvPowerSeries.coeff_apply _ ν

/-- The `ν`-th coefficient of `twoSidedNegShiftPart f` is the `-(ν 0 + 1)`-th coefficient of `f`. -/
@[simp]
theorem coeff_twoSidedNegShiftPart (f : twoSidedRestrictedSubmodule A A)
    (ν : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff ν (twoSidedNegShiftPart f : MvPowerSeries (Fin 1) A) =
      (f : ℤ → A) (-((ν 0 + 1 : ℕ) : ℤ)) :=
  MvPowerSeries.coeff_apply _ ν

variable (A) in
/-- The `A`-linear difference homomorphism `μ : A⟨ζ⟩ × A⟨η⟩ →ₗ[A] A⟨X, X⁻¹⟩` given by
`μ(g, h) = j_+(g) - j_-(h)`. -/
noncomputable def twoSidedDiffLinearMap :
    ((weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) ×
      weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) →ₗ[A]
      twoSidedRestrictedSubmodule A A :=
  (twoSidedIncludeNonnegLinearMap A).comp (LinearMap.fst A _ _) -
    (twoSidedIncludeNonposLinearMap A).comp (LinearMap.snd A _ _)

variable (A) in
/-- Unfolding equation for `twoSidedDiffLinearMap`. -/
theorem twoSidedDiffLinearMap_def :
    twoSidedDiffLinearMap A =
      (twoSidedIncludeNonnegLinearMap A).comp (LinearMap.fst A _ _) -
        (twoSidedIncludeNonposLinearMap A).comp (LinearMap.snd A _ _) := (rfl)

/-- Pointwise evaluation of `twoSidedDiffLinearMap A` on a pair `(g, h)`. -/
@[simp]
theorem twoSidedDiffLinearMap_apply
    (p : (weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) ×
      weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedDiffLinearMap A p =
      twoSidedIncludeNonnegLinearMap A p.1 - twoSidedIncludeNonposLinearMap A p.2 := (rfl)

/-- Every two-sided restricted series decomposes as `j_+(g) - j_-(h)` for one-sided restricted
series `g, h` over any nonarchimedean commutative ring `A` (without completeness or
separatedness). -/
theorem twoSidedDiffLinearMap_surjective :
    Function.Surjective (twoSidedDiffLinearMap A) := by
  intro f
  let hRaw : MvPowerSeries (Fin 1) A :=
    fun ν ↦ if ν 0 = 0 then 0 else -(f : ℤ → A) (-(ν 0 : ℤ))
  have hf0 : Tendsto (f : ℤ → A) cofinite (𝓝 0) := mem_twoSidedRestrictedSubmodule.mp f.2
  have hhRes : IsWeightedRestricted (fun _ : Fin 1 ↦ ({1} : Set A)) hRaw := by
    rw [isWeightedRestricted_one_weight_iff]
    have hinj : Function.Injective (fun ν : Fin 1 →₀ ℕ ↦ -(ν 0 : ℤ)) := fun u v huv ↦
      Finsupp.ext fun i ↦ by fin_cases i; exact Int.ofNat.inj (neg_inj.mp huv)
    have hcomp : ZeroAtFilter cofinite (fun ν : Fin 1 →₀ ℕ ↦ (f : ℤ → A) (-(ν 0 : ℤ))) :=
      Tendsto.comp hf0 hinj.tendsto_cofinite
    have hlim : ZeroAtFilter cofinite (fun ν : Fin 1 →₀ ℕ ↦ -(f : ℤ → A) (-(ν 0 : ℤ))) :=
      ZeroAtFilter.neg hcomp
    refine hlim.of_eventually_eq_or_eq_zero (.of_forall fun ν ↦ ?_)
    rw [MvPowerSeries.coeff_apply]
    by_cases h0 : ν 0 = 0
    · exact Or.inr (ite_eq_left h0)
    · exact Or.inl (ite_eq_right h0)
  let h : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight :=
    ⟨hRaw, mem_weightedRestrictedSubring.mpr hhRes⟩
  refine ⟨(twoSidedPosPart f, h), ?_⟩
  ext n
  rw [twoSidedDiffLinearMap_apply, Submodule.coe_sub, Pi.sub_apply,
    twoSidedIncludeNonposLinearMap_apply, coe_twoSidedInvolution_apply]
  cases n with
  | ofNat k =>
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Int.ofNat_eq_natCast, Nat.cast_zero, neg_zero,
        coe_twoSidedIncludeNonnegLinearMap_zero, coe_twoSidedIncludeNonnegLinearMap_zero,
        coeff_twoSidedPosPart]
      change (f : ℤ → A) 0 - MvPowerSeries.coeff 0 hRaw = (f : ℤ → A) 0
      rw [MvPowerSeries.coeff_apply]
      simp [hRaw]
    · have hneg : -((k : ℤ)) < 0 := by omega
      rw [Int.ofNat_eq_natCast, coe_twoSidedIncludeNonnegLinearMap_natCast,
        coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ hneg, sub_zero, coeff_twoSidedPosPart]
      simp
  | negSucc k =>
    have hlt : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    have hneg : -Int.negSucc k = ((k + 1 : ℕ) : ℤ) := by omega
    rw [coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ hlt, hneg,
      coe_twoSidedIncludeNonnegLinearMap_natCast, zero_sub]
    change -MvPowerSeries.coeff (Finsupp.single 0 (k + 1)) hRaw = (f : ℤ → A) (Int.negSucc k)
    rw [MvPowerSeries.coeff_apply]
    simp [hRaw, Int.negSucc_eq]

/-- Exactness of `0 → A → A⟨ζ⟩ × A⟨η⟩ → A⟨X, X⁻¹⟩ → 0` in the middle over any nonarchimedean
commutative ring `A` (without completeness or separatedness): `j_+(g) = j_-(h)` if and only if
`g` and `h` are the same constant series. -/
theorem exact_algebraMap_twoSidedDiffLinearMap :
    Function.Exact
      (algebraMap A
        ((weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) ×
          weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight))
      (twoSidedDiffLinearMap A) := fun p ↦ by
  constructor
  · intro hp
    rw [twoSidedDiffLinearMap_apply, sub_eq_zero] at hp
    let a : A := MvPowerSeries.coeff 0 (p.1 : MvPowerSeries (Fin 1) A)
    have hp0 := congrArg (fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) 0) hp
    simp only [twoSidedIncludeNonposLinearMap_apply, coe_twoSidedInvolution_apply, neg_zero,
      coe_twoSidedIncludeNonnegLinearMap_zero] at hp0
    have h0eq : MvPowerSeries.coeff 0 (p.2 : MvPowerSeries (Fin 1) A) = a := hp0.symm
    refine ⟨a, Prod.ext ?_ ?_⟩
    · refine Subtype.ext (MvPowerSeries.ext fun ν ↦ ?_)
      have hν := finupp_fin_one_eq_single ν
      change MvPowerSeries.coeff ν
        (algebraMap A (weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A))
          isWeightFamily_one_weight) a : MvPowerSeries (Fin 1) A) =
        MvPowerSeries.coeff ν (p.1 : MvPowerSeries (Fin 1) A)
      rw [algebraMap_weightedRestrictedSubring, coe_weightedC]
      rcases eq_or_ne (ν 0) 0 with h0 | hk
      · have hν0 : ν = 0 := by rw [hν, h0]; simp
        subst hν0
        simp [a]
      · have hνne : ν ≠ 0 := by intro h; exact hk (by simp [h])
        rw [MvPowerSeries.coeff_C, ite_eq_right hνne, hν,
          ← coe_twoSidedIncludeNonnegLinearMap_natCast, hp,
          twoSidedIncludeNonposLinearMap_apply, coe_twoSidedInvolution_apply,
          coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ (by omega : -((ν 0 : ℕ) : ℤ) < 0)]
    · refine Subtype.ext (MvPowerSeries.ext fun ν ↦ ?_)
      have hν := finupp_fin_one_eq_single ν
      change MvPowerSeries.coeff ν
        (algebraMap A (weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A))
          isWeightFamily_one_weight) a : MvPowerSeries (Fin 1) A) =
        MvPowerSeries.coeff ν (p.2 : MvPowerSeries (Fin 1) A)
      rw [algebraMap_weightedRestrictedSubring, coe_weightedC]
      rcases eq_or_ne (ν 0) 0 with h0 | hk
      · have hν0 : ν = 0 := by rw [hν, h0]; simp
        subst hν0
        simp [h0eq]
      · have hνne : ν ≠ 0 := by intro h; exact hk (by simp [h])
        have hpos : -((ν 0 : ℕ) : ℤ) < 0 := by omega
        have hp_neg := congrArg
          (fun f : twoSidedRestrictedSubmodule A A ↦ (f : ℤ → A) (-((ν 0 : ℕ) : ℤ))) hp
        rw [coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ hpos,
          twoSidedIncludeNonposLinearMap_apply, coe_twoSidedInvolution_apply, neg_neg,
          coe_twoSidedIncludeNonnegLinearMap_natCast] at hp_neg
        rw [MvPowerSeries.coeff_C, ite_eq_right hνne, hν, hp_neg.symm]
  · rintro ⟨a, rfl⟩
    rw [twoSidedDiffLinearMap_apply]
    change twoSidedIncludeNonnegLinearMap A (weightedC _ isWeightFamily_one_weight a) -
      twoSidedIncludeNonposLinearMap A (weightedC _ isWeightFamily_one_weight a) = 0
    rw [twoSidedIncludeNonnegLinearMap_weightedC, twoSidedIncludeNonposLinearMap_apply,
      twoSidedIncludeNonnegLinearMap_weightedC, twoSidedInvolution_twoSidedMonomial,
      neg_zero, sub_self]

end NonarchimedeanRow

section CompleteAlgHomEmbeddings

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]

/-- The injective `A`-algebra embedding `j_+ : A⟨ζ⟩ →ₐ[A] A⟨X, X⁻¹⟩` extending one-sided
restricted series by `0` in negative degrees and sending `ζ ↦ X`. -/
noncomputable def twoSidedIncludeNonneg :
    weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight →ₐ[A]
      twoSidedRestrictedSubmodule A A :=
  AlgHom.ofLinearMap (twoSidedIncludeNonnegLinearMap A)
    twoSidedIncludeNonnegLinearMap_one twoSidedIncludeNonnegLinearMap_mul

/-- Unfolding equation for `twoSidedIncludeNonneg`. -/
theorem twoSidedIncludeNonneg_def :
    twoSidedIncludeNonneg A =
      AlgHom.ofLinearMap (twoSidedIncludeNonnegLinearMap A)
        twoSidedIncludeNonnegLinearMap_one twoSidedIncludeNonnegLinearMap_mul := (rfl)

/-- The injective `A`-algebra embedding `j_- = σ ∘ j_+ : A⟨η⟩ →ₐ[A] A⟨X, X⁻¹⟩` sending `η ↦ X⁻¹`. -/
noncomputable def twoSidedIncludeNonpos :
    weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight →ₐ[A]
      twoSidedRestrictedSubmodule A A :=
  (twoSidedInvolutionAlgEquiv A).toAlgHom.comp (twoSidedIncludeNonneg A)

/-- Unfolding equation for `twoSidedIncludeNonpos`. -/
theorem twoSidedIncludeNonpos_def :
    twoSidedIncludeNonpos A =
      (twoSidedInvolutionAlgEquiv A).toAlgHom.comp (twoSidedIncludeNonneg A) := (rfl)

variable {A}

/-- The underlying `A`-linear map of `twoSidedIncludeNonneg A` is
`twoSidedIncludeNonnegLinearMap A`. -/
@[simp]
theorem twoSidedIncludeNonneg_toLinearMap :
    (twoSidedIncludeNonneg A).toLinearMap = twoSidedIncludeNonnegLinearMap A := (rfl)

/-- Pointwise evaluation of `twoSidedIncludeNonneg A` coincides with
`twoSidedIncludeNonnegLinearMap A`. -/
@[simp]
theorem twoSidedIncludeNonneg_apply
    (g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedIncludeNonneg A g = twoSidedIncludeNonnegLinearMap A g := (rfl)

/-- The underlying `A`-linear map of `twoSidedIncludeNonpos A` is
`twoSidedIncludeNonposLinearMap A`. -/
@[simp]
theorem twoSidedIncludeNonpos_toLinearMap :
    (twoSidedIncludeNonpos A).toLinearMap = twoSidedIncludeNonposLinearMap A := by
  ext h n
  simp [twoSidedIncludeNonpos_def]

/-- Pointwise evaluation of `twoSidedIncludeNonpos A` as `σ(j_+(h))`. -/
@[simp]
theorem twoSidedIncludeNonpos_apply
    (h : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedIncludeNonpos A h =
      twoSidedInvolutionAlgEquiv A (twoSidedIncludeNonneg A h) := (rfl)

/-- The algebra embedding `j_+` maps the indeterminate `ζ` (`weightedX 0`) to `X`. -/
theorem twoSidedIncludeNonneg_weightedX :
    twoSidedIncludeNonneg A (weightedX _ isWeightFamily_one_weight 0) = twoSidedX A :=
  twoSidedIncludeNonnegLinearMap_weightedX

/-- The algebra embedding `j_-` maps the indeterminate `η` (`weightedX 0`) to `X⁻¹`. -/
theorem twoSidedIncludeNonpos_weightedX :
    twoSidedIncludeNonpos A (weightedX _ isWeightFamily_one_weight 0) = twoSidedXInv A := by
  rw [twoSidedIncludeNonpos_apply, twoSidedIncludeNonneg_weightedX,
    twoSidedInvolutionAlgEquiv_twoSidedX]

/-- The `A`-algebra embedding `j_+` is injective. -/
theorem twoSidedIncludeNonneg_injective :
    Function.Injective (twoSidedIncludeNonneg A) :=
  twoSidedIncludeNonnegLinearMap_injective

/-- The `A`-algebra embedding `j_-` is injective. -/
theorem twoSidedIncludeNonpos_injective :
    Function.Injective (twoSidedIncludeNonpos A) :=
  (twoSidedInvolutionAlgEquiv A).injective.comp twoSidedIncludeNonneg_injective

end CompleteAlgHomEmbeddings

end OneSidedEmbeddingsAndExactRow

end TauCeti.Huber

end
