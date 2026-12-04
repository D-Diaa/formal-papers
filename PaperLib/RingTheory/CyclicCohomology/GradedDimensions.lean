module

public import PaperLib.RingTheory.CyclicCohomology.GradedComplex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Graded Dimensions of Hochschild and Cyclic Homology

For a nonnegatively graded associative algebra `R = ⨁_{d ≥ 0} 𝒜 d` over a field `k` of
characteristic `0`, Rinehart's Euler contraction `α_n : C_{n+1}(R) → C_n(R)` from
`PaperLib.RingTheory.CyclicCohomology.GradedComplex` induces a splitting
`rinehartSplit : HH_{n+1}(R)_w → HC_n(R)_w` in every positive weight `w ≠ 0`, satisfying
`rinehartSplit ∘ B_{n,w} = id`.

Consequently, for every positive weight `w ≠ 0` and every `n : ℕ`, Connes' sequence splits into
exact short exact sequences
`0 → HC_n(R)_w -B→ HH_{n+1}(R)_w -I→ HC_{n+1}(R)_w → 0`.
When every homogeneous component `𝒜 d` is finite-dimensional over `k`, each weight space
`C_n(R)_w`, `HH_n(R)_w`, and `HC_n(R)_w` is finite-dimensional, yielding the exact graded
dimension formulas of Goodwillie, Loday, and Weibel:
* `dim HH_0(R)_w = dim HC_0(R)_w` for all `w`,
* `dim HH_{n+1}(R)_w = dim HC_{n+1}(R)_w + dim HC_n(R)_w` for all `w ≠ 0`,
* `dim HC_n(R)_w = (-1)^n ∑_{i=0}^n (-1)^i dim HH_i(R)_w` for all `w ≠ 0`,
* `∑_{n ≥ 0} (dim HH_n(R)_w) T^n = (1 + T) ∑_{n ≥ 0} (dim HC_n(R)_w) T^n` in `ℤ⟦T⟧` for `w ≠ 0`.

## Main declarations

* `GradedDimensions.hochschildWeightHomologyZeroEquivCyclic`,
  `GradedDimensions.hochschildWeightHomology.toCyclic_one_surjective`,
  `GradedDimensions.hochschildWeightHomology.toCyclic_comp_connesB`: low-degree and general
  weight-`w` properties of `I_{n,w}` and `B_{n,w}`.
* `GradedDimensions.rinehartAlpha_mem_cyclicWeightCycles`, `GradedDimensions.rinehartSplit`,
  `GradedDimensions.rinehartSplit_mk`, `GradedDimensions.rinehartSplit_comp_connesB`,
  `GradedDimensions.cyclicWeightHomology.connesB_injective`,
  `GradedDimensions.cyclicWeightHomology.exact_connesB_toCyclic`,
  `GradedDimensions.hochschildWeightHomology.toCyclic_succ_surjective`: split SBI sequence in
  positive weight over a characteristic-`0` field.
* `GradedDimensions.instModuleFiniteHochschildWeightSubmodule`,
  `GradedDimensions.instModuleFiniteHochschildWeightHomology`,
  `GradedDimensions.instModuleFiniteCyclicWeightHomology`: finite-dimensionality of weight-`w`
  spaces.
* `GradedDimensions.finrank_hochschildWeightHomology_zero_eq`,
  `GradedDimensions.finrank_hochschildWeightHomology_succ_eq`,
  `GradedDimensions.finrank_cyclicWeightHomology_eq_alternating_sum`,
  `GradedDimensions.hochschildWeightSeries`, `GradedDimensions.cyclicWeightSeries`,
  `GradedDimensions.hochschildWeightSeries_eq_one_add_X_mul_cyclicWeightSeries`: exact graded
  dimensions and formal power series identity.
* `GradedDimensions.hochschildWeightSubmoduleZeroEquiv`,
  `GradedDimensions.hochschildWeightHomologyZeroEquivGrade`, and concrete `ℚ[X]` witnesses
  (`GradedDimensions.finrank_hochschildWeightHomology_zero_mvPolynomial_one`,
  `GradedDimensions.finrank_cyclicWeightHomology_zero_mvPolynomial_one`,
  `GradedDimensions.finrank_hochschildWeightHomology_one_mvPolynomial_one`).
-/

public section

noncomputable section

namespace GradedDimensions

open PiTensorProduct TauCeti

/-! ### Section 1: Low-degree and composition properties in weight `w` -/

section WeightLowDegree

variable (k R : Type*) [CommRing k] [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R)
  [GradedAlgebra 𝒜]

/-- In degree `0`, `I_{0,w} : HH_0(R)_w ≃ₗ[k] HC_0(R)_w` is an isomorphism for every weight `w`. -/
def hochschildWeightHomologyZeroEquivCyclic (w : ℕ) :
    hochschildWeightHomology k R 𝒜 0 w ≃ₗ[k] cyclicWeightHomology k R 𝒜 0 w :=
  LinearEquiv.ofBijective (hochschildWeightHomology.toCyclic k R 𝒜 0 w) <| by
    constructor
    · intro h₁ h₂ heq
      obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := hochschildWeightHomology.mk_surjective k R 𝒜 0 w h₁
      obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := hochschildWeightHomology.mk_surjective k R 𝒜 0 w h₂
      rw [← sub_eq_zero] at heq ⊢
      have hsub : hochschildWeightHomology.mk ⟨x₁, hx₁⟩ - hochschildWeightHomology.mk ⟨x₂, hx₂⟩ =
          hochschildWeightHomology.mk
            ⟨x₁ - x₂, by rw [hochschildWeightCycles_zero]; exact Submodule.mem_top⟩ :=
        hochschildWeightHomology.mk_sub ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      rw [← map_sub, hsub, hochschildWeightHomology.toCyclic_mk,
        cyclicWeightHomology.mk_eq_zero_iff] at heq
      rw [hsub]
      obtain ⟨q, hq⟩ := heq
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [cyclicWeightBoundary_mk, Submodule.Quotient.eq, cyclicWeightRelSubmodule_zero,
        Submodule.mem_bot, sub_eq_zero] at hq
      exact (hochschildWeightHomology.mk_eq_zero_iff _).2 ⟨y, hq⟩
    · intro c
      obtain ⟨⟨q, _⟩, rfl⟩ := cyclicWeightHomology.mk_surjective k R 𝒜 0 w c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨hochschildWeightHomology.mk
          ⟨x, by rw [hochschildWeightCycles_zero]; exact Submodule.mem_top⟩,
        hochschildWeightHomology.toCyclic_mk k R 𝒜 _⟩

/-- Underlying map of `hochschildWeightHomologyZeroEquivCyclic`. -/
@[simp]
theorem hochschildWeightHomologyZeroEquivCyclic_apply (w : ℕ)
    (h : hochschildWeightHomology k R 𝒜 0 w) :
    hochschildWeightHomologyZeroEquivCyclic k R 𝒜 w h =
      hochschildWeightHomology.toCyclic k R 𝒜 0 w h := (rfl)

/-- Evaluation of `(hochschildWeightHomologyZeroEquivCyclic k R 𝒜 w).symm` on a represented
cyclic `0`-cycle. -/
@[simp]
theorem hochschildWeightHomologyZeroEquivCyclic_symm_mk (w : ℕ)
    (x : hochschildWeightSubmodule k R 𝒜 0 w) :
    (hochschildWeightHomologyZeroEquivCyclic k R 𝒜 w).symm
        (cyclicWeightHomology.mk
          ⟨Submodule.Quotient.mk x,
            by rw [cyclicWeightCycles_zero]; exact Submodule.mem_top⟩) =
      hochschildWeightHomology.mk
        ⟨x, by rw [hochschildWeightCycles_zero]; exact Submodule.mem_top⟩ := by
  apply (hochschildWeightHomologyZeroEquivCyclic k R 𝒜 w).injective
  rw [LinearEquiv.apply_symm_apply, hochschildWeightHomologyZeroEquivCyclic_apply,
    hochschildWeightHomology.toCyclic_mk]

/-- In degree `1`, `I_{1,w} : HH_1(R)_w → HC_1(R)_w` is surjective for every weight `w`. -/
theorem hochschildWeightHomology.toCyclic_one_surjective (w : ℕ) :
    Function.Surjective (hochschildWeightHomology.toCyclic k R 𝒜 1 w) := by
  intro c
  obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicWeightHomology.mk_surjective k R 𝒜 1 w c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [cyclicWeightCycles_succ, LinearMap.mem_ker, cyclicWeightBoundary_mk,
    Submodule.Quotient.mk_eq_zero, cyclicWeightRelSubmodule_zero, Submodule.mem_bot] at hq
  exact ⟨hochschildWeightHomology.mk
      ⟨x, by rw [hochschildWeightCycles_succ, LinearMap.mem_ker]; exact hq⟩,
    hochschildWeightHomology.toCyclic_mk k R 𝒜 _⟩

/-- In every weight `w`, `I_{n+1,w} ∘ B_{n,w} = 0`. -/
theorem hochschildWeightHomology.toCyclic_comp_connesB (n w : ℕ) :
    hochschildWeightHomology.toCyclic k R 𝒜 (n + 1) w ∘ₗ
        cyclicWeightHomology.connesB k R 𝒜 n w = 0 := by
  apply LinearMap.ext; intro c
  obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicWeightHomology.mk_surjective k R 𝒜 n w c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.comp_apply, cyclicWeightHomology.connesB_mk, hochschildWeightHomology.toCyclic_mk,
    LinearMap.zero_apply, cyclicWeightHomology.mk_eq_zero_iff]
  refine ⟨0, ?_⟩
  rw [map_zero, eq_comm, Submodule.Quotient.mk_eq_zero, mem_cyclicWeightRelSubmodule_iff]
  refine ⟨⟨barChainContraction k R n (cyclicChainNorm k R n x.1),
    barChainContraction_mem_hochschildWeightSubmodule k R 𝒜
      (cyclicChainNorm_mem_hochschildWeightSubmodule k R 𝒜 x.2)⟩, ?_⟩
  rw [cyclicWeightChainConnesB_mk, connesChainB_def]; rfl

/-- Rinehart's contraction `α_n` sends every weight-`w` Hochschild `(n + 1)`-cycle to a
weight-`w` cyclic `n`-cycle. -/
theorem rinehartAlpha_mem_cyclicWeightCycles (n w : ℕ)
    (z : hochschildWeightCycles k R 𝒜 (n + 1) w) :
    (Submodule.Quotient.mk
        ⟨rinehartAlpha k R 𝒜 n z.1.1,
          rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜 z.1.2⟩ :
      cyclicWeightChains k R 𝒜 n w) ∈ cyclicWeightCycles k R 𝒜 n w := by
  cases n with
  | zero =>
    rw [cyclicWeightCycles_zero]
    exact Submodule.mem_top
  | succ m =>
    rw [cyclicWeightCycles_succ, LinearMap.mem_ker, cyclicWeightBoundary_mk,
      Submodule.Quotient.mk_eq_zero]
    let v := z.1
    have hz : v ∈ hochschildWeightCycles k R 𝒜 (m + 1 + 1) w := z.2
    rw [hochschildWeightCycles_succ, LinearMap.mem_ker] at hz
    have hanti := LinearMap.congr_fun
      (rinehartAlpha_comp_hochschildBoundary_add k R 𝒜 m) v.1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
    have hbz : hochschildBoundary k R (m + 1) v.1 = 0 := by
      rw [← hochschildWeightBoundary_apply k R 𝒜 (m + 1) w v, hz]; rfl
    rw [hbz, map_zero, zero_add] at hanti
    have h0 : hochschildWeightBoundary k R 𝒜 m w
        ⟨rinehartAlpha k R 𝒜 (m + 1) v.1,
          rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜 v.2⟩ = 0 := by
      apply Subtype.ext; rw [hochschildWeightBoundary_apply]; exact hanti
    rw [h0]
    exact zero_mem _

end WeightLowDegree

/-! ### Section 2: Split SBI short exact sequence in positive weight (characteristic `0`) -/

section RinehartSplitDef

variable (k R : Type*) [Field k] [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

/-- Rinehart's splitting `HH_{n+1}(R)_w →ₗ[k] HC_n(R)_w`, descending `x ↦ (w : k)⁻¹ • α_n(x)`
(which totalizes to `0` when `(w : k) = 0`). Over a field of characteristic `0` and positive
weight `w ≠ 0`, it satisfies `rinehartSplit ∘ B_{n,w} = id` (see `rinehartSplit_comp_connesB`). -/
def rinehartSplit (n w : ℕ) :
    hochschildWeightHomology k R 𝒜 (n + 1) w →ₗ[k] cyclicWeightHomology k R 𝒜 n w :=
  hochschildWeightHomology.desc
    (((w : k)⁻¹) • ((cyclicWeightBoundaries k R 𝒜 n w).mkQ ∘ₗ
      (((cyclicWeightRelSubmodule k R 𝒜 n w).mkQ ∘ₗ
        ((rinehartAlpha k R 𝒜 n).restrict fun _ hx ↦
          rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜 hx) ∘ₗ
        (hochschildWeightCycles k R 𝒜 (n + 1) w).subtype).codRestrict
        (cyclicWeightCycles k R 𝒜 n w) fun z ↦
          rinehartAlpha_mem_cyclicWeightCycles k R 𝒜 n w z)))
    fun y ↦ by
      rw [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine Submodule.smul_mem _ _ ((mem_cyclicWeightBoundaries_iff k R 𝒜).2
        ⟨-Submodule.Quotient.mk ⟨rinehartAlpha k R 𝒜 (n + 1) y.1,
          rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜 y.2⟩, ?_⟩)
      simp only [map_neg, cyclicWeightBoundary_mk, ← Submodule.Quotient.mk_neg]
      congr 1; apply Subtype.ext
      rw [Submodule.coe_neg, hochschildWeightBoundary_apply]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.restrict_apply,
        hochschildWeightBoundary_apply]
      have hanti := LinearMap.congr_fun (rinehartAlpha_comp_hochschildBoundary_add k R 𝒜 n) y.1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
      exact neg_eq_of_add_eq_zero_left hanti

/-- Explicit evaluation of `rinehartSplit` on a weight-`w` Hochschild `(n + 1)`-cycle:
`rinehartSplit([z]) = (w : k)⁻¹ • [α_n(z)̄]`. -/
@[simp]
theorem rinehartSplit_mk (n w : ℕ) (z : hochschildWeightCycles k R 𝒜 (n + 1) w) :
    rinehartSplit k R 𝒜 n w (hochschildWeightHomology.mk z) =
      (w : k)⁻¹ • cyclicWeightHomology.mk
        ⟨Submodule.Quotient.mk
            ⟨rinehartAlpha k R 𝒜 n z.1.1,
              rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜 z.1.2⟩,
          rinehartAlpha_mem_cyclicWeightCycles k R 𝒜 n w z⟩ := by
  rw [rinehartSplit, hochschildWeightHomology.desc_mk]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
    ← cyclicWeightHomology.mk_def]
  rfl

end RinehartSplitDef

section PositiveWeightSplit

variable (k R : Type*) [Field k] [CharZero k] [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R)

/-- Over a field of characteristic `0`, `im((1 - t_n)|_{C_n(R)_w}) = ker(N_n|_{C_n(R)_w})`. -/
theorem mem_cyclicWeightRelSubmodule_iff_cyclicChainNorm_eq_zero {n w : ℕ}
    {x : hochschildWeightSubmodule k R 𝒜 n w} :
    x ∈ cyclicWeightRelSubmodule k R 𝒜 n w ↔ cyclicChainNorm k R n x.1 = 0 := by
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := (mem_cyclicWeightRelSubmodule_iff k R 𝒜).1 hx
    rw [← hu]
    exact LinearMap.congr_fun (cyclicChainNorm_mul_one_sub_cyclicChainOperator k R n) u.1
  · intro hNx
    have hsplit := LinearMap.congr_fun
      (one_sub_cyclicChainOperator_mul_unnormalizedCyclicChainRowHomotopy k R n) x.1
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      hNx, sub_zero] at hsplit
    refine (mem_cyclicWeightRelSubmodule_iff k R 𝒜).2
      ⟨⟨((n + 1 : k)⁻¹) • unnormalizedCyclicChainRowHomotopy k R n x.1,
        Submodule.smul_mem _ _
          (unnormalizedCyclicChainRowHomotopy_mem_hochschildWeightSubmodule k R 𝒜 x.2)⟩, ?_⟩
    rw [map_smul, LinearMap.sub_apply, one_apply_eq_self, hsplit, smul_smul,
      inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), one_smul]

variable [GradedAlgebra 𝒜]

/-- Left-inverse property: for every positive weight `w ≠ 0`, `rinehartSplit ∘ B_{n,w} = id`. -/
theorem rinehartSplit_comp_connesB (n : ℕ) {w : ℕ} (hw : w ≠ 0) :
    rinehartSplit k R 𝒜 n w ∘ₗ cyclicWeightHomology.connesB k R 𝒜 n w = LinearMap.id := by
  apply LinearMap.ext; intro c
  obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicWeightHomology.mk_surjective k R 𝒜 n w c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.comp_apply, LinearMap.id_apply, cyclicWeightHomology.connesB_mk, rinehartSplit_mk]
  have hw0 : (w : k) ≠ 0 := Nat.cast_ne_zero.mpr hw
  have hcyc : (⟨Submodule.Quotient.mk
      ⟨rinehartAlpha k R 𝒜 n (cyclicWeightChainConnesB k R 𝒜 n w (Submodule.Quotient.mk x)).1,
        rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜
          (cyclicWeightChainConnesB k R 𝒜 n w (Submodule.Quotient.mk x)).2⟩,
      rinehartAlpha_mem_cyclicWeightCycles k R 𝒜 n w
        ⟨cyclicWeightChainConnesB k R 𝒜 n w (Submodule.Quotient.mk x),
          cyclicWeightChainConnesB_mem_cycles k R 𝒜 n w ⟨Submodule.Quotient.mk x, hq⟩⟩⟩ :
      cyclicWeightCycles k R 𝒜 n w) =
      (w : k) • (⟨Submodule.Quotient.mk x, hq⟩ : cyclicWeightCycles k R 𝒜 n w) := by
    apply Subtype.ext
    rw [SetLike.val_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have hsub : (⟨rinehartAlpha k R 𝒜 n
        (cyclicWeightChainConnesB k R 𝒜 n w (Submodule.Quotient.mk x)).1,
        rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜
          (cyclicWeightChainConnesB k R 𝒜 n w (Submodule.Quotient.mk x)).2⟩ :
        hochschildWeightSubmodule k R 𝒜 n w) =
        ⟨rinehartAlpha k R 𝒜 n (connesChainB k R n x.1),
          rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜
            (connesChainB_mem_hochschildWeightSubmodule k R 𝒜 x.2)⟩ :=
      Subtype.ext (by dsimp only; rw [cyclicWeightChainConnesB_mk])
    rw [hsub]
    exact rinehartAlpha_connesChainB_sub_smul_mem k R 𝒜 x
  rw [hcyc, cyclicWeightHomology.mk_smul, smul_smul, inv_mul_cancel₀ hw0, one_smul]

/-- For every positive weight `w ≠ 0` and degree `n`, Connes' operator
`B_{n,w} : HC_n(R)_w → HH_{n+1}(R)_w` is injective. -/
theorem cyclicWeightHomology.connesB_injective (n : ℕ) {w : ℕ} (hw : w ≠ 0) :
    Function.Injective (cyclicWeightHomology.connesB k R 𝒜 n w) :=
  Function.LeftInverse.injective fun c ↦
    LinearMap.congr_fun (rinehartSplit_comp_connesB k R 𝒜 n hw) c

/-- In every weight `w` and degree `n`, Connes' sequence is exact at `HH_{n+1}(R)_w`:
`im(B_{n,w}) = ker(I_{n+1,w})`. -/
theorem cyclicWeightHomology.exact_connesB_toCyclic (n w : ℕ) :
    LinearMap.range (cyclicWeightHomology.connesB k R 𝒜 n w) =
      LinearMap.ker (hochschildWeightHomology.toCyclic k R 𝒜 (n + 1) w) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact LinearMap.congr_fun (hochschildWeightHomology.toCyclic_comp_connesB k R 𝒜 n w) c
  · intro h hh
    obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildWeightHomology.mk_surjective k R 𝒜 (n + 1) w h
    rw [LinearMap.mem_ker, hochschildWeightHomology.toCyclic_mk,
      cyclicWeightHomology.mk_eq_zero_iff] at hh
    obtain ⟨q, hq⟩ := hh
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [cyclicWeightBoundary_mk, Submodule.Quotient.eq] at hq
    obtain ⟨u, hu⟩ := (mem_cyclicWeightRelSubmodule_iff k R 𝒜).1 hq
    have hbz : hochschildBoundary k R n z.1 = 0 := by
      rw [hochschildWeightCycles_succ, LinearMap.mem_ker] at hz
      rw [← hochschildWeightBoundary_apply k R 𝒜 n w z, hz]; rfl
    have hbu : hochschildBoundary k R n ((1 - cyclicChainOperator k R (n + 1)) u.1) = 0 := by
      have hbb := LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary k R n) y.1
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
      rw [hu, Submodule.coe_sub, map_sub, hochschildWeightBoundary_apply, hbb, hbz, sub_self]
    let _ : Invertible (n + 1 : k) := invertibleOfNonzero (Nat.cast_add_one_ne_zero n)
    let x : hochschildWeightSubmodule k R 𝒜 n w :=
      ⟨⅟(n + 1 : k) • barBoundary k R n u.1,
        Submodule.smul_mem _ _ (barBoundary_mem_hochschildWeightSubmodule k R 𝒜 u.2)⟩
    have ⟨hNx, hdiff⟩ := connesChainB_sub_eq_hochschildBoundary_of_apply_one_sub k R u.1 hbu
    have hxcyc : (Submodule.Quotient.mk x : cyclicWeightChains k R 𝒜 n w) ∈
        cyclicWeightCycles k R 𝒜 n w := by
      cases n with
      | zero => rw [cyclicWeightCycles_zero]; exact Submodule.mem_top
      | succ m =>
        rw [cyclicWeightCycles_succ, LinearMap.mem_ker, cyclicWeightBoundary_mk,
          Submodule.Quotient.mk_eq_zero,
          mem_cyclicWeightRelSubmodule_iff_cyclicChainNorm_eq_zero]
        have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary k R m) x.1
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hNx] at hcomm
        rw [hochschildWeightBoundary_apply, hcomm]
        exact LinearMap.congr_fun (barBoundary_comp_barBoundary k R m) u.1
    refine ⟨cyclicWeightHomology.mk ⟨Submodule.Quotient.mk (-x),
      (cyclicWeightCycles k R 𝒜 n w).neg_mem hxcyc⟩, ?_⟩
    rw [cyclicWeightHomology.connesB_mk, ← sub_eq_zero, hochschildWeightHomology.mk_sub,
      hochschildWeightHomology.mk_eq_zero_iff]
    let corr : hochschildWeightSubmodule k R 𝒜 (n + 2) w :=
      ⟨(1 - cyclicChainOperator k R (n + 2)) (barChainContraction k R (n + 1) u.1),
        sub_mem (barChainContraction_mem_hochschildWeightSubmodule k R 𝒜 u.2)
          (cyclicChainOperator_mem_hochschildWeightSubmodule k R 𝒜
            (barChainContraction_mem_hochschildWeightSubmodule k R 𝒜 u.2))⟩
    refine ⟨-(y - corr), ?_⟩
    apply Subtype.ext
    simp only [corr, Submodule.coe_sub, Submodule.coe_neg, map_neg, map_sub,
      hochschildWeightBoundary_apply, cyclicWeightChainConnesB_mk]
    rw [← hdiff, hu, Submodule.coe_sub, hochschildWeightBoundary_apply]
    abel

/-- For every positive weight `w ≠ 0` and every `n`, `I_{n+1,w} : HH_{n+1}(R)_w → HC_{n+1}(R)_w`
is surjective. -/
theorem hochschildWeightHomology.toCyclic_succ_surjective (n : ℕ) {w : ℕ} (hw : w ≠ 0) :
    Function.Surjective (hochschildWeightHomology.toCyclic k R 𝒜 (n + 1) w) := by
  cases n with
  | zero => exact hochschildWeightHomology.toCyclic_one_surjective k R 𝒜 w
  | succ m =>
    intro c
    obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicWeightHomology.mk_surjective k R 𝒜 (m + 2) w c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hbz : hochschildWeightBoundary k R 𝒜 (m + 1) w z ∈
        cyclicWeightRelSubmodule k R 𝒜 (m + 1) w := by
      rw [cyclicWeightCycles_succ, LinearMap.mem_ker, cyclicWeightBoundary_mk,
        Submodule.Quotient.mk_eq_zero] at hq
      exact hq
    obtain ⟨u, hu⟩ := (mem_cyclicWeightRelSubmodule_iff k R 𝒜).1 hbz
    have hbu : hochschildBoundary k R m ((1 - cyclicChainOperator k R (m + 1)) u.1) = 0 := by
      rw [hu, hochschildWeightBoundary_apply]
      exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary k R m) z.1
    let _ : Invertible (m + 1 : k) := invertibleOfNonzero (Nat.cast_add_one_ne_zero m)
    let x : hochschildWeightSubmodule k R 𝒜 m w :=
      ⟨⅟(m + 1 : k) • barBoundary k R m u.1,
        Submodule.smul_mem _ _ (barBoundary_mem_hochschildWeightSubmodule k R 𝒜 u.2)⟩
    have ⟨hNx, hdiff⟩ := connesChainB_sub_eq_hochschildBoundary_of_apply_one_sub k R u.1 hbu
    have hxcyc : (Submodule.Quotient.mk x : cyclicWeightChains k R 𝒜 m w) ∈
        cyclicWeightCycles k R 𝒜 m w := by
      cases m with
      | zero => rw [cyclicWeightCycles_zero]; exact Submodule.mem_top
      | succ p =>
        rw [cyclicWeightCycles_succ, LinearMap.mem_ker, cyclicWeightBoundary_mk,
          Submodule.Quotient.mk_eq_zero,
          mem_cyclicWeightRelSubmodule_iff_cyclicChainNorm_eq_zero]
        have hcomm := LinearMap.congr_fun (cyclicChainNorm_comp_hochschildBoundary k R p) x.1
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hNx] at hcomm
        rw [hochschildWeightBoundary_apply, hcomm]
        exact LinearMap.congr_fun (barBoundary_comp_barBoundary k R p) u.1
    let corr : hochschildWeightSubmodule k R 𝒜 (m + 2) w :=
      ⟨(1 - cyclicChainOperator k R (m + 2)) (barChainContraction k R (m + 1) u.1),
        sub_mem (barChainContraction_mem_hochschildWeightSubmodule k R 𝒜 u.2)
          (cyclicChainOperator_mem_hochschildWeightSubmodule k R 𝒜
            (barChainContraction_mem_hochschildWeightSubmodule k R 𝒜 u.2))⟩
    have hBx0 : cyclicWeightHomology.connesB k R 𝒜 m w
        (cyclicWeightHomology.mk ⟨Submodule.Quotient.mk x, hxcyc⟩) = 0 := by
      rw [cyclicWeightHomology.connesB_mk, hochschildWeightHomology.mk_eq_zero_iff]
      refine ⟨z - corr, ?_⟩
      apply Subtype.ext
      rw [hochschildWeightBoundary_apply, Submodule.coe_sub, map_sub,
        cyclicWeightChainConnesB_mk, ← hdiff, hu, hochschildWeightBoundary_apply]
      abel
    have hx0 : cyclicWeightHomology.mk ⟨Submodule.Quotient.mk x, hxcyc⟩ = 0 :=
      cyclicWeightHomology.connesB_injective k R 𝒜 m hw (by rw [hBx0, map_zero])
    obtain ⟨qp, hqp⟩ := (cyclicWeightHomology.mk_eq_zero_iff _).1 hx0
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ qp
    rw [cyclicWeightBoundary_mk, Submodule.Quotient.eq] at hqp
    obtain ⟨r, hr⟩ := (mem_cyclicWeightRelSubmodule_iff k R 𝒜).1 hqp
    have hx_eq : x.1 = hochschildBoundary k R m p.1 - (1 - cyclicChainOperator k R m) r.1 := by
      rw [hr, Submodule.coe_sub, hochschildWeightBoundary_apply]; abel
    let Bp : hochschildWeightSubmodule k R 𝒜 (m + 2) w :=
      ⟨connesChainB k R (m + 1) p.1, connesChainB_mem_hochschildWeightSubmodule k R 𝒜 p.2⟩
    let z' : hochschildWeightSubmodule k R 𝒜 (m + 2) w := z + Bp - corr
    have hz'_cyc : z' ∈ hochschildWeightCycles k R 𝒜 (m + 2) w := by
      rw [hochschildWeightCycles_succ, LinearMap.mem_ker]
      apply Subtype.ext
      simp only [hochschildWeightBoundary_apply, z', Bp, corr, Submodule.coe_sub, Submodule.coe_add,
        map_sub, map_add, ZeroMemClass.coe_zero]
      have hanti := LinearMap.congr_fun (connesChainB_comp_hochschildBoundary_add k R m) p.1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
      have hbBp : hochschildBoundary k R (m + 1) (connesChainB k R (m + 1) p.1) =
          -connesChainB k R m (hochschildBoundary k R m p.1) := eq_neg_of_add_eq_zero_right hanti
      have hBx : connesChainB k R m x.1 = connesChainB k R m (hochschildBoundary k R m p.1) := by
        have h0 := LinearMap.congr_fun (connesChainB_comp_one_sub_cyclicChainOperator k R m) r.1
        rw [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        rw [hx_eq, map_sub, h0, sub_zero]
      rw [hbBp, ← hBx, ← hdiff, hu, hochschildWeightBoundary_apply]
      abel
    refine ⟨hochschildWeightHomology.mk ⟨z', hz'_cyc⟩, ?_⟩
    rw [hochschildWeightHomology.toCyclic_mk]
    congr 1; apply Subtype.ext
    change Submodule.Quotient.mk z' = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq, mem_cyclicWeightRelSubmodule_iff]
    refine ⟨⟨barChainContraction k R (m + 1) (cyclicChainNorm k R (m + 1) p.1 - u.1),
      barChainContraction_mem_hochschildWeightSubmodule k R 𝒜
        (sub_mem (cyclicChainNorm_mem_hochschildWeightSubmodule k R 𝒜 p.2) u.2)⟩, ?_⟩
    simp only [z', Bp, corr, Submodule.coe_sub, Submodule.coe_add, map_sub]
    rw [connesChainB_def, LinearMap.comp_apply, LinearMap.comp_apply]
    abel

end PositiveWeightSplit

/-! ### Section 3: Finite-dimensionality, exact `finrank` formulas, and formal power series -/

section GradedDimensions

variable (k R : Type*) [Field k] [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R)

private theorem tprod_mem_span_piFinset {n : ℕ} [DecidableEq (hochschildChains k R n)]
    (S : Fin (n + 1) → Finset R) {r : Fin (n + 1) → R}
    (hr : ∀ i, r i ∈ Submodule.span k (S i : Set R)) :
    tprod k r ∈ Submodule.span k
      (((Fintype.piFinset S).image (fun a : Fin (n + 1) → R ↦ tprod k a) :
        Finset (hochschildChains k R n)) : Set (hochschildChains k R n)) := by
  let F : Finset (hochschildChains k R n) := (Fintype.piFinset S).image (fun a ↦ tprod k a)
  suffices h : ∀ m : ℕ, m ≤ n + 1 → ∀ r : Fin (n + 1) → R,
      (∀ i, r i ∈ Submodule.span k (S i : Set R)) →
      (∀ i : Fin (n + 1), m ≤ i.1 → r i ∈ S i) → tprod k r ∈ Submodule.span k (F : Set _) from
    h (n + 1) le_rfl r hr (fun i hi ↦ absurd hi (not_le_of_gt i.2))
  intro m
  induction m with
  | zero =>
    intro _ r _ hmem
    exact Submodule.subset_span (Finset.mem_coe.2 <|
      Finset.mem_image.2 ⟨r, Fintype.mem_piFinset.2 fun i ↦ hmem i (Nat.zero_le _), rfl⟩)
  | succ m ih =>
    intro hm r hr hmem
    let idx : Fin (n + 1) := ⟨m, by omega⟩
    have hupd : Function.update r idx (r idx) = r := Function.update_eq_self idx r
    rw [← hupd]
    refine Submodule.span_induction (p := fun x _ ↦
        tprod k (Function.update r idx x) ∈ Submodule.span k (F : Set _)) ?_ ?_ ?_ ?_ (hr idx)
    · intro x hx
      refine ih (by omega) (Function.update r idx x) (fun i ↦ ?_) (fun i hi ↦ ?_)
      · by_cases hEq : i = idx
        · subst hEq; rw [Function.update_self]; exact Submodule.subset_span hx
        · rw [Function.update_of_ne hEq]; exact hr i
      · by_cases hEq : i = idx
        · subst hEq; rw [Function.update_self]; exact Finset.mem_coe.1 hx
        · rw [Function.update_of_ne hEq]
          exact hmem i (by have : i.1 ≠ m := fun h ↦ hEq (Fin.ext h); omega)
    · rw [(tprod k : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ R) _).map_update_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [(tprod k : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ R) _).map_update_add]
      exact add_mem hx hy
    · intro c x _ hx
      rw [(tprod k : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ R) _).map_update_smul]
      exact Submodule.smul_mem _ c hx

/-- When every homogeneous component `𝒜 d` is finite-dimensional over `k`, the weight-`w` chain
space `C_n(R)_w` is finite-dimensional over `k`. -/
instance instModuleFiniteHochschildWeightSubmodule [∀ i, Module.Finite k (𝒜 i)] (n w : ℕ) :
    Module.Finite k (hochschildWeightSubmodule k R 𝒜 n w) := by
  classical
  have hfg : ∀ d : ℕ, ∃ S : Finset R, Submodule.span k (S : Set R) = 𝒜 d := fun d ↦
    Module.Finite.iff_fg.1 (inferInstance : Module.Finite k (𝒜 d))
  choose S hS using hfg
  let D : Finset (Fin (n + 1) → Fin (w + 1)) :=
    Finset.univ.filter fun d ↦ ∑ i : Fin (n + 1), (d i : ℕ) = w
  let T : Finset (hochschildChains k R n) :=
    D.biUnion fun d ↦ (Fintype.piFinset fun i ↦ S (d i)).image fun a ↦ tprod k a
  refine Module.Finite.iff_fg.2 ⟨T, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ hx
    simp only [Finset.mem_coe, T, Finset.mem_biUnion, Finset.mem_image,
      Fintype.mem_piFinset] at hx
    obtain ⟨d, hd, a, ha, rfl⟩ := hx
    rw [Finset.mem_filter] at hd
    exact tprod_mem_hochschildWeightSubmodule k R 𝒜 (d := fun i ↦ (d i : ℕ))
      (fun i ↦ by rw [← hS (d i)]; exact Submodule.subset_span (Finset.mem_coe.2 (ha i))) hd.2
  · rw [hochschildWeightSubmodule_def, Submodule.span_le]
    rintro _ ⟨r, d, hr, hd, rfl⟩
    let d' : Fin (n + 1) → Fin (w + 1) := fun i ↦
      ⟨d i, Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))⟩
    have hd' : d' ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩
    have hmem := tprod_mem_span_piFinset k R (fun i ↦ S (d' i)) (r := r)
      fun i ↦ by rw [hS (d' i)]; exact hr i
    refine Submodule.span_mono ?_ hmem
    intro x hx
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨d', hd', Finset.mem_coe.1 hx⟩)

variable [GradedAlgebra 𝒜]

/-- When every homogeneous component `𝒜 d` is finite-dimensional over `k`, `HH_n(R)_w` is
finite-dimensional over `k`. -/
instance instModuleFiniteHochschildWeightHomology [∀ i, Module.Finite k (𝒜 i)] (n w : ℕ) :
    Module.Finite k (hochschildWeightHomology k R 𝒜 n w) :=
  inferInstance

/-- When every homogeneous component `𝒜 d` is finite-dimensional over `k`, `HC_n(R)_w` is
finite-dimensional over `k`. -/
instance instModuleFiniteCyclicWeightHomology [∀ i, Module.Finite k (𝒜 i)] (n w : ℕ) :
    Module.Finite k (cyclicWeightHomology k R 𝒜 n w) :=
  inferInstance

/-- In degree `0`, `dim HH_0(R)_w = dim HC_0(R)_w` for every weight `w`. -/
theorem finrank_hochschildWeightHomology_zero_eq (w : ℕ) :
    Module.finrank k (hochschildWeightHomology k R 𝒜 0 w) =
      Module.finrank k (cyclicWeightHomology k R 𝒜 0 w) :=
  (hochschildWeightHomologyZeroEquivCyclic k R 𝒜 w).finrank_eq

/-- The weight-`w` Hochschild Poincaré series `∑_{n ≥ 0} (dim HH_n(R)_w) T^n ∈ ℤ⟦T⟧`. -/
def hochschildWeightSeries (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Module.finrank k (hochschildWeightHomology k R 𝒜 n w) : ℤ)

/-- Coefficient formula for `hochschildWeightSeries`. -/
@[simp]
theorem coeff_hochschildWeightSeries (w n : ℕ) :
    PowerSeries.coeff n (hochschildWeightSeries k R 𝒜 w) =
      (Module.finrank k (hochschildWeightHomology k R 𝒜 n w) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The weight-`w` cyclic Poincaré series `∑_{n ≥ 0} (dim HC_n(R)_w) T^n ∈ ℤ⟦T⟧`. -/
def cyclicWeightSeries (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Module.finrank k (cyclicWeightHomology k R 𝒜 n w) : ℤ)

/-- Coefficient formula for `cyclicWeightSeries`. -/
@[simp]
theorem coeff_cyclicWeightSeries (w n : ℕ) :
    PowerSeries.coeff n (cyclicWeightSeries k R 𝒜 w) =
      (Module.finrank k (cyclicWeightHomology k R 𝒜 n w) : ℤ) :=
  PowerSeries.coeff_mk n _

variable [CharZero k] [∀ i, Module.Finite k (𝒜 i)]

/-- Graded dimension recurrence in positive weight `w ≠ 0`:
`dim HH_{n+1}(R)_w = dim HC_{n+1}(R)_w + dim HC_n(R)_w`. -/
theorem finrank_hochschildWeightHomology_succ_eq (n : ℕ) {w : ℕ} (hw : w ≠ 0) :
    Module.finrank k (hochschildWeightHomology k R 𝒜 (n + 1) w) =
      Module.finrank k (cyclicWeightHomology k R 𝒜 (n + 1) w) +
        Module.finrank k (cyclicWeightHomology k R 𝒜 n w) := by
  let f := hochschildWeightHomology.toCyclic k R 𝒜 (n + 1) w
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq
        (f.quotKerEquivOfSurjective (hochschildWeightHomology.toCyclic_succ_surjective k R 𝒜 n hw)),
      ← cyclicWeightHomology.exact_connesB_toCyclic k R 𝒜 n w,
      LinearMap.finrank_range_of_inj (cyclicWeightHomology.connesB_injective k R 𝒜 n hw)] at h
  exact h.symm

/-- Exact alternating-sum formula for cyclic graded dimensions in positive weight `w ≠ 0`:
`dim HC_n(R)_w = (-1)^n ∑_{i=0}^n (-1)^i dim HH_i(R)_w`. -/
theorem finrank_cyclicWeightHomology_eq_alternating_sum (n : ℕ) {w : ℕ} (hw : w ≠ 0) :
    (Module.finrank k (cyclicWeightHomology k R 𝒜 n w) : ℤ) =
      (-1 : ℤ) ^ n * ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * (Module.finrank k (hochschildWeightHomology k R 𝒜 i w) : ℤ) := by
  induction n with
  | zero => simp [finrank_hochschildWeightHomology_zero_eq k R 𝒜 w]
  | succ n ih =>
    have hrec : (Module.finrank k (hochschildWeightHomology k R 𝒜 (n + 1) w) : ℤ) =
        (Module.finrank k (cyclicWeightHomology k R 𝒜 (n + 1) w) : ℤ) +
          (Module.finrank k (cyclicWeightHomology k R 𝒜 n w) : ℤ) := by
      exact_mod_cast finrank_hochschildWeightHomology_succ_eq k R 𝒜 n hw
    rw [Finset.sum_range_succ, mul_add, pow_succ, mul_assoc, mul_comm (-1 : ℤ), ← mul_assoc,
      ← pow_succ, ← ih]
    have hsq : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (Module.finrank k (cyclicWeightHomology k R 𝒜 (n + 1) w) : ℤ) =
          (Module.finrank k (hochschildWeightHomology k R 𝒜 (n + 1) w) : ℤ) -
            (Module.finrank k (cyclicWeightHomology k R 𝒜 n w) : ℤ) := by linarith
      _ = (-1 : ℤ) * (Module.finrank k (cyclicWeightHomology k R 𝒜 n w) : ℤ) +
            ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1)) *
              (Module.finrank k (hochschildWeightHomology k R 𝒜 (n + 1) w) : ℤ) := by
        rw [hsq]; ring
      _ = _ := by ring

/-- Formal power series identity in positive weight `w ≠ 0`:
`∑_{n ≥ 0} (dim HH_n(R)_w) T^n = (1 + T) ∑_{n ≥ 0} (dim HC_n(R)_w) T^n`. -/
theorem hochschildWeightSeries_eq_one_add_X_mul_cyclicWeightSeries {w : ℕ} (hw : w ≠ 0) :
    hochschildWeightSeries k R 𝒜 w = (1 + PowerSeries.X) * cyclicWeightSeries k R 𝒜 w := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_hochschildWeightSeries, coeff_cyclicWeightSeries]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, add_zero]
    exact_mod_cast finrank_hochschildWeightHomology_zero_eq k R 𝒜 w
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_cyclicWeightSeries]
    exact_mod_cast finrank_hochschildWeightHomology_succ_eq k R 𝒜 m hw

end GradedDimensions

/-! ### Section 4: Commutative degree-0 identification and polynomial witness -/

section Witnesses

/-- In degree `0`, the weight-`w` chain submodule `C_0(R)_w` is canonically isomorphic to `𝒜 w`. -/
def hochschildWeightSubmoduleZeroEquiv (k R : Type*) [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) (w : ℕ) :
    hochschildWeightSubmodule k R 𝒜 0 w ≃ₗ[k] 𝒜 w := by
  let e0 : hochschildChains k R 0 ≃ₗ[k] R := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  have hmem : ∀ x ∈ hochschildWeightSubmodule k R 𝒜 0 w, e0 x ∈ 𝒜 w := fun x hx ↦ by
    rw [hochschildWeightSubmodule_def] at hx
    refine Submodule.span_induction (p := fun y _ ↦ e0 y ∈ 𝒜 w) ?_
      (by rw [map_zero]; exact zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨r, d, hr, hd, rfl⟩
    have hdw : d 0 = w := by simpa [Fin.sum_univ_one] using hd
    simpa [e0, hdw] using hr 0
  have hmem_symm : ∀ y : 𝒜 w, e0.symm y.1 ∈ hochschildWeightSubmodule k R 𝒜 0 w := fun y ↦ by
    have hs : e0.symm y.1 = tprod k (fun _ : Fin 1 ↦ y.1) := by apply e0.injective; simp [e0]
    rw [hs]
    exact tprod_mem_hochschildWeightSubmodule k R 𝒜 (d := fun _ ↦ w) (fun _ ↦ y.2) (by simp)
  exact LinearEquiv.ofLinearMap
    ((e0.toLinearMap ∘ₗ (hochschildWeightSubmodule k R 𝒜 0 w).subtype).codRestrict (𝒜 w)
      fun x ↦ hmem x.1 x.2)
    ((e0.symm.toLinearMap ∘ₗ (𝒜 w).subtype).codRestrict (hochschildWeightSubmodule k R 𝒜 0 w)
      hmem_symm)
    (by apply LinearMap.ext; intro y; apply Subtype.ext; exact e0.apply_symm_apply y.1)
    (by apply LinearMap.ext; intro x; apply Subtype.ext; exact e0.symm_apply_apply x.1)

/-- Forward evaluation of `hochschildWeightSubmoduleZeroEquiv`. -/
@[simp]
theorem hochschildWeightSubmoduleZeroEquiv_apply (k R : Type*) [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) (w : ℕ) (x : hochschildWeightSubmodule k R 𝒜 0 w) :
    ((hochschildWeightSubmoduleZeroEquiv k R 𝒜 w x : 𝒜 w) : R) =
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) x.1 :=
  (rfl)

/-- Inverse evaluation of `hochschildWeightSubmoduleZeroEquiv`. -/
@[simp]
theorem hochschildWeightSubmoduleZeroEquiv_symm_apply (k R : Type*) [CommRing k] [Ring R]
    [Algebra k R] (𝒜 : ℕ → Submodule k R) (w : ℕ) (y : 𝒜 w) :
    ((hochschildWeightSubmoduleZeroEquiv k R 𝒜 w).symm y : hochschildChains k R 0) =
      tprod k (fun _ : Fin 1 ↦ y.1) := by
  apply (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective
  rw [← hochschildWeightSubmoduleZeroEquiv_apply, LinearEquiv.apply_symm_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- For a commutative graded `k`-algebra `S`, `HH_0(S)_w ≃ₗ[k] 𝒜 w` for every weight `w`. -/
def hochschildWeightHomologyZeroEquivGrade (k S : Type*) [CommRing k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] (w : ℕ) :
    hochschildWeightHomology k S 𝒜 0 w ≃ₗ[k] 𝒜 w := by
  have hb0 : hochschildWeightBoundary k S 𝒜 0 w = 0 := by
    ext x
    have h0 : hochschildBoundary k S 0 = 0 := by
      apply PiTensorProduct.ext; ext a
      apply (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective
      rw [LinearMap.compMultilinearMap_apply, hochschildBoundary_tprod, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_add,
        map_neg, LinearMap.compMultilinearMap_apply, LinearMap.zero_apply, map_zero]
      have hf0 : PiTensorProduct.subsingletonEquiv (0 : Fin 1)
          (tprod k (hochschildFace (0 : Fin 2) a)) = a 0 * a 1 := by
        change PiTensorProduct.subsingletonEquiv (0 : Fin 1)
          (tprod k (hochschildFace (0 : Fin 1).castSucc a)) = _
        rw [hochschildFace_castSucc, PiTensorProduct.subsingletonEquiv_apply_tprod]
        simp [Fin.contractNth]
      have hf1 : PiTensorProduct.subsingletonEquiv (0 : Fin 1)
          (tprod k (hochschildFace (1 : Fin 2) a)) = a 1 * a 0 := by
        change PiTensorProduct.subsingletonEquiv (0 : Fin 1)
          (tprod k (hochschildFace (Fin.last 1) a)) = _
        rw [hochschildFace_last, PiTensorProduct.subsingletonEquiv_apply_tprod]; simp
      rw [hf0, hf1, mul_comm (a 1), add_neg_cancel]
    simp [hochschildWeightBoundary_apply, h0]
  have hB0 : hochschildWeightBoundaries k S 𝒜 0 w = ⊥ := by
    ext z
    rw [mem_hochschildWeightBoundaries_iff, Submodule.mem_bot]
    exact ⟨fun ⟨y, hy⟩ ↦ Subtype.ext (by rw [← hy, hb0]; rfl),
      fun hz ↦ ⟨0, by rw [hb0, hz]; rfl⟩⟩
  exact ((Submodule.quotEquivOfEqBot (hochschildWeightBoundaries k S 𝒜 0 w) hB0).trans
    (LinearEquiv.ofTop (hochschildWeightCycles k S 𝒜 0 w)
      (hochschildWeightCycles_zero k S 𝒜 w))).trans
    (hochschildWeightSubmoduleZeroEquiv k S 𝒜 w)

/-- Forward evaluation of `hochschildWeightHomologyZeroEquivGrade` on a degree-`0` cycle. -/
@[simp]
theorem hochschildWeightHomologyZeroEquivGrade_mk (k S : Type*) [CommRing k] [CommRing S]
    [Algebra k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] (w : ℕ)
    (x : hochschildWeightCycles k S 𝒜 0 w) :
    hochschildWeightHomologyZeroEquivGrade k S 𝒜 w (hochschildWeightHomology.mk x) =
      hochschildWeightSubmoduleZeroEquiv k S 𝒜 w x.1 := by
  rw [hochschildWeightHomology.mk_def, hochschildWeightHomologyZeroEquivGrade]
  rfl

/-- Inverse evaluation of `hochschildWeightHomologyZeroEquivGrade`. -/
@[simp]
theorem hochschildWeightHomologyZeroEquivGrade_symm_apply (k S : Type*) [CommRing k] [CommRing S]
    [Algebra k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] (w : ℕ) (y : 𝒜 w) :
    (hochschildWeightHomologyZeroEquivGrade k S 𝒜 w).symm y =
      hochschildWeightHomology.mk
        ⟨(hochschildWeightSubmoduleZeroEquiv k S 𝒜 w).symm y,
          by rw [hochschildWeightCycles_zero]; exact Submodule.mem_top⟩ := by
  apply (hochschildWeightHomologyZeroEquivGrade k S 𝒜 w).injective
  rw [LinearEquiv.apply_symm_apply, hochschildWeightHomologyZeroEquivGrade_mk,
    LinearEquiv.apply_symm_apply]

section MvPolynomialWitness

attribute [local instance] MvPolynomial.gradedAlgebra

private instance instModuleFiniteHomogeneousSubmoduleRatFinOne :
    ∀ i : ℕ, Module.Finite ℚ (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ i) :=
  fun i ↦ Module.Finite.iff_fg.2 (MvPolynomial.homogeneousSubmodule_fg (Fin 1) ℚ i)

/-- Concrete graded witness: for `ℚ[X]` (`MvPolynomial (Fin 1) ℚ`), `dim HH_0(ℚ[X])_1 = 1`. -/
theorem finrank_hochschildWeightHomology_zero_mvPolynomial_one :
    Module.finrank ℚ
      (hochschildWeightHomology ℚ (MvPolynomial (Fin 1) ℚ)
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 0 1) = 1 := by
  rw [(hochschildWeightHomologyZeroEquivGrade ℚ (MvPolynomial (Fin 1) ℚ)
      (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 1).finrank_eq,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  have hrange : Set.range (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) ℚ) =
      {MvPolynomial.X (0 : Fin 1)} := by
    ext p; simp [Fin.exists_fin_one, eq_comm]
  rw [hrange]
  exact finrank_span_singleton (MvPolynomial.X_ne_zero (0 : Fin 1))

/-- Concrete graded witness: for `ℚ[X]`, `dim HC_0(ℚ[X])_1 = 1`. -/
theorem finrank_cyclicWeightHomology_zero_mvPolynomial_one :
    Module.finrank ℚ
      (cyclicWeightHomology ℚ (MvPolynomial (Fin 1) ℚ)
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 0 1) = 1 := by
  rw [← finrank_hochschildWeightHomology_zero_eq ℚ (MvPolynomial (Fin 1) ℚ)
    (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 1]
  exact finrank_hochschildWeightHomology_zero_mvPolynomial_one

/-- Concrete graded witness: in weight `1` of `ℚ[X]`, `dim HH_1(ℚ[X])_1 = dim HC_1(ℚ[X])_1 + 1`,
exhibiting nontrivial positive-weight Hochschild homology and the split SBI recurrence. -/
theorem finrank_hochschildWeightHomology_one_mvPolynomial_one :
    Module.finrank ℚ
      (hochschildWeightHomology ℚ (MvPolynomial (Fin 1) ℚ)
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 1 1) =
      Module.finrank ℚ
        (cyclicWeightHomology ℚ (MvPolynomial (Fin 1) ℚ)
          (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 1 1) + 1 := by
  rw [finrank_hochschildWeightHomology_succ_eq ℚ (MvPolynomial (Fin 1) ℚ)
    (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 0 one_ne_zero,
    finrank_cyclicWeightHomology_zero_mvPolynomial_one]

end MvPolynomialWitness

end Witnesses

end GradedDimensions
