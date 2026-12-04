module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Reindex
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.UnconditionalBasisRigidity.PittGeneral
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Rosenthal's Transfinite Pitt Theorem and Uncountable Rigidity of `ℓ^p(Γ)` and `C₀(Γ)`

This module develops Rosenthal's transfinite extension of Pitt's compactness theorem to sequence
spaces `ℓ^p(Γ, 𝕜)` and discrete vanishing-at-infinity spaces `C₀(Γ, 𝕜)` over arbitrary (possibly
uncountable) index types `Γ`, together with contractive `ℓ^p ↪ ℓ^q` inclusions, indicator-reindexing
operators, co-countable kernel structure via Schauder adjoint factorization, and universal
non-injectivity of operators from uncountable `ℓ^p(Γ₁, 𝕜)` (`1 ≤ q < p < ∞`) or discrete
`C₀(Γ₁, 𝕜)` (`1 ≤ p < ∞`) into `ℓ^q(Γ₂, 𝕜)`.

## Main declarations

- Countable support and `p = ∞` sharpness:
  `Memℓp.countable_support`, `lp.countable_support`,
  `ZeroAtInftyContinuousMap.countable_support`, `lp.exists_not_countable_support_infty`.
- Contractive `ℓ^p ↪ ℓ^q` inclusions and indicator-reindexing operators:
  `lp.inclusionCLM`, `lp.inclusionCLM_def`, `lp.coeFn_inclusionCLM`, `lp.inclusionCLM_apply`,
  `lp.toLinearMap_inclusionCLM`, `lp.inclusionCLM_single`, `lp.norm_inclusionCLM_apply_le`,
  `lp.norm_inclusionCLM_le`, `lp.inclusionCLM_refl`, `lp.inclusionCLM_comp`,
  `lp.inclusionCLM_injective`, `lp.exists_injective_of_le`,
  `lp.not_isCompactOperator_inclusionCLM`, `lp.indicatorCompCLM`, `lp.indicatorCompCLM_def`,
  `lp.coeFn_indicatorCompCLM`, `lp.indicatorCompCLM_apply`, `lp.norm_indicatorCompCLM_apply_le`,
  `lp.norm_indicatorCompCLM_le`.
- Rosenthal's transfinite Pitt compactness theorem:
  `lp.isCompactOperator_of_lt_general`,
  `ZeroAtInftyContinuousMap.isCompactOperator_to_lp_general`.
- Countable active coordinate cores and non-injectivity on uncountable index types:
  `lp.exists_countable_subset_span_single_compl_le_ker`,
  `lp.exists_countable_forall_eq_zero_imp_map_eq_zero`,
  `lp.not_injective_of_lt_of_uncountable`,
  `ZeroAtInftyContinuousMap.exists_countable_subset_span_single_compl_le_ker`,
  `ZeroAtInftyContinuousMap.exists_countable_forall_eq_zero_imp_map_eq_zero`,
  `ZeroAtInftyContinuousMap.not_injective_to_lp_of_uncountable`.
- Transfinite `ω₁` non-vacuity and sharpness witnesses:
  `lp.exists_nonzero_isCompactOperator_omega1`,
  `lp.exists_injective_not_isCompactOperator_omega1`,
  `lp.exists_injective_nat_of_all`.
-/

noncomputable section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### Section 1: Countable Support on `ℓ^p(Γ)` (`p < ∞`) and Discrete `C₀(Γ)` -/

public section

namespace Memℓp

/-- Every family `f` satisfying `Memℓp f p` for `p ≠ ∞` has countable support `{i | f i ≠ 0}`. -/
theorem countable_support {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {f : ∀ i, E i} {p : ℝ≥0∞} (hf : Memℓp f p) (hp : p ≠ ∞) :
    {i : ι | f i ≠ 0}.Countable := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact hf.finite_dsupport.countable
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    refine (hf.summable hpos).countable_support.mono fun i hi ↦ ?_
    rw [Function.mem_support]
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).ne'

end Memℓp

namespace lp

/-- Every element `x : lp E p` with `p ≠ ∞` has countable support `{i | x i ≠ 0}`. -/
theorem countable_support {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (hp : p ≠ ∞) (x : lp E p) : {i : ι | x i ≠ 0}.Countable :=
  (lp.memℓp x).countable_support hp

/-- **Sharpness of `p ≠ ∞` in `lp.countable_support`**: on any uncountable index type `Γ` over a
nontrivial normed ring `𝕜` with `‖(1 : 𝕜)‖ = 1`, `ℓ^∞(Γ, 𝕜)` contains an element whose support is
uncountable. -/
theorem exists_not_countable_support_infty {Γ : Type*} (hΓ : ¬ Countable Γ)
    (𝕜 : Type*) [NormedRing 𝕜] [NormOneClass 𝕜] :
    ∃ x : ℓ^∞(Γ, 𝕜), ¬ {γ : Γ | x γ ≠ 0}.Countable := by
  have h10 : (1 : 𝕜) ≠ 0 := fun h ↦ by simpa [h] using (norm_one : ‖(1 : 𝕜)‖ = 1)
  refine ⟨(1 : ℓ^∞(Γ, 𝕜)), fun hcnt ↦ hΓ ?_⟩
  have huniv : {γ : Γ | (1 : ℓ^∞(Γ, 𝕜)) γ ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ h10
  rw [huniv, Set.countable_univ_iff] at hcnt
  exact hcnt

end lp

namespace ZeroAtInftyContinuousMap

/-- On a discrete index space `ι`, every `f : C₀(ι, β)` taking values in a first-countable `T₁`
space `β` with `0` has countable support `{i | f i ≠ 0}`. -/
theorem countable_support {ι β : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace β] [Zero β] [FirstCountableTopology β] [T1Space β]
    (f : C₀(ι, β)) : {i : ι | f i ≠ 0}.Countable := by
  obtain ⟨U, hU⟩ := (𝓝 (0 : β)).exists_antitone_basis
  have hfin (n : ℕ) : {i : ι | f i ∉ U n}.Finite :=
    eventually_cofinite.mp (f.tendsto_cofinite (hU.mem n))
  refine (Set.countable_iUnion fun n ↦ (hfin n).countable).mono fun i hi ↦ ?_
  have hnhds : ({f i}ᶜ : Set β) ∈ 𝓝 (0 : β) :=
    isOpen_compl_singleton.mem_nhds (Ne.symm hi)
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hnhds
  exact Set.mem_iUnion.mpr ⟨n, fun hmem ↦ hn hmem rfl⟩

end ZeroAtInftyContinuousMap

/-! ### Section 2: Contractive `ℓ^p ↪ ℓ^q` Inclusions and Indicator-Reindexing Operators -/

namespace lp

section Inclusion

variable {ι 𝕜 : Type*} {E : ι → Type*} [NormedRing 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (𝕜 E) in
/-- The canonical contractive continuous linear inclusion `lp E p →L[𝕜] lp E q` for `1 ≤ p ≤ q`,
upgrading `lp.linearMapOfLE`. -/
@[expose]
def inclusionCLM (hpq : p ≤ q) : lp E p →L[𝕜] lp E q :=
  (linearMapOfLE 𝕜 E hpq).mkContinuous 1 fun x ↦ by
    simpa only [one_mul] using
      norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hpq fun _ ↦ rfl

/-- Definitional formula for `lp.inclusionCLM` via `LinearMap.mkContinuous`. -/
theorem inclusionCLM_def (hpq : p ≤ q) :
    inclusionCLM 𝕜 E hpq =
      (linearMapOfLE 𝕜 E hpq).mkContinuous 1 (fun x ↦ by
        simpa only [one_mul] using
          norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hpq fun _ ↦ rfl) :=
  rfl

@[simp, grind =]
theorem coeFn_inclusionCLM (hpq : p ≤ q) (x : lp E p) :
    ⇑(inclusionCLM 𝕜 E hpq x) = ⇑x :=
  rfl

theorem inclusionCLM_apply (hpq : p ≤ q) (x : lp E p) (i : ι) :
    inclusionCLM 𝕜 E hpq x i = x i :=
  rfl

@[simp, grind =]
theorem toLinearMap_inclusionCLM (hpq : p ≤ q) :
    (inclusionCLM 𝕜 E hpq).toLinearMap = linearMapOfLE 𝕜 E hpq :=
  rfl

@[simp, grind =]
theorem inclusionCLM_single [DecidableEq ι] (hpq : p ≤ q) (i : ι) (a : E i) :
    inclusionCLM 𝕜 E hpq (lp.single p i a) = lp.single q i a := by
  ext j; rfl

/-- The canonical inclusion `lp.inclusionCLM` does not increase norms: `‖J_{p,q} x‖ ≤ ‖x‖`. -/
theorem norm_inclusionCLM_apply_le (hpq : p ≤ q) (x : lp E p) :
    ‖inclusionCLM 𝕜 E hpq x‖ ≤ ‖x‖ :=
  norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hpq fun _ ↦ rfl

/-- The canonical inclusion `lp.inclusionCLM` is injective. -/
theorem inclusionCLM_injective (hpq : p ≤ q) :
    Function.Injective (inclusionCLM 𝕜 E hpq) :=
  fun _ _ h ↦ lp.ext (funext fun i ↦ congrArg (fun z : lp E q ↦ z i) h)

@[simp, grind =]
theorem inclusionCLM_refl :
    inclusionCLM 𝕜 E (le_refl p) = ContinuousLinearMap.id 𝕜 (lp E p) := by
  ext x i; rfl

@[simp, grind =]
theorem inclusionCLM_comp [Fact (1 ≤ r)] (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusionCLM 𝕜 E hqr).comp (inclusionCLM 𝕜 E hpq) =
      inclusionCLM 𝕜 E (hpq.trans hqr) := by
  ext x i; rfl

end Inclusion

section InclusionNormedSpace

variable {ι 𝕜 : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Over a nontrivially normed field, `lp.inclusionCLM` has operator norm at most `1`. -/
theorem norm_inclusionCLM_le (hpq : p ≤ q) :
    ‖inclusionCLM 𝕜 E hpq‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_inclusionCLM_apply_le hpq x

end InclusionNormedSpace

/-- For any index type `Γ`, nontrivially normed field `𝕜`, and `1 ≤ p ≤ q ≤ ∞`, there exists an
injective continuous linear contraction `T : ℓ^p(Γ, 𝕜) →L[𝕜] ℓ^q(Γ, 𝕜)` with `‖T‖ ≤ 1`. -/
theorem exists_injective_of_le (𝕜 Γ : Type*) [NontriviallyNormedField 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ∃ T : ℓ^p(Γ, 𝕜) →L[𝕜] ℓ^q(Γ, 𝕜), Function.Injective T ∧ ‖T‖ ≤ 1 :=
  ⟨inclusionCLM 𝕜 (fun _ : Γ ↦ 𝕜) hpq,
    inclusionCLM_injective hpq, norm_inclusionCLM_le hpq⟩

/-- **Sharpness of `p < q` in Pitt's theorem**: on any infinite index type `Γ` over a nontrivially
normed field `𝕜`, for all `1 ≤ p ≤ q ≤ ∞`, the canonical inclusion
`lp.inclusionCLM : ℓ^p(Γ, 𝕜) →L[𝕜] ℓ^q(Γ, 𝕜)` is not a compact operator. -/
theorem not_isCompactOperator_inclusionCLM {𝕜 Γ : Type*} [NontriviallyNormedField 𝕜]
    [Infinite Γ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ¬ IsCompactOperator (inclusionCLM 𝕜 (fun _ : Γ ↦ 𝕜) hpq) := fun hK ↦ by
  classical
  let e : ℕ ↪ Γ := Infinite.natEmbedding Γ
  let u : ℕ → ℓ^p(Γ, 𝕜) := fun n ↦ lp.single p (e n) (1 : 𝕜)
  have hu : ∀ n, ‖u n‖ ≤ 1 := fun n ↦ by
    rw [lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one]
  obtain ⟨m, n, hmn, hlt⟩ := hK.exists_dist_lt_of_norm_le hu zero_lt_one
  have hge : 1 ≤ dist (inclusionCLM 𝕜 (fun _ : Γ ↦ 𝕜) hpq (u m))
      (inclusionCLM 𝕜 (fun _ : Γ ↦ 𝕜) hpq (u n)) := by
    rw [dist_eq_norm, inclusionCLM_single, inclusionCLM_single]
    have hval : (lp.single (E := fun _ : Γ ↦ 𝕜) q (e m) 1 -
        lp.single (E := fun _ : Γ ↦ 𝕜) q (e n) 1) (e m) = 1 := by
      simp [lp.single_apply, e.injective.ne hmn.ne]
    calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖(lp.single (E := fun _ : Γ ↦ 𝕜) q (e m) 1 -
            lp.single (E := fun _ : Γ ↦ 𝕜) q (e n) 1) (e m)‖ := by rw [hval]
      _ ≤ ‖lp.single (E := fun _ : Γ ↦ 𝕜) q (e m) 1 -
            lp.single (E := fun _ : Γ ↦ 𝕜) q (e n) 1‖ :=
          lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ (e m)
  exact not_lt_of_ge hge hlt

section IndicatorComp

variable {ι ι' 𝕜 G : Type*} [NormedRing 𝕜] [NormedAddCommGroup G]
  [Module 𝕜 G] [IsBoundedSMul 𝕜 G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 G p) in
/-- The contractive continuous linear indicator-reindexing operator `ℓ^p(ι, G) →L[𝕜] ℓ^p(ι', G)`
associated with a map `g : ι' → ι` injective on `s : Set ι'`, sending `f` to `s.indicator (f ∘ g)`.
-/
@[expose]
def indicatorCompCLM {g : ι' → ι} {s : Set ι'} (hg : s.InjOn g) :
    ℓ^p(ι, G) →L[𝕜] ℓ^p(ι', G) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨s.indicator (⇑f ∘ g), (lp.memℓp f).indicator_comp hg⟩
      map_add' := fun f₁ f₂ ↦ by
        ext j
        change s.indicator (⇑(f₁ + f₂) ∘ g) j =
          s.indicator (⇑f₁ ∘ g) j + s.indicator (⇑f₂ ∘ g) j
        by_cases hj : j ∈ s
        · simp only [hj, Set.indicator_of_mem]; rfl
        · simp [hj]
      map_smul' := fun c f ↦ by
        ext j
        change s.indicator (⇑(c • f) ∘ g) j = c • s.indicator (⇑f ∘ g) j
        by_cases hj : j ∈ s
        · simp only [hj, Set.indicator_of_mem]; rfl
        · simp [hj] }
    1 fun f ↦ by
      simpa only [one_mul] using
        lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ rfl

/-- Definitional formula for `lp.indicatorCompCLM`. -/
theorem indicatorCompCLM_def {g : ι' → ι} {s : Set ι'} (hg : s.InjOn g) :
    indicatorCompCLM 𝕜 G p hg =
      LinearMap.mkContinuous
        { toFun := fun f ↦ ⟨s.indicator (⇑f ∘ g), (lp.memℓp f).indicator_comp hg⟩
          map_add' := fun f₁ f₂ ↦ by
            ext j
            change s.indicator (⇑(f₁ + f₂) ∘ g) j =
              s.indicator (⇑f₁ ∘ g) j + s.indicator (⇑f₂ ∘ g) j
            by_cases hj : j ∈ s
            · simp only [hj, Set.indicator_of_mem]; rfl
            · simp [hj]
          map_smul' := fun c f ↦ by
            ext j
            change s.indicator (⇑(c • f) ∘ g) j = c • s.indicator (⇑f ∘ g) j
            by_cases hj : j ∈ s
            · simp only [hj, Set.indicator_of_mem]; rfl
            · simp [hj] }
        1 (fun f ↦ by
          simpa only [one_mul] using
            lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ rfl) :=
  rfl

@[simp, grind =]
theorem coeFn_indicatorCompCLM {g : ι' → ι} {s : Set ι'} (hg : s.InjOn g) (f : ℓ^p(ι, G)) :
    ⇑(indicatorCompCLM 𝕜 G p hg f) = s.indicator (⇑f ∘ g) :=
  rfl

theorem indicatorCompCLM_apply {g : ι' → ι} {s : Set ι'} (hg : s.InjOn g)
    (f : ℓ^p(ι, G)) (j : ι') :
    indicatorCompCLM 𝕜 G p hg f j = s.indicator (⇑f ∘ g) j :=
  rfl

/-- Indicator-reindexing does not increase `ℓ^p` norms. -/
theorem norm_indicatorCompCLM_apply_le {g : ι' → ι} {s : Set ι'} (hg : s.InjOn g)
    (f : ℓ^p(ι, G)) : ‖indicatorCompCLM 𝕜 G p hg f‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ rfl

end IndicatorComp

section IndicatorCompNorm

variable {ι ι' 𝕜 G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Over a nontrivially normed field, `lp.indicatorCompCLM` has operator norm at most `1`. -/
theorem norm_indicatorCompCLM_le {g : ι' → ι} {s : Set ι'} (hg : s.InjOn g) :
    ‖indicatorCompCLM 𝕜 G p hg‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_indicatorCompCLM_apply_le hg f

end IndicatorCompNorm

end lp

end

/-! ### Section 3: Rosenthal's Transfinite Pitt Theorem -/

section TransfinitePittHelpers

private lemma exists_seq_norm_le_one_dist_ge_of_not_isCompactOperator {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} (hnot : ¬ IsCompactOperator T) :
    ∃ (ε : ℝ) (x : ℕ → X), 0 < ε ∧ (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ m n, m < n → ε ≤ dist (T (x m)) (T (x n)) := by
  have hnot_tb : ¬ TotallyBounded (T '' Metric.closedBall (0 : X) 1) :=
    mt (isCompactOperator_iff_totallyBounded_image_closedBall (T : X →ₗ[𝕜] Y) zero_lt_one).mpr
      hnot
  rw [Metric.totallyBounded_iff] at hnot_tb
  push Not at hnot_tb
  obtain ⟨ε, hε, hcov⟩ := hnot_tb
  have hnext : ∀ L : List {u : X // ‖u‖ ≤ 1},
      ∃ v : {u : X // ‖u‖ ≤ 1}, ∀ u ∈ L, ε ≤ dist (T u.1) (T v.1) := fun L ↦ by
    let t : Set Y := (fun u : {u : X // ‖u‖ ≤ 1} ↦ T u.1) '' {u | u ∈ L}
    have ht : t.Finite := (List.finite_toSet L).image _
    obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := Set.not_subset.mp (hcov t ht)
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨⟨w, hw⟩, fun u hu ↦ not_lt.mp fun hlt ↦ hz ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨T u.1, ⟨u, hu, rfl⟩, by rwa [mem_ball, dist_comm]⟩
  let seq : ℕ → List {u : X // ‖u‖ ≤ 1} :=
    Nat.rec [] fun _ L ↦ (hnext L).choose :: L
  let v : ℕ → {u : X // ‖u‖ ≤ 1} := fun n ↦ (hnext (seq n)).choose
  have hmem : ∀ {m n : ℕ}, m < n → v m ∈ seq n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hlt)
  exact ⟨ε, fun n ↦ (v n).1, hε, fun n ↦ (v n).2,
    fun m n hmn ↦ (hnext (seq n)).choose_spec (v m) (hmem hmn)⟩

private lemma exists_countable_injOn_pair {Γ : Type*} [Nonempty Γ] {S : Set Γ}
    (hS : S.Countable) :
    ∃ (g : Γ → ℕ) (M : Set ℕ) (ψ : ℕ → Γ),
      S.InjOn g ∧ M.InjOn ψ ∧ (∀ γ ∈ S, g γ ∈ M ∧ ψ (g γ) = γ) := by
  classical
  have : Countable S := hS.to_subtype
  obtain ⟨φ, hφ⟩ := exists_injective_nat S
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  let g : Γ → ℕ := fun γ ↦ if h : γ ∈ S then φ ⟨γ, h⟩ else 0
  have hg_on (γ : Γ) (h : γ ∈ S) : g γ = φ ⟨γ, h⟩ := by simp [g, h]
  have hg : S.InjOn g := fun γ₁ h₁ γ₂ h₂ heq ↦ by
    rw [hg_on γ₁ h₁, hg_on γ₂ h₂] at heq
    exact congrArg Subtype.val (hφ heq)
  let M : Set ℕ := Set.range φ
  let ψ : ℕ → Γ := fun n ↦ if hn : n ∈ M then (hn.choose : S).1 else γ₀
  have hψ_on (n : ℕ) (hn : n ∈ M) : ψ n = (hn.choose : S).1 := by simp [ψ, hn]
  have hψ : M.InjOn ψ := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [hψ_on n₁ hn₁, hψ_on n₂ hn₂] at heq
    have hsub : hn₁.choose = hn₂.choose := Subtype.ext heq
    rw [← hn₁.choose_spec, ← hn₂.choose_spec, hsub]
  refine ⟨g, M, ψ, hg, hψ, fun γ hγ ↦ ?_⟩
  have hgm : g γ ∈ M := ⟨⟨γ, hγ⟩, (hg_on γ hγ).symm⟩
  refine ⟨hgm, ?_⟩
  rw [hψ_on (g γ) hgm]
  have h1 : φ hgm.choose = φ ⟨γ, hγ⟩ := hgm.choose_spec.trans (hg_on γ hγ)
  exact congrArg Subtype.val (hφ h1)

private lemma lp_exists_countable_retraction {𝕜 Γ : Type*} [NontriviallyNormedField 𝕜]
    [Nonempty Γ] {r : ℝ≥0∞} [Fact (1 ≤ r)] {S : Set Γ} (hS : S.Countable) :
    ∃ (L : ℓ^r(Γ, 𝕜) →L[𝕜] ℓ^r(ℕ, 𝕜)) (E : ℓ^r(ℕ, 𝕜) →L[𝕜] ℓ^r(Γ, 𝕜)),
      (∀ x, ‖L x‖ ≤ ‖x‖) ∧ (∀ u, ‖E u‖ ≤ ‖u‖) ∧
      ∀ x : ℓ^r(Γ, 𝕜), (∀ γ ∉ S, x γ = 0) → E (L x) = x := by
  obtain ⟨g, M, ψ, hg, hψ, hinv⟩ := exists_countable_injOn_pair hS
  refine ⟨lp.indicatorCompCLM 𝕜 𝕜 r hψ, lp.indicatorCompCLM 𝕜 𝕜 r hg,
    lp.norm_indicatorCompCLM_apply_le hψ, lp.norm_indicatorCompCLM_apply_le hg, fun x hx ↦ ?_⟩
  ext γ
  rw [lp.indicatorCompCLM_apply]
  by_cases hγ : γ ∈ S
  · obtain ⟨hgm, hψg⟩ := hinv γ hγ
    simp [hγ, Function.comp_apply, hgm, hψg]
  · simp [hγ, hx γ hγ]

private def c0IndicatorFun {𝕜 I J : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
    {h : J → I} {A : Set J} (hA : A.InjOn h) (f : C₀(I, 𝕜)) : C₀(J, 𝕜) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (A.indicator (⇑f ∘ h)) <| by
    intro U hU
    have h0 : (0 : 𝕜) ∈ U := mem_of_mem_nhds hU
    have hfin : {i : I | f i ∉ U}.Finite :=
      eventually_cofinite.mp (f.tendsto_cofinite hU)
    refine eventually_cofinite.mpr <|
      Set.Finite.of_finite_image (f := h) ?_ (hA.mono fun j hj ↦ ?_)
    · refine hfin.subset ?_
      rintro _ ⟨j, hj, rfl⟩
      by_cases hjA : j ∈ A
      · simpa [hjA] using hj
      · exact (hj (by simp [hjA, h0])).elim
    · by_contra hjA
      exact hj (by simp [hjA, h0])

private lemma c0IndicatorFun_apply {𝕜 I J : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
    {h : J → I} {A : Set J} (hA : A.InjOn h) (f : C₀(I, 𝕜)) (j : J) :
    c0IndicatorFun hA f j = A.indicator (⇑f ∘ h) j :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) j

private def c0IndicatorCompCLM {𝕜 I J : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
    {h : J → I} {A : Set J} (hA : A.InjOn h) :
    C₀(I, 𝕜) →L[𝕜] C₀(J, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := c0IndicatorFun hA
      map_add' := fun f₁ f₂ ↦ by
        ext j
        change c0IndicatorFun hA (f₁ + f₂) j =
          c0IndicatorFun hA f₁ j + c0IndicatorFun hA f₂ j
        rw [c0IndicatorFun_apply, c0IndicatorFun_apply, c0IndicatorFun_apply]
        by_cases hj : j ∈ A <;> simp [hj]
      map_smul' := fun c f ↦ by
        ext j
        change c0IndicatorFun hA (c • f) j = c • c0IndicatorFun hA f j
        rw [c0IndicatorFun_apply, c0IndicatorFun_apply]
        by_cases hj : j ∈ A <;> simp [hj] }
    1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun j ↦ ?_
      change ‖c0IndicatorFun hA f j‖ ≤ ‖f‖
      rw [c0IndicatorFun_apply]
      by_cases hj : j ∈ A
      · simpa [hj] using ZeroAtInftyContinuousMap.norm_coe_le_norm f (h j)
      · simp [hj]

private lemma c0IndicatorCompCLM_apply {𝕜 I J : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
    {h : J → I} {A : Set J} (hA : A.InjOn h) (f : C₀(I, 𝕜)) (j : J) :
    c0IndicatorCompCLM hA f j = A.indicator (⇑f ∘ h) j :=
  c0IndicatorFun_apply hA f j

private lemma norm_c0IndicatorCompCLM_apply_le {𝕜 I J : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
    {h : J → I} {A : Set J} (hA : A.InjOn h) (f : C₀(I, 𝕜)) :
    ‖c0IndicatorCompCLM hA f‖ ≤ ‖f‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun j ↦ ?_
  rw [c0IndicatorCompCLM_apply]
  by_cases hj : j ∈ A
  · simpa [hj] using ZeroAtInftyContinuousMap.norm_coe_le_norm f (h j)
  · simp [hj]

private lemma c0_exists_countable_retraction {𝕜 Γ : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Nonempty Γ] {S : Set Γ} (hS : S.Countable) :
    ∃ (L : C₀(Γ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)) (E : C₀(ℕ, 𝕜) →L[𝕜] C₀(Γ, 𝕜)),
      (∀ f, ‖L f‖ ≤ ‖f‖) ∧ (∀ u, ‖E u‖ ≤ ‖u‖) ∧
      ∀ f : C₀(Γ, 𝕜), (∀ γ ∉ S, f γ = 0) → E (L f) = f := by
  obtain ⟨g, M, ψ, hg, hψ, hinv⟩ := exists_countable_injOn_pair hS
  refine ⟨c0IndicatorCompCLM hψ, c0IndicatorCompCLM hg,
    norm_c0IndicatorCompCLM_apply_le hψ, norm_c0IndicatorCompCLM_apply_le hg, fun f hf ↦ ?_⟩
  ext γ
  rw [c0IndicatorCompCLM_apply]
  by_cases hγ : γ ∈ S
  · obtain ⟨hgm, hψg⟩ := hinv γ hγ
    simp [hγ, Function.comp_apply, c0IndicatorCompCLM_apply, hgm, hψg]
  · simp [hγ, hf γ hγ]

private lemma isCompactOperator_of_countable_support_reduction {𝕜 X XNat Γ₁ Γ₂ : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup XNat] [NormedSpace 𝕜 XNat]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (evalX : X → Γ₁ → 𝕜) (heval_inj : Function.Injective evalX)
    (hcntX : ∀ x : X, {γ : Γ₁ | evalX x γ ≠ 0}.Countable)
    (hretractX : Nonempty Γ₁ → ∀ {S : Set Γ₁}, S.Countable →
      ∃ (L : X →L[𝕜] XNat) (E : XNat →L[𝕜] X),
        (∀ x, ‖L x‖ ≤ ‖x‖) ∧ (∀ x : X, (∀ γ ∉ S, evalX x γ = 0) → E (L x) = x))
    (hpittNat : ∀ K : XNat →L[𝕜] ℓ^p(ℕ, 𝕜), IsCompactOperator K)
    (T : X →L[𝕜] ℓ^p(Γ₂, 𝕜)) :
    IsCompactOperator T := by
  by_contra hnot
  obtain ⟨ε, x, hε, hx_norm, hx_sep⟩ :=
    exists_seq_norm_le_one_dist_ge_of_not_isCompactOperator hnot
  have hTx01 : T (x 0) ≠ T (x 1) := fun heq ↦ by
    have h := hx_sep 0 1 zero_lt_one; rw [heq, dist_self] at h; linarith
  have hx01 : x 0 ≠ x 1 := fun heq ↦ hTx01 (congrArg T heq)
  obtain ⟨γ₀, -⟩ := Function.ne_iff.mp (heval_inj.ne hx01)
  have hne₂ : Nonempty Γ₂ := by
    by_contra! hemp
    exact hTx01 (lp.ext (funext fun β ↦ (IsEmpty.false β).elim))
  have hne₁ : Nonempty Γ₁ := ⟨γ₀⟩
  let S : Set Γ₁ := ⋃ n : ℕ, {γ : Γ₁ | evalX (x n) γ ≠ 0}
  let R : Set Γ₂ := ⋃ n : ℕ, {β : Γ₂ | T (x n) β ≠ 0}
  have hS_cnt : S.Countable := Set.countable_iUnion fun n ↦ hcntX (x n)
  have hR_cnt : R.Countable := Set.countable_iUnion fun n ↦ lp.countable_support hp (T (x n))
  obtain ⟨LS, ES, hLS_norm, hLS_inv⟩ := hretractX hne₁ hS_cnt
  obtain ⟨PR, ER, -, hER_norm, hPR_inv⟩ :=
    lp_exists_countable_retraction (𝕜 := 𝕜) (r := p) hR_cnt
  let K : XNat →L[𝕜] ℓ^p(ℕ, 𝕜) := PR.comp (T.comp ES)
  have hK : IsCompactOperator K := hpittNat K
  let u : ℕ → XNat := fun n ↦ LS (x n)
  have hu_norm : ∀ n, ‖u n‖ ≤ 1 := fun n ↦ (hLS_norm (x n)).trans (hx_norm n)
  obtain ⟨m, n, hmn, hlt⟩ := hK.exists_dist_lt_of_norm_le hu_norm hε
  have hx_inv (k : ℕ) : ES (u k) = x k :=
    hLS_inv (x k) fun γ hγ ↦ by
      by_contra hne; exact hγ (Set.mem_iUnion.mpr ⟨k, hne⟩)
  have hKu (k : ℕ) : K (u k) = PR (T (x k)) := by
    simp [K, u, hx_inv k]
  have hdiff_R : ∀ β ∉ R, (T (x m) - T (x n)) β = 0 := fun β hβ ↦ by
    have hm0 : T (x m) β = 0 := by
      by_contra hne; exact hβ (Set.mem_iUnion.mpr ⟨m, hne⟩)
    have hn0 : T (x n) β = 0 := by
      by_contra hne; exact hβ (Set.mem_iUnion.mpr ⟨n, hne⟩)
    simp [hm0, hn0]
  have hge : ε ≤ dist (K (u m)) (K (u n)) := by
    calc ε ≤ dist (T (x m)) (T (x n)) := hx_sep m n hmn
      _ = ‖T (x m) - T (x n)‖ := dist_eq_norm _ _
      _ = ‖ER (PR (T (x m) - T (x n)))‖ := by rw [hPR_inv _ hdiff_R]
      _ ≤ ‖PR (T (x m) - T (x n))‖ := hER_norm _
      _ = dist (K (u m)) (K (u n)) := by rw [map_sub, ← hKu m, ← hKu n, dist_eq_norm]
  exact not_lt_of_ge hge hlt

end TransfinitePittHelpers

public section

namespace lp

/-- **Rosenthal's Transfinite Pitt Compactness Theorem (`1 ≤ p < q < ∞`)**: over `ℝ` or `ℂ`, for
arbitrary index types `Γ₁` and `Γ₂` (possibly uncountable), every continuous linear operator
`T : ℓ^q(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)` is compact. -/
theorem isCompactOperator_of_lt_general {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) (hq : q ≠ ∞)
    (T : ℓ^q(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)) : IsCompactOperator T :=
  isCompactOperator_of_countable_support_reduction (ne_top_of_lt hpq)
    (fun x γ ↦ x γ) (fun _ _ h ↦ lp.ext h) (lp.countable_support hq)
    (fun _ _ hS ↦ by
      obtain ⟨L, E, hL, _, hinv⟩ := lp_exists_countable_retraction (𝕜 := 𝕜) (r := q) hS
      exact ⟨L, E, hL, hinv⟩)
    (lp.isCompactOperator_of_lt hpq hq) T

end lp

namespace ZeroAtInftyContinuousMap

/-- **Transfinite Pitt Compactness Theorem for `C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)`**: over `ℝ` or `ℂ`,
for any discrete index space `Γ₁`, any index type `Γ₂`, and any `1 ≤ p < ∞`, every continuous
linear operator `T : C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)` is compact. -/
theorem isCompactOperator_to_lp_general {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace Γ₁] [DiscreteTopology Γ₁]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)) : IsCompactOperator T :=
  isCompactOperator_of_countable_support_reduction hp
    (fun f γ ↦ f γ) (fun _ _ h ↦ DFunLike.coe_injective h)
    ZeroAtInftyContinuousMap.countable_support
    (fun _ _ hS ↦ by
      obtain ⟨L, E, hL, _, hinv⟩ := c0_exists_countable_retraction (𝕜 := 𝕜) hS
      exact ⟨L, E, hL, hinv⟩)
    (ZeroAtInftyContinuousMap.isCompactOperator_to_lp hp) T

end ZeroAtInftyContinuousMap

end

/-! ### Section 4: Countable Active Cores and Non-Injectivity -/

section CountableCoreHelpers

private lemma exists_countable_core_of_dualEquiv {𝕜 X Y Γ₁ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (Φ : ℓ^r(Γ₁, 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 X)
    (singleX : Γ₁ → X)
    (hΦ_symm : ∀ (Λ : StrongDual 𝕜 X) (γ : Γ₁), Φ.symm Λ γ = Λ (singleX γ))
    {T : X →L[𝕜] Y} (hT : IsCompactOperator T) :
    ∃ A : Set Γ₁, A.Countable ∧
      ∀ (Λ : StrongDual 𝕜 Y) (γ : Γ₁), γ ∉ A → Λ (T (singleX γ)) = 0 := by
  let T' : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := ContinuousLinearMap.precomp 𝕜 T
  have hT' : IsCompactOperator T' := hT.precomp
  have hsep_ball : ∀ m : ℕ,
      TopologicalSpace.IsSeparable (T' '' Metric.closedBall 0 (m + 1 : ℝ)) :=
    fun m ↦ (hT'.totallyBounded_image_closedBall (σ₁₂ := RingHom.id 𝕜) (m + 1 : ℝ)).isSeparable
  have hrange_eq : Set.range T' = ⋃ m : ℕ, T' '' Metric.closedBall 0 (m + 1 : ℝ) := by
    ext φ
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, mem_closedBall_zero_iff]
    refine ⟨fun ⟨Λ, hΛ⟩ ↦ ?_, fun ⟨_, Λ, _, hΛ⟩ ↦ ⟨Λ, hΛ⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ‖Λ‖
    exact ⟨m, Λ, hm.trans (by linarith), hΛ⟩
  have hsep_U : TopologicalSpace.IsSeparable (Φ.symm '' Set.range T') := by
    rw [hrange_eq]
    exact (TopologicalSpace.IsSeparable.iUnion hsep_ball).image Φ.symm.continuous
  obtain ⟨D, hD_cnt, hD_clos⟩ := hsep_U
  let A : Set Γ₁ := ⋃ a ∈ D, {γ : Γ₁ | a γ ≠ 0}
  have hA_cnt : A.Countable := hD_cnt.biUnion fun a _ ↦ lp.countable_support hr a
  refine ⟨A, hA_cnt, fun Λ γ hγA ↦ ?_⟩
  have hmemU : Φ.symm (T' Λ) ∈ closure D := hD_clos ⟨T' Λ, ⟨Λ, rfl⟩, rfl⟩
  have hclosed : IsClosed {u : ℓ^r(Γ₁, 𝕜) | u γ = 0} :=
    isClosed_eq (lp.lipschitzWith_one_eval r γ).continuous continuous_const
  have hD_sub : D ⊆ {u : ℓ^r(Γ₁, 𝕜) | u γ = 0} := fun a ha ↦ by
    by_contra hne
    exact hγA (Set.mem_biUnion ha hne)
  have hzero : Φ.symm (T' Λ) γ = 0 := (closure_minimal hD_sub hclosed) hmemU
  simpa only [hΦ_symm, T', ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    using hzero

end CountableCoreHelpers

public section

namespace lp

/-- **Countable Active Coordinate Core for `ℓ^p(Γ₁, 𝕜) →L[𝕜] ℓ^q(Γ₂, 𝕜)` (`1 ≤ q < p < ∞`)**:
over `ℝ` or `ℂ`, every continuous linear operator `T : ℓ^p(Γ₁, 𝕜) →L[𝕜] ℓ^q(Γ₂, 𝕜)` is compact
and vanishes on the closed linear span of all unit coordinate vectors outside a countable subset
`A ⊆ Γ₁`. -/
theorem exists_countable_subset_span_single_compl_le_ker {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    [DecidableEq Γ₁] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q < p) (hp : p ≠ ∞) (T : ℓ^p(Γ₁, 𝕜) →L[𝕜] ℓ^q(Γ₂, 𝕜)) :
    IsCompactOperator T ∧ ∃ A : Set Γ₁, A.Countable ∧
      (Submodule.span 𝕜
        (Set.range fun γ : (Aᶜ : Set Γ₁) ↦ lp.single p γ.1 (1 : 𝕜))).topologicalClosure ≤
        LinearMap.ker (T : ℓ^p(Γ₁, 𝕜) →ₗ[𝕜] ℓ^q(Γ₂, 𝕜)) := by
  have hT : IsCompactOperator T := isCompactOperator_of_lt_general hqp hp T
  have hp1 : 1 < p := lt_of_le_of_lt (Fact.out : 1 ≤ q) hqp
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hp'_top : p.conjExponent ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp1).ne
  obtain ⟨A, hA_cnt, hA_van⟩ := exists_countable_core_of_dualEquiv hp'_top
    (lp.dualEquiv 𝕜 Γ₁ p.conjExponent p hp) (fun γ ↦ lp.single p γ 1)
    (fun Λ γ ↦ lp.dualEquiv_symm_apply hp Λ γ) hT
  refine ⟨hT, A, hA_cnt, ?_⟩
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) T.isClosed_ker
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  ext β
  simpa only [lp.evalCLM_apply, lp.coeFn_zero, Pi.zero_apply] using
    hA_van (lp.evalCLM 𝕜 (fun _ : Γ₂ ↦ 𝕜) q β) γ hγ

/-- Coordinatewise form of `lp.exists_countable_subset_span_single_compl_le_ker` without
`[DecidableEq Γ₁]`: for `1 ≤ q < p < ∞`, every `T : ℓ^p(Γ₁, 𝕜) →L[𝕜] ℓ^q(Γ₂, 𝕜)` admits a
countable set `A ⊆ Γ₁` such that any `x` vanishing on `A` satisfies `T x = 0`. -/
theorem exists_countable_forall_eq_zero_imp_map_eq_zero {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q < p) (hp : p ≠ ∞) (T : ℓ^p(Γ₁, 𝕜) →L[𝕜] ℓ^q(Γ₂, 𝕜)) :
    ∃ A : Set Γ₁, A.Countable ∧
      ∀ x : ℓ^p(Γ₁, 𝕜), (∀ γ ∈ A, x γ = 0) → T x = 0 := by
  classical
  obtain ⟨_, A, hA_cnt, hker⟩ := exists_countable_subset_span_single_compl_le_ker hqp hp T
  refine ⟨A, hA_cnt, fun x hx ↦ ?_⟩
  have hmem : x ∈ (LinearMap.ker (T : ℓ^p(Γ₁, 𝕜) →ₗ[𝕜] ℓ^q(Γ₂, 𝕜)) : Set ℓ^p(Γ₁, 𝕜)) := by
    refine T.isClosed_ker.mem_of_tendsto (lp.hasSum_single hp x)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun γ _ ↦ ?_)
    by_cases hγ : γ ∈ A
    · simp [hx γ hγ]
    · have hsingle : lp.single (E := fun _ : Γ₁ ↦ 𝕜) p γ (x γ) =
          x γ • lp.single (E := fun _ : Γ₁ ↦ 𝕜) p γ (1 : 𝕜) := by
        ext β
        by_cases hβ : β = γ <;> simp [lp.single_apply, hβ]
      rw [hsingle]
      exact Submodule.smul_mem _ _ <|
        hker (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩))
  exact hmem

/-- **Non-Injectivity on Uncountable Index Types (`1 ≤ q < p < ∞`)**: over `ℝ` or `ℂ`, if `Γ₁` is
uncountable, no continuous linear operator `T : ℓ^p(Γ₁, 𝕜) →L[𝕜] ℓ^q(Γ₂, 𝕜)` is injective. -/
theorem not_injective_of_lt_of_uncountable {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    (hΓ : ¬ Countable Γ₁) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q < p) (hp : p ≠ ∞) (T : ℓ^p(Γ₁, 𝕜) →L[𝕜] ℓ^q(Γ₂, 𝕜)) :
    ¬ Function.Injective T := by
  classical
  obtain ⟨_, A, hA_cnt, hker⟩ := exists_countable_subset_span_single_compl_le_ker hqp hp T
  have hne : (Aᶜ : Set Γ₁).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [compl_empty_iff] at hemp
    subst hemp
    exact hΓ (Set.countable_univ_iff.mp hA_cnt)
  obtain ⟨γ₀, hγ₀⟩ := hne
  intro hinj
  have hT0 : T (lp.single p γ₀ (1 : 𝕜)) = T 0 := by
    rw [map_zero]
    exact hker (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨γ₀, hγ₀⟩, rfl⟩))
  have hval := congrArg (fun u : ℓ^p(Γ₁, 𝕜) ↦ u γ₀) (hinj hT0)
  simp [lp.single_apply] at hval

end lp

namespace ZeroAtInftyContinuousMap

/-- **Countable Active Coordinate Core for `C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)` (`1 ≤ p < ∞`)**:
over `ℝ` or `ℂ`, on a discrete index space `Γ₁`, every continuous linear operator
`T : C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)` is compact and vanishes on the closed linear span of all unit
coordinate vectors outside a countable subset `A ⊆ Γ₁`. -/
theorem exists_countable_subset_span_single_compl_le_ker {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace Γ₁] [DiscreteTopology Γ₁] [DecidableEq Γ₁]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (T : C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)) :
    IsCompactOperator T ∧ ∃ A : Set Γ₁, A.Countable ∧
      (Submodule.span 𝕜
        (Set.range fun γ : (Aᶜ : Set Γ₁) ↦
          ZeroAtInftyContinuousMap.single γ.1 (1 : 𝕜))).topologicalClosure ≤
        LinearMap.ker (T : C₀(Γ₁, 𝕜) →ₗ[𝕜] ℓ^p(Γ₂, 𝕜)) := by
  have hT : IsCompactOperator T := isCompactOperator_to_lp_general hp T
  obtain ⟨A, hA_cnt, hA_van⟩ := exists_countable_core_of_dualEquiv ENNReal.one_ne_top
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 Γ₁) (fun γ ↦ ZeroAtInftyContinuousMap.single γ 1)
    (fun Λ γ ↦ ZeroAtInftyContinuousMap.dualEquiv_symm_apply Λ γ) hT
  refine ⟨hT, A, hA_cnt, ?_⟩
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) T.isClosed_ker
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  ext β
  simpa only [lp.evalCLM_apply, lp.coeFn_zero, Pi.zero_apply] using
    hA_van (lp.evalCLM 𝕜 (fun _ : Γ₂ ↦ 𝕜) p β) γ hγ

/-- Coordinatewise form of
`ZeroAtInftyContinuousMap.exists_countable_subset_span_single_compl_le_ker` without
`[DecidableEq Γ₁]`. -/
theorem exists_countable_forall_eq_zero_imp_map_eq_zero {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace Γ₁] [DiscreteTopology Γ₁]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (T : C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)) :
    ∃ A : Set Γ₁, A.Countable ∧
      ∀ f : C₀(Γ₁, 𝕜), (∀ γ ∈ A, f γ = 0) → T f = 0 := by
  classical
  obtain ⟨_, A, hA_cnt, hker⟩ := exists_countable_subset_span_single_compl_le_ker hp T
  refine ⟨A, hA_cnt, fun f hf ↦ ?_⟩
  have hmem : f ∈ (LinearMap.ker (T : C₀(Γ₁, 𝕜) →ₗ[𝕜] ℓ^p(Γ₂, 𝕜)) : Set C₀(Γ₁, 𝕜)) := by
    refine T.isClosed_ker.mem_of_tendsto (hasSum_smul_single_one f)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun γ _ ↦ ?_)
    by_cases hγ : γ ∈ A
    · simp [hf γ hγ]
    · exact Submodule.smul_mem _ _ <|
        hker (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩))
  exact hmem

/-- **Non-Injectivity of `C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)` on Uncountable Discrete `Γ₁`**: over `ℝ` or
`ℂ`, if a discrete space `Γ₁` is uncountable and `1 ≤ p < ∞`, no continuous linear operator
`T : C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)` is injective. -/
theorem not_injective_to_lp_of_uncountable {𝕜 Γ₁ Γ₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace Γ₁] [DiscreteTopology Γ₁] (hΓ : ¬ Countable Γ₁)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (T : C₀(Γ₁, 𝕜) →L[𝕜] ℓ^p(Γ₂, 𝕜)) :
    ¬ Function.Injective T := by
  classical
  obtain ⟨_, A, hA_cnt, hker⟩ := exists_countable_subset_span_single_compl_le_ker hp T
  have hne : (Aᶜ : Set Γ₁).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [compl_empty_iff] at hemp
    subst hemp
    exact hΓ (Set.countable_univ_iff.mp hA_cnt)
  obtain ⟨γ₀, hγ₀⟩ := hne
  intro hinj
  have hT0 : T (ZeroAtInftyContinuousMap.single γ₀ (1 : 𝕜)) = T 0 := by
    rw [map_zero]
    exact hker (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨γ₀, hγ₀⟩, rfl⟩))
  have hval := congrArg (fun u : C₀(Γ₁, 𝕜) ↦ u γ₀) (hinj hT0)
  simp [ZeroAtInftyContinuousMap.single_apply] at hval

end ZeroAtInftyContinuousMap

end

/-! ### Section 5: Transfinite `ω₁` Witnesses and Sharpness -/

section Omega1Helpers

private lemma not_countable_omega1 : ¬ Countable (Ordinal.omega.{0} 1).ToType := fun _ ↦ by
  have h1 : Cardinal.mk (Ordinal.omega.{0} 1).ToType ≤ Cardinal.aleph 0 := by
    simpa [Cardinal.aleph_zero] using
      (Cardinal.mk_le_aleph0 (α := (Ordinal.omega.{0} 1).ToType))
  rw [Cardinal.mk_toType, Ordinal.card_omega] at h1
  exact not_lt_of_ge h1 (Cardinal.aleph_lt_aleph.2 zero_lt_one)

private lemma nonempty_omega1 : Nonempty (Ordinal.omega.{0} 1).ToType :=
  Ordinal.nonempty_toType_iff.2 (Ordinal.omega_pos 1).ne'

private lemma infinite_omega1 : Infinite (Ordinal.omega.{0} 1).ToType :=
  not_finite_iff_infinite.mp fun hfin ↦
    not_countable_omega1 (@Finite.to_countable _ hfin)

end Omega1Helpers

public section

namespace lp

/-- **Transfinite `ω₁` Non-Vacuity and Universal Non-Injectivity**: on the uncountable set
`ω₁ = (Ordinal.omega 1).ToType` of countable ordinals (`|ω₁| = ℵ₁`), there exists a nonzero
compact continuous linear operator `ℓ^2(ω₁, ℝ) →L[ℝ] ℓ^1(ω₁, ℝ)`, while every continuous linear
operator `ℓ^2(ω₁, ℝ) →L[ℝ] ℓ^1(ω₁, ℝ)` fails to be injective. -/
theorem exists_nonzero_isCompactOperator_omega1 :
    (∃ T : ℓ^2((Ordinal.omega.{0} 1).ToType, ℝ) →L[ℝ]
        ℓ^1((Ordinal.omega.{0} 1).ToType, ℝ),
      T ≠ 0 ∧ IsCompactOperator T) ∧
    ∀ S : ℓ^2((Ordinal.omega.{0} 1).ToType, ℝ) →L[ℝ]
        ℓ^1((Ordinal.omega.{0} 1).ToType, ℝ),
      ¬ Function.Injective S := by
  classical
  refine ⟨?_, fun S ↦ not_injective_of_lt_of_uncountable not_countable_omega1
    (by norm_num) (by norm_num) S⟩
  obtain ⟨ξ₀⟩ := nonempty_omega1
  let T : ℓ^2((Ordinal.omega.{0} 1).ToType, ℝ) →L[ℝ] ℓ^1((Ordinal.omega.{0} 1).ToType, ℝ) :=
    (lp.evalCLM ℝ (fun _ : (Ordinal.omega.{0} 1).ToType ↦ ℝ) 2 ξ₀).smulRight
      (lp.single 1 ξ₀ (1 : ℝ))
  refine ⟨T, fun h0 ↦ ?_, isCompactOperator_of_lt_general (by norm_num) (by norm_num) T⟩
  have hval := congrArg
    (fun R : ℓ^2((Ordinal.omega.{0} 1).ToType, ℝ) →L[ℝ]
        ℓ^1((Ordinal.omega.{0} 1).ToType, ℝ) ↦ R (lp.single 2 ξ₀ 1) ξ₀) h0
  simp [T] at hval

/-- **Sharpness of `q < p` on `ω₁`**: reversing the exponents to `1 ≤ 2` on the uncountable index
set `ω₁ = (Ordinal.omega 1).ToType`, there exists an injective continuous linear contraction
`J : ℓ^1(ω₁, ℝ) →L[ℝ] ℓ^2(ω₁, ℝ)` with `‖J‖ ≤ 1` that is not compact. -/
theorem exists_injective_not_isCompactOperator_omega1 :
    ∃ J : ℓ^1((Ordinal.omega.{0} 1).ToType, ℝ) →L[ℝ]
        ℓ^2((Ordinal.omega.{0} 1).ToType, ℝ),
      Function.Injective J ∧ ‖J‖ ≤ 1 ∧ ¬ IsCompactOperator J := by
  have : Infinite (Ordinal.omega.{0} 1).ToType := infinite_omega1
  have hpq : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  exact ⟨inclusionCLM ℝ (fun _ : (Ordinal.omega.{0} 1).ToType ↦ ℝ) hpq,
    inclusionCLM_injective hpq, norm_inclusionCLM_le hpq,
    not_isCompactOperator_inclusionCLM hpq⟩

/-- **Sharpness of `¬ Countable Γ₁` in `lp.not_injective_of_lt_of_uncountable`**: on the countable
index set `ℕ`, for all `1 ≤ p, q ≤ ∞` over `ℝ` or `ℂ` (in particular for `1 ≤ q < p < ∞`), the
geometric diagonal multiplier `(W x)_n = 2^{-n} x_n` is an injective continuous linear operator
`ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^q(ℕ, 𝕜)` with `‖W‖ ≤ 2`. -/
theorem exists_injective_nat_of_all (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ W : ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^q(ℕ, 𝕜), Function.Injective W ∧ ‖W‖ ≤ 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hgeom_bound (x : ℓ^p(ℕ, 𝕜)) (n : ℕ) :
      ‖((2 : 𝕜)⁻¹) ^ n * x n‖ ≤ ‖x‖ * (1 / 2 : ℝ) ^ n := by
    rw [norm_mul, norm_pow, norm_inv, RCLike.norm_ofNat, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm hp0 x n) (by positivity)
  let W : ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^q(ℕ, 𝕜) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun n ↦ ((2 : 𝕜)⁻¹) ^ n * x n,
          Memℓp.of_norm_le_geometric (by norm_num) (by norm_num) (hgeom_bound x) hq0⟩
        map_add' := fun x y ↦ by ext n; exact mul_add _ (x n) (y n)
        map_smul' := fun c x ↦ by
          ext n
          change ((2 : 𝕜)⁻¹) ^ n * (c * x n) = c * (((2 : 𝕜)⁻¹) ^ n * x n)
          ring }
      2 fun x ↦ by
        calc ‖(⟨fun n ↦ ((2 : 𝕜)⁻¹) ^ n * x n,
                Memℓp.of_norm_le_geometric (by norm_num) (by norm_num) (hgeom_bound x) hq0⟩ :
                ℓ^q(ℕ, 𝕜))‖
            ≤ ‖x‖ * (1 - 1 / 2 : ℝ)⁻¹ :=
              lp.norm_le_of_norm_le_geometric (by norm_num) (by norm_num) (hgeom_bound x)
          _ = 2 * ‖x‖ := by ring
  refine ⟨W, fun x y hxy ↦ lp.ext (funext fun n ↦ ?_),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  · have hn := congrArg (fun z : ℓ^q(ℕ, 𝕜) ↦ z n) hxy
    change ((2 : 𝕜)⁻¹) ^ n * x n = ((2 : 𝕜)⁻¹) ^ n * y n at hn
    exact mul_left_cancel₀ (pow_ne_zero n (inv_ne_zero two_ne_zero)) hn
  · calc ‖W x‖ ≤ ‖x‖ * (1 - 1 / 2 : ℝ)⁻¹ :=
          lp.norm_le_of_norm_le_geometric (by norm_num) (by norm_num) (hgeom_bound x)
      _ = 2 * ‖x‖ := by ring

end lp

end

end
