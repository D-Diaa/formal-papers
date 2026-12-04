module

public import PaperLib.Analysis.Normed.WeaklyCompactGenerated.ProjectiveResolution

import Mathlib.Analysis.Normed.Module.HahnBanach
import PaperLib.Analysis.Normed.Lp.TransfinitePitt
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# The Amir–Lindenstrauss Embedding Theorem

This module proves the Amir–Lindenstrauss embedding theorem: every weakly compactly generated (WCG)
Banach space `X` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) admits a contractive continuous linear injection
`T : X →L[𝕜] C₀(Γ, 𝕜)` into the Banach space of functions vanishing at infinity on a discrete
index set `Γ` of cardinality at most the topological density character of `X`.

## Main declarations (in `PaperLib`)

* `NormedSpace.exists_injective_to_zeroAtInfty_nat_of_separableSpace`: every separable normed
  space `X` over `[RCLike 𝕜]` admits a contractive continuous linear injection
  `T : X →L[𝕜] C₀(ℕ, 𝕜)`.
* `NormedSpace.IsWeaklyCompactlyGenerated.exists_injective_to_zeroAtInfty`:
  **Amir–Lindenstrauss embedding theorem** — every WCG Banach space `X : Type u` over `[RCLike 𝕜]`
  admits a discrete index space `Γ : Type u` and a contractive continuous linear injection
  `T : X →L[𝕜] C₀(Γ, 𝕜)`.
* `NormedSpace.IsWeaklyCompactlyGenerated.exists_injective_to_zeroAtInfty_of_densityCharacter_le`:
  **density-character refinement** — for every WCG Banach space `X : Type u` over `[RCLike 𝕜]`
  and every discrete index space `Δ : Type v` with `lift (densityCharacter X) ≤ lift #Δ`, there
  exists a contractive continuous linear injection `T : X →L[𝕜] C₀(Δ, 𝕜)`.
* `lp.exists_injective_to_zeroAtInfty_two_Iio_omega_one`: contractive continuous linear injection
  from the non-separable Hilbert space `ℓ²(Set.Iio ω₁, ℝ)` into `C₀(Set.Iio ω₁, ℝ)`.
-/

public section

open Filter Function Metric Set Topology
open scoped Cardinal ENNReal Ordinal ZeroAtInfty

universe u v

namespace PaperLib

/-! ### Separable Normed Spaces Embed into `C₀(ℕ, 𝕜)` -/

namespace NormedSpace

/-- Every separable normed space `X` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) admits a contractive
continuous linear injection `T : X →L[𝕜] C₀(ℕ, 𝕜)` (`‖T‖ ≤ 1`), constructed from Hahn–Banach
norm-attaining functionals on a countable dense sequence weighted by `2⁻ⁿ`. -/
theorem exists_injective_to_zeroAtInfty_nat_of_separableSpace
    (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [_root_.TopologicalSpace.SeparableSpace X] :
    ∃ T : X →L[𝕜] C₀(ℕ, 𝕜), Function.Injective T ∧ ‖T‖ ≤ 1 := by
  obtain ⟨x, hx_dense⟩ := _root_.TopologicalSpace.exists_dense_seq X
  choose f hf_norm hf_val using fun n : ℕ ↦ exists_dual_vector'' 𝕜 (x n)
  let w : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ n
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by positivity
  have hw_le_one : ∀ n : ℕ, w n ≤ 1 := fun n ↦ pow_le_one₀ (by positivity) (by norm_num)
  have hw_tendsto : Tendsto w atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hterm_norm : ∀ (u : X) (n : ℕ), ‖((w n : ℝ) : 𝕜) * f n u‖ ≤ w n * ‖u‖ := fun u n ↦ by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hw_pos n)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_pos n).le
    exact ((f n).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg u)).trans_eq (one_mul _))
  have hterm_tendsto : ∀ u : X,
      Tendsto (fun n : ℕ ↦ ((w n : ℝ) : 𝕜) * f n u) cofinite (𝓝 0) := fun u ↦ by
    rw [Nat.cofinite_eq_atTop, NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    have hmul : Tendsto (fun n : ℕ ↦ w n * ‖u‖) atTop (𝓝 0) := by
      simpa using hw_tendsto.mul_const ‖u‖
    filter_upwards [hmul.eventually (gt_mem_nhds hε)] with n hn
    exact (hterm_norm u n).trans_lt hn
  let L₀ : X →ₗ[𝕜] C₀(ℕ, 𝕜) :=
    { toFun := fun u ↦ ZeroAtInftyContinuousMap.mkOfDiscrete
        (fun n : ℕ ↦ ((w n : ℝ) : 𝕜) * f n u) (hterm_tendsto u)
      map_add' := fun u v ↦ by
        ext n
        simp [map_add, mul_add]
      map_smul' := fun c u ↦ by
        ext n
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_smul, smul_eq_mul,
          RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply]
        ring }
  let T : X →L[𝕜] C₀(ℕ, 𝕜) :=
    L₀.mkContinuous 1 fun u ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg u)).mpr fun n ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete
        (fun k : ℕ ↦ ((w k : ℝ) : 𝕜) * f k u) (hterm_tendsto u) n‖ ≤ ‖u‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact (hterm_norm u n).trans ((mul_le_mul_of_nonneg_right (hw_le_one n)
        (norm_nonneg u)).trans_eq (one_mul ‖u‖))
  refine ⟨T, (injective_iff_map_eq_zero T).mpr fun u hu ↦ ?_,
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  have hf_zero : ∀ n : ℕ, f n u = 0 := fun n ↦ by
    have h0 : (T u) n = 0 := congrArg (fun g : C₀(ℕ, 𝕜) ↦ g n) hu
    change ZeroAtInftyContinuousMap.mkOfDiscrete
      (fun k : ℕ ↦ ((w k : ℝ) : 𝕜) * f k u) (hterm_tendsto u) n = 0 at h0
    rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete] at h0
    exact (mul_eq_zero.mp h0).resolve_left (RCLike.ofReal_ne_zero.mpr (hw_pos n).ne')
  have hu_norm : ‖u‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hx_dense u) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hn
    have hxn : ‖x n‖ ≤ ‖u - x n‖ := by
      have heq : ((‖x n‖ : ℝ) : 𝕜) = f n (x n - u) := by
        rw [map_sub, hf_val n, hf_zero n, sub_zero]
      calc ‖x n‖ = ‖((‖x n‖ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_norm]
        _ = ‖f n (x n - u)‖ := by rw [heq]
        _ ≤ ‖f n‖ * ‖x n - u‖ := (f n).le_opNorm _
        _ ≤ 1 * ‖x n - u‖ := mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg _)
        _ = ‖u - x n‖ := by rw [one_mul, norm_sub_rev]
    have htri : ‖u‖ ≤ ‖u - x n‖ + ‖x n‖ := by
      simpa [sub_add_cancel] using norm_add_le (u - x n) (x n)
    linarith
  exact norm_le_zero_iff.mp hu_norm

/-! ### Transfinite PRI Step Helpers -/

section AmirLindenstraussHelpers

private lemma isClosed_range_of_comp_self {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {Q : Y →L[𝕜] Y} (hQ : Q.comp Q = Q) :
    IsClosed (LinearMap.range (Q : Y →ₗ[𝕜] Y) : Set Y) := by
  have heq : (LinearMap.range (Q : Y →ₗ[𝕜] Y) : Set Y) = {y : Y | Q y = y} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y, hy⟩⟩
    rintro ⟨x, rfl⟩
    exact DFunLike.congr_fun hQ x
  rw [heq]
  exact isClosed_eq Q.continuous continuous_id

private lemma surjective_codRestrict_range {𝕜 Y : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] (Q : Y →L[𝕜] Y) :
    Function.Surjective (Q.codRestrict (LinearMap.range (Q : Y →ₗ[𝕜] Y)) fun y ↦ ⟨y, rfl⟩) := by
  rintro ⟨z, y, rfl⟩
  exact ⟨y, Subtype.ext rfl⟩

private lemma max_aleph0_card_lt_of_lt_ord {κ : Cardinal.{u}} (hunc : Cardinal.aleph0 < κ)
    {α : Ordinal.{u}} (hα : α < κ.ord) :
    max Cardinal.aleph0 α.card < κ :=
  max_lt hunc (Cardinal.lt_ord.mp hα)

private noncomputable def sigmaZeroAtInftyCLM {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type u} {Γ : ι → Type u} [∀ i, TopologicalSpace (Γ i)] [∀ i, DiscreteTopology (Γ i)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Z : ι → Type u} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (q : ∀ i, Y →L[𝕜] Z i) (T : ∀ i, Z i →L[𝕜] C₀(Γ i, 𝕜))
    (hq_bound : ∀ i, ‖q i‖ ≤ 2) (hT_bound : ∀ i, ‖T i‖ ≤ 1)
    (hfin_step : ∀ (y : Y) {ε : ℝ}, 0 < ε → {i : ι | ε ≤ ‖q i y‖}.Finite) :
    let _ : TopologicalSpace (Σ i, Γ i) := ⊥
    Y →L[𝕜] C₀(Σ i, Γ i, 𝕜) := by
  let _ : TopologicalSpace (Σ i, Γ i) := ⊥
  have : DiscreteTopology (Σ i, Γ i) := ⟨rfl⟩
  let φ : Y → (Σ i, Γ i) → 𝕜 := fun y p ↦ ((2⁻¹ : ℝ) : 𝕜) * T p.1 (q p.1 y) p.2
  have hpoint_bound : ∀ (y : Y) (p : Σ i, Γ i), ‖φ y p‖ ≤ 2⁻¹ * ‖q p.1 y‖ := fun y p ↦ by
    dsimp only [φ]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖T p.1 (q p.1 y) p.2‖ ≤ ‖T p.1 (q p.1 y)‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖T p.1‖ * ‖q p.1 y‖ := (T p.1).le_opNorm _
      _ ≤ 1 * ‖q p.1 y‖ := mul_le_mul_of_nonneg_right (hT_bound p.1) (norm_nonneg _)
      _ = ‖q p.1 y‖ := one_mul _
  have ht : ∀ y : Y, Tendsto (φ y) cofinite (𝓝 0) := fun y ↦ by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    rw [eventually_cofinite]
    let S : Set ι := {i : ι | 2 * ε ≤ ‖q i y‖}
    have hS : S.Finite := hfin_step y (by positivity)
    let B : ∀ i : ι, Set (Γ i) := fun i ↦ {γ : Γ i | ¬ ‖T i (q i y) γ‖ < 2 * ε}
    have hB : ∀ i : ι, (B i).Finite := fun i ↦
      eventually_cofinite.mp
        (NormedAddGroup.tendsto_nhds_zero.mp (T i (q i y)).tendsto_cofinite (2 * ε) (by positivity))
    refine (hS.sigma fun i _ ↦ hB i).subset fun p hp ↦ ?_
    rw [Set.mem_ofPred_eq, not_lt] at hp
    have h1 : 2 * ε ≤ ‖q p.1 y‖ := by
      have hle := hp.trans (hpoint_bound y p)
      linarith
    have h2 : ¬ ‖T p.1 (q p.1 y) p.2‖ < 2 * ε := by
      rw [not_lt]
      have hmul : 2⁻¹ * ‖T p.1 (q p.1 y) p.2‖ = ‖φ y p‖ := by
        dsimp only [φ]
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      linarith
    exact ⟨h1, h2⟩
  let L₀ : Y →ₗ[𝕜] C₀(Σ i, Γ i, 𝕜) :=
    { toFun := fun y ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (φ y) (ht y)
      map_add' := fun y₁ y₂ ↦ by
        ext p
        simp [φ, map_add, mul_add]
      map_smul' := fun c y ↦ by
        ext p
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, φ, map_smul, smul_eq_mul,
          RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply]
        ring }
  refine L₀.mkContinuous 1 fun y ↦ ?_
  rw [one_mul]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg y)).mpr fun p ↦ ?_
  change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (φ y) (ht y) p‖ ≤ ‖y‖
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  calc ‖φ y p‖ ≤ 2⁻¹ * ‖q p.1 y‖ := hpoint_bound y p
    _ ≤ 2⁻¹ * (‖q p.1‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((q p.1).le_opNorm y) (by positivity)
    _ ≤ 2⁻¹ * (2 * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hq_bound p.1) (norm_nonneg y)) (by positivity)
    _ = ‖y‖ := by ring

private lemma sigmaZeroAtInftyCLM_apply {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type u} {Γ : ι → Type u} [∀ i, TopologicalSpace (Γ i)] [∀ i, DiscreteTopology (Γ i)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Z : ι → Type u} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (q : ∀ i, Y →L[𝕜] Z i) (T : ∀ i, Z i →L[𝕜] C₀(Γ i, 𝕜))
    (hq_bound : ∀ i, ‖q i‖ ≤ 2) (hT_bound : ∀ i, ‖T i‖ ≤ 1)
    (hfin_step : ∀ (y : Y) {ε : ℝ}, 0 < ε → {i : ι | ε ≤ ‖q i y‖}.Finite)
    (y : Y) (p : Σ i, Γ i) :
    let _ : TopologicalSpace (Σ i, Γ i) := ⊥
    sigmaZeroAtInftyCLM q T hq_bound hT_bound hfin_step y p =
      ((2⁻¹ : ℝ) : 𝕜) * T p.1 (q p.1 y) p.2 := by
  let _ : TopologicalSpace (Σ i, Γ i) := ⊥
  have : DiscreteTopology (Σ i, Γ i) := ⟨rfl⟩
  dsimp only [sigmaZeroAtInftyCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) p

private lemma sigmaZeroAtInftyCLM_norm_le {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type u} {Γ : ι → Type u} [∀ i, TopologicalSpace (Γ i)] [∀ i, DiscreteTopology (Γ i)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Z : ι → Type u} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (q : ∀ i, Y →L[𝕜] Z i) (T : ∀ i, Z i →L[𝕜] C₀(Γ i, 𝕜))
    (hq_bound : ∀ i, ‖q i‖ ≤ 2) (hT_bound : ∀ i, ‖T i‖ ≤ 1)
    (hfin_step : ∀ (y : Y) {ε : ℝ}, 0 < ε → {i : ι | ε ≤ ‖q i y‖}.Finite) :
    let _ : TopologicalSpace (Σ i, Γ i) := ⊥
    ‖sigmaZeroAtInftyCLM q T hq_bound hT_bound hfin_step‖ ≤ 1 := by
  let _ : TopologicalSpace (Σ i, Γ i) := ⊥
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg y)).mpr fun p ↦ ?_
  rw [sigmaZeroAtInftyCLM_apply, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
  calc 2⁻¹ * ‖T p.1 (q p.1 y) p.2‖
      ≤ 2⁻¹ * ‖T p.1 (q p.1 y)‖ :=
        mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _) (by positivity)
    _ ≤ 2⁻¹ * (‖T p.1‖ * ‖q p.1 y‖) :=
        mul_le_mul_of_nonneg_left ((T p.1).le_opNorm _) (by positivity)
    _ ≤ 2⁻¹ * (1 * ‖q p.1 y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hT_bound p.1) (norm_nonneg _)) (by positivity)
    _ ≤ 2⁻¹ * (1 * (‖q p.1‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((q p.1).le_opNorm y) zero_le_one) (by positivity)
    _ ≤ 2⁻¹ * (1 * (2 * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hq_bound p.1) (norm_nonneg y)) zero_le_one) (by positivity)
    _ = ‖y‖ := by ring

private lemma sigmaZeroAtInftyCLM_injective {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type u} {Γ : ι → Type u} [∀ i, TopologicalSpace (Γ i)] [∀ i, DiscreteTopology (Γ i)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Z : ι → Type u} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (q : ∀ i, Y →L[𝕜] Z i) (T : ∀ i, Z i →L[𝕜] C₀(Γ i, 𝕜))
    (hq_bound : ∀ i, ‖q i‖ ≤ 2) (hT_bound : ∀ i, ‖T i‖ ≤ 1)
    (hfin_step : ∀ (y : Y) {ε : ℝ}, 0 < ε → {i : ι | ε ≤ ‖q i y‖}.Finite)
    (hT_inj : ∀ i, Function.Injective (T i))
    (hq_sep : ∀ y : Y, (∀ i, q i y = 0) → y = 0) :
    let _ : TopologicalSpace (Σ i, Γ i) := ⊥
    Function.Injective (sigmaZeroAtInftyCLM q T hq_bound hT_bound hfin_step) := by
  let _ : TopologicalSpace (Σ i, Γ i) := ⊥
  rw [injective_iff_map_eq_zero]
  intro y hy
  refine hq_sep y fun i ↦ ?_
  have hTi : T i (q i y) = 0 := by
    ext γ
    have h0 : sigmaZeroAtInftyCLM q T hq_bound hT_bound hfin_step y ⟨i, γ⟩ = 0 :=
      congrArg (fun g : C₀(Σ i, Γ i, 𝕜) ↦ g ⟨i, γ⟩) hy
    rw [sigmaZeroAtInftyCLM_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (RCLike.ofReal_ne_zero.mpr (by positivity : (2⁻¹ : ℝ) ≠ 0))
  exact (injective_iff_map_eq_zero (T i)).mp (hT_inj i) (q i y) hTi

end AmirLindenstraussHelpers

/-! ### Amir–Lindenstrauss Embedding Theorem -/

/-- **Amir–Lindenstrauss Embedding Theorem**: every weakly compactly generated Banach space
`X : Type u` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) admits a discrete index space `Γ : Type u` and a
contractive continuous linear injection `T : X →L[𝕜] C₀(Γ, 𝕜)` (`‖T‖ ≤ 1`). -/
theorem IsWeaklyCompactlyGenerated.exists_injective_to_zeroAtInfty
    {𝕜 : Type*} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hX : IsWeaklyCompactlyGenerated 𝕜 X) :
    ∃ (Γ : Type u) (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ)
      (T : X →L[𝕜] C₀(Γ, 𝕜)), Function.Injective T ∧ ‖T‖ ≤ 1 := by
  let Motive : Cardinal.{u} → Prop := fun κ ↦
    ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      IsWeaklyCompactlyGenerated 𝕜 Y → TopologicalSpace.densityCharacter Y = κ →
      ∃ (Γ : Type u) (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ)
        (T : Y →L[𝕜] C₀(Γ, 𝕜)), Function.Injective T ∧ ‖T‖ ≤ 1
  suffices hmain : ∀ κ : Cardinal.{u}, Motive κ from
    hmain (TopologicalSpace.densityCharacter X) X hX rfl
  intro κ
  refine
    (wellFounded_lt : WellFounded ((· < ·) : Cardinal.{u} → Cardinal.{u} → Prop)).induction κ ?_
  clear κ
  intro κ ih Y _ _ _ hY hY_dens
  rcases le_or_gt κ Cardinal.aleph0 with hsep_card | hunc_card
  · have : _root_.TopologicalSpace.SeparableSpace Y :=
      (TopologicalSpace.separableSpace_iff_densityCharacter_le_aleph0 Y).mpr
        (hY_dens.le.trans hsep_card)
    obtain ⟨T₀, hT₀_inj, hT₀_norm⟩ := exists_injective_to_zeroAtInfty_nat_of_separableSpace 𝕜 Y
    let Γ : Type u := ULift.{u} ℕ
    let _ : TopologicalSpace Γ := ⊥
    have : DiscreteTopology Γ := ⟨rfl⟩
    let e : C₀(ℕ, 𝕜) ≃ₗᵢ[𝕜] C₀(Γ, 𝕜) :=
      ZeroAtInftyContinuousMap.congrLeft 𝕜 𝕜 Equiv.ulift.symm.toHomeomorphOfDiscrete
    let T : Y →L[𝕜] C₀(Γ, 𝕜) := e.toLinearIsometry.toContinuousLinearMap.comp T₀
    refine ⟨Γ, inferInstance, inferInstance, T, fun y₁ y₂ h ↦ hT₀_inj (e.injective h), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    change ‖e (T₀ y)‖ ≤ ‖y‖
    rw [e.norm_map]
    exact (T₀.le_opNorm y).trans
      ((mul_le_mul_of_nonneg_right hT₀_norm (norm_nonneg y)).trans_eq (one_mul _))
  · have hunc : Cardinal.aleph0 < TopologicalSpace.densityCharacter Y := hY_dens ▸ hunc_card
    obtain ⟨P, hP⟩ := hY.exists_isProjectiveResolution hunc
    let μ₀ : Ordinal.{u} := (TopologicalSpace.densityCharacter Y).ord
    let Q : μ₀.ToType → Y →L[𝕜] Y := fun α ↦ P (Order.succ α.toOrd.1) - P α.toOrd.1
    let Yα : μ₀.ToType → Submodule 𝕜 Y := fun α ↦ LinearMap.range (Q α : Y →ₗ[𝕜] Y)
    have hYα_closed : ∀ α : μ₀.ToType, IsClosed (Yα α : Set Y) := fun α ↦
      isClosed_range_of_comp_self (hP.succ_sub_comp_self α.toOrd.2)
    have hYα_complete : ∀ α : μ₀.ToType, CompleteSpace (Yα α) := fun α ↦
      (hYα_closed α).completeSpace_coe
    let q : ∀ α : μ₀.ToType, Y →L[𝕜] Yα α := fun α ↦
      (Q α).codRestrict (Yα α) fun y ↦ ⟨y, rfl⟩
    have hYα_wcg : ∀ α : μ₀.ToType, IsWeaklyCompactlyGenerated 𝕜 (Yα α) := fun α ↦
      hY.of_surjective (surjective_codRestrict_range (Q α))
    have hYα_lt : ∀ α : μ₀.ToType, TopologicalSpace.densityCharacter (Yα α) < κ := fun α ↦
      (hP.densityCharacter_range_succ_sub_le α.toOrd.2).trans_lt
        ((max_aleph0_card_lt_of_lt_ord hunc α.toOrd.2).trans_eq hY_dens)
    have hrec : ∀ α : μ₀.ToType,
        ∃ (Γα : Type u) (_ : TopologicalSpace Γα) (_ : DiscreteTopology Γα)
          (Tα : Yα α →L[𝕜] C₀(Γα, 𝕜)), Function.Injective Tα ∧ ‖Tα‖ ≤ 1 := fun α ↦
      ih (TopologicalSpace.densityCharacter (Yα α)) (hYα_lt α) (Yα α) (hYα_wcg α) rfl
    choose Γα tΓα dΓα Tα hTα_inj hTα_norm using hrec
    let _ : TopologicalSpace (Σ α : μ₀.ToType, Γα α) := ⊥
    have : DiscreteTopology (Σ α : μ₀.ToType, Γα α) := ⟨rfl⟩
    have hq_bound : ∀ α : μ₀.ToType, ‖q α‖ ≤ 2 := fun α ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun y ↦
        ((Q α).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hP.norm_succ_sub_le_two α.toOrd.2) (norm_nonneg y))
    have hfin_step : ∀ (y : Y) {ε : ℝ}, 0 < ε → {α : μ₀.ToType | ε ≤ ‖q α y‖}.Finite :=
      fun y {ε} hε ↦
        ((hP.finite_norm_sub_ge y hε).preimage
          (Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective).injOn).subset
          fun α hα ↦ ⟨α.toOrd.2, hα⟩
    have hq_sep : ∀ y : Y, (∀ α : μ₀.ToType, q α y = 0) → y = 0 := fun y hy ↦
      hP.eq_zero_of_forall_succ_sub_eq_zero fun α hα ↦ by
        let α' : μ₀.ToType := Ordinal.ToType.mk ⟨α, hα⟩
        have hα'_ord : α'.toOrd.1 = α :=
          congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
        have hval := congrArg Subtype.val (hy α')
        change P (Order.succ α'.toOrd.1) y - P α'.toOrd.1 y = 0 at hval
        rwa [hα'_ord] at hval
    exact ⟨Σ α : μ₀.ToType, Γα α, inferInstance, inferInstance,
      sigmaZeroAtInftyCLM q Tα hq_bound hTα_norm hfin_step,
      sigmaZeroAtInftyCLM_injective q Tα hq_bound hTα_norm hfin_step hTα_inj hq_sep,
      sigmaZeroAtInftyCLM_norm_le q Tα hq_bound hTα_norm hfin_step⟩

/-! ### Density-Character Refinement -/

section ExtendByZeroHelpers

private noncomputable def extendByZeroCLM {𝕜 : Type*} [RCLike 𝕜]
    {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ]
    {Δ : Type v} [TopologicalSpace Δ] [DiscreteTopology Δ]
    (A : Set Γ) (ι : A ↪ Δ) : C₀(Γ, 𝕜) →L[𝕜] C₀(Δ, 𝕜) := by
  classical
  let φ : C₀(Γ, 𝕜) → Δ → 𝕜 := fun f ↦ Function.extend ι (fun a : A ↦ f a.1) (fun _ ↦ 0)
  have hpoint_bound : ∀ (f : C₀(Γ, 𝕜)) (δ : Δ), ‖φ f δ‖ ≤ ‖f‖ := fun f δ ↦ by
    dsimp only [φ]
    by_cases hδ : ∃ a : A, ι a = δ
    · obtain ⟨a, rfl⟩ := hδ
      rw [ι.injective.extend_apply]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm f a.1
    · rw [Function.extend_apply' _ _ _ hδ]
      simp
  have ht : ∀ f : C₀(Γ, 𝕜), Tendsto (φ f) cofinite (𝓝 0) := fun f ↦ by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    rw [eventually_cofinite]
    have hfin : {γ : Γ | ¬ ‖f γ‖ < ε}.Finite :=
      eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite ε hε)
    have hsub : {a : A | ¬ ‖f a.1‖ < ε}.Finite :=
      hfin.preimage Subtype.val_injective.injOn
    refine (hsub.image ι).subset fun δ hδ ↦ ?_
    rw [Set.mem_ofPred_eq, not_lt] at hδ
    by_cases hrange : ∃ a : A, ι a = δ
    · obtain ⟨a, rfl⟩ := hrange
      refine ⟨a, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, not_lt]
      simpa [φ, ι.injective.extend_apply] using hδ
    · exfalso
      have h0 : φ f δ = 0 := Function.extend_apply' _ _ _ hrange
      rw [h0, norm_zero] at hδ
      linarith
  let L₀ : C₀(Γ, 𝕜) →ₗ[𝕜] C₀(Δ, 𝕜) :=
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (φ f) (ht f)
      map_add' := fun f g ↦ by
        ext δ
        dsimp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_add,
          Pi.add_apply, φ]
        by_cases hδ : ∃ a : A, ι a = δ
        · obtain ⟨a, rfl⟩ := hδ
          simp [ι.injective.extend_apply]
        · simp [Function.extend_apply' _ _ _ hδ]
      map_smul' := fun c f ↦ by
        ext δ
        dsimp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_smul,
          Pi.smul_apply, RingHom.id_apply, φ]
        by_cases hδ : ∃ a : A, ι a = δ
        · obtain ⟨a, rfl⟩ := hδ
          simp [ι.injective.extend_apply]
        · simp [Function.extend_apply' _ _ _ hδ] }
  refine L₀.mkContinuous 1 fun f ↦ ?_
  rw [one_mul]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun δ ↦ ?_
  change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (φ f) (ht f) δ‖ ≤ ‖f‖
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  exact hpoint_bound f δ

private lemma extendByZeroCLM_apply {𝕜 : Type*} [RCLike 𝕜]
    {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ]
    {Δ : Type v} [TopologicalSpace Δ] [DiscreteTopology Δ]
    (A : Set Γ) (ι : A ↪ Δ) (f : C₀(Γ, 𝕜)) (δ : Δ) :
    extendByZeroCLM A ι f δ = Function.extend ι (fun b : A ↦ f b.1) (fun _ ↦ 0) δ := by
  dsimp only [extendByZeroCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) δ

private lemma extendByZeroCLM_apply_emb {𝕜 : Type*} [RCLike 𝕜]
    {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ]
    {Δ : Type v} [TopologicalSpace Δ] [DiscreteTopology Δ]
    (A : Set Γ) (ι : A ↪ Δ) (f : C₀(Γ, 𝕜)) (a : A) :
    extendByZeroCLM A ι f (ι a) = f a.1 := by
  rw [extendByZeroCLM_apply]
  exact ι.injective.extend_apply _ _ a

private lemma extendByZeroCLM_norm_le {𝕜 : Type*} [RCLike 𝕜]
    {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ]
    {Δ : Type v} [TopologicalSpace Δ] [DiscreteTopology Δ]
    (A : Set Γ) (ι : A ↪ Δ) :
    ‖(extendByZeroCLM A ι : C₀(Γ, 𝕜) →L[𝕜] C₀(Δ, 𝕜))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun δ ↦ ?_
  rw [extendByZeroCLM_apply]
  by_cases hδ : ∃ a : A, ι a = δ
  · obtain ⟨a, rfl⟩ := hδ
    rw [ι.injective.extend_apply]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm f a.1
  · rw [Function.extend_apply' _ _ _ hδ]
    simp

end ExtendByZeroHelpers

/-- **Density-Character Refinement of the Amir–Lindenstrauss Theorem**: if `X : Type u` is a
weakly compactly generated Banach space over `[RCLike 𝕜]` and `Δ : Type v` is any discrete index
space with `lift (densityCharacter X) ≤ lift #Δ`, then there exists a contractive continuous
linear injection `T : X →L[𝕜] C₀(Δ, 𝕜)` (`‖T‖ ≤ 1`). -/
theorem IsWeaklyCompactlyGenerated.exists_injective_to_zeroAtInfty_of_densityCharacter_le
    {𝕜 : Type*} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hX : IsWeaklyCompactlyGenerated 𝕜 X)
    (Δ : Type v) [TopologicalSpace Δ] [DiscreteTopology Δ]
    (hcard : Cardinal.lift.{v} (TopologicalSpace.densityCharacter X) ≤ Cardinal.lift.{u} #Δ) :
    ∃ T : X →L[𝕜] C₀(Δ, 𝕜), Function.Injective T ∧ ‖T‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact ⟨0, Function.injective_of_subsingleton (f := (0 : X →L[𝕜] C₀(Δ, 𝕜))), by simp⟩
  · have : Infinite X := Module.Free.infinite 𝕜 X
    have haleph0 : Cardinal.aleph0 ≤ TopologicalSpace.densityCharacter X :=
      TopologicalSpace.aleph0_le_densityCharacter X
    obtain ⟨W, hW_dense, hW_card⟩ := TopologicalSpace.exists_dense_card_eq_densityCharacter X
    have : Nonempty W := (hW_dense.nonempty_iff.mpr inferInstance).to_subtype
    obtain ⟨Γ, _, _, T₀, hT₀_inj, hT₀_norm⟩ := hX.exists_injective_to_zeroAtInfty
    let A : Set Γ := ⋃ w : W, {γ : Γ | T₀ w.1 γ ≠ 0}
    have hA_card : #A ≤ TopologicalSpace.densityCharacter X := by
      have hsupp : ∀ w : W, #{γ : Γ | T₀ w.1 γ ≠ 0} ≤ Cardinal.aleph0 := fun w ↦
        Cardinal.le_aleph0_iff_set_countable.mpr
          (ZeroAtInftyContinuousMap.countable_support (T₀ w.1))
      calc #A ≤ #W * ⨆ w : W, #{γ : Γ | T₀ w.1 γ ≠ 0} := Cardinal.mk_iUnion_le _
        _ ≤ #W * Cardinal.aleph0 := mul_le_mul_of_nonneg_left (ciSup_le hsupp) zero_le
        _ = (TopologicalSpace.densityCharacter X) * Cardinal.aleph0 := by rw [hW_card]
        _ ≤ (TopologicalSpace.densityCharacter X) * (TopologicalSpace.densityCharacter X) :=
            mul_le_mul_of_nonneg_left haleph0 zero_le
        _ = TopologicalSpace.densityCharacter X := Cardinal.mul_eq_self haleph0
    have hA_le_Δ : Cardinal.lift.{v} #A ≤ Cardinal.lift.{u} #Δ :=
      (Cardinal.lift_le.mpr hA_card).trans hcard
    obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hA_le_Δ
    let E : C₀(Γ, 𝕜) →L[𝕜] C₀(Δ, 𝕜) := extendByZeroCLM A ι
    let T : X →L[𝕜] C₀(Δ, 𝕜) := E.comp T₀
    refine ⟨T, (injective_iff_map_eq_zero T).mpr fun x hx ↦ ?_, ?_⟩
    · refine (injective_iff_map_eq_zero T₀).mp hT₀_inj x ?_
      ext γ
      by_cases hγA : γ ∈ A
      · have hval : T x (ι ⟨γ, hγA⟩) = 0 := congrArg (fun g : C₀(Δ, 𝕜) ↦ g (ι ⟨γ, hγA⟩)) hx
        simpa [T, E, extendByZeroCLM_apply_emb] using hval
      · have hcont : Continuous fun u : X ↦ T₀ u γ := by
          simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
            (ZeroAtInftyContinuousMap.evalCLM 𝕜 γ).continuous.comp T₀.continuous
        have hclosed : IsClosed {u : X | T₀ u γ = 0} := isClosed_eq hcont continuous_const
        have hW_sub : W ⊆ {u : X | T₀ u γ = 0} := fun w hw ↦ by
          by_contra hne
          exact hγA (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hne⟩)
        have huniv : {u : X | T₀ u γ = 0} = Set.univ :=
          Set.eq_univ_of_forall fun u ↦ (closure_minimal hW_sub hclosed) (hW_dense u)
        exact Set.eq_univ_iff_forall.mp huniv x
    · calc ‖T‖ ≤ ‖E‖ * ‖T₀‖ := ContinuousLinearMap.opNorm_comp_le E T₀
        _ ≤ 1 * 1 := mul_le_mul (extendByZeroCLM_norm_le A ι) hT₀_norm (norm_nonneg T₀) zero_le_one
        _ = 1 := one_mul 1

end NormedSpace

/-! ### Application to `ℓ²(Set.Iio ω₁, ℝ)` -/

namespace lp

/-- On the uncountable index type `Set.Iio (Ordinal.omega 1 : Ordinal.{0})`, the non-separable
reflexive Hilbert sequence space `ℓ²(Set.Iio ω₁, ℝ)` admits a contractive continuous linear
injection into `C₀(Set.Iio ω₁, ℝ)` (equipped with the discrete topology on `Set.Iio ω₁`),
contrasting with Rosenthal's transfinite Pitt theorem (`C₀(ω₁, ℝ)` admits no continuous linear
injection into `ℓ²(ω₁, ℝ)`). -/
theorem exists_injective_to_zeroAtInfty_two_Iio_omega_one :
    let _ : TopologicalSpace (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) := ⊥
    ∃ T : _root_.lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2 →L[ℝ]
        C₀(Set.Iio (Ordinal.omega 1 : Ordinal.{0}), ℝ),
      Function.Injective T ∧ ‖T‖ ≤ 1 := by
  have : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    Cardinal.aleph0_lt_mk_iff.mp (by simp)
  let Δ : Type 1 := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
  let _ : TopologicalSpace Δ := ⊥
  have : DiscreteTopology Δ := ⟨rfl⟩
  have hwcg : NormedSpace.IsWeaklyCompactlyGenerated ℝ (_root_.lp (fun _ : Δ ↦ ℝ) 2) :=
    isWeaklyCompactlyGenerated_of_one_lt ENNReal.one_lt_two ENNReal.ofNat_ne_top
  have hcard : Cardinal.lift.{1}
      (TopologicalSpace.densityCharacter (_root_.lp (fun _ : Δ ↦ ℝ) 2)) ≤ Cardinal.lift.{1} #Δ := by
    rw [densityCharacter_eq Δ (p := 2) ENNReal.ofNat_ne_top]
  exact hwcg.exists_injective_to_zeroAtInfty_of_densityCharacter_le Δ hcard

end lp

end PaperLib
