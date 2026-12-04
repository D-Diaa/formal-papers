/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.LocallyConstant.Basic

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Uniformly and Sequentially Uniformly Continuous Linear Group Representations

This module develops the general functional-analytic theory of uniformly continuous and sequentially
uniformly continuous linear group representations $\rho \colon G \to^* \mathrm{End}_{\mathbb{K}}(E)$
on locally convex topological vector spaces $E$:

1. **Uniform and sequential uniform continuity**: `IsUniformlyContinuousRep`,
   `IsSeqUniformlyContinuousRep`, filter-convergence bounds (`tendsto_uniform`,
   `tendsto_iSup_zero`), and the implication from uniform continuity to sequential uniform
   continuity.
2. **Invariant supremum seminorms and equicontinuity criteria**: `orbitSupSeminorm` together with
   its `G`-invariance (`orbitSupSeminorm_map_mul`), criteria on
   `TauCeti.finestLocallyConvexTopology E` from pointwise boundedness and from finite orbits, lower
   semicontinuity of `orbitSupSeminorm`, barrelled-space Banach--Steinhaus criteria
   (`isUniformlyContinuousRep_of_barrelled_of_bddAbove`,
   `isUniformlyContinuousRep_of_barrelled_of_compact`), and Bourbaki barrel bridges.
3. **Open-stabilizer actions of compact groups and joint continuity**: locally constant and finite
   orbits under open-stabilizer hypotheses (`isLocallyConstant_orbit_of_open_stabilizer`,
   `finite_orbit_of_open_stabilizer`, `continuous_orbit_of_open_stabilizer`), joint continuity of
   `(g, v) ↦ ρ g v` from uniform continuity and orbit continuity on polynormable spaces
   (`continuous_uncurry_of_isUniformlyContinuousRep`), and combined uniform and joint continuity on
   `TauCeti.finestLocallyConvexTopology E`.
4. **Quotient permanence and concrete witnesses**: the induced representation `quotientRep` on
   $E / M$ for a $\rho$-invariant submodule $M$, quotient permanence
   (`IsUniformlyContinuousRep.quotient`, `IsUniformlyContinuousRep.quotient_seq`), positive
   witnesses on `EuclideanSpace ℂ (Fin 2)` (coordinate-swap action of `Multiplicative (ZMod 2)`
   with nontrivial invariant quotient, and scalar action of `Circle`) and `ℕ →₀ ℂ` with
   `TauCeti.finestLocallyConvexTopology`, and a negative sharpness witness via dyadic scaling on
   `ℝ`.

## Main declarations

- `AdelicTheta.IsUniformlyContinuousRep`, `AdelicTheta.isUniformlyContinuousRep_def`,
  `AdelicTheta.isUniformlyContinuousRep_iff`, `AdelicTheta.IsSeqUniformlyContinuousRep`,
  `AdelicTheta.isSeqUniformlyContinuousRep_def`, `AdelicTheta.isSeqUniformlyContinuousRep_iff`,
  `AdelicTheta.IsUniformlyContinuousRep.tendsto_uniform`,
  `AdelicTheta.IsUniformlyContinuousRep.tendsto_iSup_zero`,
  `AdelicTheta.isUniformlyContinuousRep_iff_forall_tendsto_iSup_zero`,
  `AdelicTheta.IsUniformlyContinuousRep.toSeqUniformlyContinuousRep`,
  `AdelicTheta.IsSeqUniformlyContinuousRep.tendsto_iSup_zero`,
  `AdelicTheta.isSeqUniformlyContinuousRep_iff_forall_tendsto_iSup_zero`
- `AdelicTheta.orbitSupSeminorm`, `AdelicTheta.orbitSupSeminorm_apply`,
  `AdelicTheta.le_orbitSupSeminorm`, `AdelicTheta.orbitSupSeminorm_map_mul`,
  `AdelicTheta.continuous_seminorm_of_finest`,
  `AdelicTheta.isUniformlyContinuousRep_of_finest_of_bddAbove`,
  `AdelicTheta.isSeqUniformlyContinuousRep_of_finest_of_bddAbove`,
  `AdelicTheta.isUniformlyContinuousRep_of_finest_of_finite_orbit`,
  `AdelicTheta.isSeqUniformlyContinuousRep_of_finest_of_finite_orbit`,
  `AdelicTheta.lowerSemicontinuous_orbitSupSeminorm`,
  `AdelicTheta.isBarrel_closedBall_orbitSupSeminorm`,
  `AdelicTheta.isUniformlyContinuousRep_of_barrelled_of_bddAbove`,
  `AdelicTheta.isSeqUniformlyContinuousRep_of_barrelled_of_bddAbove`,
  `AdelicTheta.isUniformlyContinuousRep_of_forall_isBarrel_mem_nhds`,
  `AdelicTheta.isUniformlyContinuousRep_of_barrelled_of_compact`,
  `AdelicTheta.isSeqUniformlyContinuousRep_of_barrelled_of_compact`
- `AdelicTheta.isLocallyConstant_orbit_of_open_stabilizer`,
  `AdelicTheta.finite_orbit_of_open_stabilizer`,
  `AdelicTheta.continuous_orbit_of_open_stabilizer`,
  `AdelicTheta.continuous_uncurry_of_isUniformlyContinuousRep`,
  `AdelicTheta.isUniformlyContinuousRep_of_finest_of_open_stabilizer`,
  `AdelicTheta.isSeqUniformlyContinuousRep_of_finest_of_open_stabilizer`,
  `AdelicTheta.continuous_uncurry_of_finest_of_open_stabilizer`
- `AdelicTheta.quotientRep`, `AdelicTheta.quotientRep_mk`, `AdelicTheta.quotientRep_mkQ`,
  `AdelicTheta.IsUniformlyContinuousRep.quotient`,
  `AdelicTheta.IsUniformlyContinuousRep.quotient_seq`
- `AdelicTheta.euclideanSwapRep`, `AdelicTheta.euclideanSwapWitness`,
  `AdelicTheta.circleScalarRep`, `AdelicTheta.circleScalarWitness`,
  `AdelicTheta.finsuppSwapRep`, `AdelicTheta.finsuppSwapWitness`,
  `AdelicTheta.dyadicScaleRep`, `AdelicTheta.dyadicScale_not_seqUniformlyContinuous`
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder

namespace AdelicTheta

section InternalHelpers

private lemma tendsto_iSup_zero_of_eventually_lt {G 𝕜 E ι : Type*} [Monoid G] [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (ρ : G →* (E →ₗ[𝕜] E)) {l : Filter ι} (v : ι → E)
    {p : Seminorm 𝕜 E} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ g : G, p (ρ g (v i)) < ε) :
    Tendsto (fun i ↦ ⨆ g : G, p (ρ g (v i))) l (𝓝 0) ∧
      ∀ᶠ i in l, BddAbove (Set.range fun g : G ↦ p (ρ g (v i))) := by
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · filter_upwards [h (ε / 2) (half_pos hε)] with i hi
    have hbdd : BddAbove (Set.range fun g : G ↦ p (ρ g (v i))) :=
      ⟨ε / 2, forall_mem_range.mpr fun g ↦ (hi g).le⟩
    have hnonneg : 0 ≤ ⨆ g : G, p (ρ g (v i)) :=
      (apply_nonneg p (ρ 1 (v i))).trans (le_ciSup hbdd (1 : G))
    have hle : (⨆ g : G, p (ρ g (v i))) ≤ ε / 2 := ciSup_le fun g ↦ (hi g).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  · filter_upwards [h 1 one_pos] with i hi
    exact ⟨1, forall_mem_range.mpr fun g ↦ (hi g).le⟩

private lemma finestLocallyConvexTopology_eq_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] :
    TauCeti.finestLocallyConvexTopology E =
      TauCeti.finalLocallyConvexTopology
        (fun i : Empty ↦ ((Empty.elim i : 𝕜 →ₗ[𝕜] E).restrictScalars ℝ)) := by
  rw [TauCeti.finestLocallyConvexTopology_def E]
  exact TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor
    (f := (Empty.elim : Empty → ℝ →ₗ[ℝ] E))
    (fun i : Empty ↦ ((Empty.elim i : 𝕜 →ₗ[𝕜] E).restrictScalars ℝ))
    (fun i ↦ i.elim) (fun j ↦ j.elim)

end InternalHelpers

section UniformDefs

section BasicDefs

variable {G 𝕜 E : Type*} [Monoid G] [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A linear monoid representation `ρ : G →* (E →ₗ[𝕜] E)` is *uniformly continuous*
(equivalently, equicontinuous at `0`) if for every continuous `𝕜`-seminorm `p` on `E` and every
`ε > 0`, there is a `0`-neighborhood `U` in `E` such that `p (ρ g x) < ε` for all `x ∈ U` and
all `g : G`. -/
def IsUniformlyContinuousRep (ρ : G →* (E →ₗ[𝕜] E)) : Prop :=
  ∀ p : Seminorm 𝕜 E, Continuous p → ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ g : G, p (ρ g x) < ε

/-- Definitional unfolding of `IsUniformlyContinuousRep`. -/
theorem isUniformlyContinuousRep_def (ρ : G →* (E →ₗ[𝕜] E)) :
    IsUniformlyContinuousRep ρ =
      (∀ p : Seminorm 𝕜 E, Continuous p → ∀ ε : ℝ, 0 < ε →
        ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ g : G, p (ρ g x) < ε) := rfl

/-- Characterization of `IsUniformlyContinuousRep`. -/
@[simp, grind =]
theorem isUniformlyContinuousRep_iff {ρ : G →* (E →ₗ[𝕜] E)} :
    IsUniformlyContinuousRep ρ ↔
      ∀ p : Seminorm 𝕜 E, Continuous p → ∀ ε : ℝ, 0 < ε →
        ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ g : G, p (ρ g x) < ε := Iff.rfl

/-- A linear monoid representation `ρ : G →* (E →ₗ[𝕜] E)` is *sequentially uniformly continuous*
if for every convergent sequence `u n → x` in `E`, every continuous `𝕜`-seminorm `p` on `E`, and
every `ε > 0`, eventually `p (ρ g (u n - x)) < ε` uniformly in `g : G`. -/
def IsSeqUniformlyContinuousRep (ρ : G →* (E →ₗ[𝕜] E)) : Prop :=
  ∀ (u : ℕ → E) (x : E), Tendsto u atTop (𝓝 x) →
    ∀ p : Seminorm 𝕜 E, Continuous p → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ g : G, p (ρ g (u n - x)) < ε

/-- Definitional unfolding of `IsSeqUniformlyContinuousRep`. -/
theorem isSeqUniformlyContinuousRep_def (ρ : G →* (E →ₗ[𝕜] E)) :
    IsSeqUniformlyContinuousRep ρ =
      (∀ (u : ℕ → E) (x : E), Tendsto u atTop (𝓝 x) →
        ∀ p : Seminorm 𝕜 E, Continuous p → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ g : G, p (ρ g (u n - x)) < ε) := rfl

/-- Characterization of `IsSeqUniformlyContinuousRep`. -/
@[simp, grind =]
theorem isSeqUniformlyContinuousRep_iff {ρ : G →* (E →ₗ[𝕜] E)} :
    IsSeqUniformlyContinuousRep ρ ↔
      ∀ (u : ℕ → E) (x : E), Tendsto u atTop (𝓝 x) →
        ∀ p : Seminorm 𝕜 E, Continuous p → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ g : G, p (ρ g (u n - x)) < ε := Iff.rfl

/-- A sequentially uniformly continuous representation drives the orbit supremum
`⨆ g : G, p (ρ g (u n - x))` to `0` along any convergent sequence `u → x`, with eventual
boundedness of each orbit range. -/
theorem IsSeqUniformlyContinuousRep.tendsto_iSup_zero {ρ : G →* (E →ₗ[𝕜] E)}
    (hρ : IsSeqUniformlyContinuousRep ρ) {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {p : Seminorm 𝕜 E} (hp : Continuous p) :
    Tendsto (fun n ↦ ⨆ g : G, p (ρ g (u n - x))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, BddAbove (Set.range fun g : G ↦ p (ρ g (u n - x))) :=
  tendsto_iSup_zero_of_eventually_lt ρ (fun n ↦ u n - x) (hρ u x hu p hp)

end BasicDefs

section UniformFilter

variable {G 𝕜 E : Type*} [Monoid G] [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSub E]

/-- If `ρ` is uniformly continuous and `f → x` along any filter `l`, then for every continuous
seminorm `p` and `ε > 0`, `p (ρ g (f i - x)) < ε` holds eventually along `l`, uniformly in
`g : G`. -/
theorem IsUniformlyContinuousRep.tendsto_uniform {ι : Type*} {ρ : G →* (E →ₗ[𝕜] E)}
    (hρ : IsUniformlyContinuousRep ρ) {l : Filter ι} {f : ι → E} {x : E}
    (hf : Tendsto f l (𝓝 x)) {p : Seminorm 𝕜 E} (hp : Continuous p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ g : G, p (ρ g (f i - x)) < ε := by
  obtain ⟨U, hU, hU_bound⟩ := hρ p hp ε hε
  have hsub : Tendsto (fun i ↦ f i - x) l (𝓝 0) := by
    simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := x))
  exact (hsub.eventually hU).mono fun i hi ↦ hU_bound (f i - x) hi

/-- Filter-level supremum convergence for a uniformly continuous representation: along any filter
`l` with `f → x` and any continuous seminorm `p`, `⨆ g : G, p (ρ g (f i - x))` converges to `0`
and each orbit range is eventually bounded above. -/
theorem IsUniformlyContinuousRep.tendsto_iSup_zero {ι : Type*} {ρ : G →* (E →ₗ[𝕜] E)}
    (hρ : IsUniformlyContinuousRep ρ) {l : Filter ι} {f : ι → E} {x : E}
    (hf : Tendsto f l (𝓝 x)) {p : Seminorm 𝕜 E} (hp : Continuous p) :
    Tendsto (fun i ↦ ⨆ g : G, p (ρ g (f i - x))) l (𝓝 0) ∧
      ∀ᶠ i in l, BddAbove (Set.range fun g : G ↦ p (ρ g (f i - x))) :=
  tendsto_iSup_zero_of_eventually_lt ρ (fun i ↦ f i - x) fun _ hε ↦ hρ.tendsto_uniform hf hp hε

/-- Uniform continuity of a linear representation implies sequential uniform continuity. -/
theorem IsUniformlyContinuousRep.toSeqUniformlyContinuousRep {ρ : G →* (E →ₗ[𝕜] E)}
    (hρ : IsUniformlyContinuousRep ρ) : IsSeqUniformlyContinuousRep ρ :=
  fun _ _ hu _ hp _ hε ↦ hρ.tendsto_uniform hu hp hε

end UniformFilter

section OrbitSupEquiv

universe u

/-- A linear representation `ρ` on a space with continuous subtraction is uniformly continuous
if and only if along every convergent filter `f → x` (over index types in the same universe as `E`)
and every continuous seminorm `p`, the orbit supremum `⨆ g, p (ρ g (f i - x))` converges to `0`
with eventually bounded orbits. -/
theorem isUniformlyContinuousRep_iff_forall_tendsto_iSup_zero {G 𝕜 : Type*} {E : Type u}
    [Monoid G] [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSub E] {ρ : G →* (E →ₗ[𝕜] E)} :
    IsUniformlyContinuousRep ρ ↔
      ∀ (ι : Type u) (l : Filter ι) (f : ι → E) (x : E), Tendsto f l (𝓝 x) →
        ∀ p : Seminorm 𝕜 E, Continuous p →
          Tendsto (fun i ↦ ⨆ g : G, p (ρ g (f i - x))) l (𝓝 0) ∧
            ∀ᶠ i in l, BddAbove (Set.range fun g : G ↦ p (ρ g (f i - x))) := by
  constructor
  · intro hρ ι l f x hf p hp
    exact hρ.tendsto_iSup_zero hf hp
  · intro h p hp ε hε
    obtain ⟨htend, hbdd⟩ := h E (𝓝 (0 : E)) id 0 tendsto_id p hp
    have hlt : ∀ᶠ y : E in 𝓝 (0 : E), (⨆ g : G, p (ρ g (y - 0))) < ε := by
      filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with y hy
      rw [Real.dist_eq, sub_zero] at hy
      exact (le_abs_self _).trans_lt hy
    refine ⟨{y : E | (⨆ g : G, p (ρ g (y - 0))) < ε ∧
        BddAbove (Set.range fun g : G ↦ p (ρ g (y - 0)))},
      hlt.and hbdd, fun y ⟨hy_lt, hy_bdd⟩ g ↦ ?_⟩
    simpa only [sub_zero] using (le_ciSup hy_bdd g).trans_lt hy_lt

/-- A linear representation `ρ` is sequentially uniformly continuous if and only if for every
convergent sequence `u → x` and every continuous seminorm `p`, the orbit supremum
`⨆ g, p (ρ g (u n - x))` converges to `0` with eventually bounded orbits. -/
theorem isSeqUniformlyContinuousRep_iff_forall_tendsto_iSup_zero {G 𝕜 E : Type*}
    [Monoid G] [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {ρ : G →* (E →ₗ[𝕜] E)} :
    IsSeqUniformlyContinuousRep ρ ↔
      ∀ (u : ℕ → E) (x : E), Tendsto u atTop (𝓝 x) →
        ∀ p : Seminorm 𝕜 E, Continuous p →
          Tendsto (fun n ↦ ⨆ g : G, p (ρ g (u n - x))) atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, BddAbove (Set.range fun g : G ↦ p (ρ g (u n - x))) := by
  constructor
  · intro hρ u x hu p hp
    exact hρ.tendsto_iSup_zero hu hp
  · intro h u x hu p hp ε hε
    obtain ⟨htend, hbdd⟩ := h u x hu p hp
    filter_upwards [Metric.tendsto_nhds.mp htend ε hε, hbdd] with n hn_lt hn_bdd g
    rw [Real.dist_eq, sub_zero] at hn_lt
    exact (le_ciSup hn_bdd g).trans_lt ((le_abs_self _).trans_lt hn_lt)

end OrbitSupEquiv

end UniformDefs

section OrbitSupAndEquicontinuity

section OrbitSup

variable {G 𝕜 E : Type*} [Monoid G] [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The orbit-supremum seminorm `v ↦ ⨆ g : G, p (ρ g v)` associated to a seminorm `p` with
pointwise bounded `ρ`-orbits. -/
noncomputable def orbitSupSeminorm (ρ : G →* (E →ₗ[𝕜] E)) (p : Seminorm 𝕜 E)
    (hbdd : ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) : Seminorm 𝕜 E :=
  Seminorm.of (fun v ↦ ⨆ g : G, p (ρ g v))
    (fun v₁ v₂ ↦ ciSup_le fun g ↦ by
      rw [map_add]
      exact (map_add_le_add p _ _).trans
        (add_le_add (le_ciSup (hbdd v₁) g) (le_ciSup (hbdd v₂) g)))
    (fun a v ↦ by
      have hsmul : (fun g : G ↦ p (ρ g (a • v))) = fun g : G ↦ ‖a‖ • p (ρ g v) := by
        ext g
        rw [LinearMap.map_smul, map_smul_eq_mul, smul_eq_mul]
      rw [hsmul, ← Real.smul_iSup_of_nonneg (norm_nonneg a) (fun g : G ↦ p (ρ g v)),
        smul_eq_mul])

/-- Pointwise evaluation of `orbitSupSeminorm`. -/
@[simp, grind =]
theorem orbitSupSeminorm_apply (ρ : G →* (E →ₗ[𝕜] E)) (p : Seminorm 𝕜 E)
    (hbdd : ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) (v : E) :
    orbitSupSeminorm ρ p hbdd v = ⨆ g : G, p (ρ g v) := rfl

/-- Every seminorm `p` is bounded above by its orbit-supremum seminorm
`orbitSupSeminorm ρ p hbdd`. -/
theorem le_orbitSupSeminorm (ρ : G →* (E →ₗ[𝕜] E)) (p : Seminorm 𝕜 E)
    (hbdd : ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) :
    p ≤ orbitSupSeminorm ρ p hbdd := fun v ↦ by
  have h1 : p (ρ 1 v) = p v := by rw [map_one, Module.End.one_eq_id, LinearMap.id_apply]
  rw [← h1, orbitSupSeminorm_apply]
  exact le_ciSup (hbdd v) (1 : G)

/-- Left invariance of `orbitSupSeminorm` under group actions:
`orbitSupSeminorm ρ p hbdd (ρ h v) = orbitSupSeminorm ρ p hbdd v`. -/
theorem orbitSupSeminorm_map_mul {G : Type*} [Group G] (ρ : G →* (E →ₗ[𝕜] E)) (p : Seminorm 𝕜 E)
    (hbdd : ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) (h : G) (v : E) :
    orbitSupSeminorm ρ p hbdd (ρ h v) = orbitSupSeminorm ρ p hbdd v := by
  simp only [orbitSupSeminorm_apply]
  have hleft : (⨆ g : G, p (ρ g (ρ h v))) = ⨆ g : G, p (ρ (g * h) v) := by
    congr 1
    ext g
    rw [← mul_apply_eq_comp, ← map_mul]
  have hbdd_mul : BddAbove (Set.range fun g : G ↦ p (ρ (g * h) v)) := by
    obtain ⟨M, hM⟩ := hbdd (ρ h v)
    refine ⟨M, forall_mem_range.mpr fun g ↦ ?_⟩
    rw [map_mul, mul_apply_eq_comp]
    exact hM (mem_range_self g)
  rw [hleft]
  refine le_antisymm (ciSup_le fun g ↦ le_ciSup (hbdd v) (g * h)) (ciSup_le fun k ↦ ?_)
  have hk : k = (k * h⁻¹) * h := by group
  rw [hk]
  exact le_ciSup hbdd_mul (k * h⁻¹)

end OrbitSup

section FinestCriteria

variable {G 𝕜 E : Type*} [Monoid G] [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- Every `𝕜`-seminorm on `E` is continuous for `TauCeti.finestLocallyConvexTopology E`. -/
theorem continuous_seminorm_of_finest (q : Seminorm 𝕜 E) :
    @Continuous E ℝ (TauCeti.finestLocallyConvexTopology E) inferInstance q := by
  rw [finestLocallyConvexTopology_eq_rclike (𝕜 := 𝕜)]
  exact (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff
    (fun i : Empty ↦ (Empty.elim i : 𝕜 →ₗ[𝕜] E)) q).mpr fun i ↦ i.elim

/-- On `TauCeti.finestLocallyConvexTopology E`, pointwise boundedness of every `𝕜`-seminorm on
every `ρ`-orbit implies uniform continuity of `ρ`. -/
theorem isUniformlyContinuousRep_of_finest_of_bddAbove (ρ : G →* (E →ₗ[𝕜] E))
    (hbdd : ∀ p : Seminorm 𝕜 E, ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) :
    @IsUniformlyContinuousRep G 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) ρ := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  intro p _ ε hε
  let q := orbitSupSeminorm ρ p (hbdd p)
  have hq : Continuous q := continuous_seminorm_of_finest q
  refine ⟨q.ball 0 ε, Seminorm.ball_mem_nhds hq hε, fun x hx g ↦ ?_⟩
  rw [Seminorm.mem_ball_zero, orbitSupSeminorm_apply] at hx
  exact (le_ciSup (hbdd p x) g).trans_lt hx

/-- On `TauCeti.finestLocallyConvexTopology E`, pointwise boundedness of every `𝕜`-seminorm on
every `ρ`-orbit implies sequential uniform continuity of `ρ`. -/
theorem isSeqUniformlyContinuousRep_of_finest_of_bddAbove (ρ : G →* (E →ₗ[𝕜] E))
    (hbdd : ∀ p : Seminorm 𝕜 E, ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) :
    @IsSeqUniformlyContinuousRep G 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) ρ := by
  have htop : @IsTopologicalAddGroup E (TauCeti.finestLocallyConvexTopology E) _ := by
    rw [TauCeti.finestLocallyConvexTopology_def E]
    exact inferInstance
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  exact (isUniformlyContinuousRep_of_finest_of_bddAbove ρ hbdd).toSeqUniformlyContinuousRep

/-- On `TauCeti.finestLocallyConvexTopology E`, if every vector has a finite `ρ`-orbit, then `ρ`
is uniformly continuous. -/
theorem isUniformlyContinuousRep_of_finest_of_finite_orbit (ρ : G →* (E →ₗ[𝕜] E))
    (hfin : ∀ v : E, (Set.range fun g : G ↦ ρ g v).Finite) :
    @IsUniformlyContinuousRep G 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) ρ :=
  isUniformlyContinuousRep_of_finest_of_bddAbove ρ fun p v ↦
    ((hfin v).image p).bddAbove.mono <| by
      rintro _ ⟨g, rfl⟩
      exact ⟨ρ g v, ⟨g, rfl⟩, rfl⟩

/-- On `TauCeti.finestLocallyConvexTopology E`, if every vector has a finite `ρ`-orbit, then `ρ`
is sequentially uniformly continuous. -/
theorem isSeqUniformlyContinuousRep_of_finest_of_finite_orbit (ρ : G →* (E →ₗ[𝕜] E))
    (hfin : ∀ v : E, (Set.range fun g : G ↦ ρ g v).Finite) :
    @IsSeqUniformlyContinuousRep G 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) ρ :=
  isSeqUniformlyContinuousRep_of_finest_of_bddAbove ρ fun p v ↦
    ((hfin v).image p).bddAbove.mono <| by
      rintro _ ⟨g, rfl⟩
      exact ⟨ρ g v, ⟨g, rfl⟩, rfl⟩

end FinestCriteria

section BarrelledCriteria

section SemicompactGeneral

variable {G 𝕜 E : Type*} [Monoid G] [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- When `p` and every `ρ g` are continuous, `orbitSupSeminorm ρ p hbdd` is lower
semicontinuous as a pointwise supremum of continuous functions. -/
theorem lowerSemicontinuous_orbitSupSeminorm (ρ : G →* (E →ₗ[𝕜] E))
    (hρ : ∀ g : G, Continuous (ρ g)) (p : Seminorm 𝕜 E) (hp : Continuous p)
    (hbdd : ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) :
    LowerSemicontinuous (orbitSupSeminorm ρ p hbdd) :=
  lowerSemicontinuous_ciSup hbdd fun g ↦ (hp.comp (hρ g)).lowerSemicontinuous

/-- **Banach--Steinhaus criterion for representations on barrelled spaces**: on any
`BarrelledSpace 𝕜 E`, if every `ρ g` is continuous and every continuous seminorm `p` is bounded
above along every `ρ`-orbit, then `ρ` is uniformly continuous. -/
theorem isUniformlyContinuousRep_of_barrelled_of_bddAbove [BarrelledSpace 𝕜 E]
    (ρ : G →* (E →ₗ[𝕜] E)) (hρ : ∀ g : G, Continuous (ρ g))
    (hbdd : ∀ p : Seminorm 𝕜 E, Continuous p → ∀ v : E,
      BddAbove (Set.range fun g : G ↦ p (ρ g v))) :
    IsUniformlyContinuousRep ρ := by
  intro p hp ε hε
  let q := orbitSupSeminorm ρ p (hbdd p hp)
  have hq : Continuous q :=
    Seminorm.continuous_of_lowerSemicontinuous q
      (lowerSemicontinuous_orbitSupSeminorm ρ hρ p hp (hbdd p hp))
  refine ⟨q.ball 0 ε, Seminorm.ball_mem_nhds hq hε, fun x hx g ↦ ?_⟩
  rw [Seminorm.mem_ball_zero, orbitSupSeminorm_apply] at hx
  exact (le_ciSup (hbdd p hp x) g).trans_lt hx

/-- Sequential uniform continuity on a barrelled space with continuous individual operators and
pointwise bounded orbits. -/
theorem isSeqUniformlyContinuousRep_of_barrelled_of_bddAbove [ContinuousSub E] [BarrelledSpace 𝕜 E]
    (ρ : G →* (E →ₗ[𝕜] E)) (hρ : ∀ g : G, Continuous (ρ g))
    (hbdd : ∀ p : Seminorm 𝕜 E, Continuous p → ∀ v : E,
      BddAbove (Set.range fun g : G ↦ p (ρ g v))) :
    IsSeqUniformlyContinuousRep ρ :=
  (isUniformlyContinuousRep_of_barrelled_of_bddAbove ρ hρ hbdd).toSeqUniformlyContinuousRep

/-- Compact-group specialization on a barrelled space: if `G` is compact, each `ρ g` is
continuous in the vector variable, and each orbit `g ↦ ρ g v` is continuous on `G`, then `ρ` is
uniformly continuous. -/
theorem isUniformlyContinuousRep_of_barrelled_of_compact [TopologicalSpace G] [CompactSpace G]
    [BarrelledSpace 𝕜 E] (ρ : G →* (E →ₗ[𝕜] E)) (hρ_space : ∀ g : G, Continuous (ρ g))
    (hρ_orbit : ∀ v : E, Continuous (fun g : G ↦ ρ g v)) :
    IsUniformlyContinuousRep ρ :=
  isUniformlyContinuousRep_of_barrelled_of_bddAbove ρ hρ_space fun _ hp v ↦
    (isCompact_range (hp.comp (hρ_orbit v))).bddAbove

/-- Sequential uniform continuity on a barrelled space for a compact monoid with continuous
action maps and continuous orbits. -/
theorem isSeqUniformlyContinuousRep_of_barrelled_of_compact [TopologicalSpace G] [CompactSpace G]
    [ContinuousSub E] [BarrelledSpace 𝕜 E] (ρ : G →* (E →ₗ[𝕜] E))
    (hρ_space : ∀ g : G, Continuous (ρ g))
    (hρ_orbit : ∀ v : E, Continuous (fun g : G ↦ ρ g v)) :
    IsSeqUniformlyContinuousRep ρ :=
  (isUniformlyContinuousRep_of_barrelled_of_compact ρ hρ_space hρ_orbit).toSeqUniformlyContinuousRep

end SemicompactGeneral

section BarrelBridge

variable {G 𝕜 E : Type*} [Monoid G] [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

/-- Every closed ball `(orbitSupSeminorm ρ p hbdd).closedBall 0 r` (`r > 0`) of a continuous
seminorm `p` under a representation by continuous linear maps is a barrel in `E`. -/
theorem isBarrel_closedBall_orbitSupSeminorm (ρ : G →* (E →ₗ[𝕜] E))
    (hρ : ∀ g : G, Continuous (ρ g)) (p : Seminorm 𝕜 E) (hp : Continuous p)
    (hbdd : ∀ v : E, BddAbove (Set.range fun g : G ↦ p (ρ g v))) {r : ℝ} (hr : 0 < r) :
    IsBarrel 𝕜 ((orbitSupSeminorm ρ p hbdd).closedBall 0 r) :=
  Seminorm.isBarrel_closedBall (lowerSemicontinuous_orbitSupSeminorm ρ hρ p hp hbdd) hr

/-- Bourbaki barrel criterion for uniform continuity: over `𝕜 ∈ {ℝ, ℂ}`, if every `𝕜`-barrel in
`E` is a `0`-neighborhood, each `ρ g` is continuous, and every continuous `𝕜`-seminorm is bounded
above along every `ρ`-orbit, then `ρ` is uniformly continuous. -/
theorem isUniformlyContinuousRep_of_forall_isBarrel_mem_nhds [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] (hbar : ∀ T : Set E, IsBarrel 𝕜 T → T ∈ 𝓝 (0 : E))
    (ρ : G →* (E →ₗ[𝕜] E)) (hρ : ∀ g : G, Continuous (ρ g))
    (hbdd : ∀ p : Seminorm 𝕜 E, Continuous p → ∀ v : E,
      BddAbove (Set.range fun g : G ↦ p (ρ g v))) :
    IsUniformlyContinuousRep ρ := by
  have : BarrelledSpace 𝕜 E := barrelledSpace_iff_forall_isBarrel_mem_nhds.mpr hbar
  exact isUniformlyContinuousRep_of_barrelled_of_bddAbove ρ hρ hbdd

end BarrelBridge

end BarrelledCriteria

end OrbitSupAndEquicontinuity

section SmoothOpenStabilizerAndJointContinuity

section OpenStabilizerOrbits

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- If every vector `v : E` is fixed by an open neighborhood of `1 : G`, then every orbit map
`g ↦ ρ g v` is locally constant on `G`. -/
theorem isLocallyConstant_orbit_of_open_stabilizer (ρ : G →* (E →ₗ[𝕜] E))
    (hstab : ∀ v : E, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, ρ g v = v) (v : E) :
    IsLocallyConstant (fun g : G ↦ ρ g v) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g₀
  obtain ⟨U, hU_open, h1, hU⟩ := hstab (ρ g₀ v)
  refine ⟨(fun g : G ↦ g * g₀⁻¹) ⁻¹' U, hU_open.preimage (continuous_mul_const g₀⁻¹), ?_, ?_⟩
  · simpa using h1
  · intro g hg
    have hg' : g = (g * g₀⁻¹) * g₀ := by group
    rw [hg', map_mul, mul_apply_eq_comp, hU (g * g₀⁻¹) hg]

/-- If `G` is compact and every vector `v : E` is fixed on an open neighborhood of `1 : G`, then
every `ρ`-orbit `(Set.range fun g : G ↦ ρ g v)` is finite. -/
theorem finite_orbit_of_open_stabilizer [CompactSpace G] (ρ : G →* (E →ₗ[𝕜] E))
    (hstab : ∀ v : E, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, ρ g v = v) (v : E) :
    (Set.range fun g : G ↦ ρ g v).Finite :=
  (isLocallyConstant_orbit_of_open_stabilizer ρ hstab v).range_finite

/-- Under any topology on `E`, if every vector `v : E` is fixed on an open neighborhood of `1 : G`,
then every orbit map `g ↦ ρ g v` is continuous. -/
theorem continuous_orbit_of_open_stabilizer [TopologicalSpace E] (ρ : G →* (E →ₗ[𝕜] E))
    (hstab : ∀ v : E, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, ρ g v = v) (v : E) :
    Continuous (fun g : G ↦ ρ g v) :=
  (isLocallyConstant_orbit_of_open_stabilizer ρ hstab v).continuous

end OpenStabilizerOrbits

section JointContinuity

/-- **Joint continuity from uniform continuity and orbit continuity**: on any polynormable space
`E`, if a linear representation `ρ` is uniformly continuous and has continuous orbits
`g ↦ ρ g v`, then the action map `(g, v) ↦ ρ g v` is jointly continuous on `G × E`. -/
theorem continuous_uncurry_of_isUniformlyContinuousRep {G 𝕜 E : Type*} [Monoid G]
    [TopologicalSpace G] [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [PolynormableSpace 𝕜 E] {ρ : G →* (E →ₗ[𝕜] E)} (hρ : IsUniformlyContinuousRep ρ)
    (horbit : ∀ v : E, Continuous (fun g : G ↦ ρ g v)) :
    Continuous (fun p : G × E ↦ ρ p.1 p.2) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, x₀⟩
  rw [ContinuousAt, (PolynormableSpace.withSeminorms 𝕜 E).tendsto_nhds]
  rintro ⟨q, hq⟩ ε hε
  obtain ⟨U, hU, hU_bound⟩ := hρ q hq (ε / 2) (half_pos hε)
  have hx_ev : ∀ᶠ p : G × E in 𝓝 (g₀, x₀), p.2 - x₀ ∈ U := by
    have hsub : Tendsto (fun p : G × E ↦ p.2 - x₀) (𝓝 (g₀, x₀)) (𝓝 0) := by
      simpa only [sub_self] using
        (continuous_snd.continuousAt (x := (g₀, x₀))).tendsto.sub (tendsto_const_nhds (x := x₀))
    exact hsub.eventually hU
  have hg_ev : ∀ᶠ p : G × E in 𝓝 (g₀, x₀), q (ρ p.1 x₀ - ρ g₀ x₀) < ε / 2 := by
    have hcont_g : Continuous (fun g : G ↦ q (ρ g x₀ - ρ g₀ x₀)) :=
      hq.comp ((horbit x₀).sub continuous_const)
    have hg0 : q (ρ g₀ x₀ - ρ g₀ x₀) < ε / 2 := by simpa [sub_self] using half_pos hε
    exact (continuousAt_fst (p := (g₀, x₀))).eventually
      (hcont_g.continuousAt.eventually_lt_const hg0)
  filter_upwards [hx_ev, hg_ev] with ⟨g, x⟩ hx hg
  have hsplit : ρ g x - ρ g₀ x₀ = ρ g (x - x₀) + (ρ g x₀ - ρ g₀ x₀) := by
    rw [map_sub]
    abel
  calc q (ρ g x - ρ g₀ x₀)
      ≤ q (ρ g (x - x₀)) + q (ρ g x₀ - ρ g₀ x₀) := hsplit ▸ map_add_le_add q _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hU_bound (x - x₀) hx g) hg
    _ = ε := add_halves ε

section FinestOpenStabilizer

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]
  [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- A representation of a compact topological group with open stabilizers is uniformly continuous
on `TauCeti.finestLocallyConvexTopology E`. -/
theorem isUniformlyContinuousRep_of_finest_of_open_stabilizer (ρ : G →* (E →ₗ[𝕜] E))
    (hstab : ∀ v : E, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, ρ g v = v) :
    @IsUniformlyContinuousRep G 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) ρ :=
  isUniformlyContinuousRep_of_finest_of_finite_orbit ρ (finite_orbit_of_open_stabilizer ρ hstab)

/-- A representation of a compact topological group with open stabilizers is sequentially uniformly
continuous on `TauCeti.finestLocallyConvexTopology E`. -/
theorem isSeqUniformlyContinuousRep_of_finest_of_open_stabilizer (ρ : G →* (E →ₗ[𝕜] E))
    (hstab : ∀ v : E, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, ρ g v = v) :
    @IsSeqUniformlyContinuousRep G 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) ρ :=
  isSeqUniformlyContinuousRep_of_finest_of_finite_orbit ρ (finite_orbit_of_open_stabilizer ρ hstab)

/-- A representation of a compact topological group with open stabilizers on
`TauCeti.finestLocallyConvexTopology E` is jointly continuous as a map `G × E → E`. -/
theorem continuous_uncurry_of_finest_of_open_stabilizer (ρ : G →* (E →ₗ[𝕜] E))
    (hstab : ∀ v : E, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, ρ g v = v) :
    @Continuous (G × E) E
      (@instTopologicalSpaceProd G E _ (TauCeti.finestLocallyConvexTopology E))
      (TauCeti.finestLocallyConvexTopology E) (fun p ↦ ρ p.1 p.2) := by
  have hpoly : @PolynormableSpace 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) := by
    rw [finestLocallyConvexTopology_eq_rclike (𝕜 := 𝕜)]
    exact TauCeti.FinalLocallyConvexTopology.polynormableSpace
      (fun i : Empty ↦ (Empty.elim i : 𝕜 →ₗ[𝕜] E))
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  exact continuous_uncurry_of_isUniformlyContinuousRep
    (isUniformlyContinuousRep_of_finest_of_open_stabilizer ρ hstab)
    (continuous_orbit_of_open_stabilizer ρ hstab)

end FinestOpenStabilizer

end JointContinuity

end SmoothOpenStabilizerAndJointContinuity

section QuotientPermanence

section QuotientDef

variable {G 𝕜 E : Type*} [Monoid G] [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {M : Submodule 𝕜 E}

/-- The quotient representation induced by `ρ : G →* (E →ₗ[𝕜] E)` on `E ⧸ M` when `M` is
`ρ`-invariant. -/
def quotientRep (ρ : G →* (E →ₗ[𝕜] E)) (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) :
    G →* ((E ⧸ M) →ₗ[𝕜] (E ⧸ M)) where
  toFun g := M.mapQ M (ρ g) fun x hx ↦ hM g x hx
  map_one' := LinearMap.ext fun y ↦ Submodule.Quotient.induction_on M y fun x ↦ by
    simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := LinearMap.ext fun y ↦ Submodule.Quotient.induction_on M y fun x ↦ by
    simp [mul_apply_eq_comp]

/-- Evaluation of `quotientRep` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotientRep_mk (ρ : G →* (E →ₗ[𝕜] E)) (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M)
    (g : G) (x : E) :
    quotientRep ρ hM g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := rfl

/-- Evaluation of `quotientRep` on `M.mkQ x`. -/
theorem quotientRep_mkQ (ρ : G →* (E →ₗ[𝕜] E)) (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M)
    (g : G) (x : E) :
    quotientRep ρ hM g (M.mkQ x) = M.mkQ (ρ g x) := rfl

end QuotientDef

section QuotientContinuity

variable {G 𝕜 E : Type*} [Monoid G] [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {M : Submodule 𝕜 E}

/-- **Quotient permanence of uniform continuity**: if `ρ` is uniformly continuous on `E` and `M`
is a `ρ`-invariant submodule, then `quotientRep ρ hM` is uniformly continuous on `E ⧸ M` with the
quotient topology. -/
theorem IsUniformlyContinuousRep.quotient {ρ : G →* (E →ₗ[𝕜] E)}
    (hρ : IsUniformlyContinuousRep ρ) (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) :
    IsUniformlyContinuousRep (quotientRep ρ hM) := by
  intro q hq ε hε
  obtain ⟨U, hU, hU_bound⟩ := hρ (q.comp M.mkQ) (hq.comp M.continuous_mkQ) ε hε
  have hV : M.mkQ '' U ∈ 𝓝 (0 : E ⧸ M) := by
    simpa only [map_zero] using M.isOpenMap_mkQ.image_mem_nhds hU
  refine ⟨M.mkQ '' U, hV, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ g
  rw [quotientRep_mkQ]
  exact hU_bound x hx g

/-- **Quotient permanence of sequential uniform continuity** from uniform continuity on `E`. -/
theorem IsUniformlyContinuousRep.quotient_seq {ρ : G →* (E →ₗ[𝕜] E)}
    (hρ : IsUniformlyContinuousRep ρ) (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) :
    IsSeqUniformlyContinuousRep (quotientRep ρ hM) :=
  (hρ.quotient hM).toSeqUniformlyContinuousRep

end QuotientContinuity

end QuotientPermanence

section ConcreteWitnesses

private lemma zmod2_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod2_involution_mul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.comp T = LinearMap.id) (g₁ g₂ : Multiplicative (ZMod 2)) :
    (if Multiplicative.toAdd (g₁ * g₂) = 0 then LinearMap.id else T) =
      (if Multiplicative.toAdd g₁ = 0 then LinearMap.id else T) *
        (if Multiplicative.toAdd g₂ = 0 then LinearMap.id else T) := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g₁
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective g₂
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_zero_or_one a with rfl | rfl <;> rcases zmod2_zero_or_one b with rfl | rfl
  · simp [Module.End.mul_eq_comp]
  · simp [h10, Module.End.mul_eq_comp]
  · simp [h10, Module.End.mul_eq_comp]
  · rw [← ofAdd_add, h11]
    simpa [h10, Module.End.mul_eq_comp] using hT.symm

/-- The coordinate-swap linear operator on `EuclideanSpace ℂ (Fin 2)`. -/
def euclideanSwapOp : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 fun i ↦ x (Equiv.swap 0 1 i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private lemma euclideanSwapOp_comp_self : euclideanSwapOp.comp euclideanSwapOp = LinearMap.id := by
  ext x i
  simp [euclideanSwapOp]

/-- The coordinate-swap linear representation of `Multiplicative (ZMod 2)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def euclideanSwapRep :
    Multiplicative (ZMod 2) →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun g := if Multiplicative.toAdd g = 0 then LinearMap.id else euclideanSwapOp
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := by exact zmod2_involution_mul euclideanSwapOp euclideanSwapOp_comp_self g₁ g₂

/-- The diagonal line `ℂ ∙ !₂[1, 1]` is invariant under `euclideanSwapRep`. -/
theorem euclideanSwap_diag_invariant :
    ∀ g : Multiplicative (ZMod 2),
      ∀ x ∈ Submodule.span ℂ {WithLp.toLp 2 (![1, 1] : Fin 2 → ℂ)},
        euclideanSwapRep g x ∈ Submodule.span ℂ {WithLp.toLp 2 (![1, 1] : Fin 2 → ℂ)} := by
  intro g x hx
  rw [Submodule.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  rw [map_smul]
  refine Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton_iff.mpr ?_))
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  rcases zmod2_zero_or_one a with rfl | rfl
  · simp [euclideanSwapRep]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    ext i
    fin_cases i <;> simp [euclideanSwapRep, euclideanSwapOp, h10]

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: `euclideanSwapRep` is a nontrivial action
of `Multiplicative (ZMod 2)` that is uniformly continuous, sequentially uniformly continuous, and
induces a uniformly and sequentially uniformly continuous representation on the nontrivial quotient
by the invariant diagonal line. -/
theorem euclideanSwapWitness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      euclideanSwapRep (Multiplicative.ofAdd 1) ≠ 1 ∧
      IsUniformlyContinuousRep euclideanSwapRep ∧
      IsSeqUniformlyContinuousRep euclideanSwapRep ∧
      Nontrivial (EuclideanSpace ℂ (Fin 2) ⧸
        Submodule.span ℂ {WithLp.toLp 2 (![1, 1] : Fin 2 → ℂ)}) ∧
      IsUniformlyContinuousRep
        (quotientRep euclideanSwapRep euclideanSwap_diag_invariant) ∧
      IsSeqUniformlyContinuousRep
        (quotientRep euclideanSwapRep euclideanSwap_diag_invariant) := by
  have hne : euclideanSwapRep (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    have h1 := LinearMap.congr_fun h (EuclideanSpace.single 0 1)
    have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h1
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [euclideanSwapRep, euclideanSwapOp, h10] at hcoord
  have huc : IsUniformlyContinuousRep euclideanSwapRep :=
    isUniformlyContinuousRep_of_barrelled_of_bddAbove euclideanSwapRep
      (fun g ↦ (euclideanSwapRep g).continuous_of_finiteDimensional)
      fun p _ v ↦
        (Set.finite_range fun g : Multiplicative (ZMod 2) ↦ p (euclideanSwapRep g v)).bddAbove
  have hq_nt : Nontrivial (EuclideanSpace ℂ (Fin 2) ⧸
      Submodule.span ℂ {WithLp.toLp 2 (![1, 1] : Fin 2 → ℂ)}) := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    have hmem : WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ) ∈
        Submodule.span ℂ {WithLp.toLp 2 (![1, 1] : Fin 2 → ℂ)} := by
      rw [htop]
      trivial
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 : c = 1 := by
      simpa using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
    have hc1 : c = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    exact zero_ne_one (hc1.symm.trans hc0)
  exact ⟨inferInstance, hne, huc, huc.toSeqUniformlyContinuousRep, hq_nt,
    huc.quotient euclideanSwap_diag_invariant, huc.quotient_seq euclideanSwap_diag_invariant⟩

/-- The scalar representation of the compact circle group `Circle` on `EuclideanSpace ℂ (Fin 2)`. -/
def circleScalarRep :
    Circle →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun z := (z : ℂ) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' z₁ z₂ := by
    ext x i
    change ((z₁ * z₂ : Circle) : ℂ) * x i = (z₁ : ℂ) * ((z₂ : ℂ) * x i)
    simp [mul_assoc]

/-- Compact-group witness on `Circle` acting on `EuclideanSpace ℂ (Fin 2)`: the action is
nontrivial, uniformly continuous, sequentially uniformly continuous, and jointly continuous on
`Circle × EuclideanSpace ℂ (Fin 2)`. -/
theorem circleScalarWitness :
    circleScalarRep (-1) ≠ 1 ∧
      IsUniformlyContinuousRep circleScalarRep ∧
      IsSeqUniformlyContinuousRep circleScalarRep ∧
      Continuous (fun p : Circle × EuclideanSpace ℂ (Fin 2) ↦ circleScalarRep p.1 p.2) := by
  have hne : circleScalarRep (-1) ≠ 1 := by
    intro h
    have h1 := LinearMap.congr_fun h (EuclideanSpace.single 0 1)
    have hc := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h1
    simp [circleScalarRep] at hc
    norm_num at hc
  have huc : IsUniformlyContinuousRep circleScalarRep :=
    isUniformlyContinuousRep_of_barrelled_of_compact circleScalarRep
      (fun z ↦ (circleScalarRep z).continuous_of_finiteDimensional)
      fun v ↦ (continuous_subtype_val.smul continuous_const).congr fun _ ↦ rfl
  have hjoint : Continuous (fun p : Circle × EuclideanSpace ℂ (Fin 2) ↦ circleScalarRep p.1 p.2) :=
    continuous_uncurry_of_isUniformlyContinuousRep huc fun v ↦
      (continuous_subtype_val.smul continuous_const).congr fun _ ↦ rfl
  exact ⟨hne, huc, huc.toSeqUniformlyContinuousRep, hjoint⟩

/-- The coordinate-swap representation of `Multiplicative (ZMod 2)` on `ℕ →₀ ℂ` exchanging
coordinates `0` and `1`. -/
noncomputable def finsuppSwapRep :
    Multiplicative (ZMod 2) →* ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) where
  toFun g :=
    if Multiplicative.toAdd g = 0 then LinearMap.id
    else Finsupp.lmapDomain ℂ ℂ (Equiv.swap 0 1)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := by
    exact zmod2_involution_mul (Finsupp.lmapDomain ℂ ℂ (Equiv.swap 0 1)) (by ext n; simp) g₁ g₂

/-- Infinite-dimensional finest-topology witness on `ℕ →₀ ℂ`: with the discrete compact group
topology on `Multiplicative (ZMod 2)`, `finsuppSwapRep` is nontrivial, has open stabilizers, and
hence is uniformly continuous, sequentially uniformly continuous, and jointly continuous on
`TauCeti.finestLocallyConvexTopology (ℕ →₀ ℂ)`. -/
theorem finsuppSwapWitness :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    Nontrivial (ℕ →₀ ℂ) ∧
      finsuppSwapRep (Multiplicative.ofAdd 1) ≠ 1 ∧
      @IsUniformlyContinuousRep (Multiplicative (ZMod 2)) ℂ (ℕ →₀ ℂ) _ _ _ _
        (TauCeti.finestLocallyConvexTopology (ℕ →₀ ℂ)) finsuppSwapRep ∧
      @IsSeqUniformlyContinuousRep (Multiplicative (ZMod 2)) ℂ (ℕ →₀ ℂ) _ _ _ _
        (TauCeti.finestLocallyConvexTopology (ℕ →₀ ℂ)) finsuppSwapRep ∧
      @Continuous (Multiplicative (ZMod 2) × (ℕ →₀ ℂ)) (ℕ →₀ ℂ)
        (@instTopologicalSpaceProd _ _ ⊥ (TauCeti.finestLocallyConvexTopology (ℕ →₀ ℂ)))
        (TauCeti.finestLocallyConvexTopology (ℕ →₀ ℂ))
        (fun p ↦ finsuppSwapRep p.1 p.2) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := discreteTopology_bot _
  have : ContinuousMul (Multiplicative (ZMod 2)) := continuousMul_of_discreteTopology
  have : CompactSpace (Multiplicative (ZMod 2)) := Finite.compactSpace
  have hstab : ∀ v : ℕ →₀ ℂ,
      ∃ U : Set (Multiplicative (ZMod 2)), IsOpen U ∧ (1 : Multiplicative (ZMod 2)) ∈ U ∧
        ∀ g ∈ U, finsuppSwapRep g v = v :=
    fun v ↦ ⟨{1}, isOpen_discrete _, rfl, fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg, map_one, Module.End.one_eq_id, LinearMap.id_apply]⟩
  have hne : finsuppSwapRep (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    have h1 := LinearMap.congr_fun h (Finsupp.single 0 1)
    have h0 := congr_arg (fun f : ℕ →₀ ℂ ↦ f 1) h1
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [finsuppSwapRep, h10] at h0
  exact ⟨⟨Finsupp.single 0 1, 0, by simp⟩, hne,
    isUniformlyContinuousRep_of_finest_of_open_stabilizer finsuppSwapRep hstab,
    isSeqUniformlyContinuousRep_of_finest_of_open_stabilizer finsuppSwapRep hstab,
    continuous_uncurry_of_finest_of_open_stabilizer finsuppSwapRep hstab⟩

/-- The non-uniform dyadic scaling representation of `Multiplicative ℤ` on `ℝ` sending
`Multiplicative.ofAdd n` to multiplication by `2 ^ n`. -/
noncomputable def dyadicScaleRep : Multiplicative ℤ →* (ℝ →ₗ[ℝ] ℝ) where
  toFun g := (2 : ℝ) ^ (Multiplicative.toAdd g) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := LinearMap.ext fun x ↦ by
    change ((2 : ℝ) ^ (Multiplicative.toAdd (g₁ * g₂))) * x =
      ((2 : ℝ) ^ (Multiplicative.toAdd g₁)) * (((2 : ℝ) ^ (Multiplicative.toAdd g₂)) * x)
    rw [toAdd_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]

/-- Negative sharpness witness: each individual operator `dyadicScaleRep g` is continuous on `ℝ`,
yet `dyadicScaleRep` fails sequential uniform continuity and uniform continuity. -/
theorem dyadicScale_not_seqUniformlyContinuous :
    (∀ g : Multiplicative ℤ, Continuous (dyadicScaleRep g)) ∧
      ¬ IsSeqUniformlyContinuousRep dyadicScaleRep ∧
      ¬ IsUniformlyContinuousRep dyadicScaleRep := by
  have hcont : ∀ g : Multiplicative ℤ, Continuous (dyadicScaleRep g) :=
    fun g ↦ continuous_id.const_smul _
  have hnot_seq : ¬ IsSeqUniformlyContinuousRep dyadicScaleRep := by
    intro hseq
    let u : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))
    have hu : Tendsto u atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine hpow.congr fun n ↦ ?_
      simp [u, zpow_neg, zpow_natCast, one_div]
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hseq u 0 hu (normSeminorm ℝ ℝ) continuous_norm (1 / 2) (by norm_num))
    have hbad := hN N le_rfl (Multiplicative.ofAdd (N : ℤ))
    have hval : dyadicScaleRep (Multiplicative.ofAdd (N : ℤ)) (u N - 0) = 1 := by
      simp only [dyadicScaleRep, sub_zero, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
        LinearMap.id_apply, toAdd_ofAdd, smul_eq_mul, u]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    rw [coe_normSeminorm, hval, norm_one] at hbad
    norm_num at hbad
  exact ⟨hcont, hnot_seq, fun huc ↦ hnot_seq huc.toSeqUniformlyContinuousRep⟩

end ConcreteWitnesses

end AdelicTheta
