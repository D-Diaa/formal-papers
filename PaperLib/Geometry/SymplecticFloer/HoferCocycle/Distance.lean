module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.CompleteSeparated

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# $C^0$-Topology, Uniform Homeomorphism Metric, and Abstract Limit Subgroups

1. **$C^0$ topology and uniform metric (`Homeomorph`)**: `cZeroTopology M` on `M ≃ₜ M` induced by
   `f ↦ ((f : C(M, M)), (f.symm : C(M, M)))`, topological-group structure on locally compact
   spaces (`isTopologicalGroup_cZeroTopology`), uniform $C^0$ metric `cZeroDist` on compact metric
   spaces, equivalence with `cZeroTopology M` convergence (`tendsto_cZeroTopology_iff_cZeroDist`),
   and unique continuous extension `extendCZeroDist` to the $C^0$-closure.
2. **Closure normality and limit subgroups (`TopologicalGroup`)**: normality of
   `(N.map ι).topologicalClosure` under `DenseRange ι`, bounded-functional limit subgroup
   `bddLimitSubgroup` ($\mathrm{FHomeo}$) with sequential characterization and unconditional
   normality, and Cauchy limit subgroup `cauchyLimitSubgroup` ($\mathrm{Hameo}$) with inclusion
   hierarchy and normality under commutator continuity.
3. **`[Nontrivial]` witnesses**: on `AddCircle (1 : ℝ)` and `Multiplicative ℚ →* Multiplicative ℝ`.

## Main declarations

- `Homeomorph`: `cZeroTopology`, `cZeroTopology_def`, `continuous_cZeroTopology_iff`,
  `tendsto_cZeroTopology_iff`, `isTopologicalGroup_cZeroTopology`, `t2Space_cZeroTopology`,
  `cZeroDist`, `cZeroDist_def`, `cZeroDist_eq_dist`, `cZeroDist_nonneg`, `cZeroDist_self`,
  `cZeroDist_comm`, `cZeroDist_triangle`, `cZeroDist_eq_zero_iff`, `dist_apply_le_cZeroDist`,
  `cZeroDist_le_iff`, `cZeroDist_mul_right`, `cZeroDist_mul_inv_one`, `cZeroDist_inv_one`,
  `cZeroDist_mul_left_of_isometry`, `tendsto_cZeroTopology_iff_cZeroDist`,
  `firstCountableTopology_cZeroTopology`, `extendCZeroDist`, `extendCZeroDist_eq_of_mem`,
  `continuousOn_closure_of_uniformContinuous_cZeroDist`,
  `eqOn_closure_of_continuousOn_cZeroTopology`, `exists_nontrivial_cZeroDist_addCircle`.
- `TopologicalGroup`: `normal_topologicalClosure_map_of_dense`, `nonneg_of_subadditive_symm`,
  `bddLimitSubgroup`, `mem_bddLimitSubgroup_iff`, `map_le_bddLimitSubgroup`,
  `bddLimitSubgroup_le_topologicalClosure`, `normal_bddLimitSubgroup`,
  `mem_bddLimitSubgroup_iff_exists_tendsto`, `cauchyLimitSubgroup`, `mem_cauchyLimitSubgroup_iff`,
  `map_le_cauchyLimitSubgroup`, `map_restrict_le_cauchyLimitSubgroup`,
  `cauchyLimitSubgroup_le_bddLimitSubgroup`, `normal_cauchyLimitSubgroup`,
  `exists_nontrivial_limit_subgroups_multiplicative`.
-/

@[expose] public section

open Filter Function Set Topology

/-! ### 1. $C^0$-Topology and Uniform Distance on Self-Homeomorphisms -/

namespace Homeomorph

section CZeroTopology

/-- The canonical $C^0$ topology on `M ≃ₜ M`, induced by
`f ↦ ((f : C(M, M)), (f.symm : C(M, M))) : (M ≃ₜ M) → C(M, M) × C(M, M)`
where `C(M, M)` carries the compact-open topology. -/
@[instance_reducible]
def cZeroTopology (M : Type*) [TopologicalSpace M] : TopologicalSpace (M ≃ₜ M) :=
  TopologicalSpace.induced
    (fun f : M ≃ₜ M ↦ ((f : C(M, M)), (f.symm : C(M, M)))) inferInstance

/-- Definitional characterization of `Homeomorph.cZeroTopology`. -/
theorem cZeroTopology_def (M : Type*) [TopologicalSpace M] :
    cZeroTopology M = TopologicalSpace.induced
      (fun f : M ≃ₜ M ↦ ((f : C(M, M)), (f.symm : C(M, M)))) inferInstance := rfl

/-- A map into `(M ≃ₜ M, cZeroTopology M)` is continuous iff both forward and inverse maps are
continuous into the compact-open topology on `C(M, M)`. -/
theorem continuous_cZeroTopology_iff {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {g : X → M ≃ₜ M} :
    @Continuous X (M ≃ₜ M) _ (cZeroTopology M) g ↔
      Continuous (fun x ↦ (g x : C(M, M))) ∧
        Continuous (fun x ↦ ((g x).symm : C(M, M))) := by
  rw [cZeroTopology_def, continuous_induced_rng, continuous_prodMk]; rfl

/-- Filter convergence in `(M ≃ₜ M, cZeroTopology M)` is equivalent to simultaneous convergence of
the forward and inverse continuous maps in `C(M, M)`. -/
theorem tendsto_cZeroTopology_iff {ι M : Type*} [TopologicalSpace M]
    {u : ι → M ≃ₜ M} {l : Filter ι} {f : M ≃ₜ M} :
    @Tendsto ι (M ≃ₜ M) u l (@nhds (M ≃ₜ M) (cZeroTopology M) f) ↔
      Tendsto (fun i ↦ (u i : C(M, M))) l (𝓝 (f : C(M, M))) ∧
        Tendsto (fun i ↦ ((u i).symm : C(M, M))) l (𝓝 (f.symm : C(M, M))) := by
  rw [cZeroTopology_def, nhds_induced, tendsto_comap_iff, nhds_prod_eq, tendsto_prod_iff']; rfl

/-- On a locally compact space `M`, `cZeroTopology M` makes `M ≃ₜ M` a topological group. -/
theorem isTopologicalGroup_cZeroTopology (M : Type*) [TopologicalSpace M]
    [LocallyCompactSpace M] :
    @IsTopologicalGroup (M ≃ₜ M) (cZeroTopology M) _ := by
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
  have hind : Continuous (fun f : M ≃ₜ M ↦ ((f : C(M, M)), (f.symm : C(M, M)))) :=
    continuous_induced_dom
  have hfst : Continuous (fun f : M ≃ₜ M ↦ (f : C(M, M))) := continuous_fst.comp hind
  have hsnd : Continuous (fun f : M ≃ₜ M ↦ (f.symm : C(M, M))) := continuous_snd.comp hind
  refine @IsTopologicalGroup.mk (M ≃ₜ M) (cZeroTopology M) _ ?_ ?_
  · refine @ContinuousMul.mk (M ≃ₜ M) (cZeroTopology M) _ ?_
    rw [continuous_cZeroTopology_iff]
    exact ⟨ContinuousMap.continuous_comp'.comp
        ((hfst.comp continuous_snd).prodMk (hfst.comp continuous_fst)),
      ContinuousMap.continuous_comp'.comp
        ((hsnd.comp continuous_fst).prodMk (hsnd.comp continuous_snd))⟩
  · refine @ContinuousInv.mk (M ≃ₜ M) (cZeroTopology M) _ ?_
    rw [continuous_cZeroTopology_iff]; exact ⟨hsnd, hfst⟩

/-- On a Hausdorff space `M`, `(M ≃ₜ M, cZeroTopology M)` is Hausdorff. -/
theorem t2Space_cZeroTopology (M : Type*) [TopologicalSpace M] [T2Space M] :
    @T2Space (M ≃ₜ M) (cZeroTopology M) := by
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
  have hinj : Injective (fun f : M ≃ₜ M ↦ ((f : C(M, M)), (f.symm : C(M, M)))) :=
    fun _ _ h ↦ Homeomorph.ext fun x ↦ DFunLike.congr_fun (congrArg Prod.fst h) x
  exact T2Space.of_injective_continuous hinj continuous_induced_dom

/-- Inclusion of a subset `S` into its `cZeroTopology M` closure is dense and inducing. -/
lemma isDenseInducing_closureInclusion {M : Type*} [TopologicalSpace M] (S : _root_.Set (M ≃ₜ M)) :
    let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
    IsDenseInducing (fun f : S ↦ (⟨f.1, subset_closure f.2⟩ : closure S)) := by
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
  refine ⟨IsInducing.of_comp
      (f := fun f : S ↦ (⟨f.1, subset_closure f.2⟩ : closure S)) (g := Subtype.val)
      (continuous_subtype_val.subtype_mk (fun f ↦ subset_closure f.2))
      continuous_subtype_val IsInducing.subtypeVal, fun ⟨g, hg⟩ ↦ ?_⟩
  rw [mem_closure_iff_nhds]; intro U hU
  rw [nhds_subtype_eq_comap] at hU; rcases mem_comap.mp hU with ⟨V, hV, hVU⟩
  obtain ⟨x, hxV, hxS⟩ := (mem_closure_iff_nhds.mp hg) V hV
  exact ⟨⟨x, subset_closure hxS⟩, hVU hxV, ⟨⟨x, hxS⟩, rfl⟩⟩

end CZeroTopology

section CZeroDistBasic

variable {M : Type*} [MetricSpace M]

/-- The uniform $C^0$ distance $d_{C^0}(f, g) = \sup_{x \in M} d(f(x), g(x))$ between two
self-homeomorphisms of a metric space `M`. -/
noncomputable def cZeroDist (f g : M ≃ₜ M) : ℝ :=
  sSup (_root_.Set.range fun x : M ↦ dist (f x) (g x))

/-- Definitional characterization of `Homeomorph.cZeroDist`. -/
theorem cZeroDist_def (f g : M ≃ₜ M) :
    cZeroDist f g = sSup (_root_.Set.range fun x : M ↦ dist (f x) (g x)) := rfl

/-- Right-invariance of `cZeroDist` under composition in `M ≃ₜ M`. -/
@[simp]
theorem cZeroDist_mul_right (f g h : M ≃ₜ M) : cZeroDist (f * h) (g * h) = cZeroDist f g := by
  rw [cZeroDist_def, cZeroDist_def]; congr 1; ext r
  simp only [_root_.Set.mem_range, Homeomorph.mul_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨h x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨h.symm y, by simpa using hy⟩⟩

/-- Right-invariant reduction `cZeroDist (f * g⁻¹) 1 = cZeroDist f g`. -/
@[simp]
theorem cZeroDist_mul_inv_one (f g : M ≃ₜ M) : cZeroDist (f * g⁻¹) 1 = cZeroDist f g := by
  simpa using (cZeroDist_mul_right (f * g⁻¹) 1 g).symm

/-- Postcomposition by an isometry preserves `cZeroDist`. -/
theorem cZeroDist_mul_left_of_isometry {h : M ≃ₜ M} (hh : Isometry h) (f g : M ≃ₜ M) :
    cZeroDist (h * f) (h * g) = cZeroDist f g := by
  simp only [cZeroDist_def, Homeomorph.mul_apply, hh.dist_eq]

end CZeroDistBasic

section CZeroDistCompact

variable {M : Type*} [MetricSpace M] [CompactSpace M]

private lemma bddAbove_range_dist (f g : M ≃ₜ M) :
    BddAbove (_root_.Set.range fun x : M ↦ dist (f x) (g x)) := by
  rw [← _root_.Set.image_univ]
  exact isCompact_univ.bddAbove_image ((f.continuous.dist g.continuous).continuousOn)

/-- `cZeroDist f g` coincides with the uniform metric `dist (f : C(M, M)) (g : C(M, M))`. -/
theorem cZeroDist_eq_dist (f g : M ≃ₜ M) : cZeroDist f g = dist (f : C(M, M)) (g : C(M, M)) := by
  rw [cZeroDist_def, ContinuousMap.dist_eq_iSup]; rfl

/-- Nonnegativity of `cZeroDist`. -/
theorem cZeroDist_nonneg (f g : M ≃ₜ M) : 0 ≤ cZeroDist f g :=
  (cZeroDist_eq_dist f g).symm ▸ dist_nonneg

/-- The uniform $C^0$ distance from a homeomorphism to itself vanishes. -/
@[simp]
theorem cZeroDist_self (f : M ≃ₜ M) : cZeroDist f f = 0 := by rw [cZeroDist_eq_dist, dist_self]

/-- Symmetry of `cZeroDist`. -/
theorem cZeroDist_comm (f g : M ≃ₜ M) : cZeroDist f g = cZeroDist g f := by
  rw [cZeroDist_eq_dist, cZeroDist_eq_dist, dist_comm]

/-- Inversion preserves distance to the identity: `cZeroDist f⁻¹ 1 = cZeroDist f 1`. -/
@[simp]
theorem cZeroDist_inv_one (f : M ≃ₜ M) : cZeroDist f⁻¹ 1 = cZeroDist f 1 := by
  calc cZeroDist f⁻¹ 1 = cZeroDist (f⁻¹ * f) (1 * f) := (cZeroDist_mul_right _ _ f).symm
    _ = cZeroDist f 1 := by simpa using cZeroDist_comm 1 f

/-- Triangle inequality for `cZeroDist`. -/
theorem cZeroDist_triangle (f g h : M ≃ₜ M) : cZeroDist f h ≤ cZeroDist f g + cZeroDist g h := by
  simp only [cZeroDist_eq_dist]; exact dist_triangle (f : C(M, M)) (g : C(M, M)) (h : C(M, M))

/-- Definiteness of `cZeroDist`: `cZeroDist f g = 0` if and only if `f = g`. -/
@[simp]
theorem cZeroDist_eq_zero_iff {f g : M ≃ₜ M} : cZeroDist f g = 0 ↔ f = g := by
  rw [cZeroDist_eq_dist, dist_eq_zero]
  exact ⟨fun h ↦ Homeomorph.ext fun x ↦ DFunLike.congr_fun h x, fun h ↦ by subst h; rfl⟩

/-- Every pointwise distance is bounded above by `cZeroDist`. -/
theorem dist_apply_le_cZeroDist (f g : M ≃ₜ M) (x : M) : dist (f x) (g x) ≤ cZeroDist f g :=
  le_csSup (bddAbove_range_dist f g) (_root_.Set.mem_range_self x)

/-- On a nonempty compact metric space, `cZeroDist f g ≤ C` iff `dist (f x) (g x) ≤ C` for all
`x`. -/
theorem cZeroDist_le_iff [Nonempty M] {f g : M ≃ₜ M} {C : ℝ} :
    cZeroDist f g ≤ C ↔ ∀ x : M, dist (f x) (g x) ≤ C := by
  rw [cZeroDist_eq_dist, ContinuousMap.dist_le_iff_of_nonempty]; rfl

/-- For `0 ≤ C`, `cZeroDist f g ≤ C` iff `dist (f x) (g x) ≤ C` for all `x`. -/
theorem cZeroDist_le_of_nonneg {f g : M ≃ₜ M} {C : ℝ} (hC : 0 ≤ C) :
    cZeroDist f g ≤ C ↔ ∀ x : M, dist (f x) (g x) ≤ C := by
  rw [cZeroDist_eq_dist, ContinuousMap.dist_le hC]; rfl

private lemma tendsto_continuousMap_iff_cZeroDist {ι : Type*}
    {u : ι → M ≃ₜ M} {l : Filter ι} {f : M ≃ₜ M} :
    Tendsto (fun i ↦ (u i : C(M, M))) l (𝓝 (f : C(M, M))) ↔
      Tendsto (fun i ↦ cZeroDist (u i) f) l (𝓝 0) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]; constructor
  · intro h
    have hunif : TendstoUniformly (fun i x ↦ u i x) f l :=
      tendstoUniformlyOn_univ.mp (h _root_.Set.univ isCompact_univ)
    rw [Metric.tendstoUniformly_iff] at hunif; rw [Metric.tendsto_nhds]
    intro ε hε; filter_upwards [hunif (ε / 2) (half_pos hε)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cZeroDist_nonneg (u i) f)]
    exact ((cZeroDist_le_of_nonneg (half_pos hε).le).mpr fun x ↦
      dist_comm (f x) (u i x) ▸ (hi x).le).trans_lt (half_lt_self hε)
  · intro h K _; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    rw [Metric.tendsto_nhds] at h; filter_upwards [h ε hε] with i hi x _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cZeroDist_nonneg (u i) f)] at hi
    rw [dist_comm]; exact (dist_apply_le_cZeroDist (u i) f x).trans_lt hi

/-- On a compact metric space `M`, filter convergence in `cZeroTopology M` is equivalent to
convergence in `cZeroDist`. -/
theorem tendsto_cZeroTopology_iff_cZeroDist {ι : Type*}
    {u : ι → M ≃ₜ M} {l : Filter ι} {f : M ≃ₜ M} :
    @Tendsto ι (M ≃ₜ M) u l (@nhds (M ≃ₜ M) (cZeroTopology M) f) ↔
      Tendsto (fun i ↦ cZeroDist (u i) f) l (𝓝 0) := by
  rw [tendsto_cZeroTopology_iff]
  refine ⟨fun h ↦ tendsto_continuousMap_iff_cZeroDist.mp h.1, fun h ↦
    ⟨tendsto_continuousMap_iff_cZeroDist.mpr h, ?_⟩⟩
  rw [tendsto_continuousMap_iff_cZeroDist, Metric.tendsto_nhds]; rw [Metric.tendsto_nhds] at h
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) (ε / 2) (half_pos hε)
  filter_upwards [h δ hδ_pos] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cZeroDist_nonneg (u i) f)] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cZeroDist_nonneg (u i).symm f.symm)]
  have hle : cZeroDist (u i).symm f.symm ≤ ε / 2 := by
    rw [cZeroDist_le_of_nonneg (half_pos hε).le]; intro y
    have hxy : dist y (f ((u i).symm y)) < δ := by
      simpa using (dist_apply_le_cZeroDist (u i) f ((u i).symm y)).trans_lt hi
    simpa [dist_comm] using (hδ hxy).le
  linarith

private lemma nhds_ball_cZeroDist_mem (f : M ≃ₜ M) {r : ℝ} (hr : 0 < r) :
    {g : M ≃ₜ M | cZeroDist g f < r} ∈ @nhds (M ≃ₜ M) (cZeroTopology M) f := by
  have ht : @Tendsto (M ≃ₜ M) ℝ (fun g ↦ cZeroDist g f)
      (@nhds (M ≃ₜ M) (cZeroTopology M) f) (𝓝 0) :=
    tendsto_cZeroTopology_iff_cZeroDist.mp tendsto_id
  filter_upwards [(Metric.tendsto_nhds.mp ht) r hr] with g hg
  simpa [Real.dist_eq, abs_of_nonneg (cZeroDist_nonneg g f)] using hg

end CZeroDistCompact

/-- On a compact metric space `M`, `(M ≃ₜ M, cZeroTopology M)` is first-countable. -/
theorem firstCountableTopology_cZeroTopology (M : Type*) [MetricSpace M] [CompactSpace M] :
    @FirstCountableTopology (M ≃ₜ M) (cZeroTopology M) := by
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M; refine ⟨fun f ↦ ?_⟩
  let B : ℕ → _root_.Set (M ≃ₜ M) := fun n ↦
    {g : M ≃ₜ M | cZeroDist g f < (1 : ℝ) / ((n : ℝ) + 1)}
  have hB_anti : Antitone B := fun m n hmn g hg ↦ hg.trans_le (one_div_le_one_div_of_le
    (by positivity) (show (m : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hmn 1))
  refine HasBasis.isCountablyGenerated (s := B) (p := fun _ ↦ True) ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · have hl_dist : Tendsto (fun g : M ≃ₜ M ↦ cZeroDist g f) (⨅ n : ℕ, 𝓟 (B n)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine mem_iInf_of_mem n (mem_principal.mpr fun g hg ↦ ?_)
      change dist (cZeroDist g f) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (cZeroDist_nonneg g f)]; exact hg.trans hn
    rcases (hasBasis_iInf_principal_finite B).mem_iff.mp
      ((tendsto_cZeroTopology_iff_cZeroDist.mpr hl_dist) hs) with ⟨I, hI, hIs⟩
    obtain ⟨n, hn⟩ := hI.bddAbove
    exact ⟨n, trivial, fun g hg ↦ hIs (by
      rw [_root_.Set.mem_iInter₂]; exact fun m hm ↦ hB_anti (hn hm) hg)⟩
  · rintro ⟨n, -, hn⟩; exact mem_of_superset (nhds_ball_cZeroDist_mem f (by positivity)) hn

section CZeroDistExtension

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- Canonical extension of `φ : S → ℝ` to `M ≃ₜ M` along the $C^0$-closure of `S` (returning
`0` outside `closure S`). -/
noncomputable def extendCZeroDist (S : _root_.Set (M ≃ₜ M)) (φ : S → ℝ) (g : M ≃ₜ M) : ℝ :=
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
  by classical
  exact if hg : g ∈ closure S then (isDenseInducing_closureInclusion S).extend φ ⟨g, hg⟩ else 0

/-- On elements of `S`, `extendCZeroDist S φ` agrees with `φ` when `φ` is `cZeroDist`-uniformly
continuous. -/
theorem extendCZeroDist_eq_of_mem {S : _root_.Set (M ≃ₜ M)} {φ : S → ℝ}
    (hφ : ∀ ε > 0, ∃ δ > 0, ∀ f g : S, cZeroDist f.1 g.1 < δ → |φ f - φ g| < ε)
    (f : S) : extendCZeroDist S φ f.1 = φ f := by
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
  classical
  simp only [extendCZeroDist, dite_eq_left_of_eq_true (eq_true (subset_closure f.2))]
  refine (isDenseInducing_closureInclusion S).extend_eq_at ?_
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hφ ε hε
  rw [nhds_subtype_eq_comap, eventually_comap]
  filter_upwards [nhds_ball_cZeroDist_mem f.1 hδ_pos] with g hg g' hg'
  subst hg'; rw [Real.dist_eq]; exact hδ g' f hg

/-- Any `cZeroDist`-uniformly continuous function `φ : S → ℝ` extends continuously (via
`extendCZeroDist S φ`) to `closure S` in `cZeroTopology M`. -/
theorem continuousOn_closure_of_uniformContinuous_cZeroDist {S : _root_.Set (M ≃ₜ M)} {φ : S → ℝ}
    (hφ : ∀ ε > 0, ∃ δ > 0, ∀ f g : S, cZeroDist f.1 g.1 < δ → |φ f - φ g| < ε) :
    let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
    ContinuousOn (extendCZeroDist S φ) (closure S) := by
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous ((isDenseInducing_closureInclusion S).extend φ) := by
    refine (isDenseInducing_closureInclusion S).continuous_extend_of_cauchy fun g ↦ ?_
    rw [Metric.cauchy_iff]
    refine ⟨((isDenseInducing_closureInclusion S).comap_nhds_neBot g).map φ, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hφ ε hε
    let U : _root_.Set S := {f : S | cZeroDist f.1 g.1 < δ / 2}
    have hU_mem : U ∈ comap (fun f : S ↦ (⟨f.1, subset_closure f.2⟩ : closure S)) (𝓝 g) := by
      rw [mem_comap]
      refine ⟨Subtype.val ⁻¹' {x : M ≃ₜ M | cZeroDist x g.1 < δ / 2}, ?_, fun _ hx ↦ hx⟩
      rw [nhds_subtype_eq_comap]
      exact mem_comap.mpr ⟨_, nhds_ball_cZeroDist_mem g.1 (half_pos hδ_pos), fun _ hx ↦ hx⟩
    refine ⟨φ '' U, mem_map.mpr (mem_of_superset hU_mem (_root_.Set.subset_preimage_image φ U)), ?_⟩
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    rw [Real.dist_eq]; refine hδ f₁ f₂ ?_
    have htri := cZeroDist_triangle f₁.1 g.1 f₂.1; rw [cZeroDist_comm g.1 f₂.1] at htri
    linarith [hf₁.out, hf₂.out]
  refine hcont.congr fun g ↦ ?_; classical
  change (isDenseInducing_closureInclusion S).extend φ g = extendCZeroDist S φ g.1
  simp only [extendCZeroDist, dite_eq_left_of_eq_true (eq_true g.2)]

/-- Uniqueness of the continuous extension to `closure S` in `cZeroTopology M`. -/
theorem eqOn_closure_of_continuousOn_cZeroTopology {S : _root_.Set (M ≃ₜ M)} {φ : S → ℝ}
    (hφ : ∀ ε > 0, ∃ δ > 0, ∀ f g : S, cZeroDist f.1 g.1 < δ → |φ f - φ g| < ε)
    {Ψ : M ≃ₜ M → ℝ}
    (hΨ_cont : let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M; ContinuousOn Ψ (closure S))
    (hΨ_eq : ∀ f : S, Ψ f.1 = φ f) :
    let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M
    EqOn Ψ (extendCZeroDist S φ) (closure S) := by
  let _ : TopologicalSpace (M ≃ₜ M) := cZeroTopology M; dsimp only
  have heq := (isDenseInducing_closureInclusion S).dense.equalizer
    (continuousOn_iff_continuous_domRestrict.mp hΨ_cont)
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_closure_of_uniformContinuous_cZeroDist hφ))
    (funext fun f ↦ by
      change Ψ f.1 = extendCZeroDist S φ f.1; rw [hΨ_eq f, extendCZeroDist_eq_of_mem hφ f])
  intro g hg; exact congrArg (fun f : closure S → ℝ ↦ f ⟨g, hg⟩) heq

end CZeroDistExtension

end Homeomorph

/-! ### 2. Closure Normality and Finite-Energy / Cauchy Limit Subgroups -/

namespace TopologicalGroup

section LimitSubgroups

/-- If `N` is a normal subgroup of `H` and `ι : H →* G` has dense range in a topological group `G`,
then `(N.map ι).topologicalClosure` is a normal subgroup of `G`. -/
theorem normal_topologicalClosure_map_of_dense {H G : Type*} [Group H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup H) [N.Normal]
    (ι : H →* G) (hdense : DenseRange ι) : (N.map ι).topologicalClosure.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have hclosed : IsClosed ((N.map ι).topologicalClosure : Set G) :=
    Subgroup.isClosed_topologicalClosure _
  have hconj_mem : ∀ x ∈ (N.map ι : Set G), g * x * g⁻¹ ∈ (N.map ι).topologicalClosure := by
    rintro _ ⟨f, hf, rfl⟩
    refine (hclosed.closure_subset_iff.mpr ?_)
      (image_closure_subset_closure_image (f := fun y : G ↦ y * ι f * y⁻¹)
        ((continuous_id.mul continuous_const).mul continuous_inv) ⟨g, hdense g, rfl⟩)
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; simp only [← map_inv, ← map_mul]
    exact Subgroup.le_topologicalClosure _ ⟨s * f * s⁻¹, ‹N.Normal›.conj_mem f hf s, rfl⟩
  refine (hclosed.closure_subset_iff.mpr ?_)
    (image_closure_subset_closure_image (f := fun x : G ↦ g * x * g⁻¹)
      ((continuous_const.mul continuous_id).mul continuous_const) ⟨n, hn, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩; exact hconj_mem x hx

/-- Every subadditive symmetric functional `ν : N → ℝ` with `ν 1 = 0` is nonnegative. -/
theorem nonneg_of_subadditive_symm {N : Type*} [Group N] {ν : N → ℝ}
    (h1 : ν 1 = 0) (hinv : ∀ x : N, ν x⁻¹ = ν x) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (x : N) : 0 ≤ ν x := by
  have hle := hmul x x⁻¹; rw [mul_inv_cancel, h1, hinv] at hle; linarith

section BoundedLimitSubgroup

variable {H G : Type*} [Group H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The **bounded-functional limit subgroup** (abstracting $\mathrm{FHomeo}$): elements `g : G`
approximable in every `U ∈ 𝓝 g` by `ι x` (`x : N`) of uniformly bounded `ν`-energy `ν x ≤ C`. -/
def bddLimitSubgroup (N : Subgroup H) (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hinv : ∀ x : N, ν x⁻¹ = ν x) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y) :
    Subgroup G where
  carrier := {g : G | ∃ C : ℝ, ∀ U ∈ 𝓝 g, ∃ x : N, ι x.1 ∈ U ∧ ν x ≤ C}
  one_mem' := ⟨0, fun U hU ↦ ⟨1, by simpa using mem_of_mem_nhds hU, h1.le⟩⟩
  inv_mem' := by
    rintro g ⟨C, hC⟩; refine ⟨C, fun U hU ↦ ?_⟩
    obtain ⟨x, hxU, hxC⟩ := hC _ (continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hU))
    exact ⟨x⁻¹, by simpa [map_inv] using hxU, (hinv x).le.trans hxC⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩; refine ⟨C₁ + C₂, fun U hU ↦ ?_⟩
    have hprod : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 (g₁, g₂) :=
      (continuous_mul : Continuous fun p : G × G ↦ p.1 * p.2).continuousAt.preimage_mem_nhds hU
    rw [nhds_prod_eq, mem_prod_iff] at hprod; obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hprod
    obtain ⟨x₁, hx₁U, hx₁C⟩ := hC₁ U₁ hU₁; obtain ⟨x₂, hx₂U, hx₂C⟩ := hC₂ U₂ hU₂
    exact ⟨x₁ * x₂, by simpa [map_mul] using hsub (Set.mk_mem_prod hx₁U hx₂U),
      (hmul x₁ x₂).trans (add_le_add hx₁C hx₂C)⟩

/-- Membership characterization for `TopologicalGroup.bddLimitSubgroup`. -/
theorem mem_bddLimitSubgroup_iff {N : Subgroup H} {ι : H →* G} {ν : N → ℝ}
    {h1 : ν 1 = 0} {hinv : ∀ x : N, ν x⁻¹ = ν x} {hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y}
    {g : G} :
    g ∈ bddLimitSubgroup N ι ν h1 hinv hmul ↔
      ∃ C : ℝ, ∀ U ∈ 𝓝 g, ∃ x : N, ι x.1 ∈ U ∧ ν x ≤ C := Iff.rfl

/-- Every element of `N.map ι` belongs to `bddLimitSubgroup N ι ν`. -/
theorem map_le_bddLimitSubgroup (N : Subgroup H) (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hinv : ∀ x : N, ν x⁻¹ = ν x) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y) :
    N.map ι ≤ bddLimitSubgroup N ι ν h1 hinv hmul := by
  rintro _ ⟨h, hh, rfl⟩; exact ⟨ν ⟨h, hh⟩, fun U hU ↦ ⟨⟨h, hh⟩, mem_of_mem_nhds hU, le_rfl⟩⟩

/-- `bddLimitSubgroup N ι ν` is contained in `(N.map ι).topologicalClosure`. -/
theorem bddLimitSubgroup_le_topologicalClosure (N : Subgroup H) (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hinv : ∀ x : N, ν x⁻¹ = ν x) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y) :
    bddLimitSubgroup N ι ν h1 hinv hmul ≤ (N.map ι).topologicalClosure := by
  rintro g ⟨C, hC⟩; change g ∈ closure (N.map ι : Set G)
  rw [mem_closure_iff_nhds]; intro U hU
  obtain ⟨x, hxU, -⟩ := hC U hU; exact ⟨ι x.1, hxU, x.1, x.2, rfl⟩

/-- **Normality of `bddLimitSubgroup` (`FHomeo` normality)**: if `N ◁ H`, `DenseRange ι`, and `ν`
is `H`-conjugation-invariant, then `bddLimitSubgroup N ι ν` is a normal subgroup of `G`. -/
theorem normal_bddLimitSubgroup (N : Subgroup H) [N.Normal] (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hinv : ∀ x : N, ν x⁻¹ = ν x) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (hdense : DenseRange ι)
    (hconj : ∀ (h : H) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x) :
    (bddLimitSubgroup N ι ν h1 hinv hmul).Normal := by
  refine ⟨fun n ⟨C, hC⟩ g ↦ ⟨C, fun U hU ↦ ?_⟩⟩
  have hcont : Continuous (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) :=
    (continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)
  have hpre : (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) ⁻¹' U ∈ 𝓝 (g, n) :=
    hcont.continuousAt.preimage_mem_nhds hU
  rw [nhds_prod_eq, mem_prod_iff] at hpre; obtain ⟨W, hW, V, hV, hsub⟩ := hpre
  obtain ⟨_, ⟨h, rfl⟩, hhW⟩ := hdense.inter_nhds_nonempty hW; obtain ⟨x, hxV, hxC⟩ := hC V hV
  exact ⟨⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩,
    by simpa [map_mul, map_inv] using hsub (Set.mk_mem_prod hhW hxV), (hconj h x).trans_le hxC⟩

/-- Sequential characterization of `bddLimitSubgroup N ι ν` on first-countable groups. -/
theorem mem_bddLimitSubgroup_iff_exists_tendsto [FirstCountableTopology G]
    {N : Subgroup H} {ι : H →* G} {ν : N → ℝ}
    {h1 : ν 1 = 0} {hinv : ∀ x : N, ν x⁻¹ = ν x} {hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y}
    {g : G} :
    g ∈ bddLimitSubgroup N ι ν h1 hinv hmul ↔
      ∃ u : ℕ → N, ∃ C : ℝ, Tendsto (fun n ↦ ι (u n).1) atTop (𝓝 g) ∧ ∀ n, ν (u n) ≤ C := by
  constructor
  · rintro ⟨C, hC⟩; obtain ⟨B, hB⟩ := (𝓝 g).exists_antitone_basis
    choose u huB huC using fun n : ℕ ↦ hC (B n) (hB.mem n)
    refine ⟨u, C, ?_, huC⟩; rw [hB.toHasBasis.tendsto_right_iff]; intro n _
    rw [eventually_atTop]; exact ⟨n, fun m hm ↦ hB.antitone hm (huB m)⟩
  · rintro ⟨u, C, hu, huC⟩; refine ⟨C, fun U hU ↦ ?_⟩
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hu.eventually_mem hU)
    exact ⟨u n, hn n le_rfl, huC n⟩

end BoundedLimitSubgroup

section CauchyLimitSubgroup

variable {H G : Type*} [Group H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The **Cauchy limit subgroup** (abstracting $\mathrm{Hameo}$): elements `g : G` realized as
limits `ι (u n) → g` of sequences `u : ℕ → N` that are Cauchy in `(x, y) ↦ ν (x * y⁻¹)`. -/
def cauchyLimitSubgroup (N : Subgroup H) [N.Normal] (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (hconj : ∀ (h : H) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x) :
    Subgroup G where
  carrier :=
    {g : G | ∃ u : ℕ → N, Tendsto (fun n ↦ ι (u n).1) atTop (𝓝 g) ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, ν (u m * (u n)⁻¹) < ε}
  one_mem' := ⟨fun _ ↦ 1, by simp [tendsto_const_nhds], fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by
    simpa [h1] using hε⟩⟩
  inv_mem' := by
    rintro g ⟨u, hu, huc⟩
    refine ⟨fun n ↦ (u n)⁻¹, by simpa [map_inv] using hu.inv, fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := huc ε hε; refine ⟨K, fun m hm n hn ↦ ?_⟩
    have heq : (u m)⁻¹ * ((u n)⁻¹)⁻¹ =
        ⟨(u m).1⁻¹ * (u n * (u m)⁻¹).1 * ((u m).1⁻¹)⁻¹,
          ‹N.Normal›.conj_mem _ (u n * (u m)⁻¹).2 _⟩ := Subtype.ext <| by simp [mul_assoc]
    rw [heq, hconj (u m).1⁻¹ (u n * (u m)⁻¹)]; exact hK n hn m hm
  mul_mem' := by
    rintro g₁ g₂ ⟨u, hu, huc⟩ ⟨v, hv, hvc⟩
    refine ⟨fun n ↦ u n * v n, by simpa [map_mul] using hu.mul hv, fun ε hε ↦ ?_⟩
    obtain ⟨K₁, hK₁⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := hvc (ε / 2) (half_pos hε)
    refine ⟨max K₁ K₂, fun m hm n hn ↦ ?_⟩
    let c : N := ⟨(u m).1 * (v m * (v n)⁻¹).1 * (u m).1⁻¹,
      ‹N.Normal›.conj_mem _ (v m * (v n)⁻¹).2 _⟩
    have heq : u m * v m * (u n * v n)⁻¹ = c * (u m * (u n)⁻¹) :=
      Subtype.ext <| by simp [c, mul_assoc]
    rw [heq]; have hle := hmul c (u m * (u n)⁻¹)
    rw [hconj (u m).1 (v m * (v n)⁻¹)] at hle
    linarith [hK₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn),
      hK₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)]

/-- Membership characterization for `TopologicalGroup.cauchyLimitSubgroup`. -/
theorem mem_cauchyLimitSubgroup_iff {N : Subgroup H} [N.Normal] {ι : H →* G} {ν : N → ℝ}
    {h1 : ν 1 = 0} {hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y}
    {hconj : ∀ (h : H) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x}
    {g : G} :
    g ∈ cauchyLimitSubgroup N ι ν h1 hmul hconj ↔
      ∃ u : ℕ → N, Tendsto (fun n ↦ ι (u n).1) atTop (𝓝 g) ∧
        ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, ν (u m * (u n)⁻¹) < ε := Iff.rfl

/-- Every element of `N.map ι` lies in `cauchyLimitSubgroup N ι ν`. -/
theorem map_le_cauchyLimitSubgroup (N : Subgroup H) [N.Normal] (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (hconj : ∀ (h : H) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x) :
    N.map ι ≤ cauchyLimitSubgroup N ι ν h1 hmul hconj := by
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨fun _ ↦ ⟨h, hh⟩, tendsto_const_nhds, fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [h1]⟩⟩

/-- The image of `ι.comp N.subtype : N →* G` lies in `cauchyLimitSubgroup N ι ν`. -/
theorem map_restrict_le_cauchyLimitSubgroup (N : Subgroup H) [N.Normal] (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (hconj : ∀ (h : H) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x) :
    Subgroup.map (ι.comp N.subtype) ⊤ ≤ cauchyLimitSubgroup N ι ν h1 hmul hconj := by
  rintro _ ⟨x, -, rfl⟩; exact map_le_cauchyLimitSubgroup N ι ν h1 hmul hconj ⟨x.1, x.2, rfl⟩

/-- Every element of `cauchyLimitSubgroup N ι ν` lies in `bddLimitSubgroup N ι ν`. -/
theorem cauchyLimitSubgroup_le_bddLimitSubgroup (N : Subgroup H) [N.Normal] (ι : H →* G)
    (ν : N → ℝ) (h1 : ν 1 = 0) (hinv : ∀ x : N, ν x⁻¹ = ν x)
    (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (hconj : ∀ (h : H) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x) :
    cauchyLimitSubgroup N ι ν h1 hmul hconj ≤ bddLimitSubgroup N ι ν h1 hinv hmul := by
  rintro g ⟨u, hu, huc⟩; obtain ⟨K, hK⟩ := huc 1 zero_lt_one
  refine ⟨1 + ν (u K), fun U hU ↦ ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hu.eventually_mem hU); let m := max K M
  refine ⟨u m, hM m (le_max_right K M), ?_⟩
  have hle := hmul (u m * (u K)⁻¹) (u K); rw [show u m * (u K)⁻¹ * u K = u m by simp] at hle
  linarith [hK m (le_max_left K M) K le_rfl]

private lemma commutator_norm_le {A : Type*} [Group A] {N : Subgroup A} [N.Normal]
    {ν : N → ℝ} (hinv : ∀ x : N, ν x⁻¹ = ν x) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (hconj : ∀ (h : A) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x)
    (x y : N) (k : A) :
    ν ⟨x.1 * (k * x.1⁻¹ * k⁻¹), N.mul_mem x.2 (‹N.Normal›.conj_mem x.1⁻¹ (N.inv_mem x.2) k)⟩ ≤
      ν ⟨y.1 * (k * y.1⁻¹ * k⁻¹), N.mul_mem y.2 (‹N.Normal›.conj_mem y.1⁻¹ (N.inv_mem y.2) k)⟩ +
      2 * ν (x * y⁻¹) := by
  let a : N := x * y⁻¹
  let cy : N := ⟨y.1 * (k * y.1⁻¹ * k⁻¹),
    N.mul_mem y.2 (‹N.Normal›.conj_mem y.1⁻¹ (N.inv_mem y.2) k)⟩
  let acy : N := ⟨a.1 * cy.1 * a.1⁻¹, ‹N.Normal›.conj_mem cy.1 cy.2 a.1⟩
  let ka : N := ⟨k * a.1⁻¹ * k⁻¹, ‹N.Normal›.conj_mem a⁻¹.1 a⁻¹.2 k⟩
  have hcomm_eq : (⟨x.1 * (k * x.1⁻¹ * k⁻¹),
      N.mul_mem x.2 (‹N.Normal›.conj_mem x.1⁻¹ (N.inv_mem x.2) k)⟩ : N) = acy * (a * ka) :=
    Subtype.ext <| by simp [acy, a, cy, ka, mul_assoc]
  rw [hcomm_eq]
  have h1 := hmul acy (a * ka); have h2 := hmul a ka
  have hka : ν ka = ν a⁻¹ := hconj k a⁻¹; have hacy : ν acy = ν cy := hconj a.1 cy
  linarith [hinv a]

/-- **Normality of `cauchyLimitSubgroup` (`Hameo` normality)**: if `G` is first-countable,
`DenseRange ι`, `ν` is symmetric, subadditive, and `H`-conjugation-invariant, and commutators
`k ↦ x * (k * x⁻¹ * k⁻¹)` are continuous at `1` into `(N, ν)`, then
`cauchyLimitSubgroup N ι ν` is a normal subgroup of `G`. -/
theorem normal_cauchyLimitSubgroup [FirstCountableTopology G]
    (N : Subgroup H) [N.Normal] (ι : H →* G) (ν : N → ℝ)
    (h1 : ν 1 = 0) (hinv : ∀ x : N, ν x⁻¹ = ν x) (hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y)
    (hconj : ∀ (h : H) (x : N), ν ⟨h * x.1 * h⁻¹, ‹N.Normal›.conj_mem x.1 x.2 h⟩ = ν x)
    (hdense : DenseRange ι)
    (hcomm : ∀ (x : N) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 (1 : G), ∀ k : H, ι k ∈ V →
      ν ⟨x.1 * (k * x.1⁻¹ * k⁻¹),
        N.mul_mem x.2 (‹N.Normal›.conj_mem x.1⁻¹ (N.inv_mem x.2) k)⟩ < ε) :
    (cauchyLimitSubgroup N ι ν h1 hmul hconj).Normal := by
  refine ⟨fun n ⟨u, hu, huc⟩ g ↦ ?_⟩
  obtain ⟨B, hB⟩ := (𝓝 g).exists_antitone_basis
  have hpick : ∀ j : ℕ, ∃ h : H, ι h ∈ B j := fun j ↦ by
    obtain ⟨_, ⟨h, rfl⟩, hhB⟩ := hdense.inter_nhds_nonempty (hB.mem j); exact ⟨h, hhB⟩
  choose h hhB using hpick
  have hh_lim : Tendsto (fun j ↦ ι (h j)) atTop (𝓝 g) := by
    rw [hB.toHasBasis.tendsto_right_iff]; intro j _
    rw [eventually_atTop]; exact ⟨j, fun m hm ↦ hB.antitone hm (hhB m)⟩
  let w : ℕ → N := fun j ↦ ⟨h j * (u j).1 * (h j)⁻¹, ‹N.Normal›.conj_mem (u j).1 (u j).2 (h j)⟩
  refine ⟨w, ?_, fun ε hε ↦ ?_⟩
  · have hw : (fun j ↦ ι (w j).1) = fun j ↦ ι (h j) * ι (u j).1 * (ι (h j))⁻¹ := by
      ext j; simp [w, map_mul, map_inv]
    rw [hw]; exact (hh_lim.mul hu).mul hh_lim.inv
  · obtain ⟨K, hK⟩ := huc (ε / 8) (by positivity)
    obtain ⟨V, hV, hV_comm⟩ := hcomm (u K) (ε / 4) (by positivity)
    have hcont : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2) :=
      (continuous_inv.comp continuous_fst).mul continuous_snd
    have hpre : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 (g, g) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV)
    rw [nhds_prod_eq, mem_prod_iff] at hpre; obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := hpre
    obtain ⟨M, hM⟩ :=
      eventually_atTop.mp ((hh_lim.eventually_mem hW₁).and (hh_lim.eventually_mem hW₂))
    refine ⟨max K M, fun m hm n hn ↦ ?_⟩
    let k : H := (h m)⁻¹ * h n
    have hkV : ι k ∈ V := by
      rw [show ι k = (ι (h m))⁻¹ * ι (h n) by simp [k, map_mul, map_inv]]
      exact hsub (Set.mk_mem_prod (hM m (le_trans (le_max_right _ _) hm)).1
        (hM n (le_trans (le_max_right _ _) hn)).2)
    let p₁ : N := ⟨h m * (u m * (u n)⁻¹).1 * (h m)⁻¹,
      ‹N.Normal›.conj_mem _ (u m * (u n)⁻¹).2 (h m)⟩
    let ck : N := ⟨(u n).1 * (k * (u n).1⁻¹ * k⁻¹),
      N.mul_mem (u n).2 (‹N.Normal›.conj_mem (u n).1⁻¹ (N.inv_mem (u n).2) k)⟩
    let p₂ : N := ⟨h m * ck.1 * (h m)⁻¹, ‹N.Normal›.conj_mem ck.1 ck.2 (h m)⟩
    have heq : w m * (w n)⁻¹ = p₁ * p₂ := Subtype.ext <| by simp [w, p₁, p₂, ck, k, mul_assoc]
    rw [heq]; have hcomm_le := commutator_norm_le hinv hmul hconj (u n) (u K) k
    have hu_nK := hK n (le_trans (le_max_left _ _) hn) K le_rfl
    have hu_mn := hK m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have hmul_le := hmul p₁ p₂
    rw [hconj (h m) (u m * (u n)⁻¹), hconj (h m) ck] at hmul_le; linarith [hV_comm k hkV]

end CauchyLimitSubgroup

end LimitSubgroups

end TopologicalGroup

/-! ### 3. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private instance instFactZeroLtOneCZeroDist : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Concrete `[Nontrivial]` witness for `Homeomorph.cZeroDist` on `AddCircle (1 : ℝ)`:
rotation by `1 / 4` has strictly positive uniform $C^0$ distance to the identity. -/
theorem Homeomorph.exists_nontrivial_cZeroDist_addCircle :
    Nontrivial (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) ∧
      ∃ f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ), 0 < Homeomorph.cZeroDist f 1 := by
  let a : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  have ha : a ≠ 0 := fun h0 ↦ by
    have hnorm : ‖a‖ = (0 : ℝ) := by simp [h0]
    rw [AddCircle.norm_eq, show (1 : ℝ)⁻¹ * (1 / 4 : ℝ) = 1 / 4 by norm_num] at hnorm
    have hf : Int.fract (1 / 4 : ℝ) = 1 / 4 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    have hround : |((1 / 4 : ℝ) - round (1 / 4 : ℝ) * 1)| = 1 / 4 := by
      rw [mul_one, abs_sub_round_eq_min, hf]; norm_num
    linarith
  let f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := Homeomorph.addLeft a
  have hf_ne : f ≠ 1 := fun h1 ↦ ha <| by
    have h0 := congrArg (fun g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) ↦ g 0) h1
    change a + 0 = 0 at h0; simpa using h0
  exact ⟨⟨⟨f, 1, hf_ne⟩⟩, f, lt_of_le_of_ne (Homeomorph.cZeroDist_nonneg f 1) fun h0 ↦
    hf_ne (Homeomorph.cZeroDist_eq_zero_iff.mp h0.symm)⟩

/-- Concrete `[Nontrivial]` witness for `TopologicalGroup.cauchyLimitSubgroup` and
`TopologicalGroup.bddLimitSubgroup` using `ι : Multiplicative ℚ →* Multiplicative ℝ` with the
absolute-value norm: `Multiplicative.ofAdd (Real.sqrt 2)` lies in `cauchyLimitSubgroup` (and hence
in `bddLimitSubgroup`), strictly outside `⊤.map ι`. -/
theorem TopologicalGroup.exists_nontrivial_limit_subgroups_multiplicative :
    let ι : Multiplicative ℚ →* Multiplicative ℝ :=
      { toFun := fun q ↦ Multiplicative.ofAdd ((Multiplicative.toAdd q : ℚ) : ℝ)
        map_one' := by simp
        map_mul' := fun x y ↦ by simp }
    let N : Subgroup (Multiplicative ℚ) := ⊤
    let ν : N → ℝ := fun x ↦ |((Multiplicative.toAdd x.1 : ℚ) : ℝ)|
    have h1 : ν 1 = 0 := by simp [ν]
    have hinv : ∀ x : N, ν x⁻¹ = ν x := fun x ↦ by simp [ν]
    have hmul : ∀ x y : N, ν (x * y) ≤ ν x + ν y := fun x y ↦ by
      simpa [ν] using abs_add_le
        ((Multiplicative.toAdd x.1 : ℚ) : ℝ) ((Multiplicative.toAdd y.1 : ℚ) : ℝ)
    have hconj : ∀ (h : Multiplicative ℚ) (x : N),
        ν ⟨h * x.1 * h⁻¹, (inferInstance : N.Normal).conj_mem x.1 x.2 h⟩ = ν x :=
      fun h x ↦ by simp [ν, mul_assoc]
    let g : Multiplicative ℝ := Multiplicative.ofAdd (Real.sqrt 2)
    Nontrivial (TopologicalGroup.cauchyLimitSubgroup N ι ν h1 hmul hconj) ∧
      Nontrivial (TopologicalGroup.bddLimitSubgroup N ι ν h1 hinv hmul) ∧
      g ∈ TopologicalGroup.cauchyLimitSubgroup N ι ν h1 hmul hconj ∧
      g ∉ N.map ι := by
  intro ι N ν h1 hinv hmul hconj g
  have happrox : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - Real.sqrt 2| < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (sub_lt_self (Real.sqrt 2) (one_div_pos.mpr (by positivity : (0 : ℝ) < n + 1)))
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using happrox
  have hq_lim : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε; rw [eventually_atTop]
    refine ⟨K, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
    exact ((hq n).trans_le (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1))).trans hK
  let u : ℕ → N := fun n ↦ ⟨Multiplicative.ofAdd (q n), trivial⟩
  have hu_lim : Tendsto (fun n ↦ ι (u n).1) atTop (𝓝 g) :=
    (continuous_id : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ)).continuousAt.tendsto
      |>.comp hq_lim
  have hu_cauchy : ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, ν (u m * (u n)⁻¹) < ε := by
    intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hbd : ∀ k ≥ K, |(q k : ℝ) - Real.sqrt 2| < ε / 2 := fun k hk ↦
      ((hq k).trans_le (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1))).trans hK
    rw [show ν (u m * (u n)⁻¹) = |(q m : ℝ) - (q n : ℝ)| by simp [ν, u, sub_eq_add_neg]]
    calc |(q m : ℝ) - (q n : ℝ)| = |((q m : ℝ) - Real.sqrt 2) - ((q n : ℝ) - Real.sqrt 2)| := by
          ring_nf
      _ ≤ |(q m : ℝ) - Real.sqrt 2| + |(q n : ℝ) - Real.sqrt 2| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hbd m hm) (hbd n hn)
      _ = ε := add_halves ε
  have hg_cauchy : g ∈ TopologicalGroup.cauchyLimitSubgroup N ι ν h1 hmul hconj :=
    ⟨u, hu_lim, hu_cauchy⟩
  have hg_ne_one : g ≠ 1 := fun h1g ↦ (Real.sqrt_pos.mpr two_pos).ne' (by
    simpa [g] using congrArg Multiplicative.toAdd h1g)
  have hg_not_mem : g ∉ N.map ι := by
    rintro ⟨x, -, hx⟩; exact irrational_sqrt_two ⟨Multiplicative.toAdd x, by
      simpa [ι, g] using congrArg Multiplicative.toAdd hx⟩
  exact ⟨⟨⟨⟨g, hg_cauchy⟩, 1, fun h ↦ hg_ne_one (congrArg Subtype.val h)⟩⟩,
    ⟨⟨⟨g, TopologicalGroup.cauchyLimitSubgroup_le_bddLimitSubgroup N ι ν h1 hinv hmul hconj
      hg_cauchy⟩, 1, fun h ↦ hg_ne_one (congrArg Subtype.val h)⟩⟩,
    hg_cauchy, hg_not_mem⟩

end Witnesses

end
