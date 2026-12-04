module

public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Continuous
public import PaperLib.Optimization.LatticeFree.Basic

/-!
# Minkowski Gauge Duality for Lattice-Free Convex Sets and Minimal CCGFs

Minkowski gauge duality between minimal continuous cut-generating functions (CCGFs) on an affine
lattice $b + \mathbb{Z}^\iota$ and maximal $(b + \mathbb{Z}^\iota)$-free convex sets containing the
origin in their interior, together with exact polyhedral gauge and $\ell_1$-sphere norm formulas and
perturbation stability estimates:

1. **Gauge invariance, sublevel sets, and lineality**: linear-equivalence invariance of `gauge`,
   `IsContinuousCGF`, `IsMinimalCCGF`, and `IsExtremeCCGF`; sublinearity of `gauge K`; closed-convex
   sublevel recovery `{x | gauge K x ≤ 1} = K` and `{x | gauge K x ≤ c} = c • K`; recession-cone
   and lineality-space kernel characterizations (`gauge K v = 0`).
2. **Minkowski gauge duality**: nonnegativity of sublinear / minimal CCGFs on `affineLattice b`,
   maximal lattice-freeness of the unit sublevel set `{x | ψ x ≤ 1}`, minimality of `gauge K` for
   maximal `(affineLattice b)`-free convex sets with `0 ∈ interior K`, and full existence and
   unique-existence equivalences (`isMinimalCCGF_affineLattice_iff_exists_maximalLatticeFree_gauge`,
   `isMinimalCCGF_affineLattice_iff_existsUnique_maximalLatticeFree_gauge`).
3. **Polyhedral gauge and $\ell_1$-sphere norm formulas**: unit-RHS normalization of irredundant
   half-space representations with `0 ∈ interior K`, general formulas
   `gauge (halfspaceInter a (fun _ ↦ 1)) r = max 0 (sup' i, a i ⬝ᵥ r)` and
   `l1SphereSup (gauge (halfspaceInter a (fun _ ↦ 1))) = sup' i, ‖a i‖` (plus `⨆` forms), and
   unconditional nonnegativity of `sup' i, a i ⬝ᵥ r` for any `(affineLattice b)`-free polyhedron.
4. **$\ell_1$-sphere perturbation and sublevel inclusion bounds**: Lipschitz dependence of
   polyhedral gauges on normal vectors in `l1SphereNorm` and `l1SphereSup`, bounded-set
   $\ell_1$-norm vs gauge inequality, and sublevel containment `{x | ψ x ≤ 1} ⊆ (1 - ε M)⁻¹ • K`
   under $\ell_1$-sphere approximation.
5. **Nontrivial separation witnesses on `Fin 2 → ℝ`**.

## Main declarations

* `Optimization.LatticeFree.gauge_image_linearEquiv`,
  `Optimization.LatticeFree.gauge_image_linearEquiv_apply`,
  `Optimization.LatticeFree.isSublinear_gauge`,
  `Optimization.LatticeFree.isContinuousCGF_image_linearEquiv_iff`,
  `Optimization.LatticeFree.isMinimalCCGF_image_linearEquiv_iff`,
  `Optimization.LatticeFree.isExtremeCCGF_image_linearEquiv_iff`.
* `Optimization.LatticeFree.gauge_le_one_iff_mem`,
  `Optimization.LatticeFree.setOf_gauge_le_one_eq`,
  `Optimization.LatticeFree.setOf_gauge_le_eq_smul`,
  `Optimization.LatticeFree.gauge_eq_zero_iff_mem_recessionCone`,
  `Optimization.LatticeFree.gauge_eq_zero_iff_mem_linealitySubmodule`,
  `Optimization.LatticeFree.gauge_add_of_mem_linealitySubmodule`.
* `Optimization.LatticeFree.nonneg_of_isSublinear_isContinuousCGF_affineLattice`,
  `Optimization.LatticeFree.nonneg_of_isMinimalCCGF_affineLattice`,
  `Optimization.LatticeFree.isMaximalLatticeFreeConvex_sublevel_of_isMinimalCCGF`,
  `Optimization.LatticeFree.isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex`,
  `Optimization.LatticeFree.eq_of_isMaximalLatticeFreeConvex_gauge_eq`,
  `Optimization.LatticeFree.isMinimalCCGF_affineLattice_iff_exists_maximalLatticeFree_gauge`,
  `Optimization.LatticeFree.isMinimalCCGF_affineLattice_iff_existsUnique_maximalLatticeFree_gauge`.
* `Optimization.LatticeFree.zero_mem_interior_halfspaceInter_one`,
  `Optimization.LatticeFree.halfspaceInter_normalize_one`,
  `Optimization.LatticeFree.isIrredundantHalfspaceRep_normalize_one`,
  `Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_one_of_isMaximalLatticeFreeConvex`,
  `Optimization.LatticeFree.gauge_halfspaceInter_one_eq_max_sup'`,
  `Optimization.LatticeFree.gauge_halfspaceInter_one_eq_max_iSup`,
  `Optimization.LatticeFree.l1SphereSup_gauge_halfspaceInter_one`,
  `Optimization.LatticeFree.l1SphereNorm_gauge_halfspaceInter_one`,
  `Optimization.LatticeFree.l1SphereSup_gauge_halfspaceInter_one_eq_iSup`,
  `Optimization.LatticeFree.nonempty_univ_of_isLatticeFreeOn_halfspaceInter_one`,
  `Optimization.LatticeFree.nonneg_sup'_dotProduct_of_isLatticeFreeOn_halfspaceInter_one`,
  `Optimization.LatticeFree.gauge_halfspaceInter_one_eq_sup'_of_isLatticeFreeOn`,
  `Optimization.LatticeFree.gauge_halfspaceInter_one_eq_iSup_of_isLatticeFreeOn`.
* `Optimization.LatticeFree.abs_gauge_halfspaceInter_one_sub_le`,
  `Optimization.LatticeFree.l1SphereNorm_gauge_halfspaceInter_one_sub_le`,
  `Optimization.LatticeFree.l1SphereSup_gauge_halfspaceInter_one_sub_le`,
  `Optimization.LatticeFree.l1Norm_le_mul_gauge`,
  `Optimization.LatticeFree.sublevel_subset_smul_of_l1SphereSup_sub_le`,
  `Optimization.LatticeFree.sublevel_subset_smul_of_l1SphereNorm_sub_le`.
-/

@[expose] public section

open Set Filter Topology PaperLib.Optimization.CutGenerating
open scoped Pointwise Matrix

namespace Optimization.LatticeFree

/-! ### 1. Gauge invariance, sublevel sets, and lineality -/

section InvarianceAndSublevel

/-- The Minkowski gauge is invariant under linear equivalences:
`gauge (e '' K) (e x) = gauge K x`. -/
@[simp] theorem gauge_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (K : Set E) (x : E) :
    gauge (e '' K) (e x) = gauge K x := by
  rw [gauge_def', gauge_def']
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  refine and_congr_right fun _ ↦ ?_
  rw [← map_smul, e.injective.mem_set_image]

/-- Applied form of linear-equivalence invariance of `gauge`:
`gauge (e '' K) y = gauge K (e.symm y)`. -/
theorem gauge_image_linearEquiv_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (K : Set E) (y : F) :
    gauge (e '' K) y = gauge K (e.symm y) := by
  simpa using gauge_image_linearEquiv e K (e.symm y)

/-- The Minkowski gauge of a convex absorbent set is sublinear (`Subadditive.IsSublinear`). -/
theorem isSublinear_gauge {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hconv : Convex ℝ K) (habs : Absorbent ℝ K) :
    Subadditive.IsSublinear (gauge K) :=
  ⟨gauge_add_le hconv habs, fun _ r hc ↦ gauge_smul_of_nonneg hc r⟩

private lemma isContinuousCGF_image_linearEquiv {ι κ : Type*}
    (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hψ : IsContinuousCGF S ψ) :
    IsContinuousCGF (e '' S) (ψ ∘ e.symm) := by
  rw [isContinuousCGF_iff]
  intro k r s hs
  rw [mem_continuousFeasibleSet_iff] at hs
  obtain ⟨x, hxS, hxe⟩ := hs.2
  have hsum : ∑ i : Fin k, s i • e.symm (r i) = x := by
    calc ∑ i : Fin k, s i • e.symm (r i)
        = ∑ i : Fin k, e.symm (s i • r i) :=
          Finset.sum_congr rfl fun i _ ↦ (map_smul e.symm (s i) (r i)).symm
      _ = e.symm (∑ i : Fin k, s i • r i) := (map_sum e.symm _ _).symm
      _ = x := by rw [← hxe, e.symm_apply_apply]
  exact isContinuousCGF_iff.mp hψ k (e.symm ∘ r) s
    (mem_continuousFeasibleSet_iff.mpr ⟨hs.1, hsum.symm ▸ hxS⟩)

/-- Linear equivalences preserve `IsContinuousCGF`. -/
theorem isContinuousCGF_image_linearEquiv_iff {ι κ : Type*}
    (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} :
    IsContinuousCGF (e '' S) (ψ ∘ e.symm) ↔ IsContinuousCGF S ψ := by
  refine ⟨fun h ↦ ?_, isContinuousCGF_image_linearEquiv e⟩
  have h' := isContinuousCGF_image_linearEquiv e.symm h
  have hS : e.symm '' (e '' S) = S := by ext x; simp
  have hψ' : (ψ ∘ e.symm) ∘ e.symm.symm = ψ := by ext x; simp
  rwa [hS, hψ'] at h'

private lemma isMinimalCCGF_image_linearEquiv {ι κ : Type*}
    (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hmin : IsMinimalCCGF S ψ) :
    IsMinimalCCGF (e '' S) (ψ ∘ e.symm) := by
  rw [isMinimalCCGF_iff]
  refine ⟨(isContinuousCGF_image_linearEquiv_iff e).mpr hmin.isContinuousCGF, fun φ hφ hle ↦ ?_⟩
  have hφ' : IsContinuousCGF S (φ ∘ e) := by
    have h := (isContinuousCGF_image_linearEquiv_iff e.symm).mpr hφ
    have hS : e.symm '' (e '' S) = S := by ext x; simp
    simpa [hS] using h
  have heq : φ ∘ e = ψ :=
    (isMinimalCCGF_iff.mp hmin).2 (φ ∘ e) hφ' fun r ↦ by simpa using hle (e r)
  ext y; simpa using congrFun heq (e.symm y)

/-- Linear equivalences preserve `IsMinimalCCGF`. -/
theorem isMinimalCCGF_image_linearEquiv_iff {ι κ : Type*}
    (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} :
    IsMinimalCCGF (e '' S) (ψ ∘ e.symm) ↔ IsMinimalCCGF S ψ := by
  refine ⟨fun h ↦ ?_, isMinimalCCGF_image_linearEquiv e⟩
  have h' := isMinimalCCGF_image_linearEquiv e.symm h
  have hS : e.symm '' (e '' S) = S := by ext x; simp
  have hψ' : (ψ ∘ e.symm) ∘ e.symm.symm = ψ := by ext x; simp
  rwa [hS, hψ'] at h'

private lemma isExtremeCCGF_image_linearEquiv {ι κ : Type*}
    (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ}
    (hext : IsExtremeCCGF S ψ) :
    IsExtremeCCGF (e '' S) (ψ ∘ e.symm) := by
  rw [isExtremeCCGF_iff]
  refine ⟨(isContinuousCGF_image_linearEquiv_iff e).mpr hext.isContinuousCGF,
    fun φ₁ φ₂ h₁ h₂ hmid ↦ ?_⟩
  have hS : e.symm '' (e '' S) = S := by ext x; simp
  have h₁' : IsContinuousCGF S (φ₁ ∘ e) := by
    simpa [hS] using (isContinuousCGF_image_linearEquiv_iff e.symm).mpr h₁
  have h₂' : IsContinuousCGF S (φ₂ ∘ e) := by
    simpa [hS] using (isContinuousCGF_image_linearEquiv_iff e.symm).mpr h₂
  have heq : φ₁ ∘ e = φ₂ ∘ e := (isExtremeCCGF_iff.mp hext).2 (φ₁ ∘ e) (φ₂ ∘ e) h₁' h₂' fun r ↦ by
    simpa using hmid (e r)
  ext y; simpa using congrFun heq (e.symm y)

/-- Linear equivalences preserve `IsExtremeCCGF`. -/
theorem isExtremeCCGF_image_linearEquiv_iff {ι κ : Type*}
    (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) {S : Set (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} :
    IsExtremeCCGF (e '' S) (ψ ∘ e.symm) ↔ IsExtremeCCGF S ψ := by
  refine ⟨fun h ↦ ?_, isExtremeCCGF_image_linearEquiv e⟩
  have h' := isExtremeCCGF_image_linearEquiv e.symm h
  have hS : e.symm '' (e '' S) = S := by ext x; simp
  have hψ' : (ψ ∘ e.symm) ∘ e.symm.symm = ψ := by ext x; simp
  rwa [hS, hψ'] at h'

/-- For a closed convex set `K` with `0 ∈ interior K`, `gauge K x ≤ 1 ↔ x ∈ K`. -/
theorem gauge_le_one_iff_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {x : E} : gauge K x ≤ 1 ↔ x ∈ K := by
  rw [gauge_le_one_iff_mem_closure hconv (mem_interior_iff_mem_nhds.mp h0), hclosed.closure_eq]

/-- For a closed convex set `K` with `0 ∈ interior K`, the unit sublevel set of `gauge K` is `K`. -/
theorem setOf_gauge_le_one_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) :
    {x : E | gauge K x ≤ 1} = K := by
  ext x; exact gauge_le_one_iff_mem hclosed hconv h0

/-- For a closed convex set `K` with `0 ∈ interior K` and `0 < c`, the `c`-sublevel set of
`gauge K` is `c • K`. -/
theorem setOf_gauge_le_eq_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {c : ℝ} (hc : 0 < c) :
    {x : E | gauge K x ≤ c} = c • K := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    ← gauge_le_one_iff_mem hclosed hconv h0, gauge_smul_of_nonneg (inv_nonneg.mpr hc.le),
    smul_eq_mul, inv_mul_le_iff₀ hc, mul_one]

private lemma gauge_eq_zero_of_mem_recessionCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (h0 : (0 : E) ∈ K) {v : E} (hv : v ∈ Set.recessionCone ℝ K) :
    gauge K v = 0 := by
  refine le_antisymm ?_ (gauge_nonneg v)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  refine gauge_le_of_mem hε.le ⟨ε⁻¹ • v, ?_, smul_inv_smul₀ hε.ne' v⟩
  simpa using Set.mem_recessionCone.mp hv 0 h0 ε⁻¹ (inv_nonneg.mpr hε.le)

/-- For a closed convex set `K` with `0 ∈ interior K`, `gauge K v = 0` if and only if `v` lies in
the recession cone `Set.recessionCone ℝ K`. -/
theorem gauge_eq_zero_iff_mem_recessionCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {v : E} :
    gauge K v = 0 ↔ v ∈ Set.recessionCone ℝ K := by
  refine ⟨fun hgv ↦ ?_, gauge_eq_zero_of_mem_recessionCone (interior_subset h0)⟩
  rw [Set.mem_recessionCone]
  intro x hx t ht
  have hray : ∀ s : ℝ, 0 ≤ s → s • v ∈ K := fun s hs ↦ by
    rw [← gauge_le_one_iff_mem hclosed hconv h0, gauge_smul_of_nonneg hs, smul_eq_mul, hgv,
      mul_zero]
    exact zero_le_one
  have hcont : Continuous fun s : ℝ ↦ (1 - s) • x + t • v := by fun_prop
  have htend : Tendsto (fun s : ℝ ↦ (1 - s) • x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 (x + t • v)) := by
    simpa [sub_zero, one_smul] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine hclosed.mem_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs_pos : 0 < s := hs.1
  have hvec : (1 - s) • x + t • v = (1 - s) • x + s • ((t / s) • v) := by
    rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
  rw [hvec]
  exact hconv hx (hray (t / s) (div_nonneg ht hs_pos.le)) (sub_nonneg.mpr hs.2.le) hs_pos.le
    (sub_add_cancel 1 s)

/-- For a maximal `(affineLattice b)`-free convex set `K ⊆ (Fin n → ℝ)` with `0 ∈ interior K`,
`gauge K v = 0` if and only if `v ∈ linealitySubmodule K`. -/
theorem gauge_eq_zero_iff_mem_linealitySubmodule {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) {v : Fin n → ℝ} :
    gauge K v = 0 ↔ v ∈ linealitySubmodule K := by
  rw [gauge_eq_zero_iff_mem_recessionCone hmax.isClosed hmax.convex h0]
  change v ∈ (Set.recessionCone ℝ K : Set (Fin n → ℝ)) ↔
    v ∈ (linealitySubmodule K : Set (Fin n → ℝ))
  rw [recessionCone_eq_linealitySubmodule_of_maximalLatticeFree hmax]

/-- Translating a vector by an element of `linealitySubmodule K` leaves `gauge K` unchanged. -/
theorem gauge_add_of_mem_linealitySubmodule {n : ℕ} {K : Set (Fin n → ℝ)}
    (hconv : Convex ℝ K) (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {v : Fin n → ℝ} (hv : v ∈ linealitySubmodule K) (x : Fin n → ℝ) :
    gauge K (x + v) = gauge K x := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨hv_rec, hnv_rec⟩ := mem_linealitySubmodule_iff.mp hv
  have hgv : gauge K v = 0 := gauge_eq_zero_of_mem_recessionCone (interior_subset h0) hv_rec
  have hgnv : gauge K (-v) = 0 := gauge_eq_zero_of_mem_recessionCone (interior_subset h0) hnv_rec
  refine le_antisymm ?_ ?_
  · linarith [gauge_add_le hconv habs x v]
  · have hback := gauge_add_le hconv habs (x + v) (-v)
    rw [add_neg_cancel_right] at hback; linarith

end InvarianceAndSublevel

/-! ### 2. Minkowski gauge duality for minimal continuous CGFs -/

section GaugeDuality

private lemma exists_mem_affineLattice_sub_norm_le_one {ι : Type*} [Fintype ι]
    (b x : ι → ℝ) : ∃ s ∈ affineLattice b, ‖s - x‖ ≤ 1 := by
  let z : ι → ℤ := fun j ↦ ⌊x j - b j⌋
  refine ⟨b + intCastVec z, mem_affineLattice_iff.mpr ⟨z, rfl⟩,
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_⟩
  rw [Real.norm_eq_abs]
  simp only [Pi.sub_apply, Pi.add_apply, intCastVec_apply, z]
  have hle : (⌊x j - b j⌋ : ℝ) ≤ x j - b j := Int.floor_le (x j - b j)
  have hgt : x j - b j - 1 < (⌊x j - b j⌋ : ℝ) := Int.sub_one_lt_floor (x j - b j)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every sublinear continuous CGF for an affine lattice `affineLattice b` (`[Finite ι]`) is
nonnegative everywhere. -/
theorem nonneg_of_isSublinear_isContinuousCGF_affineLattice {ι : Type*} [Finite ι]
    {b : ι → ℝ} {ψ : (ι → ℝ) → ℝ} (hsub : Subadditive.IsSublinear ψ)
    (hcgf : IsContinuousCGF (affineLattice b) ψ) (r : ι → ℝ) :
    0 ≤ ψ r := by
  let _ := Fintype.ofFinite ι
  by_contra hneg; push Not at hneg
  have hcont : Continuous ψ := continuous_of_isSublinear hsub
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) r hneg
  let t : ℝ := 2 / ρ
  have ht_pos : 0 < t := div_pos two_pos hρ_pos
  obtain ⟨s, hs_lat, hs_norm⟩ := exists_mem_affineLattice_sub_norm_le_one b (t • r)
  have hdist : dist (t⁻¹ • s) r < ρ := by
    rw [dist_eq_norm, show t⁻¹ • s - r = t⁻¹ • (s - t • r) by
        rw [smul_sub, inv_smul_smul₀ ht_pos.ne'],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc t⁻¹ * ‖s - t • r‖ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left hs_norm (inv_nonneg.mpr ht_pos.le)
      _ = ρ / 2 := by dsimp only [t]; field_simp
      _ < ρ := half_lt_self hρ_pos
  have hlt0 : ψ (t⁻¹ • s) < 0 := hρ hdist
  have hs_neg : ψ s < 0 := by
    have hmul := hsub.map_smul_of_nonneg ht_pos.le (t⁻¹ • s)
    rw [smul_inv_smul₀ ht_pos.ne'] at hmul
    rw [hmul]; exact mul_neg_of_pos_of_neg ht_pos hlt0
  linarith [hcgf.one_le_of_mem hs_lat]

/-- Every minimal continuous CGF for an affine lattice `affineLattice b` (`[Finite ι]`) is
nonnegative everywhere. -/
theorem nonneg_of_isMinimalCCGF_affineLattice {ι : Type*} [Finite ι]
    {b : ι → ℝ} {ψ : (ι → ℝ) → ℝ} (hmin : IsMinimalCCGF (affineLattice b) ψ) (r : ι → ℝ) :
    0 ≤ ψ r :=
  nonneg_of_isSublinear_isContinuousCGF_affineLattice (isSublinear_of_isMinimalCCGF hmin)
    hmin.isContinuousCGF r

/-- For any minimal continuous CGF `ψ` on `affineLattice b`, its unit sublevel set
`K = {x | ψ x ≤ 1}` is a maximal `(affineLattice b)`-free convex set containing `0` in its interior
with `gauge K = ψ`. -/
theorem isMaximalLatticeFreeConvex_sublevel_of_isMinimalCCGF {ι : Type*} [Finite ι]
    {b : ι → ℝ} {ψ : (ι → ℝ) → ℝ} (hmin : IsMinimalCCGF (affineLattice b) ψ) :
    IsMaximalLatticeFreeConvex (affineLattice b) {x : ι → ℝ | ψ x ≤ 1} ∧
      (0 : ι → ℝ) ∈ interior {x : ι → ℝ | ψ x ≤ 1} ∧
      gauge {x : ι → ℝ | ψ x ≤ 1} = ψ := by
  obtain ⟨_, hK_conv, h0, hgauge⟩ := gauge_sublevel_eq_of_isSublinear_nonneg
    (isSublinear_of_isMinimalCCGF hmin) (nonneg_of_isMinimalCCGF_affineLattice hmin)
  have hlf : IsLatticeFreeOn (affineLattice b) {x : ι → ℝ | ψ x ≤ 1} := by
    rw [isLatticeFreeOn_iff, ← isContinuousCGF_gauge_iff hK_conv h0, hgauge]
    exact hmin.isContinuousCGF
  refine ⟨isMaximalLatticeFreeConvex_iff.mpr ⟨hK_conv, hlf, fun K' hconv' hlf' hsub' ↦ ?_⟩,
    h0, hgauge⟩
  have h0' : (0 : ι → ℝ) ∈ interior K' := interior_mono hsub' h0
  have hcgf' : IsContinuousCGF (affineLattice b) (gauge K') :=
    (isContinuousCGF_gauge_iff hconv' h0').mpr (isLatticeFreeOn_iff.mp hlf')
  have hle : ∀ r, gauge K' r ≤ ψ r := fun r ↦ hgauge ▸
    gauge_mono (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)) hsub' r
  have heq : gauge K' = ψ := (isMinimalCCGF_iff.mp hmin).2 (gauge K') hcgf' hle
  exact Subset.antisymm (fun x hx ↦ heq ▸ gauge_le_one_of_mem hx) hsub'

private lemma nonneg_of_isContinuousCGF_le_gauge_affineLattice {ι : Type*} [Finite ι]
    {b : ι → ℝ} {K : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ interior K)
    {ψ' : (ι → ℝ) → ℝ} (hψ' : IsContinuousCGF (affineLattice b) ψ')
    (hle : ∀ r, ψ' r ≤ gauge K r) (r : ι → ℝ) :
    0 ≤ ψ' r := by
  let _ := Fintype.ofFinite ι
  by_contra hneg; push Not at hneg
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let M : ℝ := 1 / ρ
  let t : ℝ := (M + 1) / (-ψ' r)
  have ht_pos : 0 < t := div_pos (by dsimp only [M]; positivity) (neg_pos.mpr hneg)
  obtain ⟨s, hs_lat, hs_norm⟩ := exists_mem_affineLattice_sub_norm_le_one b (t • r)
  let w : ι → ℝ := s - t • r
  have hw_le : ψ' w ≤ M := by
    have hgw : ρ * gauge K w ≤ ‖w‖ := mul_gauge_le_norm hball
    have hgw' : gauge K w ≤ M := by
      dsimp only [M]; rw [le_div_iff₀ hρ_pos, mul_comm]; exact hgw.trans hs_norm
    exact (hle w).trans hgw'
  have hval := isContinuousCGF_iff.mp hψ' 2 ![w, r] ![1, t] (mem_continuousFeasibleSet_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> [exact zero_le_one; exact ht_pos.le], by
      simpa [Fin.sum_univ_two, w] using hs_lat⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hval
  have htr : ψ' r * t = -(M + 1) := by
    dsimp only [t]; field_simp [hneg.ne]
  linarith

/-- If `K ⊆ (ι → ℝ)` (`[Finite ι]`) is a maximal `(affineLattice b)`-free convex set containing `0`
in its interior, then `gauge K` is a minimal continuous CGF for `affineLattice b`. -/
theorem isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex {ι : Type*} [Finite ι]
    {b : ι → ℝ} {K : Set (ι → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : ι → ℝ) ∈ interior K) :
    IsMinimalCCGF (affineLattice b) (gauge K) := by
  let _ := Fintype.ofFinite ι
  have hcgf : IsContinuousCGF (affineLattice b) (gauge K) :=
    (isContinuousCGF_gauge_iff hmax.convex h0).mpr (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn)
  refine isMinimalCCGF_iff.mpr ⟨hcgf, fun ψ' hψ' hle ↦ ?_⟩
  let B : Set (ι → ℝ) := {x | ∃ (k : ℕ) (r : Fin k → ι → ℝ) (s : Fin k → ℝ),
    (∀ i, 0 ≤ s i) ∧ (∑ i, s i • r i) = x ∧ ∑ i, ψ' (r i) * s i < 1}
  have hB_conv : Convex ℝ B := by
    rintro x₁ ⟨k₁, r₁, s₁, hs₁, hx₁, hlt₁⟩ x₂ ⟨k₂, r₂, s₂, hs₂, hx₂, hlt₂⟩ c₁ c₂ hc₁ hc₂ hc12
    refine ⟨k₁ + k₂, Fin.append r₁ r₂, Fin.append (fun i ↦ c₁ * s₁ i) (fun j ↦ c₂ * s₂ j),
      fun q ↦ ?_, ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
      · simpa using mul_nonneg hc₁ (hs₁ i)
      · simpa using mul_nonneg hc₂ (hs₂ j)
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum, hx₁, hx₂]
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have h1 : ∑ i : Fin k₁, ψ' (r₁ i) * (c₁ * s₁ i) = c₁ * ∑ i : Fin k₁, ψ' (r₁ i) * s₁ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ j : Fin k₂, ψ' (r₂ j) * (c₂ * s₂ j) = c₂ * ∑ j : Fin k₂, ψ' (r₂ j) * s₂ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]
      rcases hc₁.eq_or_lt with rfl | hc₁_pos
      · have hc₂_eq : c₂ = 1 := by linarith
        simpa [hc₂_eq] using hlt₂
      · nlinarith
  have hB_disj : Disjoint B (affineLattice b) := Set.disjoint_left.mpr fun x hxB hxS ↦ by
    obtain ⟨k, r, s, hs_nn, hx_eq, hlt⟩ := hxB
    linarith [isContinuousCGF_iff.mp hψ' k r s
      (mem_continuousFeasibleSet_iff.mpr ⟨hs_nn, hx_eq.symm ▸ hxS⟩)]
  have hintK_sub_B : interior K ⊆ B := fun x hx ↦
    ⟨1, fun _ ↦ x, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, by
      simpa using (hle x).trans_lt
        ((gauge_lt_one_iff_mem_interior hmax.convex (mem_interior_iff_mem_nhds.mp h0)).mpr hx)⟩
  have hK_sub_clB : K ⊆ closure B := by
    calc K ⊆ closure K := subset_closure
      _ = closure (interior K) :=
          (hmax.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩).symm
      _ ⊆ closure B := closure_mono hintK_sub_B
  have hclB_lf : IsLatticeFreeOn (affineLattice b) (closure B) := by
    have h0B : (0 : ι → ℝ) ∈ interior B := (interior_maximal hintK_sub_B isOpen_interior) h0
    rw [isLatticeFreeOn_iff, hB_conv.interior_closure_eq_interior_of_nonempty_interior ⟨0, h0B⟩]
    exact hB_disj.mono_left interior_subset
  have hB_sub_K : B ⊆ K :=
    subset_closure.trans (hmax.eq_of_subset hB_conv.closure hclB_lf hK_sub_clB).subset
  funext r
  refine le_antisymm (hle r) ?_
  by_contra hlt; push Not at hlt
  have hnn : 0 ≤ ψ' r := nonneg_of_isContinuousCGF_le_gauge_affineLattice h0 hψ' hle r
  let c : ℝ := (ψ' r + gauge K r) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_gt : ψ' r < c := by dsimp only [c]; linarith
  have hc_lt : c < gauge K r := by dsimp only [c]; linarith
  have hcr_B : c⁻¹ • r ∈ B := ⟨1, fun _ ↦ r, fun _ ↦ c⁻¹, fun _ ↦ inv_nonneg.mpr hc_pos.le,
    by simp, by simpa [mul_comm] using (inv_mul_lt_iff₀ hc_pos).mpr (by linarith)⟩
  have hgle : gauge K (c⁻¹ • r) ≤ 1 := gauge_le_one_of_mem (hB_sub_K hcr_B)
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hc_pos.le), smul_eq_mul, inv_mul_le_iff₀ hc_pos,
    mul_one] at hgle
  linarith

/-- Two maximal `S`-free convex sets in `ι → ℝ` (`[Finite ι]`) containing `0` in their interiors
with equal Minkowski gauges are equal. -/
theorem eq_of_isMaximalLatticeFreeConvex_gauge_eq {ι : Type*} [Finite ι]
    {S K₁ K₂ : Set (ι → ℝ)}
    (h₁ : IsMaximalLatticeFreeConvex S K₁) (h0₁ : (0 : ι → ℝ) ∈ interior K₁)
    (h₂ : IsMaximalLatticeFreeConvex S K₂) (h0₂ : (0 : ι → ℝ) ∈ interior K₂)
    (hg : gauge K₁ = gauge K₂) :
    K₁ = K₂ := by
  let _ := Fintype.ofFinite ι
  rw [← setOf_gauge_le_one_eq h₁.isClosed h₁.convex h0₁,
    ← setOf_gauge_le_one_eq h₂.isClosed h₂.convex h0₂, hg]

/-- **Minkowski Gauge Duality**: on `ι → ℝ` (`[Finite ι]`), a function `ψ` is a minimal continuous
CGF for `affineLattice b` if and only if there exists a maximal `(affineLattice b)`-free convex set
`K` with `0 ∈ interior K` and `ψ = gauge K`. -/
theorem isMinimalCCGF_affineLattice_iff_exists_maximalLatticeFree_gauge {ι : Type*} [Finite ι]
    {b : ι → ℝ} {ψ : (ι → ℝ) → ℝ} :
    IsMinimalCCGF (affineLattice b) ψ ↔
      ∃ K : Set (ι → ℝ),
        IsMaximalLatticeFreeConvex (affineLattice b) K ∧
        (0 : ι → ℝ) ∈ interior K ∧ ψ = gauge K := by
  refine ⟨fun hmin ↦ ?_, fun ⟨K, hmax, h0, hψ⟩ ↦
    hψ ▸ isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex hmax h0⟩
  obtain ⟨hmax, h0, hgauge⟩ := isMaximalLatticeFreeConvex_sublevel_of_isMinimalCCGF hmin
  exact ⟨{x | ψ x ≤ 1}, hmax, h0, hgauge.symm⟩

/-- **Unique Minkowski Gauge Duality**: on `ι → ℝ` (`[Finite ι]`), a function `ψ` is a minimal
continuous CGF for `affineLattice b` if and only if there exists a unique maximal
`(affineLattice b)`-free convex set `K` with `0 ∈ interior K` and `ψ = gauge K`. -/
theorem isMinimalCCGF_affineLattice_iff_existsUnique_maximalLatticeFree_gauge
    {ι : Type*} [Finite ι] {b : ι → ℝ} {ψ : (ι → ℝ) → ℝ} :
    IsMinimalCCGF (affineLattice b) ψ ↔
      ∃! K : Set (ι → ℝ),
        IsMaximalLatticeFreeConvex (affineLattice b) K ∧
        (0 : ι → ℝ) ∈ interior K ∧ ψ = gauge K := by
  rw [isMinimalCCGF_affineLattice_iff_exists_maximalLatticeFree_gauge]
  refine ⟨fun ⟨K, hmax, h0, hψ⟩ ↦ ⟨K, ⟨hmax, h0, hψ⟩, fun K' ⟨hmax', h0', hψ'⟩ ↦
    eq_of_isMaximalLatticeFreeConvex_gauge_eq hmax' h0' hmax h0 (hψ'.symm.trans hψ)⟩,
    fun ⟨K, hK, _⟩ ↦ ⟨K, hK⟩⟩

end GaugeDuality

/-! ### 3. Polyhedral gauge and $\ell_1$-sphere norm formulas -/

section PolyhedralGauge

/-- For any finite family of rows `a : m → ι → ℝ`, the origin lies in the interior of the unit-RHS
polyhedron `halfspaceInter a (fun _ ↦ 1)`. -/
theorem zero_mem_interior_halfspaceInter_one {m ι : Type*} [Finite m] [Fintype ι]
    (a : m → ι → ℝ) :
    (0 : ι → ℝ) ∈ interior (halfspaceInter a (fun _ ↦ 1)) := by
  rw [interior_halfspaceInter_eq ⟨0, fun _ ↦ by simp⟩]
  intro i; simp

/-- Scaling each row of `halfspaceInter a c` by `(c i)⁻¹` (when `∀ i, 0 < c i`) yields an identical
half-space intersection with unit right-hand side. -/
theorem halfspaceInter_normalize_one {m ι : Type*} [Fintype ι]
    {a : m → ι → ℝ} {c : m → ℝ} (hc : ∀ i, 0 < c i) :
    halfspaceInter (fun i ↦ (c i)⁻¹ • a i) (fun _ ↦ 1) = halfspaceInter a c := by
  ext x
  simp only [mem_halfspaceInter_iff, smul_dotProduct, smul_eq_mul]
  exact forall_congr' fun i ↦ by rw [inv_mul_le_iff₀ (hc i), mul_one]

/-- Normalizing a strictly positive right-hand side preserves `halfspaceFacet`. -/
theorem halfspaceFacet_normalize_one {m ι : Type*} [Fintype ι]
    {a : m → ι → ℝ} {c : m → ℝ} (hc : ∀ i, 0 < c i) (i : m) :
    halfspaceFacet (fun j ↦ (c j)⁻¹ • a j) (fun _ ↦ 1) i = halfspaceFacet a c i := by
  ext x
  simp only [mem_halfspaceFacet_iff, smul_dotProduct, smul_eq_mul]
  refine and_congr (forall_congr' fun j ↦ by rw [inv_mul_le_iff₀ (hc j), mul_one]) ?_
  rw [inv_mul_eq_iff_eq_mul₀ (hc i).ne', mul_one]

/-- Normalizing a strictly positive right-hand side preserves `IsIrredundantHalfspaceRep`. -/
theorem isIrredundantHalfspaceRep_normalize_one {m ι : Type*} [Fintype ι]
    {a : m → ι → ℝ} {c : m → ℝ} (hirr : IsIrredundantHalfspaceRep a c) (hc : ∀ i, 0 < c i) :
    IsIrredundantHalfspaceRep (fun i ↦ (c i)⁻¹ • a i) (fun _ ↦ 1) := by
  rw [isIrredundantHalfspaceRep_iff] at hirr ⊢
  refine ⟨fun i h0 ↦ hirr.1 i ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero (hc i).ne')), ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hirr.2.1
    refine ⟨x₀, fun i ↦ ?_⟩
    rw [smul_dotProduct, smul_eq_mul, inv_mul_lt_iff₀ (hc i), mul_one]
    exact hx₀ i
  · intro i; obtain ⟨x, hxi, hxj⟩ := hirr.2.2 i
    refine ⟨x, ?_, fun j hji ↦ ?_⟩
    · rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (hc i).ne', mul_one]
      exact hxi
    · rw [smul_dotProduct, smul_eq_mul, inv_mul_lt_iff₀ (hc j), mul_one]
      exact hxj j hji

/-- Every maximal `(affineLattice b)`-free convex set `K ⊆ (Fin n → ℝ)` with `0 ∈ interior K`
admits a normalized unit-RHS irredundant H-representation `K = halfspaceInter a (fun _ ↦ 1)`
whose every facet contains a point of `affineLattice b` in its intrinsic interior. -/
theorem exists_isIrredundantHalfspaceRep_one_of_isMaximalLatticeFreeConvex {n : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ (m : ℕ) (a : Fin m → Fin n → ℝ),
      IsIrredundantHalfspaceRep a (fun _ ↦ 1) ∧
      K = halfspaceInter a (fun _ ↦ 1) ∧
      ∀ i : Fin m, (intrinsicInterior ℝ (halfspaceFacet a (fun _ ↦ 1) i) ∩
        affineLattice b).Nonempty := by
  obtain ⟨m, a, c, hirr, hKeq, hfac⟩ :=
    exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex hmax ⟨0, h0⟩
  have hc_pos : ∀ i : Fin m, 0 < c i := fun i ↦ by
    have h0_int : (0 : Fin n → ℝ) ∈ interior (halfspaceInter a c) := hKeq ▸ h0
    rw [interior_halfspaceInter_eq hirr.2.1] at h0_int
    simpa using h0_int i
  refine ⟨m, fun i ↦ (c i)⁻¹ • a i, isIrredundantHalfspaceRep_normalize_one hirr hc_pos,
    hKeq.trans (halfspaceInter_normalize_one hc_pos).symm, fun i ↦ ?_⟩
  rw [halfspaceFacet_normalize_one hc_pos i]; exact hfac i

/-- General polyhedral gauge formula: for any nonempty finite family `a : m → ι → ℝ`,
`gauge (halfspaceInter a (fun _ ↦ 1)) r = max 0 (Finset.univ.sup' hm fun i ↦ a i ⬝ᵥ r)`. -/
theorem gauge_halfspaceInter_one_eq_max_sup' {m ι : Type*} [Fintype m] [Fintype ι]
    (a : m → ι → ℝ) (hm : (Finset.univ : Finset m).Nonempty) (r : ι → ℝ) :
    gauge (halfspaceInter a (fun _ ↦ 1)) r =
      max 0 (Finset.univ.sup' hm fun i ↦ a i ⬝ᵥ r) := by
  set M := Finset.univ.sup' hm fun i ↦ a i ⬝ᵥ r
  rw [gauge_def']
  have hset : {t ∈ Set.Ioi (0 : ℝ) | t⁻¹ • r ∈ halfspaceInter a (fun _ ↦ 1)} =
      {t : ℝ | 0 < t ∧ M ≤ t} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, mem_halfspaceInter_iff]
    refine and_congr_right fun ht ↦ ?_
    simp_rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]
    exact ⟨fun h ↦ Finset.sup'_le hm _ fun i _ ↦ h i,
      fun h i ↦ (Finset.le_sup' (fun j ↦ a j ⬝ᵥ r) (Finset.mem_univ i)).trans h⟩
  rw [hset]
  have hne : {t : ℝ | 0 < t ∧ M ≤ t}.Nonempty :=
    ⟨max 0 M + 1, by linarith [le_max_left 0 M], by linarith [le_max_right 0 M]⟩
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ M ≤ t} := ⟨0, fun _ ht ↦ ht.1.le⟩
  refine le_antisymm ?_ (le_csInf hne fun _ ht ↦ max_le ht.1.le ht.2)
  refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le hbdd
    ⟨by linarith [le_max_left 0 M], by linarith [le_max_right 0 M]⟩

private lemma finset_sup'_univ_eq_iSup {m : Type*} [Fintype m] [Nonempty m] (f : m → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = ⨆ i : m, f i := by
  have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ le_ciSup hbdd i)
    (ciSup_le fun i ↦ Finset.le_sup' f (Finset.mem_univ i))

/-- General polyhedral gauge formula in `⨆` form for `[Finite m] [Nonempty m]`. -/
theorem gauge_halfspaceInter_one_eq_max_iSup {m ι : Type*} [Finite m] [Nonempty m] [Fintype ι]
    (a : m → ι → ℝ) (r : ι → ℝ) :
    gauge (halfspaceInter a (fun _ ↦ 1)) r = max 0 (⨆ i : m, a i ⬝ᵥ r) := by
  let _ := Fintype.ofFinite m
  rw [gauge_halfspaceInter_one_eq_max_sup' a Finset.univ_nonempty r, finset_sup'_univ_eq_iSup]

/-- **Polyhedral $\ell_1$-Sphere Supremum Formula**: for any nonempty finite family `a : m → ι → ℝ`
with `[Nonempty ι]`, `l1SphereSup (gauge (halfspaceInter a (fun _ ↦ 1))) = sup' i, ‖a i‖`. -/
theorem l1SphereSup_gauge_halfspaceInter_one {m ι : Type*} [Fintype m] [Fintype ι] [Nonempty ι]
    (a : m → ι → ℝ) (hm : (Finset.univ : Finset m).Nonempty) :
    l1SphereSup (gauge (halfspaceInter a (fun _ ↦ 1))) = Finset.univ.sup' hm fun i ↦ ‖a i‖ := by
  set M := Finset.univ.sup' hm fun i ↦ ‖a i‖
  have hM_nn : 0 ≤ M := let ⟨i₀, hi₀⟩ := hm; (norm_nonneg (a i₀)).trans
    (Finset.le_sup' (fun i ↦ ‖a i‖) hi₀)
  have hle_M : ∀ r ∈ l1Sphere, gauge (halfspaceInter a (fun _ ↦ 1)) r ≤ M := fun r hr ↦ by
    rw [gauge_halfspaceInter_one_eq_max_sup' a hm r]
    refine max_le hM_nn (Finset.sup'_le hm _ fun i _ ↦ ?_)
    calc a i ⬝ᵥ r ≤ |a i ⬝ᵥ r| := le_abs_self _
      _ ≤ ‖a i‖ * l1Norm r := abs_dotProduct_le_norm_mul_l1Norm (a i) r
      _ = ‖a i‖ := by rw [mem_l1Sphere_iff.mp hr, mul_one]
      _ ≤ M := Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i)
  have hbdd : BddAbove (gauge (halfspaceInter a (fun _ ↦ 1)) '' l1Sphere) :=
    ⟨M, forall_mem_image.mpr hle_M⟩
  refine le_antisymm ((l1SphereSup_le_iff hbdd).mpr hle_M) (Finset.sup'_le hm _ fun i _ ↦ ?_)
  obtain ⟨r, hr1, hr_dot⟩ := exists_l1Norm_eq_one_dotProduct_eq_norm (a i)
  calc ‖a i‖ = a i ⬝ᵥ r := hr_dot.symm
    _ ≤ Finset.univ.sup' hm (fun j ↦ a j ⬝ᵥ r) :=
        Finset.le_sup' (fun j ↦ a j ⬝ᵥ r) (Finset.mem_univ i)
    _ ≤ max 0 (Finset.univ.sup' hm fun j ↦ a j ⬝ᵥ r) := le_max_right _ _
    _ = gauge (halfspaceInter a (fun _ ↦ 1)) r :=
        (gauge_halfspaceInter_one_eq_max_sup' a hm r).symm
    _ ≤ l1SphereSup (gauge (halfspaceInter a (fun _ ↦ 1))) :=
        le_l1SphereSup_of_mem hbdd (mem_l1Sphere_iff.mpr hr1)

/-- **Polyhedral Two-Sided $\ell_1$-Sphere Norm Formula**: for any nonempty finite family
`a : m → ι → ℝ` with `[Nonempty ι]`,
`l1SphereNorm (gauge (halfspaceInter a (fun _ ↦ 1))) = sup' i, ‖a i‖`. -/
theorem l1SphereNorm_gauge_halfspaceInter_one {m ι : Type*} [Fintype m] [Fintype ι] [Nonempty ι]
    (a : m → ι → ℝ) (hm : (Finset.univ : Finset m).Nonempty) :
    l1SphereNorm (gauge (halfspaceInter a (fun _ ↦ 1))) = Finset.univ.sup' hm fun i ↦ ‖a i‖ := by
  have hsub : Subadditive.IsSublinear (gauge (halfspaceInter a (fun _ ↦ 1))) :=
    isSublinear_gauge (convex_halfspaceInter a (fun _ ↦ 1))
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (zero_mem_interior_halfspaceInter_one a)))
  rw [← l1SphereSup_eq_l1SphereNorm_of_isSublinear hsub,
    l1SphereSup_gauge_halfspaceInter_one a hm]

/-- Coordinatewise `⨆` form of `l1SphereSup_gauge_halfspaceInter_one` for `[Finite m] [Nonempty m]`
and `[Fintype ι] [Nonempty ι]`. -/
theorem l1SphereSup_gauge_halfspaceInter_one_eq_iSup {m ι : Type*} [Finite m] [Nonempty m]
    [Fintype ι] [Nonempty ι] (a : m → ι → ℝ) :
    l1SphereSup (gauge (halfspaceInter a (fun _ ↦ 1))) = ⨆ i : m, ⨆ j : ι, |a i j| := by
  let _ := Fintype.ofFinite m
  rw [l1SphereSup_gauge_halfspaceInter_one a Finset.univ_nonempty, finset_sup'_univ_eq_iSup]
  refine congrArg iSup (funext fun i ↦ ?_)
  rw [← finset_sup'_univ_eq_iSup]
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |a i j|) :=
    let ⟨j₀, hj₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
    (abs_nonneg (a i j₀)).trans (Finset.le_sup' (fun j ↦ |a i j|) hj₀)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hnn).mpr fun j ↦ by
      rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun k ↦ |a i k|) (Finset.mem_univ j))
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (a i) j)

/-- Any `(affineLattice b)`-free unit-RHS finite half-space polyhedron has a nonempty row index
set. -/
theorem nonempty_univ_of_isLatticeFreeOn_halfspaceInter_one {m ι : Type*} [Fintype m] [Fintype ι]
    {b : ι → ℝ} {a : m → ι → ℝ}
    (hlf : IsLatticeFreeOn (affineLattice b) (halfspaceInter a (fun _ ↦ 1))) :
    (Finset.univ : Finset m).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hemp
  have huniv : halfspaceInter a (fun _ ↦ 1) = Set.univ := by
    ext x; simp only [mem_halfspaceInter_iff, Set.mem_univ, iff_true]
    intro i; exact hemp.elim i
  exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hlf)
    (by rw [huniv, interior_univ]; trivial) (self_mem_affineLattice b)

/-- For any `(affineLattice b)`-free unit-RHS finite half-space polyhedron (bounded or unbounded),
`0 ≤ Finset.univ.sup' hm (fun i ↦ a i ⬝ᵥ r)` for all `r : ι → ℝ`. -/
theorem nonneg_sup'_dotProduct_of_isLatticeFreeOn_halfspaceInter_one {m ι : Type*}
    [Fintype m] [Fintype ι] {b : ι → ℝ} {a : m → ι → ℝ}
    (hlf : IsLatticeFreeOn (affineLattice b) (halfspaceInter a (fun _ ↦ 1)))
    (hm : (Finset.univ : Finset m).Nonempty :=
      nonempty_univ_of_isLatticeFreeOn_halfspaceInter_one hlf) (r : ι → ℝ) :
    0 ≤ Finset.univ.sup' hm fun i ↦ a i ⬝ᵥ r := by
  by_contra hneg; push Not at hneg
  let μ : ℝ := -Finset.univ.sup' hm fun i ↦ a i ⬝ᵥ r
  have hμ_pos : 0 < μ := neg_pos.mpr hneg
  let B : ℝ := Finset.univ.sup' hm fun i ↦ (Fintype.card ι : ℝ) * ‖a i‖
  have hB_nn : 0 ≤ B := let ⟨i₀, hi₀⟩ := hm
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg (a i₀))).trans
      (Finset.le_sup' (fun i ↦ (Fintype.card ι : ℝ) * ‖a i‖) hi₀)
  let t : ℝ := (B + 1) / μ
  have ht_pos : 0 < t := div_pos (by linarith) hμ_pos
  obtain ⟨s, hs_lat, hs_norm⟩ := exists_mem_affineLattice_sub_norm_le_one b (t • r)
  have hs_int : s ∈ interior (halfspaceInter a (fun _ ↦ 1)) := by
    rw [interior_halfspaceInter_eq ⟨0, fun _ ↦ by simp⟩]; intro i
    have hsplit : a i ⬝ᵥ s = t * (a i ⬝ᵥ r) + a i ⬝ᵥ (s - t • r) := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have hair : a i ⬝ᵥ r ≤ -μ := by
      dsimp only [μ]; linarith [Finset.le_sup' (fun k ↦ a k ⬝ᵥ r) (Finset.mem_univ i)]
    have hmul : t * (a i ⬝ᵥ r) ≤ -(B + 1) := by
      calc t * (a i ⬝ᵥ r) ≤ t * (-μ) := mul_le_mul_of_nonneg_left hair ht_pos.le
        _ = -(B + 1) := by dsimp only [t]; field_simp [hμ_pos.ne']
    have herr : a i ⬝ᵥ (s - t • r) ≤ B := by
      calc a i ⬝ᵥ (s - t • r) ≤ |a i ⬝ᵥ (s - t • r)| := le_abs_self _
        _ ≤ ‖a i‖ * l1Norm (s - t • r) := abs_dotProduct_le_norm_mul_l1Norm (a i) (s - t • r)
        _ ≤ ‖a i‖ * ((Fintype.card ι : ℝ) * ‖s - t • r‖) :=
            mul_le_mul_of_nonneg_left (l1Norm_le_card_mul_norm _) (norm_nonneg _)
        _ ≤ ‖a i‖ * ((Fintype.card ι : ℝ) * 1) := by gcongr
        _ = (Fintype.card ι : ℝ) * ‖a i‖ := by ring
        _ ≤ B := Finset.le_sup' (fun k ↦ (Fintype.card ι : ℝ) * ‖a k‖) (Finset.mem_univ i)
    linarith
  exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hlf) hs_int hs_lat

/-- **Unconditional Polyhedral Gauge Formula** for `(affineLattice b)`-free polyhedra (bounded or
unbounded): `gauge (halfspaceInter a (fun _ ↦ 1)) r = Finset.univ.sup' hm (fun i ↦ a i ⬝ᵥ r)`. -/
theorem gauge_halfspaceInter_one_eq_sup'_of_isLatticeFreeOn {m ι : Type*}
    [Fintype m] [Fintype ι] {b : ι → ℝ} {a : m → ι → ℝ}
    (hlf : IsLatticeFreeOn (affineLattice b) (halfspaceInter a (fun _ ↦ 1)))
    (hm : (Finset.univ : Finset m).Nonempty :=
      nonempty_univ_of_isLatticeFreeOn_halfspaceInter_one hlf) (r : ι → ℝ) :
    gauge (halfspaceInter a (fun _ ↦ 1)) r = Finset.univ.sup' hm fun i ↦ a i ⬝ᵥ r := by
  rw [gauge_halfspaceInter_one_eq_max_sup' a hm r,
    max_eq_right (nonneg_sup'_dotProduct_of_isLatticeFreeOn_halfspaceInter_one hlf hm r)]

/-- `⨆` form of `gauge_halfspaceInter_one_eq_sup'_of_isLatticeFreeOn` for `[Finite m]
`[Nonempty m]`. -/
theorem gauge_halfspaceInter_one_eq_iSup_of_isLatticeFreeOn {m ι : Type*}
    [Finite m] [Nonempty m] [Fintype ι] {b : ι → ℝ} {a : m → ι → ℝ}
    (hlf : IsLatticeFreeOn (affineLattice b) (halfspaceInter a (fun _ ↦ 1))) (r : ι → ℝ) :
    gauge (halfspaceInter a (fun _ ↦ 1)) r = ⨆ i : m, a i ⬝ᵥ r := by
  let _ := Fintype.ofFinite m
  rw [gauge_halfspaceInter_one_eq_sup'_of_isLatticeFreeOn hlf Finset.univ_nonempty r,
    finset_sup'_univ_eq_iSup]

end PolyhedralGauge

/-! ### 4. $\ell_1$-sphere perturbation and sublevel inclusion bounds -/

section PerturbationAndSublevelBounds

/-- Pointwise Lipschitz bound for unit-RHS polyhedral gauges with respect to row perturbations. -/
theorem abs_gauge_halfspaceInter_one_sub_le {m ι : Type*} [Fintype m] [Fintype ι]
    (a a' : m → ι → ℝ) (hm : (Finset.univ : Finset m).Nonempty) (r : ι → ℝ) :
    |gauge (halfspaceInter a (fun _ ↦ 1)) r - gauge (halfspaceInter a' (fun _ ↦ 1)) r| ≤
      (Finset.univ.sup' hm fun i ↦ ‖a i - a' i‖) * l1Norm r := by
  set D := Finset.univ.sup' hm fun i ↦ ‖a i - a' i‖
  have hD_nn : 0 ≤ D := let ⟨i₀, hi₀⟩ := hm
    (norm_nonneg (a i₀ - a' i₀)).trans (Finset.le_sup' (fun i ↦ ‖a i - a' i‖) hi₀)
  have hdir : ∀ (u v : m → ι → ℝ),
      (∀ i, ‖u i - v i‖ ≤ D) →
      gauge (halfspaceInter u (fun _ ↦ 1)) r - gauge (halfspaceInter v (fun _ ↦ 1)) r ≤
        D * l1Norm r := fun u v huv ↦ by
    rw [gauge_halfspaceInter_one_eq_max_sup' u hm r,
      gauge_halfspaceInter_one_eq_max_sup' v hm r, sub_le_iff_le_add]
    have h0le : (0 : ℝ) ≤ D * l1Norm r + max 0 (Finset.univ.sup' hm fun i ↦ v i ⬝ᵥ r) :=
      add_nonneg (mul_nonneg hD_nn (l1Norm_nonneg r)) (le_max_left _ _)
    refine max_le h0le (Finset.sup'_le hm _ fun i _ ↦ ?_)
    have hdiff : u i ⬝ᵥ r - v i ⬝ᵥ r ≤ D * l1Norm r := by
      calc u i ⬝ᵥ r - v i ⬝ᵥ r = (u i - v i) ⬝ᵥ r := (sub_dotProduct (u i) (v i) r).symm
        _ ≤ |(u i - v i) ⬝ᵥ r| := le_abs_self _
        _ ≤ ‖u i - v i‖ * l1Norm r := abs_dotProduct_le_norm_mul_l1Norm (u i - v i) r
        _ ≤ D * l1Norm r := mul_le_mul_of_nonneg_right (huv i) (l1Norm_nonneg r)
    have hvi : v i ⬝ᵥ r ≤ max 0 (Finset.univ.sup' hm fun j ↦ v j ⬝ᵥ r) :=
      (Finset.le_sup' (fun j ↦ v j ⬝ᵥ r) (Finset.mem_univ i)).trans (le_max_right _ _)
    linarith
  exact abs_sub_le_iff.mpr
    ⟨hdir a a' fun i ↦ Finset.le_sup' (fun j ↦ ‖a j - a' j‖) (Finset.mem_univ i),
      hdir a' a fun i ↦ by
        rw [norm_sub_rev]; exact Finset.le_sup' (fun j ↦ ‖a j - a' j‖) (Finset.mem_univ i)⟩

/-- Two-sided $\ell_1$-sphere perturbation bound for unit-RHS polyhedral gauges. -/
theorem l1SphereNorm_gauge_halfspaceInter_one_sub_le {m ι : Type*} [Fintype m] [Fintype ι]
    (a a' : m → ι → ℝ) (hm : (Finset.univ : Finset m).Nonempty) :
    l1SphereNorm (gauge (halfspaceInter a (fun _ ↦ 1)) -
        gauge (halfspaceInter a' (fun _ ↦ 1))) ≤
      Finset.univ.sup' hm fun i ↦ ‖a i - a' i‖ := by
  have hD_nn : 0 ≤ Finset.univ.sup' hm fun i ↦ ‖a i - a' i‖ := let ⟨i₀, hi₀⟩ := hm
    (norm_nonneg (a i₀ - a' i₀)).trans (Finset.le_sup' (fun i ↦ ‖a i - a' i‖) hi₀)
  refine l1SphereNorm_sub_le_of_forall hD_nn fun r hr ↦ ?_
  simpa only [mem_l1Sphere_iff.mp hr, mul_one] using
    abs_gauge_halfspaceInter_one_sub_le a a' hm r

/-- One-sided $\ell_1$-sphere perturbation bound for unit-RHS polyhedral gauges. -/
theorem l1SphereSup_gauge_halfspaceInter_one_sub_le {m ι : Type*} [Fintype m] [Fintype ι]
    (a a' : m → ι → ℝ) (hm : (Finset.univ : Finset m).Nonempty) :
    l1SphereSup (gauge (halfspaceInter a (fun _ ↦ 1)) -
        gauge (halfspaceInter a' (fun _ ↦ 1))) ≤
      Finset.univ.sup' hm fun i ↦ ‖a i - a' i‖ := by
  have hcont : Continuous (gauge (halfspaceInter a (fun _ ↦ 1)) -
      gauge (halfspaceInter a' (fun _ ↦ 1))) :=
    (continuous_gauge (convex_halfspaceInter a (fun _ ↦ 1))
        (mem_interior_iff_mem_nhds.mp (zero_mem_interior_halfspaceInter_one a))).sub
      (continuous_gauge (convex_halfspaceInter a' (fun _ ↦ 1))
        (mem_interior_iff_mem_nhds.mp (zero_mem_interior_halfspaceInter_one a')))
  have hbdd : BddAbove ((fun r ↦ |(gauge (halfspaceInter a (fun _ ↦ 1)) -
      gauge (halfspaceInter a' (fun _ ↦ 1))) r|) '' l1Sphere) :=
    (isCompact_l1Sphere.image hcont.abs).bddAbove
  exact (l1SphereSup_le_l1SphereNorm hbdd).trans
    (l1SphereNorm_gauge_halfspaceInter_one_sub_le a a' hm)

/-- If every point of an absorbent set `K ⊆ (ι → ℝ)` has `l1Norm y ≤ M`, then
`l1Norm x ≤ M * gauge K x` for all `x : ι → ℝ`. -/
theorem l1Norm_le_mul_gauge {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (habs : Absorbent ℝ K) {M : ℝ} (hM : ∀ y ∈ K, l1Norm y ≤ M) (x : ι → ℝ) :
    l1Norm x ≤ M * gauge K x := by
  have hM_nn : 0 ≤ M := (l1Norm_zero (ι := ι) ▸ hM 0 habs.zero_mem)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (M + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  obtain ⟨t, ht_pos, ht_lt, y, hyK, rfl⟩ :=
    exists_lt_of_gauge_lt habs (lt_add_of_pos_right (gauge K x) hδ_pos)
  rw [l1Norm_smul, abs_of_pos ht_pos]
  calc t * l1Norm y ≤ t * M := mul_le_mul_of_nonneg_left (hM y hyK) ht_pos.le
    _ = M * t := mul_comm _ _
    _ ≤ M * (gauge K (t • y) + δ) := mul_le_mul_of_nonneg_left ht_lt.le hM_nn
    _ = M * gauge K (t • y) + M * δ := mul_add _ _ _
    _ ≤ M * gauge K (t • y) + (M + 1) * δ := by linarith [hδ_pos]
    _ = M * gauge K (t • y) + ε := by dsimp only [δ]; field_simp

/-- Sublevel containment under one-sided $\ell_1$-sphere approximation: if `K` is closed and convex
with `0 ∈ interior K` and `∀ y ∈ K, l1Norm y ≤ M`, and a sublinear functional `ψ` satisfies
`l1SphereSup (gauge K - ψ) ≤ ε` with `0 ≤ ε` and `ε * M < 1`, then
`{x | ψ x ≤ 1} ⊆ (1 - ε * M)⁻¹ • K`. -/
theorem sublevel_subset_smul_of_l1SphereSup_sub_le {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (h0 : (0 : ι → ℝ) ∈ interior K)
    {M : ℝ} (hM : ∀ y ∈ K, l1Norm y ≤ M)
    {ψ : (ι → ℝ) → ℝ} (hsub : Subadditive.IsSublinear ψ)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε : l1SphereSup (gauge K - ψ) ≤ ε) (hεM : ε * M < 1) :
    {x : ι → ℝ | ψ x ≤ 1} ⊆ (1 - ε * M)⁻¹ • K := by
  have hnhds : K ∈ 𝓝 (0 : ι → ℝ) := mem_interior_iff_mem_nhds.mp h0
  have habs : Absorbent ℝ K := absorbent_nhds_zero hnhds
  have hcont : Continuous (gauge K - ψ) :=
    (continuous_gauge hconv hnhds).sub (continuous_of_isSublinear hsub)
  have hbdd : BddAbove ((gauge K - ψ) '' l1Sphere) := (isCompact_l1Sphere.image hcont).bddAbove
  have hhom : ∀ (c : ℝ) (r : ι → ℝ), 0 ≤ c → (gauge K - ψ) (c • r) = c * (gauge K - ψ) r :=
    fun c r hc ↦ by
      simp only [Pi.sub_apply, gauge_smul_of_nonneg hc, smul_eq_mul,
        hsub.map_smul_of_nonneg hc r]; ring
  have h1eM : 0 < 1 - ε * M := sub_pos.mpr hεM
  rw [← setOf_gauge_le_eq_smul hclosed hconv h0 (inv_pos.mpr h1eM)]
  intro x hx
  have hdiff : gauge K x - ψ x ≤ ε * l1Norm x :=
    (apply_le_l1SphereSup_mul_l1Norm hhom hbdd x).trans
      (mul_le_mul_of_nonneg_right hε (l1Norm_nonneg x))
  have hl1 : l1Norm x ≤ M * gauge K x := l1Norm_le_mul_gauge habs hM x
  have hmul : ε * l1Norm x ≤ (ε * M) * gauge K x := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl1 hε_nn
  have hx' : ψ x ≤ 1 := hx
  have hle : (1 - ε * M) * gauge K x ≤ 1 := by linarith
  change gauge K x ≤ (1 - ε * M)⁻¹
  rw [← one_div, le_div_iff₀ h1eM]
  linarith

/-- Sublevel containment under two-sided $\ell_1$-sphere approximation: if `K` is closed and convex
with `0 ∈ interior K` and `∀ y ∈ K, l1Norm y ≤ M`, and a sublinear functional `ψ` satisfies
`l1SphereNorm (gauge K - ψ) ≤ ε` with `ε * M < 1`, then `{x | ψ x ≤ 1} ⊆ (1 - ε * M)⁻¹ • K`. -/
theorem sublevel_subset_smul_of_l1SphereNorm_sub_le {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (h0 : (0 : ι → ℝ) ∈ interior K)
    {M : ℝ} (hM : ∀ y ∈ K, l1Norm y ≤ M)
    {ψ : (ι → ℝ) → ℝ} (hsub : Subadditive.IsSublinear ψ)
    {ε : ℝ} (hε : l1SphereNorm (gauge K - ψ) ≤ ε) (hεM : ε * M < 1) :
    {x : ι → ℝ | ψ x ≤ 1} ⊆ (1 - ε * M)⁻¹ • K := by
  have hnhds : K ∈ 𝓝 (0 : ι → ℝ) := mem_interior_iff_mem_nhds.mp h0
  have hcont : Continuous (gauge K - ψ) :=
    (continuous_gauge hconv hnhds).sub (continuous_of_isSublinear hsub)
  have hbdd_abs : BddAbove ((fun r ↦ |(gauge K - ψ) r|) '' l1Sphere) :=
    (isCompact_l1Sphere.image hcont.abs).bddAbove
  exact sublevel_subset_smul_of_l1SphereSup_sub_le hclosed hconv h0 hM hsub
    ((l1SphereNorm_nonneg _).trans hε) ((l1SphereSup_le_l1SphereNorm hbdd_abs).trans hε) hεM

end PerturbationAndSublevelBounds

/-! ### 5. Nontrivial separation witnesses on `Fin 2 → ℝ` -/

section Witnesses

private def centeredStripRowsFinTwo : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if j = 0 then (if i = 0 then -2 else 2) else 0

private lemma centeredStrip_irredundant :
    IsIrredundantHalfspaceRep centeredStripRowsFinTwo (fun _ ↦ 1) := by
  rw [isIrredundantHalfspaceRep_iff]
  refine ⟨fun i h0 ↦ ?_, ⟨0, fun i ↦ by simp⟩, fun i ↦ ?_⟩
  · fin_cases i <;> (have := congrFun h0 0; norm_num [centeredStripRowsFinTwo] at this)
  · fin_cases i
    · refine ⟨![-1 / 2, 0], by norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two],
        fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, 0], by norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two],
        fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two]

private lemma centeredStrip_isMaximalLatticeFreeConvex :
    IsMaximalLatticeFreeConvex (affineLattice (![1 / 2, 0] : Fin 2 → ℝ))
      (halfspaceInter centeredStripRowsFinTwo (fun _ ↦ 1)) := by
  refine isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points centeredStrip_irredundant ?_ ?_
  · rw [isLatticeFreeOn_iff, interior_halfspaceInter_eq centeredStrip_irredundant.2.1,
      Set.disjoint_left]
    intro x hx hlat
    obtain ⟨z, rfl⟩ := mem_affineLattice_iff.mp hlat
    have h0 := hx 0; have h1 := hx 1
    norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two] at h0 h1
    have hgt : (-1 : ℤ) < z 0 := by exact_mod_cast (by linarith : (-1 : ℝ) < (z 0 : ℝ))
    have hlt : z 0 < (0 : ℤ) := by exact_mod_cast (by linarith : (z 0 : ℝ) < 0)
    omega
  · intro i; fin_cases i
    · refine ⟨![-1 / 2, 0],
        (mem_intrinsicInterior_halfspaceFacet_iff centeredStrip_irredundant 0).mpr
          ⟨by norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩,
        mem_affineLattice_iff.mpr ⟨![-1, 0], by ext k; fin_cases k <;> norm_num⟩⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, 0],
        (mem_intrinsicInterior_halfspaceFacet_iff centeredStrip_irredundant 1).mpr
          ⟨by norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩,
        mem_affineLattice_iff.mpr ⟨0, by ext k; fin_cases k <;> norm_num⟩⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two]

/-- Positive witness on `Fin 2 → ℝ`: the centered vertical strip `[-1/2, 1/2] × ℝ` is maximal
`((1/2, 0) + ℤ²)`-free with `0` in its interior, its gauge `r ↦ 2 * |r 0|` is a minimal CCGF, and
`l1SphereSup (gauge K) = 2`. -/
theorem exists_maximalLatticeFree_minimalCCGF_gauge_fin_two :
    ∃ (b : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      IsMaximalLatticeFreeConvex (affineLattice b) K ∧
      (0 : Fin 2 → ℝ) ∈ interior K ∧
      IsMinimalCCGF (affineLattice b) (gauge K) ∧
      l1SphereSup (gauge K) = 2 := by
  let b : Fin 2 → ℝ := ![1 / 2, 0]
  let K : Set (Fin 2 → ℝ) := halfspaceInter centeredStripRowsFinTwo (fun _ ↦ 1)
  have hmax : IsMaximalLatticeFreeConvex (affineLattice b) K :=
    centeredStrip_isMaximalLatticeFreeConvex
  have h0 : (0 : Fin 2 → ℝ) ∈ interior K := zero_mem_interior_halfspaceInter_one _
  refine ⟨b, K, hmax, h0, isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex hmax h0, ?_⟩
  rw [l1SphereSup_gauge_halfspaceInter_one centeredStripRowsFinTwo Finset.univ_nonempty]
  have hnorm0 : ‖centeredStripRowsFinTwo 0‖ = 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_) ?_
    · fin_cases j <;> norm_num [centeredStripRowsFinTwo]
    · simpa [centeredStripRowsFinTwo, Real.norm_eq_abs] using
        norm_le_pi_norm (centeredStripRowsFinTwo 0) 0
  have hnorm1 : ‖centeredStripRowsFinTwo 1‖ = 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_) ?_
    · fin_cases j <;> norm_num [centeredStripRowsFinTwo]
    · simpa [centeredStripRowsFinTwo, Real.norm_eq_abs] using
        norm_le_pi_norm (centeredStripRowsFinTwo 1) 0
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> [exact hnorm0.le; exact hnorm1.le]
  · exact hnorm0.ge.trans (Finset.le_sup' (fun i ↦ ‖centeredStripRowsFinTwo i‖) (Finset.mem_univ 0))

/-- Sharpness witness on `Fin 2 → ℝ`: the centered square `[-1/2, 1/2]²` is convex,
`((1/2, 0) + ℤ²)`-free, and contains `0` in its interior, so `gauge K` is a valid CCGF, yet `K` is
not maximal and `gauge K` is not minimal. -/
theorem exists_nonMaximal_latticeFree_not_isMinimalCCGF_gauge_fin_two :
    ∃ (b : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      Convex ℝ K ∧
      IsLatticeFreeOn (affineLattice b) K ∧
      (0 : Fin 2 → ℝ) ∈ interior K ∧
      IsContinuousCGF (affineLattice b) (gauge K) ∧
      ¬ IsMaximalLatticeFreeConvex (affineLattice b) K ∧
      ¬ IsMinimalCCGF (affineLattice b) (gauge K) := by
  let b : Fin 2 → ℝ := ![1 / 2, 0]
  let a : Fin 4 → Fin 2 → ℝ :=
    ![![-2, 0], ![2, 0], ![0, -2], ![0, 2]]
  set K : Set (Fin 2 → ℝ) := halfspaceInter a (fun _ ↦ 1)
  set S_strip : Set (Fin 2 → ℝ) := halfspaceInter centeredStripRowsFinTwo (fun _ ↦ 1)
  have hsub : K ⊆ S_strip := fun x hx ↦ mem_halfspaceInter_iff.mpr fun i ↦ by
    have h0 := mem_halfspaceInter_iff.mp hx 0
    have h1 := mem_halfspaceInter_iff.mp hx 1
    fin_cases i
    · simpa [centeredStripRowsFinTwo, a, dotProduct, Fin.sum_univ_two] using h0
    · simpa [centeredStripRowsFinTwo, a, dotProduct, Fin.sum_univ_two] using h1
  have hlf : IsLatticeFreeOn (affineLattice b) K :=
    centeredStrip_isMaximalLatticeFreeConvex.isLatticeFreeOn.mono_set hsub
  have h0 : (0 : Fin 2 → ℝ) ∈ interior K := zero_mem_interior_halfspaceInter_one a
  have hconv : Convex ℝ K := convex_halfspaceInter a (fun _ ↦ 1)
  have hclosed : IsClosed K := isClosed_halfspaceInter a (fun _ ↦ 1)
  have hnot_max : ¬ IsMaximalLatticeFreeConvex (affineLattice b) K := fun hmax ↦ by
    have heq : S_strip = K := hmax.eq_of_subset centeredStrip_isMaximalLatticeFreeConvex.convex
      centeredStrip_isMaximalLatticeFreeConvex.isLatticeFreeOn hsub
    have hmem : (![0, 1] : Fin 2 → ℝ) ∈ S_strip := mem_halfspaceInter_iff.mpr fun i ↦ by
      fin_cases i <;> norm_num [centeredStripRowsFinTwo, dotProduct, Fin.sum_univ_two]
    have hle := mem_halfspaceInter_iff.mp (heq ▸ hmem) 3
    norm_num [a, dotProduct, Fin.sum_univ_two] at hle
  have hnot_min : ¬ IsMinimalCCGF (affineLattice b) (gauge K) := fun hmin ↦ by
    obtain ⟨K', hmax', h0', hgeq⟩ :=
      isMinimalCCGF_affineLattice_iff_exists_maximalLatticeFree_gauge.mp hmin
    have hKK' : K = K' := by
      rw [← setOf_gauge_le_one_eq hclosed hconv h0,
        ← setOf_gauge_le_one_eq hmax'.isClosed hmax'.convex h0', hgeq]
    exact hnot_max (hKK' ▸ hmax')
  exact ⟨b, K, hconv, hlf, h0,
    (isContinuousCGF_gauge_iff hconv h0).mpr (isLatticeFreeOn_iff.mp hlf),
    hnot_max, hnot_min⟩

end Witnesses

end Optimization.LatticeFree
