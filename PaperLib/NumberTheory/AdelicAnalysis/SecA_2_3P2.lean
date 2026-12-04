module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.GlobalFundamentalDomain

/-!
# Fundamental Domain of the Multiplicative $K^\times$-Action on $\mathrm{GL}_1(\mathbb{A}_K)^1$

This module collects the archimedean and global theory of fundamental domains for the
multiplicative action of $K^\times$ on the idele group $\mathrm{GL}_1(\mathbb{A}_K)$ and its
norm-one subgroup $\mathrm{GL}_1(\mathbb{A}_K)^1$ of a number field $K$.

## Module organization

* `PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.InfiniteIdele`: the archimedean norm
  `NumberField.InfiniteIdele.norm`, the norm-one subgroup `NumberField.InfiniteIdele.normOne`, the
  topological splitting `NumberField.InfiniteIdele.normOneProdEquiv`, the proper surjective open
  logarithmic homomorphism `NumberField.InfiniteIdele.normOneLogHom`, and the open embedding of
  $K_\infty^\times \hookrightarrow K_\infty$ with complement $\bigcup_{w \mid \infty} H_w$.
* `PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.ArchFundamentalDomain`: the fundamental
  parallelepiped `NumberField.InfiniteIdele.logFundamentalBox`, the torsion fundamental sector
  `NumberField.InfiniteIdele.torsionSector`, the strict archimedean fundamental domain
  `NumberField.InfiniteIdele.archFundamentalDomain` ($E_0 \subset K_\infty^{\times,1}$) for
  $\mathcal{O}_K^\times$ (relative compactness, nonempty interior, strict tiling, local finiteness),
  and the compact-ray properties of $K_{v_0} \cdot \overline{E_0}$ inside $K_\infty^\times$ and
  $K_\infty$ (`NumberField.InfiniteIdele.rayMulClosureDomain`).
* `PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.GlobalFundamentalDomain`: discreteness of
  $K^\times \le \mathrm{GL}_1(\mathbb{A}_K)$, exact topological-group sequences for
  $K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times)$ and
  $K^\times(K_\infty^{\times,1} \times \widehat{\mathcal{O}}_K^\times)$ with kernel
  $\mathcal{O}_K^\times$, ideal class group quotients, the global fundamental domains
  `NumberField.IdeleGroup.globalNormOneFundamentalDomain` ($E_K^1 \subset
  \mathrm{GL}_1(\mathbb{A}_K)^1$) and `NumberField.IdeleGroup.globalFundamentalDomain`
  ($E_K = T_{v_0,\infty} \cdot E_K^1 \subset \mathrm{GL}_1(\mathbb{A}_K)$), local finiteness,
  bijections with $C_K^1$ and $C_K$, and compact-ray properties of
  $K_{v_0} \cdot \overline{E_K^1}$.

## Concrete non-vacuity on $\mathbb{Q}$

To confirm that every main construction is genuinely inhabited on a concrete number field, the
closing section instantiates $E_0$, $E_{\mathbb{Q}}^1$, $E_{\mathbb{Q}}$, and the compact-ray
products $K_{v_0} \cdot \overline{E_0}$ and $K_{v_0} \cdot \overline{E_{\mathbb{Q}}^1}$ at the
unique real infinite place `NumberField.InfinitePlace.Rat.infinitePlace` of $\mathbb{Q}$ and the
compact ray interval $K_{v_0} = [1, 2] \subset \mathbb{R}_{>0}$.
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace Topology
open scoped NNReal NumberField

namespace NumberField.IdeleGroup

/-! ### Concrete non-vacuity on $\mathbb{Q}$ -/

/-- The compact ray interval $[1, 2] \subset \mathbb{R}_{>0}$ as a subset of `ℝ≥0ˣ`. -/
def unitRayInterval : Set ℝ≥0ˣ :=
  {t : ℝ≥0ˣ | (1 : ℝ) ≤ (t : ℝ≥0) ∧ ((t : ℝ≥0) : ℝ) ≤ 2}

/-- `unitRayInterval` is compact in `ℝ≥0ˣ`. -/
theorem isCompact_unitRayInterval : IsCompact unitRayInterval := by
  have hsub : unitRayInterval ⊆
      {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ∈ Set.Icc (1 : ℝ) 2 ∧
        (((t⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1} := by
    intro t ⟨h1, h2⟩
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, one_div]
      exact inv_anti₀ (by positivity) h2
    · rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      exact inv_le_one_of_one_le₀ h1
  have hcomp_box : IsCompact
      {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) ∈ Set.Icc (1 : ℝ) 2 ∧
        (((t⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1} := by
    have hK1 : IsCompact ((NNReal.toReal ⁻¹' Set.Icc (1 : ℝ) 2) : Set ℝ≥0) :=
      NNReal.isClosedEmbedding_coe.isCompact_preimage isCompact_Icc
    have hK2 : IsCompact ((NNReal.toReal ⁻¹' Set.Icc (1 / 2 : ℝ) 1) : Set ℝ≥0) :=
      NNReal.isClosedEmbedding_coe.isCompact_preimage isCompact_Icc
    exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hK1.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hK2))
  have hclosed : IsClosed unitRayInterval :=
    isClosed_Icc.preimage (NNReal.continuous_coe.comp Units.continuous_val)
  exact hcomp_box.of_isClosed_subset hclosed hsub

/-- `unitRayInterval` has nonempty interior in `ℝ≥0ˣ` (containing `3/2`). -/
theorem nonempty_interior_unitRayInterval : (interior unitRayInterval).Nonempty := by
  let U : Set ℝ≥0ˣ := {t : ℝ≥0ˣ | (1 : ℝ) < (t : ℝ≥0) ∧ ((t : ℝ≥0) : ℝ) < 2}
  have hU_open : IsOpen U :=
    isOpen_Ioo.preimage (NNReal.continuous_coe.comp Units.continuous_val)
  have hU_sub : U ⊆ unitRayInterval := fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  let t₀ : ℝ≥0ˣ :=
    Units.mk0 ⟨3 / 2, by norm_num⟩ (NNReal.coe_ne_zero.mp (by change (3 / 2 : ℝ) ≠ 0; norm_num))
  have ht₀ : t₀ ∈ U := by
    change (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2
    norm_num
  exact ⟨t₀, interior_maximal hU_sub hU_open ht₀⟩

/-- Non-vacuity on $\mathbb{Q}$: the archimedean fundamental domain $E_0(\mathbb{Q})$, its
compact-ray product $[1,2] \cdot \overline{E_0(\mathbb{Q})}$, the global norm-one fundamental
domain $E_{\mathbb{Q}}^1$, the global fundamental domain $E_{\mathbb{Q}}$, and the global
compact-ray product $[1,2] \cdot \overline{E_{\mathbb{Q}}^1}$ all have nonempty interior and
satisfy their compactness and coordinate-hyperplane disjointness properties. -/
theorem rat_fundamentalDomains_nonvacuous :
    let v₀ : InfinitePlace ℚ := Rat.infinitePlace
    let reps : ClassGroupReps ℚ := defaultClassGroupReps ℚ
    (interior (InfiniteIdele.archFundamentalDomain v₀)).Nonempty ∧
      IsCompact (closure (InfiniteIdele.archFundamentalDomain v₀)) ∧
      IsCompact (InfiniteIdele.rayMulClosureDomain v₀ unitRayInterval) ∧
      (interior ((Units.val : (InfiniteAdeleRing ℚ)ˣ → InfiniteAdeleRing ℚ) ''
        InfiniteIdele.rayMulClosureDomain v₀ unitRayInterval)).Nonempty ∧
      Disjoint ((Units.val : (InfiniteAdeleRing ℚ)ˣ → InfiniteAdeleRing ℚ) ''
          InfiniteIdele.rayMulClosureDomain v₀ unitRayInterval)
        (⋃ w : InfinitePlace ℚ, InfiniteIdele.coordHyperplane w) ∧
      (interior (globalNormOneFundamentalDomain v₀ reps)).Nonempty ∧
      IsCompact (closure (globalNormOneFundamentalDomain v₀ reps)) ∧
      (interior (globalFundamentalDomain v₀ reps)).Nonempty ∧
      IsCompact (rayMulClosureGlobalNormOne v₀ reps unitRayInterval) ∧
      (interior (rayMulClosureGlobalNormOne v₀ reps unitRayInterval)).Nonempty :=
  ⟨InfiniteIdele.nonempty_interior_archFundamentalDomain Rat.infinitePlace,
    InfiniteIdele.isCompact_closure_archFundamentalDomain Rat.infinitePlace,
    InfiniteIdele.isCompact_rayMulClosureDomain Rat.infinitePlace isCompact_unitRayInterval,
    InfiniteIdele.nonempty_interior_coe_rayMulClosureDomain Rat.infinitePlace
      nonempty_interior_unitRayInterval,
    InfiniteIdele.disjoint_coe_rayMulClosureDomain_iUnion_coordHyperplane Rat.infinitePlace
      unitRayInterval,
    nonempty_interior_globalNormOneFundamentalDomain Rat.infinitePlace (defaultClassGroupReps ℚ),
    isCompact_closure_globalNormOneFundamentalDomain Rat.infinitePlace (defaultClassGroupReps ℚ),
    nonempty_interior_globalFundamentalDomain Rat.infinitePlace (defaultClassGroupReps ℚ),
    isCompact_rayMulClosureGlobalNormOne Rat.infinitePlace (defaultClassGroupReps ℚ)
      isCompact_unitRayInterval,
    nonempty_interior_rayMulClosureGlobalNormOne Rat.infinitePlace (defaultClassGroupReps ℚ)
      nonempty_interior_unitRayInterval⟩

end NumberField.IdeleGroup
