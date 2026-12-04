/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CuspProperness
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicUniformization
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VolumeRigidity

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Finite-Index Holonomy Subgroups and Proper-Homotopy BCG Intertwiners

This module provides the group-theoretic and measure-theoretic bridge from arbitrary (possibly
non-orientable) finite-volume hyperbolic manifolds to the orientation-preserving BCG rigidity
engine:

1. **Torsion-freeness of holonomy groups** (`TauCeti.isTorsionFree_holonomySubgroup`): every
   finite-order element of `O⁺(V)` fixes the normalized Minkowski average of a finite orbit in
   `hyperboloid V`, contradicting `holonomySubgroup_free_action`.
2. **Finite-index Borel fundamental domains**
   (`TauCeti.exists_borelFundamentalDomain_of_finiteIndex`): taking the finite union of coset
   translates of the exact Borel fundamental domain of `holonomySubgroup g x₀ hdim` yields an
   exact finite-volume Borel fundamental domain for any finite-index subgroup `Λ ≤ SO⁺(ModV)`
   inside `holonomySubgroup`, simultaneously establishing:
   - `TauCeti.isFiniteMeasure_hyperbolicQuotient_of_finiteIndex` (`Vol(Q(Λ)) < ∞`),
   - `TauCeti.hasFiniteCovolume_of_finiteIndex` (`HasFiniteCovolume (subgroupSOToO Λ)`), and
   - `TauCeti.isMeasureLattice_of_finiteIndex` (`Λ.IsMeasureLattice specialLorentzHaarMeasure`).
3. **Normal index-`≤ 4` orientation-preserving common subgroups** (`TauCeti.lorentzDetSign`,
   `TauCeti.commonSpecialLeft`, `TauCeti.commonSpecialRight`, `TauCeti.commonSpecialEquiv`):
   given `ψ : Γ₁ ≃* Γ₂`, extracts normal finite-index subgroups `Λ₁, Λ₂ ≤ SO⁺(ModV)` intertwined
   by `ψ₀ : Λ₁ ≃* Λ₂`.
4. **BCG intertwiner from equivariant boundary maps**
   (`TauCeti.exists_lorentzConj_of_boundaryMaps`): combines `isProperMap_descend_bcgMap`,
   `isProperMap_descend_geodesicHomotopy`, `surjective_of_proper_homotopy_inverse`, and
   `bcgMap_eq_lorentz_of_surjective` to produce a global Lorentz intertwiner `h ∈ O⁺(ModV)`.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise

namespace TauCeti

/-! ### 1. Torsion-Freeness of Holonomy Subgroups -/

section HolonomyTorsionFree

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

local notation "P" => WithLp 2 (E' × ℝ)

/-- Every finite-order element of `O⁺(V)` fixes a point of `hyperboloid V` (the normalized
Minkowski average of a finite orbit). -/
theorem exists_fixed_hyperboloid_of_pow_eq_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {γ : OrthochronousLorentz V} {m : ℕ} (hm : 0 < m) (hpow : γ ^ m = 1) :
    ∃ w : hyperboloid V, γ • w = w := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let p₀ : hyperboloid V := ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩
  let q : Fin m → hyperboloid V := fun k ↦ (γ ^ k.1) • p₀
  let v : ℝ × V := ∑ k : Fin m, (q k : ℝ × V)
  have hv1_pos : 0 < v.1 := by
    have hv1_eq : v.1 = ∑ k : Fin m, (q k : ℝ × V).1 :=
      map_sum (LinearMap.fst ℝ ℝ V) (fun k : Fin m ↦ (q k : ℝ × V)) Finset.univ
    rw [hv1_eq]
    exact Finset.sum_pos (fun k _ ↦ (mem_hyperboloid.mp (q k).2).1) Finset.univ_nonempty
  have hlorentz_le : ∀ j k : Fin m, lorentzForm (q j : ℝ × V) (q k : ℝ × V) ≤ -1 := fun j k ↦ by
    have h1 := Hyperboloid.cosh_hyperboloidDist (q j) (q k)
    have h2 : (1 : ℝ) ≤ Real.cosh (Hyperboloid.hyperboloidDist (q j) (q k)) :=
      Real.one_le_cosh _
    linarith
  have hneg_pos : 0 < -lorentzForm v v := by
    have hbil : lorentzForm v v =
        ∑ j : Fin m, ∑ k : Fin m, lorentzForm (q j : ℝ × V) (q k : ℝ × V) := by
      simp only [v, map_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_comm
    rw [hbil, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun k _ ↦ by linarith [hlorentz_le j k]) Finset.univ_nonempty
  have hnorm_pos : 0 < minkowskiNormSq v := by
    have heq : minkowskiNormSq v = -lorentzForm v v := by
      simp [minkowskiNormSq_def, lorentzForm_apply, sq]
    linarith
  let r : ℝ := Real.sqrt (minkowskiNormSq v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  let wv : ℝ × V := r⁻¹ • v
  have hw_mem : wv ∈ hyperboloid V := by
    rw [mem_hyperboloid]
    refine ⟨mul_pos (inv_pos.mpr hr_pos) hv1_pos, ?_⟩
    have hms : minkowskiNormSq wv = r⁻¹ ^ 2 * minkowskiNormSq v := by
      simp [wv, minkowskiNormSq_def, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, mul_sub]
    rw [hms, inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  refine ⟨⟨wv, hw_mem⟩, Subtype.ext ?_⟩
  have hstep : ∀ k : Fin m, γ.toCLM (q k : ℝ × V) =
      (q ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩ : ℝ × V) := fun k ↦ by
    have h1 : γ.toCLM (q k : ℝ × V) = ((γ • (q k) : hyperboloid V) : ℝ × V) := rfl
    rw [h1]
    change (((γ • ((γ ^ k.1) • p₀)) : hyperboloid V) : ℝ × V) =
      (((γ ^ ((k.1 + 1) % m)) • p₀ : hyperboloid V) : ℝ × V)
    rw [← mul_smul, ← pow_succ']
    by_cases hlt : k.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
    · have heqm : k.1 + 1 = m := by omega
      rw [heqm, Nat.mod_self, hpow, pow_zero]
  let e : Fin m ≃ Fin m :=
    { toFun := fun k ↦ ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun k ↦ ⟨(k.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩
      left_inv := fun k ↦ Fin.ext <| by
        change ((k.1 + 1) % m + (m - 1)) % m = k.1
        rw [Nat.mod_add_mod]
        have : k.1 + 1 + (m - 1) = k.1 + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
      right_inv := fun k ↦ Fin.ext <| by
        change ((k.1 + (m - 1)) % m + 1) % m = k.1
        rw [Nat.mod_add_mod]
        have : k.1 + (m - 1) + 1 = k.1 + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2] }
  have hγv : γ.toCLM v = v := by
    dsimp only [v]
    rw [map_sum]
    calc ∑ k : Fin m, γ.toCLM (q k : ℝ × V)
        = ∑ k : Fin m, (q (e k) : ℝ × V) := Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = ∑ k : Fin m, (q k : ℝ × V) := e.sum_comp (fun k ↦ (q k : ℝ × V))
  change γ.toCLM (r⁻¹ • v) = r⁻¹ • v
  rw [map_smul, hγv]

/-- The holonomy subgroup of any complete connected boundaryless hyperbolic manifold is
torsion-free. -/
theorem isTorsionFree_holonomySubgroup
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    IsTorsionFree (holonomySubgroup (E' := E') g x₀ hdim) := by
  intro γ hγ hne m hm hpow
  obtain ⟨w, hw⟩ := exists_fixed_hyperboloid_of_pow_eq_one hm hpow
  have hfix : lorentzToUpperHalfSpaceIsom γ (hyperboloidToUpperHalfSpace w) =
      hyperboloidToUpperHalfSpace w := by
    rw [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace, hw]
  exact hne (holonomySubgroup_free_action g x₀ hdim hγ hfix)

end HolonomyTorsionFree

/-! ### 2. Finite-Index Subgroups of Holonomy Groups -/

section FiniteIndexSubgroups

variable {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M] [LindelofSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M]

local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "ModV" => WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
local notation "J" => 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))

omit [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Any subgroup `Λ ≤ SO⁺(ModV)` contained in `holonomySubgroup g x₀ hdim` is discrete. -/
theorem discreteTopology_of_le_holonomy
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ ModV = Module.finrank ℝ E)
    {Λ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (hΛ : subgroupSOToO Λ ≤ holonomySubgroup (E' := Euc) g x₀ hdim) :
    DiscreteTopology Λ := by
  let Γ := holonomySubgroup (E' := Euc) g x₀ hdim
  have _ : DiscreteTopology Γ := discreteTopology_holonomySubgroup g x₀ hdim
  let ι : Λ → Γ := fun γ ↦ ⟨γ.1.1, hΛ ⟨γ.1, γ.2, rfl⟩⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : Γ ↦ x.1) hab))
  have hι_cont : Continuous ι :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hpre : ({x} : Set Λ) = ι ⁻¹' {ι x} := by ext y; simp [hι_inj.eq_iff]
  rw [hpre]
  exact (isOpen_discrete _).preimage hι_cont

omit [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Any subgroup `Λ ≤ SO⁺(ModV)` contained in `holonomySubgroup g x₀ hdim` acts freely
(cancellatively) on `UpperHalfSpace Euc`. -/
theorem isCancelSMul_of_le_holonomy
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ ModV = Module.finrank ℝ E)
    {Λ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (hΛ : subgroupSOToO Λ ≤ holonomySubgroup (E' := Euc) g x₀ hdim) :
    IsCancelSMul Λ (UpperHalfSpace Euc) :=
  isCancelSMul_of_free fun γ hne _ hfix ↦
    hne (Subtype.ext (Subtype.ext
      (holonomySubgroup_free_action g x₀ hdim (hΛ ⟨γ.1, γ.2, rfl⟩) hfix)))

omit [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Any subgroup `Λ ≤ SO⁺(ModV)` contained in `holonomySubgroup g x₀ hdim` is torsion-free. -/
theorem isTorsionFree_of_le_holonomy
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ ModV = Module.finrank ℝ E)
    {Λ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (hΛ : subgroupSOToO Λ ≤ holonomySubgroup (E' := Euc) g x₀ hdim) :
    IsTorsionFree (subgroupSOToO Λ) :=
  fun γ hγ hne m hm ↦ isTorsionFree_holonomySubgroup g x₀ hdim γ (hΛ hγ) hne m hm

/-- **Finite-Index Borel Fundamental Domain**: if `Λ ≤ SO⁺(ModV)` sits inside
`holonomySubgroup g x₀ hdim` with finite index and `g.HasFiniteVolume`, then `Λ` admits an exact
Borel fundamental domain `D_Λ ⊆ UpperHalfSpace Euc` of finite hyperbolic volume. -/
theorem exists_borelFundamentalDomain_of_finiteIndex
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    (g : HyperbolicMetric (I := I) (M := M)) (hfin : g.HasFiniteVolume) (x₀ : M)
    (hdim : Module.finrank ℝ ModV = Module.finrank ℝ E)
    {Λ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (hΛ : subgroupSOToO Λ ≤ holonomySubgroup (E' := Euc) g x₀ hdim)
    (hidx : Finite (holonomySubgroup (E' := Euc) g x₀ hdim ⧸
      (subgroupSOToO Λ).subgroupOf (holonomySubgroup (E' := Euc) g x₀ hdim))) :
    ∃ DΛ : Set (UpperHalfSpace Euc),
      MeasurableSet DΛ ∧
      upperHalfSpaceVolume DΛ < ⊤ ∧
      (∀ q : UpperHalfSpace Euc, ∃! γ : Λ, lorentzToUpperHalfSpaceIsom γ.1.1⁻¹ q ∈ DΛ) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : IsContinuousRiemannianBundle ModV (fun q : UpperHalfSpace Euc ↦ TangentSpace J q) :=
    upperHalfSpaceContRiemannianBundle (E := Euc)
  let Γ := holonomySubgroup (E' := Euc) g x₀ hdim
  let K : Subgroup Γ := (subgroupSOToO Λ).subgroupOf Γ
  obtain ⟨D, hD_meas, _, _, hD_tile, hD_vol⟩ :=
    exists_borelFundamentalDomain_hyperbolicUniversalCover (E' := Euc) g x₀ hdim
  have hD_lt_top : upperHalfSpaceVolume D < ⊤ := by
    have heq : upperHalfSpaceVolume D = riemannianVolume J (UpperHalfSpace Euc) D := rfl
    rw [heq, hD_vol]
    have _ : IsFiniteMeasure (riemannianVolume I M) :=
      (HyperbolicMetric.hasFiniteVolume_iff g).mp hfin
    exact measure_lt_top (riemannianVolume I M) Set.univ
  let _ : Fintype (Γ ⧸ K) := Fintype.ofFinite (Γ ⧸ K)
  let r : (Γ ⧸ K) → Γ := fun c ↦ Quotient.out c
  have hr_mk : ∀ c : Γ ⧸ K, (r c : Γ ⧸ K) = c := fun c ↦ Quotient.out_eq c
  let DΛ : Set (UpperHalfSpace Euc) :=
    ⋃ c : Γ ⧸ K, lorentzToUpperHalfSpaceIsom (r c).1⁻¹ '' D
  have hpiece_meas : ∀ c : Γ ⧸ K,
      MeasurableSet (lorentzToUpperHalfSpaceIsom (r c).1⁻¹ '' D) := fun c ↦
    (lorentzToUpperHalfSpaceIsom (r c).1⁻¹).toDiffeomorph.toHomeomorph.measurableEmbedding
      |>.measurableSet_image.mpr hD_meas
  have hDΛ_meas : MeasurableSet DΛ := MeasurableSet.iUnion hpiece_meas
  have hDΛ_lt_top : upperHalfSpaceVolume DΛ < ⊤ := by
    calc upperHalfSpaceVolume DΛ
        ≤ ∑ c : Γ ⧸ K, upperHalfSpaceVolume (lorentzToUpperHalfSpaceIsom (r c).1⁻¹ '' D) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _c : Γ ⧸ K, upperHalfSpaceVolume D :=
          Finset.sum_congr rfl fun c _ ↦
            upperHalfSpaceVolume_image_lorentzToUpperHalfSpaceIsom (r c).1⁻¹ D
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ ↦ hD_lt_top
  refine ⟨DΛ, hDΛ_meas, hDΛ_lt_top, fun q ↦ ?_⟩
  obtain ⟨γ, hγ_mem, hγ_uniq⟩ := hD_tile q
  let c : Γ ⧸ K := QuotientGroup.mk γ⁻¹
  have hmemK : γ * r c ∈ K := by
    have hrel : (r c)⁻¹ * γ⁻¹ ∈ K := QuotientGroup.eq.mp (hr_mk c)
    have hinv : ((r c)⁻¹ * γ⁻¹)⁻¹ ∈ K := K.inv_mem hrel
    simpa [mul_inv_rev] using hinv
  have hmem_SO : (γ * r c).1 ∈ subgroupSOToO Λ := hmemK
  obtain ⟨g₀, hg₀Λ, hg₀eq⟩ := hmem_SO
  have hg₀val : g₀.1 = (γ * r c).1 := hg₀eq
  refine ⟨⟨g₀, hg₀Λ⟩, ?_, ?_⟩
  · refine mem_iUnion.mpr ⟨c, lorentzToUpperHalfSpaceIsom γ.1⁻¹ q, hγ_mem, ?_⟩
    have hinv_eq : g₀.1⁻¹ = (r c).1⁻¹ * γ.1⁻¹ := by
      rw [hg₀val]; exact mul_inv_rev γ.1 (r c).1
    rw [hinv_eq]
    simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]
  · rintro ⟨g', hg'Λ⟩ hmem'
    rcases mem_iUnion.mp hmem' with ⟨c', d, hdD, hdeq⟩
    let g'Γ : Γ := ⟨g'.1, hΛ ⟨g', hg'Λ, rfl⟩⟩
    have hg'K : g'Γ ∈ K := ⟨g', hg'Λ, rfl⟩
    have hγ'_mem : lorentzToUpperHalfSpaceIsom (g'Γ * (r c')⁻¹).1⁻¹ q ∈ D := by
      have hact : lorentzToUpperHalfSpaceIsom (g'Γ * (r c')⁻¹).1⁻¹ q = d := by
        have hinv : (g'Γ * (r c')⁻¹).1⁻¹ = (r c').1 * g'.1⁻¹ := by
          change (g'.1 * (r c').1⁻¹)⁻¹ = _; rw [mul_inv_rev, inv_inv]
        rw [hinv]
        have h1 : lorentzToUpperHalfSpaceIsom ((r c').1 * g'.1⁻¹) q =
            lorentzToUpperHalfSpaceIsom (r c').1 (lorentzToUpperHalfSpaceIsom g'.1⁻¹ q) := by
          simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]
        rw [h1, ← hdeq]
        simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
      rwa [hact]
    have hγ'_eq : g'Γ * (r c')⁻¹ = γ := hγ_uniq (g'Γ * (r c')⁻¹) hγ'_mem
    have hc'_eq : c' = c := by
      have hrel : (r c')⁻¹ * γ⁻¹ ∈ K := by
        have h1 : (r c')⁻¹ * γ⁻¹ = g'Γ⁻¹ := by rw [← hγ'_eq]; group
        rw [h1]
        exact K.inv_mem hg'K
      rw [← hr_mk c']
      exact QuotientGroup.eq.mpr hrel
    subst hc'_eq
    have hg'_eq : g'Γ = γ * r c := by rw [← hγ'_eq]; group
    have hval : g'.1 = g₀.1 := by
      change g'Γ.1 = g₀.1
      rw [hg'_eq, ← hg₀val]
    exact Subtype.ext (Subtype.ext hval)

/-- Every finite-index subgroup `Λ ≤ SO⁺(ModV)` of `holonomySubgroup g x₀ hdim` has a
finite-volume hyperbolic quotient manifold `HyperbolicQuotient Λ`. -/
theorem isFiniteMeasure_hyperbolicQuotient_of_finiteIndex
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    {Λ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Λ] [IsCancelSMul Λ (UpperHalfSpace Euc)]
    [MeasurableSpace (HyperbolicQuotient Λ)] [BorelSpace (HyperbolicQuotient Λ)]
    (g : HyperbolicMetric (I := I) (M := M)) (hfin : g.HasFiniteVolume) (x₀ : M)
    (hdim : Module.finrank ℝ ModV = Module.finrank ℝ E)
    (hΛ : subgroupSOToO Λ ≤ holonomySubgroup (E' := Euc) g x₀ hdim)
    (hidx : Finite (holonomySubgroup (E' := Euc) g x₀ hdim ⧸
      (subgroupSOToO Λ).subgroupOf (holonomySubgroup (E' := Euc) g x₀ hdim))) :
    IsFiniteMeasure (riemannianVolume J (HyperbolicQuotient Λ)) := by
  let _ : IsContinuousRiemannianBundle ModV (fun q : UpperHalfSpace Euc ↦ TangentSpace J q) :=
    upperHalfSpaceContRiemannianBundle (E := Euc)
  obtain ⟨DΛ, hDΛ_meas, hDΛ_lt_top, hDΛ_tile⟩ :=
    exists_borelFundamentalDomain_of_finiteIndex g hfin x₀ hdim hΛ hidx
  let pQ : UpperHalfSpace Euc → HyperbolicQuotient Λ :=
    Quotient.mk (MulAction.orbitRel Λ (UpperHalfSpace Euc))
  have hpQ_inj : InjOn pQ DΛ := fun p₁ hp₁ p₂ hp₂ hpeq ↦ by
    obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hpeq)
    obtain ⟨_, _, huniq⟩ := hDΛ_tile (γ • p₂)
    have h1 : lorentzToUpperHalfSpaceIsom (1 : Λ).1.1⁻¹ (γ • p₂) ∈ DΛ := by
      simpa [lorentzToUpperHalfSpaceIsom_apply, hyperboloidToUpperHalfSpace_cayley] using hp₁
    have h2 : lorentzToUpperHalfSpaceIsom γ.1.1⁻¹ (γ • p₂) ∈ DΛ := by
      simpa [subgroupSpecialLorentz_smul_upperHalfSpace, lorentzToUpperHalfSpaceIsom_apply,
        ← mul_smul, hyperboloidToUpperHalfSpace_cayley] using hp₂
    have hγ1 : γ = 1 := (huniq γ h2).trans (huniq 1 h1).symm
    dsimp only; rw [hγ1, one_smul]
  have hpQ_img : pQ '' DΛ = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨q, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨γ, hγ_mem, _⟩ := hDΛ_tile q
    refine ⟨lorentzToUpperHalfSpaceIsom γ.1.1⁻¹ q, hγ_mem, ?_⟩
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ⁻¹, rfl⟩)
  have hvol_eq : riemannianVolume J (HyperbolicQuotient Λ) Set.univ = upperHalfSpaceVolume DΛ := by
    rw [← hpQ_img]
    exact riemannianVolume_image_of_isLocalRiemannianIsometry rfl
      (isLocalRiemannianIsometry_quotientMk Λ) hDΛ_meas hpQ_inj
  exact ⟨hvol_eq.symm ▸ hDΛ_lt_top⟩

/-- Every finite-index subgroup `Λ ≤ SO⁺(ModV)` of `holonomySubgroup g x₀ hdim` satisfies
`HasFiniteCovolume (subgroupSOToO Λ)`. -/
theorem hasFiniteCovolume_of_finiteIndex
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    (g : HyperbolicMetric (I := I) (M := M)) (hfin : g.HasFiniteVolume) (x₀ : M)
    (hdim : Module.finrank ℝ ModV = Module.finrank ℝ E)
    {Λ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (hΛ : subgroupSOToO Λ ≤ holonomySubgroup (E' := Euc) g x₀ hdim)
    (hidx : Finite (holonomySubgroup (E' := Euc) g x₀ hdim ⧸
      (subgroupSOToO Λ).subgroupOf (holonomySubgroup (E' := Euc) g x₀ hdim))) :
    HasFiniteCovolume (subgroupSOToO Λ) := by
  have _ : DiscreteTopology Λ := discreteTopology_of_le_holonomy g x₀ hdim hΛ
  have _ : IsCancelSMul Λ (UpperHalfSpace Euc) := isCancelSMul_of_le_holonomy g x₀ hdim hΛ
  let _ : MeasurableSpace (HyperbolicQuotient Λ) := borel (HyperbolicQuotient Λ)
  have _ : BorelSpace (HyperbolicQuotient Λ) := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle ModV (fun q : UpperHalfSpace Euc ↦ TangentSpace J q) :=
    upperHalfSpaceContRiemannianBundle (E := Euc)
  have _ : IsFiniteMeasure (riemannianVolume J (HyperbolicQuotient Λ)) :=
    isFiniteMeasure_hyperbolicQuotient_of_finiteIndex g hfin x₀ hdim hΛ hidx
  refine ⟨riemannianVolume J (HyperbolicQuotient Λ) Set.univ,
    measure_ne_top _ Set.univ, fun S hS hdisj ↦ ?_⟩
  let pQ : UpperHalfSpace Euc → HyperbolicQuotient Λ :=
    Quotient.mk (MulAction.orbitRel Λ (UpperHalfSpace Euc))
  have hpQ_inj : InjOn pQ S := fun p₁ hp₁ p₂ hp₂ hpeq ↦ by
    obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hpeq)
    by_cases hγ1 : γ = 1
    · dsimp only; rw [hγ1, one_smul]
    · have hne : γ.1.1 ≠ 1 := fun h1 ↦ hγ1 (Subtype.ext (Subtype.ext h1))
      exfalso
      exact Set.disjoint_left.mp (hdisj γ.1.1 ⟨γ.1, γ.2, rfl⟩ hne) ⟨p₂, hp₂, rfl⟩ hp₁
  have hvol_eq : riemannianVolume J (HyperbolicQuotient Λ) (pQ '' S) = upperHalfSpaceVolume S :=
    riemannianVolume_image_of_isLocalRiemannianIsometry rfl
      (isLocalRiemannianIsometry_quotientMk Λ) hS hpQ_inj
  rw [← hvol_eq]
  exact measure_mono (Set.subset_univ _)

/-- Every finite-index subgroup `Λ ≤ SO⁺(ModV)` of `holonomySubgroup g x₀ hdim` is a measure
lattice in `SO⁺(ModV)` with respect to `specialLorentzHaarMeasure`. -/
theorem isMeasureLattice_of_finiteIndex
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    [MeasurableSpace (SpecialOrthochronousLorentz ModV)]
    [BorelSpace (SpecialOrthochronousLorentz ModV)]
    (g : HyperbolicMetric (I := I) (M := M)) (hfin : g.HasFiniteVolume) (x₀ : M)
    (hdim : Module.finrank ℝ ModV = Module.finrank ℝ E)
    {Λ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (hΛ : subgroupSOToO Λ ≤ holonomySubgroup (E' := Euc) g x₀ hdim)
    (hidx : Finite (holonomySubgroup (E' := Euc) g x₀ hdim ⧸
      (subgroupSOToO Λ).subgroupOf (holonomySubgroup (E' := Euc) g x₀ hdim))) :
    Λ.IsMeasureLattice (specialLorentzHaarMeasure (E' := Euc)) := by
  let _ : IsContinuousRiemannianBundle ModV (fun q : UpperHalfSpace Euc ↦ TangentSpace J q) :=
    upperHalfSpaceContRiemannianBundle (E := Euc)
  have hdisc : DiscreteTopology Λ := discreteTopology_of_le_holonomy g x₀ hdim hΛ
  have hcnt : Countable Λ := countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  obtain ⟨DΛ, hDΛ_meas, hDΛ_lt_top, hDΛ_tile⟩ :=
    exists_borelFundamentalDomain_of_finiteIndex g hfin x₀ hdim hΛ hidx
  let μG := specialLorentzHaarMeasure (E' := Euc)
  let proj : SpecialOrthochronousLorentz ModV → UpperHalfSpace Euc :=
    fun h ↦ (specialLorentzHomeomorphUpperHalfSpaceProdK h).1
  have hproj_meas : Measurable proj :=
    (continuous_fst.comp specialLorentzHomeomorphUpperHalfSpaceProdK.continuous).measurable
  let F : Set (SpecialOrthochronousLorentz ModV) := proj ⁻¹' DΛ
  have hF_meas : MeasurableSet F := hDΛ_meas.preimage hproj_meas
  have hF_fund : IsFundamentalDomain Λ F μG := by
    refine
      { nullMeasurableSet := hF_meas.nullMeasurableSet
        ae_covers := Filter.Eventually.of_forall fun x ↦ ?_
        aedisjoint := fun γ₁ γ₂ hne ↦ ?_ }
    · obtain ⟨γ, hγ, _⟩ := hDΛ_tile (proj x)
      refine ⟨γ⁻¹, ?_⟩
      change proj (γ.1⁻¹ * x) ∈ DΛ
      rw [show proj (γ.1⁻¹ * x) = lorentzToUpperHalfSpaceIsom γ.1.1⁻¹ (proj x) from
        specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst γ.1⁻¹ x]
      exact hγ
    · refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_left]
      rintro x ⟨a, haF, rfl⟩ ⟨b, hbF, hba⟩
      have hba' : γ₂.1 * b = γ₁.1 * a := hba
      have hp1 : proj (γ₁.1 * a) = lorentzToUpperHalfSpaceIsom γ₁.1.1 (proj a) :=
        specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst γ₁.1 a
      have hp2 : proj (γ₂.1 * b) = lorentzToUpperHalfSpaceIsom γ₂.1.1 (proj b) :=
        specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst γ₂.1 b
      have h1 : lorentzToUpperHalfSpaceIsom γ₁.1.1⁻¹ (proj (γ₁.1 * a)) ∈ DΛ := by
        rw [hp1, lorentzToUpperHalfSpaceIsom_apply, lorentzToUpperHalfSpaceIsom_apply,
          cayley_hyperboloidToUpperHalfSpace, ← mul_smul, inv_mul_cancel, one_smul,
          hyperboloidToUpperHalfSpace_cayley]
        exact haF
      have h2 : lorentzToUpperHalfSpaceIsom γ₂.1.1⁻¹ (proj (γ₁.1 * a)) ∈ DΛ := by
        rw [← hba', hp2, lorentzToUpperHalfSpaceIsom_apply, lorentzToUpperHalfSpaceIsom_apply,
          cayley_hyperboloidToUpperHalfSpace, ← mul_smul, inv_mul_cancel, one_smul,
          hyperboloidToUpperHalfSpace_cayley]
        exact hbF
      obtain ⟨_, _, huniq⟩ := hDΛ_tile (proj (γ₁.1 * a))
      exact hne ((huniq γ₁ h1).trans (huniq γ₂ h2).symm)
  have hF_vol : μG F = upperHalfSpaceVolume DΛ :=
    specialLorentzHaarMeasure_preimage_fst hDΛ_meas
  have hcov_eq : covolume Λ (SpecialOrthochronousLorentz ModV) μG = μG F :=
    hF_fund.covolume_eq_volume
  have hμG_ne_zero : μG ≠ 0 := fun h0 ↦
    (isOpen_univ.measure_pos μG ⟨1, trivial⟩).ne' (by simp [h0])
  have hF_ne_zero : μG F ≠ 0 := hF_fund.measure_ne_zero (μ := μG) hμG_ne_zero
  have hF_ne_top : μG F ≠ ⊤ := by rw [hF_vol]; exact hDΛ_lt_top.ne
  rw [Subgroup.isMeasureLattice_iff]
  exact ⟨hdisc, hcnt, ⟨F, hF_fund⟩, hcov_eq ▸ hF_ne_zero, hcov_eq ▸ hF_ne_top⟩

end FiniteIndexSubgroups

/-! ### 3. Normal Index-`≤ 4` Orientation-Preserving Common Subgroups -/

section CommonSpecialSubgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The orientation sign homomorphism `O⁺(V) →* ℤˣ` taking `1` on `SO⁺(V)` and `-1` outside. -/
def lorentzDetSign : OrthochronousLorentz V →* ℤˣ where
  toFun g := by
    let _ : Decidable ((OrthochronousLorentz.detHom g : ℝ) = 1) := Classical.dec _
    exact if (OrthochronousLorentz.detHom g : ℝ) = 1 then 1 else -1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rcases OrthochronousLorentz.det_eq_one_or_neg_one g₁ with h1 | h1 <;>
      rcases OrthochronousLorentz.det_eq_one_or_neg_one g₂ with h2 | h2 <;>
      simp [h1, h2]; norm_num

@[simp] theorem lorentzDetSign_eq_one_iff (g : OrthochronousLorentz V) :
    lorentzDetSign g = 1 ↔ g ∈ specialOrthochronousLorentzSubgroup V := by
  rw [mem_specialOrthochronousLorentzSubgroup]
  dsimp only [lorentzDetSign, MonoidHom.coe_mk, OneHom.coe_mk]
  rcases OrthochronousLorentz.det_eq_one_or_neg_one g with h | h <;> simp [h]

variable {d : ℕ}

local notation "ModV" => WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

/-- Kernel homomorphism `Γ₁ →* ℤˣ × ℤˣ` recording both `detSign γ` and `detSign (ψ γ)`. -/
def commonDetSignHom
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    Γ₁ →* ℤˣ × ℤˣ :=
  (lorentzDetSign.comp Γ₁.subtype).prod ((lorentzDetSign.comp Γ₂.subtype).comp ψ.toMonoidHom)

/-- The normal finite-index subgroup `Λ₁ ≤ SO⁺(ModV)` consisting of elements `γ ∈ Γ₁ ∩ SO⁺`
whose `ψ`-image also lies in `SO⁺`. -/
def commonSpecialLeft
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    Subgroup (SpecialOrthochronousLorentz ModV) :=
  ((commonDetSignHom ψ).ker.map Γ₁.subtype).comap (specialOrthochronousLorentzSubgroup ModV).subtype

/-- The symmetric normal finite-index subgroup `Λ₂ ≤ SO⁺(ModV)` on the target side. -/
def commonSpecialRight
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    Subgroup (SpecialOrthochronousLorentz ModV) :=
  commonSpecialLeft ψ.symm

@[simp] theorem commonSpecialRight_eq
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    commonSpecialRight ψ = commonSpecialLeft ψ.symm := rfl

theorem subgroupSOToO_commonSpecialLeft_le
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    subgroupSOToO (commonSpecialLeft ψ) ≤ Γ₁ := by
  rintro g ⟨s, hs, rfl⟩
  rcases hs with ⟨α, _, hα⟩
  rw [← hα]
  exact α.2

theorem subgroupSOToO_commonSpecialLeft_subgroupOf_eq_ker
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    (subgroupSOToO (commonSpecialLeft ψ)).subgroupOf Γ₁ = (commonDetSignHom ψ).ker := by
  ext α
  constructor
  · rintro ⟨s, ⟨β, hβ, hβα⟩, hsα⟩
    have hEq : β = α := Subtype.ext (hβα.trans hsα)
    rwa [← hEq]
  · intro hα
    have hSO : α.1 ∈ specialOrthochronousLorentzSubgroup ModV := by
      rw [← lorentzDetSign_eq_one_iff]
      exact congrArg Prod.fst hα
    exact ⟨⟨α.1, hSO⟩, ⟨α, hα, rfl⟩, rfl⟩

theorem finite_quotient_commonSpecialLeft
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    Finite (Γ₁ ⧸ (subgroupSOToO (commonSpecialLeft ψ)).subgroupOf Γ₁) := by
  rw [subgroupSOToO_commonSpecialLeft_subgroupOf_eq_ker]
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective (commonDetSignHom ψ))

theorem finite_quotient_commonSpecialRight
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    Finite (Γ₂ ⧸ (subgroupSOToO (commonSpecialRight ψ)).subgroupOf Γ₂) :=
  finite_quotient_commonSpecialLeft ψ.symm

/-- Restricted isomorphism `ψ₀ : commonSpecialLeft ψ ≃* commonSpecialRight ψ`. -/
def commonSpecialEquiv
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂) :
    commonSpecialLeft ψ ≃* commonSpecialRight ψ where
  toFun g := by
    have hmem₁ : g.1.1 ∈ Γ₁ := subgroupSOToO_commonSpecialLeft_le ψ ⟨g.1, g.2, rfl⟩
    have hker₁ : (⟨g.1.1, hmem₁⟩ : Γ₁) ∈ (commonDetSignHom ψ).ker := by
      rw [← subgroupSOToO_commonSpecialLeft_subgroupOf_eq_ker]
      exact ⟨g.1, g.2, rfl⟩
    have hSO₂ : (ψ ⟨g.1.1, hmem₁⟩).1 ∈ specialOrthochronousLorentzSubgroup ModV := by
      rw [← lorentzDetSign_eq_one_iff]
      exact congrArg Prod.snd hker₁
    refine ⟨⟨(ψ ⟨g.1.1, hmem₁⟩).1, hSO₂⟩, ⟨ψ ⟨g.1.1, hmem₁⟩, ?_, rfl⟩⟩
    exact Prod.ext (congrArg Prod.snd hker₁) (by
      change lorentzDetSign (ψ.symm (ψ ⟨g.1.1, hmem₁⟩)).1 = 1
      rw [ψ.symm_apply_apply]
      exact congrArg Prod.fst hker₁)
  invFun g := by
    have hmem₂ : g.1.1 ∈ Γ₂ := subgroupSOToO_commonSpecialLeft_le ψ.symm ⟨g.1, g.2, rfl⟩
    have hker₂ : (⟨g.1.1, hmem₂⟩ : Γ₂) ∈ (commonDetSignHom ψ.symm).ker := by
      rw [← subgroupSOToO_commonSpecialLeft_subgroupOf_eq_ker]
      exact ⟨g.1, g.2, rfl⟩
    have hSO₁ : (ψ.symm ⟨g.1.1, hmem₂⟩).1 ∈ specialOrthochronousLorentzSubgroup ModV := by
      rw [← lorentzDetSign_eq_one_iff]
      exact congrArg Prod.snd hker₂
    refine ⟨⟨(ψ.symm ⟨g.1.1, hmem₂⟩).1, hSO₁⟩, ⟨ψ.symm ⟨g.1.1, hmem₂⟩, ?_, rfl⟩⟩
    exact Prod.ext (congrArg Prod.snd hker₂) (by
      change lorentzDetSign (ψ (ψ.symm ⟨g.1.1, hmem₂⟩)).1 = 1
      rw [ψ.apply_symm_apply]
      exact congrArg Prod.fst hker₂)
  left_inv g := Subtype.ext (Subtype.ext (by
    change (ψ.symm (ψ ⟨g.1.1, _⟩)).1 = g.1.1
    rw [ψ.symm_apply_apply]))
  right_inv g := Subtype.ext (Subtype.ext (by
    change (ψ (ψ.symm ⟨g.1.1, _⟩)).1 = g.1.1
    rw [ψ.apply_symm_apply]))
  map_mul' a b := Subtype.ext (Subtype.ext (by
    have h : (⟨(a * b).1.1,
        subgroupSOToO_commonSpecialLeft_le ψ ⟨(a * b).1, (a * b).2, rfl⟩⟩ : Γ₁) =
        ⟨a.1.1, subgroupSOToO_commonSpecialLeft_le ψ ⟨a.1, a.2, rfl⟩⟩ *
        ⟨b.1.1, subgroupSOToO_commonSpecialLeft_le ψ ⟨b.1, b.2, rfl⟩⟩ := Subtype.ext rfl
    change (ψ ⟨(a * b).1.1, _⟩).1 = (ψ ⟨a.1.1, _⟩).1 * (ψ ⟨b.1.1, _⟩).1
    rw [h, map_mul]
    rfl))

/-- Normality and `ψ`-equivariance of conjugation by any `α : Γ₁` on `commonSpecialLeft ψ`. -/
theorem commonSpecialLeft_conj_equiv
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz ModV)} (ψ : Γ₁ ≃* Γ₂)
    (α : Γ₁) (g : commonSpecialLeft ψ) :
    ∃ g' : commonSpecialLeft ψ,
      g'.1.1 = α.1 * g.1.1 * α.1⁻¹ ∧
      (commonSpecialEquiv ψ g').1.1 = (ψ α).1 * (commonSpecialEquiv ψ g).1.1 * (ψ α).1⁻¹ := by
  have hgΓ₁ : g.1.1 ∈ Γ₁ := subgroupSOToO_commonSpecialLeft_le ψ ⟨g.1, g.2, rfl⟩
  let gΓ₁ : Γ₁ := ⟨g.1.1, hgΓ₁⟩
  have hg_ker : gΓ₁ ∈ (commonDetSignHom ψ).ker := by
    rw [← subgroupSOToO_commonSpecialLeft_subgroupOf_eq_ker]
    exact ⟨g.1, g.2, rfl⟩
  have hconj_ker : α * gΓ₁ * α⁻¹ ∈ (commonDetSignHom ψ).ker :=
    (commonDetSignHom ψ).normal_ker.conj_mem gΓ₁ hg_ker α
  have hSO : (α * gΓ₁ * α⁻¹).1 ∈ specialOrthochronousLorentzSubgroup ModV := by
    rw [← lorentzDetSign_eq_one_iff]
    exact congrArg Prod.fst hconj_ker
  let g' : commonSpecialLeft ψ := ⟨⟨(α * gΓ₁ * α⁻¹).1, hSO⟩, ⟨α * gΓ₁ * α⁻¹, hconj_ker, rfl⟩⟩
  refine ⟨g', rfl, ?_⟩
  change (ψ ⟨(α * gΓ₁ * α⁻¹).1, _⟩).1 = (ψ α).1 * (ψ gΓ₁).1 * (ψ α).1⁻¹
  have hsub : (⟨(α * gΓ₁ * α⁻¹).1,
      subgroupSOToO_commonSpecialLeft_le ψ ⟨g'.1, g'.2, rfl⟩⟩ : Γ₁) =
      α * gΓ₁ * α⁻¹ := Subtype.ext rfl
  rw [hsub, map_mul, map_mul, map_inv]
  rfl

end CommonSpecialSubgroup

/-! ### 4. Proper Homotopy + BCG Rigidity Intertwiner Assembly -/

section BCGIntertwinerAssembly

variable {d : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "ModV" => WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
local notation "Sph" => Metric.sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) 1

/-- Given measurable atomless equivariant boundary maps `f` (for `ψ₀`) and `g` (for `ψ₀.symm`)
between discrete freely acting torsion-free finite-covolume subgroups `Λ₁, Λ₂ ≤ SO⁺(ModV)` with
`2 ≤ d`, produces a global Lorentz isometry `h ∈ O⁺(ModV)` intertwining `Λ₁` and `Λ₂` via `ψ₀`. -/
theorem exists_lorentzConj_of_boundaryMaps
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    (hd : 2 ≤ d)
    {Λ₁ Λ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Λ₁] [IsCancelSMul Λ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Λ₂] [IsCancelSMul Λ₂ (UpperHalfSpace Euc)]
    [MeasurableSpace (HyperbolicQuotient Λ₁)] [BorelSpace (HyperbolicQuotient Λ₁)]
    [MeasurableSpace (HyperbolicQuotient Λ₂)] [BorelSpace (HyperbolicQuotient Λ₂)]
    [IsFiniteMeasure (riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Λ₁))]
    (hΛ₁_tf : IsTorsionFree (subgroupSOToO Λ₁)) (hΛ₂_tf : IsTorsionFree (subgroupSOToO Λ₂))
    (hΛ₁_vol : HasFiniteCovolume (subgroupSOToO Λ₁))
    (hΛ₂_vol : HasFiniteCovolume (subgroupSOToO Λ₂))
    (ψ₀ : Λ₁ ≃* Λ₂)
    {f g : Sph → Sph} (hf : Measurable f) (hg : Measurable g)
    (hf_atomless : ∀ ξ, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hg_atomless : ∀ ξ, (Measure.map g (sphereProbMeasure ModV)) {ξ} = 0)
    (hf_equiv : ∀ γ : Λ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (ψ₀ γ).1.1 • f θ)
    (hg_equiv : ∀ γ : Λ₂, ∀ᵐ θ ∂(sphereProbMeasure ModV), g (γ.1.1 • θ) = (ψ₀.symm γ).1.1 • g θ) :
    ∃ h : OrthochronousLorentz ModV, ∀ γ : Λ₁, h * γ.1.1 * h⁻¹ = (ψ₀ γ).1.1 := by
  let Fbar : C(HyperbolicQuotient Λ₁, HyperbolicQuotient Λ₂) :=
    ⟨bcgQuotientMap ψ₀ hf hf_atomless hf_equiv,
      (contMDiff_bcgQuotientMap ψ₀ hf hf_atomless hf_equiv).continuous⟩
  let Gbar : C(HyperbolicQuotient Λ₂, HyperbolicQuotient Λ₁) :=
    ⟨bcgQuotientMap ψ₀.symm hg hg_atomless hg_equiv,
      (contMDiff_bcgQuotientMap ψ₀.symm hg hg_atomless hg_equiv).continuous⟩
  have hF_prop : IsProperMap Fbar :=
    isProperMap_descend_bcgMap hd hΛ₁_tf hΛ₂_tf hΛ₁_vol hΛ₂_vol ψ₀ hf hf_atomless hf_equiv
  have hG_prop : IsProperMap Gbar :=
    isProperMap_descend_bcgMap hd hΛ₂_tf hΛ₁_tf hΛ₂_vol hΛ₁_vol ψ₀.symm hg hg_atomless hg_equiv
  have hH₂_prop : IsProperMap
      (bcgGeodesicHomotopy ψ₀ hf hf_atomless hf_equiv hg hg_atomless hg_equiv) :=
    isProperMap_descend_geodesicHomotopy hd hΛ₁_tf hΛ₂_tf hΛ₁_vol hΛ₂_vol ψ₀
      hf hf_atomless hf_equiv hg hg_atomless hg_equiv
  have hH₁_prop : IsProperMap
      (bcgGeodesicHomotopy ψ₀.symm hg hg_atomless hg_equiv hf hf_atomless hf_equiv) :=
    isProperMap_descend_geodesicHomotopy hd hΛ₂_tf hΛ₁_tf hΛ₂_vol hΛ₁_vol ψ₀.symm
      hg hg_atomless hg_equiv hf hf_atomless hf_equiv
  have hF_surj : Function.Surjective (bcgQuotientMap ψ₀ hf hf_atomless hf_equiv) :=
    surjective_of_proper_homotopy_inverse Λ₁ Λ₂ Fbar Gbar hF_prop hG_prop
      (bcgGeodesicHomotopy ψ₀ hf hf_atomless hf_equiv hg hg_atomless hg_equiv) hH₂_prop
  have hG_surj : Function.Surjective (bcgQuotientMap ψ₀.symm hg hg_atomless hg_equiv) :=
    surjective_of_proper_homotopy_inverse Λ₂ Λ₁ Gbar Fbar hG_prop hF_prop
      (bcgGeodesicHomotopy ψ₀.symm hg hg_atomless hg_equiv hf hf_atomless hf_equiv) hH₁_prop
  obtain ⟨h, _, hconj⟩ := bcgMap_eq_lorentz_of_surjective hd ψ₀ hf hg hf_atomless hg_atomless
    hf_equiv hg_equiv hF_surj hG_surj
  exact ⟨h, hconj⟩

end BCGIntertwinerAssembly

end TauCeti
end
