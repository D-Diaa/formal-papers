module

public import PaperLib.AlgebraicTopology.SimplicialComplex.StrongCollapse
public import PaperLib.Geometry.Building.PadicTree
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyFinite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Acyclicity of the Bruhat–Tits Tree, $\mathrm{PGL}_2(\mathbb{Q}_p)$-Action, and Graph Realizations

Building on `PaperLib.Geometry.Building.PadicTree`, this module completes the tree and
group-action foundations for Bruhat–Tits $p$-adic trees and locally finite graph complexes under
standard Lean axioms:

1. **Acyclicity and tree property** (`BruhatTits.padicTree_isAcyclic`,
   `BruhatTits.padicTree_isTree`, `BruhatTits.padicTree_isRegularOfDegree_isTree`): proves a
   strict-sandwich lemma over $\mathbb{F}_p$ for submodules strictly between
   $(p : \mathbb{Z}_p) L$ and $L$, deduces non-backtracking lattice descent along graph trails,
   and combines acyclicity with `BruhatTits.padicTree_connected` to show `padicTree p` is a
   `(p + 1)`-regular locally finite tree.
2. **Projective linear group action and stabilizers** (`BruhatTits.instMulActionPGLLatticeVertex`,
   `BruhatTits.instIsPretransitivePGLLatticeVertex`, `BruhatTits.padicTreeIsoOfPGL`,
   `BruhatTits.mem_stabilizer_stdVertex_pgl_iff`,
   `BruhatTits.diagMatrix_pgl_notMem_stabilizer_stdVertex`): descends the transitive
   `GL (Fin n) K`-action on `LatticeVertex 𝒪 K n` to `PGL(n, K)`, characterizes the stabilizer of
   `[𝒪^n]` in `PGL(n, K)` as the image of `PGL(n, 𝒪)` whenever `[FaithfulSMul 𝒪 K]`, and
   specializes to `padicTree p`.
3. **Geometric realizations of locally finite graph complexes and proper actions**: equips the
   geometric realization
   `AbstractSimplicialComplex.Realization (PaperLib.SimpleGraph.graphComplex G)` with continuous
   group actions from vertex graph actions (`SimpleGraph.IsGraphAction`,
   `SimpleGraph.smulGraphComplexMap`, `SimpleGraph.smulGraphRealizationMap`,
   `SimpleGraph.instMulActionRealizationGraphComplex`,
   `SimpleGraph.instContinuousConstSMulRealizationGraphComplex`), proves
   `LocallyCompactSpace (Realization (PaperLib.SimpleGraph.graphComplex G))` when
   `G.LocallyFinite` (`SimpleGraph.locallyCompactSpace_realization_graphComplex`), and characterizes
   `ProperlyDiscontinuousSMul` and `ProperSMul` on single graph complexes and products of two
   connected locally finite graph complexes in terms of finiteness of a single vertex(-pair)
   stabilizer.

## Main declarations

* `BruhatTits.padicTree_isAcyclic`, `BruhatTits.padicTree_isTree`,
  `BruhatTits.padicTree_isRegularOfDegree_isTree`: `padicTree p` is an acyclic connected
  `(p + 1)`-regular tree.
* `BruhatTits.instMulActionPGLLatticeVertex`, `BruhatTits.LatticeVertex.pglMk_smul`,
  `BruhatTits.instIsPretransitivePGLLatticeVertex`, `BruhatTits.isAdjacent_pglSmul_iff`,
  `BruhatTits.padicTreeIsoOfPGL`, `BruhatTits.mem_stabilizer_stdVertex_pgl_iff`,
  `BruhatTits.mem_stabilizer_stdVertex_padic_iff`,
  `BruhatTits.diagMatrix_pgl_notMem_stabilizer_stdVertex`,
  `BruhatTits.instIsGraphActionPGLVertexGraph`, `BruhatTits.instIsGraphActionPGLPadicTree`,
  `BruhatTits.instLocallyCompactSpaceRealizationPadicTree`:
  transitive `PGL(n, K)`-action on lattice vertices, automorphisms of `padicTree p`,
  vertex-stabilizer characterization, non-stabilizer witness, and locally compact tree
  realizations.
* `SimpleGraph.IsGraphAction`, `SimpleGraph.smulGraphComplexMap`,
  `SimpleGraph.smulGraphRealizationMap`, `SimpleGraph.instMulActionRealizationGraphComplex`,
  `SimpleGraph.instContinuousConstSMulRealizationGraphComplex`,
  `SimpleGraph.smul_realization_graphComplex_val`, `SimpleGraph.smul_vertex_graphComplex`,
  `SimpleGraph.support_smul_realization_graphComplex`, `SimpleGraph.isGraphAction_compHom`,
  `SimpleGraph.Iso.graphComplexMap`, `SimpleGraph.Iso.realizationHomeomorph`,
  `SimpleGraph.finite_closedStar_graphComplex`,
  `SimpleGraph.locallyCompactSpace_realization_graphComplex`,
  `SimpleGraph.finite_stabilizer_vertex_of_properlyDiscontinuousSMul_graphComplex`,
  `SimpleGraph.finite_stabilizer_prod_vertex_of_properlyDiscontinuousSMul_graphComplex`,
  `SimpleGraph.finite_stabilizer_of_reachable_of_graphAction`,
  `SimpleGraph.finite_stabilizer_prod_of_reachable_of_graphAction`,
  `SimpleGraph.properlyDiscontinuousSMul_graphComplex_iff_finite_stabilizer`,
  `SimpleGraph.properSMul_graphComplex_iff_finite_stabilizer`,
  `SimpleGraph.properlyDiscontinuousSMul_prod_graphComplex_iff_finite_stabilizer`,
  `SimpleGraph.properSMul_prod_graphComplex_iff_finite_stabilizer`: continuous graph realization
  actions, local compactness, and properness equivalence via finite vertex stabilizers.
-/

public section

noncomputable section

open Matrix SimpleGraph
open scoped MatrixGroups Pointwise

namespace BruhatTits

/-! ### 1. Acyclicity and tree property of `padicTree p` -/

section Acyclicity

private def stdLatticeLinearEquiv (p : ℕ) [Fact p.Prime] :
    (Fin 2 → ℤ_[p]) ≃ₗ[ℤ_[p]] stdSubmodule ℤ_[p] ℚ_[p] 2 where
  toFun w := ⟨fun i ↦ (w i : ℚ_[p]), fun i ↦ ⟨w i, rfl⟩⟩
  map_add' u v := by
    ext i
    simp
  map_smul' r w := by
    ext i
    simp [Algebra.smul_def, PadicInt.algebraMap_apply]
  invFun v := fun i ↦ Classical.choose (v.2 i)
  left_inv w := by
    funext i
    apply PadicInt.coe_inj.1
    simpa [PadicInt.algebraMap_apply] using Classical.choose_spec
      (show ∃ a : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] a = (w i : ℚ_[p]) from ⟨w i, rfl⟩)
  right_inv v := by
    ext i
    exact Classical.choose_spec (v.2 i)

private def vecToZModAdd (p : ℕ) [Fact p.Prime] :
    (Fin 2 → ℤ_[p]) →+ (Fin 2 → ZMod p) where
  toFun w i := PadicInt.toZMod (w i)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

private lemma vecToZModAdd_eq_zero_iff (p : ℕ) [Fact p.Prime] (w : Fin 2 → ℤ_[p]) :
    vecToZModAdd p w = 0 ↔ w ∈ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin 2 → ℤ_[p])) := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hw
    have hdvd : ∀ i : Fin 2, (p : ℤ_[p]) ∣ w i := fun i ↦ by
      rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.mem_nonunits,
        ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact congrFun hw i
    choose c hc using hdvd
    refine ⟨c, trivial, ?_⟩
    funext i
    simpa [smul_eq_mul] using (hc i).symm
  · rintro ⟨c, -, rfl⟩
    ext i
    simp [vecToZModAdd, Algebra.smul_def]

private def imageZModSubmodule {p : ℕ} [Fact p.Prime] (S : Submodule ℤ_[p] (Fin 2 → ℤ_[p])) :
    Submodule (ZMod p) (Fin 2 → ZMod p) where
  carrier := vecToZModAdd p '' (S : Set (Fin 2 → ℤ_[p]))
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, S.add_mem hu hv, map_add _ u v⟩
  zero_mem' := ⟨0, S.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro t _ ⟨u, hu, rfl⟩
    refine ⟨(t.val : ℤ_[p]) • u, S.smul_mem _ hu, ?_⟩
    ext i
    simp [vecToZModAdd, Algebra.smul_def]

private lemma sandwich_stdSubmodule {p : ℕ} [Fact p.Prime]
    {A B : Submodule ℤ_[p] (Fin 2 → ℚ_[p])}
    (hpA : (p : ℤ_[p]) • stdSubmodule ℤ_[p] ℚ_[p] 2 < A)
    (hAB : A ≤ B)
    (hB : B < stdSubmodule ℤ_[p] ℚ_[p] 2) : A = B := by
  let e := stdLatticeLinearEquiv p
  let f : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 2 → ℚ_[p]) :=
    (stdSubmodule ℤ_[p] ℚ_[p] 2).subtype.comp e.toLinearMap
  have hf_inj : Function.Injective f := (Submodule.subtype_injective _).comp e.injective
  have hrange_f : LinearMap.range f = stdSubmodule ℤ_[p] ℚ_[p] 2 := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      exact (e w).2
    · intro x hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  let A₀ : Submodule ℤ_[p] (Fin 2 → ℤ_[p]) := A.comap f
  let B₀ : Submodule ℤ_[p] (Fin 2 → ℤ_[p]) := B.comap f
  have hA₀_map : A₀.map f = A := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
    · intro x hx
      have hx_std : x ∈ stdSubmodule ℤ_[p] ℚ_[p] 2 := (hAB.trans hB.le) hx
      rw [← hrange_f] at hx_std
      rcases hx_std with ⟨w, rfl⟩
      exact Submodule.mem_map_of_mem hx
  have hB₀_map : B₀.map f = B := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
    · intro x hx
      have hx_std : x ∈ stdSubmodule ℤ_[p] ℚ_[p] 2 := hB.le hx
      rw [← hrange_f] at hx_std
      rcases hx_std with ⟨w, rfl⟩
      exact Submodule.mem_map_of_mem hx
  have hp_top : ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin 2 → ℤ_[p]))).map f =
      (p : ℤ_[p]) • stdSubmodule ℤ_[p] ℚ_[p] 2 := by
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists] at hw
      rw [Submodule.mem_smul_pointwise_iff_exists]
      rcases hw with ⟨u, -, rfl⟩
      exact ⟨f u, hrange_f ▸ LinearMap.mem_range_self f u, (map_smul f (p : ℤ_[p]) u).symm⟩
    · intro x hx
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [← hrange_f] at hy
      rcases hy with ⟨u, rfl⟩
      exact ⟨(p : ℤ_[p]) • u, Submodule.smul_mem_pointwise_smul u _ _ trivial,
        map_smul f (p : ℤ_[p]) u⟩
  have hpA₀ : (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin 2 → ℤ_[p])) < A₀ := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [← Submodule.map_le_map_iff_of_injective hf_inj, hp_top, hA₀_map]
      exact hpA.le
    · intro heq
      apply hpA.ne
      rw [← hp_top, heq, hA₀_map]
  have hA₀B₀ : A₀ ≤ B₀ := Submodule.comap_mono hAB
  have hB₀_lt : B₀ < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro heq
    apply hB.ne
    rw [← hB₀_map, heq, Submodule.map_top, hrange_f]
  let iA := imageZModSubmodule A₀
  let iB := imageZModSubmodule B₀
  have hiA_ne_bot : iA ≠ ⊥ := by
    intro hbot
    apply hpA₀.ne
    apply le_antisymm hpA₀.le
    intro w hw
    have hmem : vecToZModAdd p w ∈ iA := ⟨w, hw, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (vecToZModAdd_eq_zero_iff p w).1 hmem
  have hiB_ne_top : iB ≠ ⊤ := by
    intro htop
    apply hB₀_lt.ne
    apply le_antisymm le_top
    intro w _
    have hmem : vecToZModAdd p w ∈ iB := by rw [htop]; trivial
    rcases hmem with ⟨b, hb, hbw⟩
    have hker : vecToZModAdd p (w - b) = 0 := by rw [map_sub, hbw, sub_self]
    rw [vecToZModAdd_eq_zero_iff p] at hker
    have hsub : w - b ∈ B₀ := (hpA₀.le.trans hA₀B₀) hker
    simpa using B₀.add_mem hsub hb
  have hiAB : iA ≤ iB := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hA₀B₀ hw, rfl⟩
  have hfin_pos : 0 < Module.finrank (ZMod p) iA :=
    Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hiA_ne_bot)
  have hfin_lt : Module.finrank (ZMod p) iB < 2 := by
    have hle : Module.finrank (ZMod p) iB ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le iB
    refine lt_of_le_of_ne hle fun heq ↦ hiB_ne_top (Submodule.eq_top_of_finrank_eq ?_)
    simpa [Module.finrank_fin_fun] using heq
  have hfin_le : Module.finrank (ZMod p) iA ≤ Module.finrank (ZMod p) iB :=
    Submodule.finrank_mono hiAB
  have hi_eq : iA = iB := Submodule.eq_of_le_of_finrank_eq hiAB (by omega)
  have hAB₀ : A₀ = B₀ := by
    apply le_antisymm hA₀B₀
    intro w hw
    have hmem : vecToZModAdd p w ∈ iA := by rw [hi_eq]; exact ⟨w, hw, rfl⟩
    rcases hmem with ⟨a, ha, haw⟩
    have hker : vecToZModAdd p (w - a) = 0 := by rw [map_sub, haw, sub_self]
    rw [vecToZModAdd_eq_zero_iff p] at hker
    have hsub : w - a ∈ A₀ := hpA₀.le hker
    simpa using A₀.add_mem hsub ha
  rw [← hA₀_map, hAB₀, hB₀_map]

private lemma sandwich_fullRankLattice {p : ℕ} [Fact p.Prime]
    (L : FullRankLattice ℤ_[p] ℚ_[p] 2)
    {A B : Submodule ℤ_[p] (Fin 2 → ℚ_[p])}
    (hpA : (p : ℤ_[p]) • L.toSubmodule < A)
    (hAB : A ≤ B)
    (hB : B < L.toSubmodule) : A = B := by
  obtain ⟨g, hg⟩ := exists_smul_stdLattice L
  let φ : (Fin 2 → ℚ_[p]) ≃ₗ[ℤ_[p]] (Fin 2 → ℚ_[p]) :=
    { toFun := fun v ↦ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *ᵥ v
      invFun := fun v ↦ (g⁻¹ : GL (Fin 2) ℚ_[p]).1 *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add _ u v
      map_smul' := fun r v ↦ by
        change (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *ᵥ (r • v) =
          r • ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *ᵥ v)
        have hrv (w : Fin 2 → ℚ_[p]) : r • w = (r : ℚ_[p]) • w := by
          ext i; simp [Algebra.smul_def, PadicInt.algebraMap_apply]
        rw [hrv v, hrv ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *ᵥ v), Matrix.mulVec_smul]
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec] }
  have hL_eq : L.toSubmodule = (stdSubmodule ℤ_[p] ℚ_[p] 2).map φ.toLinearMap := by
    rw [← hg, toSubmodule_smul_fullRankLattice]
    rfl
  let A' := A.comap φ.toLinearMap
  let B' := B.comap φ.toLinearMap
  have hA'_map : A'.map φ.toLinearMap = A := by
    rw [Submodule.map_comap_eq, LinearMap.range_eq_top.2 φ.surjective, top_inf_eq]
  have hB'_map : B'.map φ.toLinearMap = B := by
    rw [Submodule.map_comap_eq, LinearMap.range_eq_top.2 φ.surjective, top_inf_eq]
  have hsmul_map : ((p : ℤ_[p]) • stdSubmodule ℤ_[p] ℚ_[p] 2).map φ.toLinearMap =
      (p : ℤ_[p]) • L.toSubmodule := by
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists] at hw
      rw [Submodule.mem_smul_pointwise_iff_exists]
      rcases hw with ⟨u, hu, rfl⟩
      exact ⟨φ u, hL_eq ▸ Submodule.mem_map_of_mem hu, (map_smul φ.toLinearMap (p : ℤ_[p]) u).symm⟩
    · intro x hx
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [hL_eq, Submodule.mem_map] at hy
      rcases hy with ⟨u, hu, rfl⟩
      exact ⟨(p : ℤ_[p]) • u, Submodule.smul_mem_pointwise_smul u _ _ hu,
        map_smul φ.toLinearMap (p : ℤ_[p]) u⟩
  have hlt_map (X Y : Submodule ℤ_[p] (Fin 2 → ℚ_[p])) :
      X.map φ.toLinearMap < Y.map φ.toLinearMap ↔ X < Y := by
    simp only [lt_iff_le_not_ge, Submodule.map_le_map_iff_of_injective φ.injective]
  have hpA' : (p : ℤ_[p]) • stdSubmodule ℤ_[p] ℚ_[p] 2 < A' := by
    rw [← hlt_map, hsmul_map, hA'_map]
    exact hpA
  have hB' : B' < stdSubmodule ℤ_[p] ℚ_[p] 2 := by
    rw [← hlt_map, hB'_map, ← hL_eq]
    exact hB
  have hA'B' : A' = B' := sandwich_stdSubmodule hpA' (Submodule.comap_mono hAB) hB'
  rw [← hA'_map, hA'B', hB'_map]

private lemma lt_smul_p_of_homothetic_of_lt {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : FullRankLattice ℤ_[p] ℚ_[p] 2}
    (hmk : LatticeVertex.mk L₁ = LatticeVertex.mk L₂)
    (hlt : L₁.toSubmodule < L₂.toSubmodule) :
    L₁.toSubmodule ≤ (p : ℤ_[p]) • L₂.toSubmodule := by
  obtain ⟨g, hg⟩ := exists_smul_stdLattice L₂
  let M₁ : FullRankLattice ℤ_[p] ℚ_[p] 2 := g⁻¹ • L₁
  have hM₁_mk : LatticeVertex.mk M₁ = LatticeVertex.mk (stdLattice ℤ_[p] ℚ_[p] 2) := by
    change g⁻¹ • LatticeVertex.mk L₁ = _
    rw [hmk, ← hg]
    change g⁻¹ • (g • LatticeVertex.mk (stdLattice ℤ_[p] ℚ_[p] 2)) = _
    rw [inv_smul_smul]
  have hM₁_lt : M₁.toSubmodule < (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
    rw [FullRankLattice.toSubmodule_lt_iff]
    rw [← hg, FullRankLattice.toSubmodule_lt_iff] at hlt
    have heq : L₁ = g • M₁ := by simp [M₁]
    rw [heq] at hlt
    exact (smul_fullRankLattice_lt_iff g).1 hlt
  rcases LatticeVertex.mk_eq_mk_iff.1 hM₁_mk.symm with ⟨c, hc⟩
  have hsc_lt : (GeneralLinearGroup.scalar (Fin 2) c • stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule <
      (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := hc ▸ hM₁_lt
  have hmem_c : ∀ i j,
      ((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) i j ∈ Set.range (algebraMap ℤ_[p] ℚ_[p]) :=
    smul_stdLattice_le_stdLattice_iff.1 hsc_lt.le
  rcases hmem_c 0 0 with ⟨c₀, hc₀⟩
  have hc_eq : (c : ℚ_[p]) = (c₀ : ℚ_[p]) := by
    simpa [GeneralLinearGroup.coe_scalar, PadicInt.algebraMap_apply] using hc₀.symm
  have hc₀_nonunit : ¬ IsUnit c₀ := by
    intro hu
    apply hsc_lt.ne
    apply le_antisymm hsc_lt.le
    obtain ⟨u, hu'⟩ := hu
    have hcu : (GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) ℚ_[p]) =
        GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])
          (GeneralLinearGroup.scalar (Fin 2) u) := by
      apply GeneralLinearGroup.ext
      intro i j
      have hu_coe : (u : ℚ_[p]) = (c : ℚ_[p]) := by
        rw [← PadicInt.algebraMap_apply, hu', PadicInt.algebraMap_apply, ← hc_eq]
      fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.coe_scalar, hu_coe]
    have hstab : GeneralLinearGroup.scalar (Fin 2) c ∈
        MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (stdLattice ℤ_[p] ℚ_[p] 2) :=
      mem_stabilizer_stdLattice_iff_exists_gl.2 ⟨GeneralLinearGroup.scalar (Fin 2) u, hcu.symm⟩
    exact (MulAction.mem_stabilizer_iff.1 hstab).ge
  rcases PadicInt.not_isUnit_iff_dvd.1 hc₀_nonunit with ⟨d, hd⟩
  have hM₁_le : M₁.toSubmodule ≤ (p : ℤ_[p]) • (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
    rw [← hc]
    intro v hv
    rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff] at hv
    have hcinv : (c : ℚ_[p]) • ((↑c⁻¹ : ℚ_[p]) • v) = v := by
      rw [smul_smul, Units.mul_inv, one_smul]
    rw [← hcinv, hc_eq, ← PadicInt.algebraMap_apply, hd, map_mul, PadicInt.algebraMap_apply,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨(d : ℚ_[p]) • ((↑c⁻¹ : ℚ_[p]) • v),
      (stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule.smul_mem d hv, ?_⟩
    ext i
    simp [Algebra.smul_def, PadicInt.algebraMap_apply, mul_assoc]
  have hsmul_g :
      (g • M₁).toSubmodule ≤ (p : ℤ_[p]) • (g • stdLattice ℤ_[p] ℚ_[p] 2).toSubmodule := by
    rw [toSubmodule_smul_fullRankLattice, smul_toSubmodule_eq]
    exact Submodule.map_mono hM₁_le
  simpa [M₁, hg] using hsmul_g

private lemma exists_lattice_of_padicTree_adj {p : ℕ} [Fact p.Prime]
    (L₁ : FullRankLattice ℤ_[p] ℚ_[p] 2) {v₂ : LatticeVertex ℤ_[p] ℚ_[p] 2}
    (hadj : (padicTree p).Adj (LatticeVertex.mk L₁) v₂) :
    ∃ L₂ : FullRankLattice ℤ_[p] ℚ_[p] 2, LatticeVertex.mk L₂ = v₂ ∧
      (p : ℤ_[p]) • L₁.toSubmodule < L₂.toSubmodule ∧ L₂.toSubmodule < L₁.toSubmodule := by
  rw [padicTree_adj_iff, isAdjacent_iff_lt (algebraMap_p_isUnit p)] at hadj
  rcases hadj with ⟨_, L₁', L₂', h₁', h₂', hπL, hL⟩
  rcases LatticeVertex.mk_eq_mk_iff.1 h₁' with ⟨c, hc⟩
  let L₂ : FullRankLattice ℤ_[p] ℚ_[p] 2 := GeneralLinearGroup.scalar (Fin 2) c • L₂'
  refine ⟨L₂, h₂' ▸ LatticeVertex.mk_scalar_smul c L₂', ?_, ?_⟩
  · rw [← hc]
    have hsub2 : L₂.toSubmodule = (L₂'.toSubmodule).map
        ((Matrix.mulVecLin ((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) ℚ_[p]) :
          Matrix (Fin 2) (Fin 2) ℚ_[p])).restrictScalars ℤ_[p]) := rfl
    rw [smul_toSubmodule_eq, hsub2]
    refine ⟨Submodule.map_mono hπL.le, fun hrev ↦ hπL.ne (le_antisymm hπL.le fun x hx ↦ ?_)⟩
    have hx' := hrev (Submodule.mem_map_of_mem hx)
    rw [Submodule.mem_map] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    have hinj : Function.Injective ((Matrix.mulVecLin ((GeneralLinearGroup.scalar (Fin 2) c :
        GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p])).restrictScalars ℤ_[p]) := by
      intro u v huv
      have h1 := congrArg (fun w ↦
        ((GeneralLinearGroup.scalar (Fin 2) c⁻¹ : GL (Fin 2) ℚ_[p]) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) *ᵥ w) huv
      simpa only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← GeneralLinearGroup.coe_mul, ← map_mul,
        inv_mul_cancel, map_one, GeneralLinearGroup.coe_one, Matrix.one_mulVec] using h1
    rwa [← hinj hyx]
  · rw [← hc, FullRankLattice.toSubmodule_lt_iff, smul_fullRankLattice_lt_iff]
    exact hL

private lemma inter_smul_p_eq_of_triple {p : ℕ} [Fact p.Prime]
    {A B C : FullRankLattice ℤ_[p] ℚ_[p] 2}
    (hpA : (p : ℤ_[p]) • A.toSubmodule < B.toSubmodule)
    (hBA : B.toSubmodule < A.toSubmodule)
    (hpB : (p : ℤ_[p]) • B.toSubmodule < C.toSubmodule)
    (hCB : C.toSubmodule < B.toSubmodule)
    (hne : LatticeVertex.mk C ≠ LatticeVertex.mk A) :
    C.toSubmodule ⊓ (p : ℤ_[p]) • A.toSubmodule = (p : ℤ_[p]) • B.toSubmodule := by
  have hpB_le_pA : (p : ℤ_[p]) • B.toSubmodule ≤ (p : ℤ_[p]) • A.toSubmodule := by
    rintro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, hBA.le hy, rfl⟩
  have hle : (p : ℤ_[p]) • B.toSubmodule ≤ C.toSubmodule ⊓ (p : ℤ_[p]) • A.toSubmodule :=
    le_inf hpB.le hpB_le_pA
  refine (eq_of_le_of_not_lt hle ?_).symm
  intro hlt
  have hC_eq : C.toSubmodule ⊓ (p : ℤ_[p]) • A.toSubmodule = C.toSubmodule :=
    sandwich_fullRankLattice B hlt inf_le_left hCB
  have hC_le_pA : C.toSubmodule ≤ (p : ℤ_[p]) • A.toSubmodule := by
    rw [← hC_eq]
    exact inf_le_right
  have hpA_lt_B : (p : ℤ_[p]) • A.toSubmodule < B.toSubmodule := hpA
  have hC_eq_pA : C.toSubmodule = (p : ℤ_[p]) • A.toSubmodule :=
    sandwich_fullRankLattice B hpB hC_le_pA hpA_lt_B
  apply hne
  have hL_eq : C = GeneralLinearGroup.scalar (Fin 2) (algebraMap_p_isUnit p).unit • A :=
    FullRankLattice.toSubmodule_injective
      (hC_eq_pA.trans (toSubmodule_scalar_smul_eq_smul (p : ℤ_[p]) _ rfl A).symm)
  rw [hL_eq, LatticeVertex.mk_scalar_smul]

private lemma walk_trail_descend {p : ℕ} [Fact p.Prime] {v_end : LatticeVertex ℤ_[p] ℚ_[p] 2} :
    ∀ {v₀ v₁ : LatticeVertex ℤ_[p] ℚ_[p] 2} (w : (padicTree p).Walk v₁ v_end)
      (h₀₁ : (padicTree p).Adj v₀ v₁) (_ : (Walk.cons h₀₁ w).IsTrail)
      (M₀ M₁ : FullRankLattice ℤ_[p] ℚ_[p] 2),
      LatticeVertex.mk M₀ = v₀ → LatticeVertex.mk M₁ = v₁ →
      (p : ℤ_[p]) • M₀.toSubmodule < M₁.toSubmodule → M₁.toSubmodule < M₀.toSubmodule →
      ∃ M_prev M_end : FullRankLattice ℤ_[p] ℚ_[p] 2,
        LatticeVertex.mk M_end = v_end ∧
        (p : ℤ_[p]) • M_prev.toSubmodule < M_end.toSubmodule ∧
        M_end.toSubmodule ≤ M₁.toSubmodule ∧
        M_end.toSubmodule ⊓ (p : ℤ_[p]) • M₀.toSubmodule = (p : ℤ_[p]) • M_prev.toSubmodule
  | _, _, .nil, _, _, M₀, M₁, _, hM₁, hpM₀, _ =>
    ⟨M₀, M₁, hM₁, hpM₀, le_rfl, inf_of_le_right hpM₀.le⟩
  | v₀, v₁, .cons (v := v₂) h₁₂ w', h₀₁, htrail, M₀, M₁, hM₀, hM₁, hpM₀, hM₁₀ => by
    have h₁₂' : (padicTree p).Adj (LatticeVertex.mk M₁) v₂ := hM₁ ▸ h₁₂
    obtain ⟨M₂, hM₂, hpM₁, hM₂₁⟩ := exists_lattice_of_padicTree_adj M₁ h₁₂'
    have htrail' : (Walk.cons h₁₂ w').IsTrail := htrail.of_cons
    have hedge_ne : s(v₀, v₁) ≠ s(v₁, v₂) := by
      rw [Walk.isTrail_cons] at htrail
      intro heq
      exact htrail.2 (heq ▸ List.Mem.head _)
    have hne02 : LatticeVertex.mk M₂ ≠ LatticeVertex.mk M₀ := by
      intro heq
      apply hedge_ne
      rw [← hM₀, ← hM₁, ← hM₂, heq, Sym2.eq_swap]
    obtain ⟨M_prev, M_end, hMend, hpMprev, hMend_le, hinter⟩ :=
      walk_trail_descend w' h₁₂ htrail' M₁ M₂ hM₁ hM₂ hpM₁ hM₂₁
    refine ⟨M_prev, M_end, hMend, hpMprev, hMend_le.trans hM₂₁.le, ?_⟩
    have h1 : M_end.toSubmodule ⊓ (p : ℤ_[p]) • M₀.toSubmodule =
        (M_end.toSubmodule ⊓ M₂.toSubmodule) ⊓ (p : ℤ_[p]) • M₀.toSubmodule := by
      rw [inf_of_le_left hMend_le]
    rw [h1, inf_assoc, inter_smul_p_eq_of_triple hpM₀ hM₁₀ hpM₁ hM₂₁ hne02, hinter]

/-- The Bruhat–Tits $p$-adic tree is acyclic. -/
theorem padicTree_isAcyclic (p : ℕ) [Fact p.Prime] : (padicTree p).IsAcyclic := by
  intro v c hcyc
  cases c with
  | nil => exact absurd rfl hcyc.ne_nil
  | @cons _ v₁ _ h₀₁ w =>
    obtain ⟨M₀, rfl⟩ := LatticeVertex.mk_surjective v
    obtain ⟨M₁, hM₁, hpM₀, hM₁₀⟩ := exists_lattice_of_padicTree_adj M₀ h₀₁
    obtain ⟨M_prev, M_end, hMend, hpMprev, hMend_le, hinter⟩ :=
      walk_trail_descend w h₀₁ hcyc.isTrail M₀ M₁ rfl hM₁ hpM₀ hM₁₀
    have hMend_le_pM₀ : M_end.toSubmodule ≤ (p : ℤ_[p]) • M₀.toSubmodule :=
      lt_smul_p_of_homothetic_of_lt hMend (hMend_le.trans_lt hM₁₀)
    have hcontr : M_end.toSubmodule = (p : ℤ_[p]) • M_prev.toSubmodule := by
      rw [← hinter, inf_of_le_left hMend_le_pM₀]
    exact hpMprev.ne hcontr.symm

/-- The Bruhat–Tits $p$-adic tree is a tree (`SimpleGraph.IsTree`). -/
theorem padicTree_isTree (p : ℕ) [Fact p.Prime] : (padicTree p).IsTree :=
  ⟨padicTree_connected p, padicTree_isAcyclic p⟩

/-- Combined summary theorem: for every prime $p$, `padicTree p` is a `(p + 1)`-regular locally
finite tree. -/
theorem padicTree_isRegularOfDegree_isTree (p : ℕ) [Fact p.Prime] :
    (padicTree p).IsTree ∧ (padicTree p).IsRegularOfDegree (p + 1) :=
  ⟨padicTree_isTree p, padicTree_isRegularOfDegree p⟩

end Acyclicity

/-! ### 2. `PGL(n, K)` action on lattice vertices and vertex stabilizers -/

section PGLAction

variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ}

/-- Descended left action of `PGL(n, K)` on `LatticeVertex 𝒪 K n`, well-defined since scalar
matrices act trivially on homothety classes (`LatticeVertex.mk_scalar_smul`). -/
instance instMulActionPGLLatticeVertex : MulAction PGL(n, K) (LatticeVertex 𝒪 K n) :=
  Matrix.ProjGenLinGroup.mulActionOfGL fun u v ↦
    Quotient.inductionOn' v fun L ↦ LatticeVertex.mk_scalar_smul u L

@[simp, grind =]
theorem LatticeVertex.pglMk_smul (g : GL (Fin n) K) (v : LatticeVertex 𝒪 K n) :
    Matrix.ProjGenLinGroup.mk g • v = g • v := rfl

/-- `PGL(n, K)` acts transitively on `LatticeVertex 𝒪 K n`. -/
instance instIsPretransitivePGLLatticeVertex :
    MulAction.IsPretransitive PGL(n, K) (LatticeVertex 𝒪 K n) where
  exists_smul_eq v₁ v₂ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL (Fin n) K) v₁ v₂
    exact ⟨Matrix.ProjGenLinGroup.mk g, hg⟩

/-- `π`-adjacency on `LatticeVertex 𝒪 K n` is `PGL(n, K)`-invariant. -/
@[simp]
theorem isAdjacent_pglSmul_iff (π : 𝒪) (g : PGL(n, K)) {v₁ v₂ : LatticeVertex 𝒪 K n} :
    IsAdjacent π (g • v₁) (g • v₂) ↔ IsAdjacent π v₁ v₂ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  exact isAdjacent_smul_iff π A

/-- When `algebraMap 𝒪 K` is injective (`[FaithfulSMul 𝒪 K]`), the stabilizer of the standard
vertex `[𝒪^n]` in `PGL(n, K)` equals the image of `PGL(n, 𝒪)` under `ProjGenLinGroup.map`. -/
theorem mem_stabilizer_stdVertex_pgl_iff [FaithfulSMul 𝒪 K] (g : PGL(n, K)) :
    g ∈ MulAction.stabilizer PGL(n, K) (LatticeVertex.mk (stdLattice 𝒪 K n)) ↔
      g ∈ (Matrix.ProjGenLinGroup.map (n := Fin n) (algebraMap 𝒪 K)).range := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  constructor
  · intro hg
    rw [MulAction.mem_stabilizer_iff, LatticeVertex.pglMk_smul, LatticeVertex.smul_mk,
      LatticeVertex.mk_eq_mk_iff] at hg
    rcases hg with ⟨c, hc⟩
    have hstab : GeneralLinearGroup.scalar (Fin n) c * A ∈
        MulAction.stabilizer (GL (Fin n) K) (stdLattice 𝒪 K n) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul]
      exact hc
    obtain ⟨U, hU⟩ := mem_stabilizer_stdLattice_iff_exists_gl.1 hstab
    refine ⟨Matrix.ProjGenLinGroup.mk U, ?_⟩
    rw [Matrix.ProjGenLinGroup.map_mk, hU, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]
  · rintro ⟨u, hu⟩
    induction u using Matrix.ProjGenLinGroup.induction_on with | mk U =>
    rw [Matrix.ProjGenLinGroup.map_mk] at hu
    rw [← hu, MulAction.mem_stabilizer_iff, LatticeVertex.pglMk_smul, LatticeVertex.smul_mk]
    have hstab : GeneralLinearGroup.map (algebraMap 𝒪 K) U ∈
        MulAction.stabilizer (GL (Fin n) K) (stdLattice 𝒪 K n) :=
      mem_stabilizer_stdLattice_iff_exists_gl.2 ⟨U, rfl⟩
    rw [MulAction.mem_stabilizer_iff.1 hstab]

/-- Graph automorphism of `padicTree p` induced by `g : PGL(2, ℚ_[p])`. -/
@[expose] def padicTreeIsoOfPGL {p : ℕ} [Fact p.Prime] (g : PGL(2, ℚ_[p])) :
    padicTree p ≃g padicTree p where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro v₁ v₂
    simp only [MulAction.toPerm_apply, padicTree_adj_iff, isAdjacent_pglSmul_iff]

@[simp, grind =]
theorem padicTreeIsoOfPGL_apply {p : ℕ} [Fact p.Prime] (g : PGL(2, ℚ_[p]))
    (v : LatticeVertex ℤ_[p] ℚ_[p] 2) : padicTreeIsoOfPGL g v = g • v := rfl

@[simp]
theorem padicTreeIsoOfPGL_symm_apply {p : ℕ} [Fact p.Prime] (g : PGL(2, ℚ_[p]))
    (v : LatticeVertex ℤ_[p] ℚ_[p] 2) : (padicTreeIsoOfPGL g).symm v = g⁻¹ • v := rfl

/-- In `PGL(2, ℚ_[p])`, the stabilizer of `stdVertex p` equals the image of `PGL(2, ℤ_[p])`. -/
theorem mem_stabilizer_stdVertex_padic_iff (p : ℕ) [Fact p.Prime] (g : PGL(2, ℚ_[p])) :
    g ∈ MulAction.stabilizer PGL(2, ℚ_[p]) (stdVertex p) ↔
      g ∈ (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap ℤ_[p] ℚ_[p])).range :=
  mem_stabilizer_stdVertex_pgl_iff g

/-- Non-stabilizer witness in `PGL(2, ℚ_[p])`: `diag(1, p)` moves `stdVertex p` to an adjacent
vertex and therefore lies outside `MulAction.stabilizer PGL(2, ℚ_[p]) (stdVertex p)`. -/
theorem diagMatrix_pgl_notMem_stabilizer_stdVertex (p : ℕ) [Fact p.Prime] :
    Matrix.ProjGenLinGroup.mk (diagMatrixGL p 0 1) ∉
      MulAction.stabilizer PGL(2, ℚ_[p]) (stdVertex p) := by
  rw [mem_stabilizer_stdVertex_padic_iff]
  rintro ⟨u, hu⟩
  induction u using Matrix.ProjGenLinGroup.induction_on with | mk U =>
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hu
  rcases hu with ⟨c, hc⟩
  have h00 : (U 0 0 : ℚ_[p]) * (c : ℚ_[p]) = 1 := by
    have h00_raw := congrArg (fun M : GL (Fin 2) ℚ_[p] ↦
      (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0) hc
    simpa [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      diagMatrixGL_apply, PadicInt.algebraMap_apply] using h00_raw
  have hc_ge_one : 1 ≤ ‖(c : ℚ_[p])‖ := by
    have hmul : ‖(U 0 0 : ℚ_[p])‖ * ‖(c : ℚ_[p])‖ = 1 := by
      rw [← norm_mul, h00, norm_one]
    have hU00 : ‖(U 0 0 : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one (U 0 0)
    nlinarith [norm_nonneg (c : ℚ_[p])]
  have hdet_eq : ‖((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) U *
      GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = (p : ℝ)⁻¹ := by
    have hdet := congrArg (fun M : GL (Fin 2) ℚ_[p] ↦
      ‖(M : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖) hc
    simpa [diagMatrixGL_apply, Matrix.det_diagonal, Fin.prod_univ_two, zpow_zero, zpow_one,
      one_mul, Padic.norm_p] using hdet
  have hdet_U : ‖((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) U : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 := by
    have hUmap : ((GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) U : GL (Fin 2) ℚ_[p]) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) =
        (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (U : Matrix (Fin 2) (Fin 2) ℤ_[p]) := rfl
    rw [hUmap, ← RingHom.map_det, ← GeneralLinearGroup.val_det_apply, PadicInt.algebraMap_apply,
      PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.1 U.det.isUnit
  have hsq_eq : ‖(c : ℚ_[p])‖ ^ 2 = (p : ℝ)⁻¹ := by
    rw [GeneralLinearGroup.coe_mul, Matrix.det_mul, GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, ← sq, norm_mul, hdet_U,
      one_mul, norm_pow] at hdet_eq
    exact hdet_eq
  have hsq_ge_one : 1 ≤ ‖(c : ℚ_[p])‖ ^ 2 := by nlinarith [norm_nonneg (c : ℚ_[p])]
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  linarith

end PGLAction

end BruhatTits

/-! ### 3. Continuous graph actions and locally compact realizations -/

namespace SimpleGraph

open AbstractSimplicialComplex PaperLib.SimpleGraph

section GraphRealization

/-- A group action `MulAction Γ V` is a **graph action** on `G : SimpleGraph V` if every `γ : Γ`
preserves adjacency. -/
class IsGraphAction (Γ : Type*) {V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) : Prop where
  /-- Every `γ : Γ` preserves graph adjacency. -/
  adj_smul : ∀ (γ : Γ) ⦃u v : V⦄, G.Adj u v → G.Adj (γ • u) (γ • v)

/-- Simplicial automorphism of `graphComplex G` induced by left action of `γ : Γ`. -/
def smulGraphComplexMap {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [h : IsGraphAction Γ G] [DecidableEq V] (γ : Γ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (graphComplex G).toPreAbstractSimplicialComplex
      (graphComplex G).toPreAbstractSimplicialComplex where
  toFun v := γ • v
  map_face' := by
    intro σ hσ
    rcases mem_graphComplex_iff.1 hσ with ⟨hne, hcliq, hcard⟩
    refine mem_graphComplex_iff.2 ⟨hne.image _, ?_, Finset.card_image_le.trans hcard⟩
    intro x hx y hy hxy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨b, hb, rfl⟩
    exact h.adj_smul γ (hcliq (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
      fun hab ↦ hxy (congrArg (γ • ·) hab))

/-- Continuous self-map of `Realization (graphComplex G)` induced by left action of `γ : Γ`. -/
noncomputable def smulGraphRealizationMap {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [IsGraphAction Γ G] (γ : Γ) :
    C(Realization (graphComplex G), Realization (graphComplex G)) :=
  let _ : DecidableEq V := Classical.typeDecidableEq V
  (smulGraphComplexMap G γ).realizationMap

private lemma smulGraphRealizationMap_val {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [IsGraphAction Γ G]
    (γ : Γ) (x : Realization (graphComplex G)) :
    (smulGraphRealizationMap G γ x : V →₀ ℝ) = Finsupp.mapDomain (γ • ·) x.1 := by
  let _ : DecidableEq V := Classical.typeDecidableEq V
  change ((smulGraphComplexMap G γ).realizationMap x : V →₀ ℝ) = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  rfl

/-- Continuous left action of `Γ` on `Realization (graphComplex G)` induced by a graph action. -/
noncomputable instance instMulActionRealizationGraphComplex {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [IsGraphAction Γ G] :
    MulAction Γ (Realization (graphComplex G)) where
  smul γ := smulGraphRealizationMap G γ
  one_smul x := by
    apply Subtype.ext
    change (smulGraphRealizationMap G 1 x : V →₀ ℝ) = x.1
    rw [smulGraphRealizationMap_val]
    have h1 : ((1 : Γ) • · : V → V) = id := funext (one_smul (M := Γ))
    rw [h1, Finsupp.mapDomain_id]
  mul_smul γ₁ γ₂ x := by
    apply Subtype.ext
    change (smulGraphRealizationMap G (γ₁ * γ₂) x : V →₀ ℝ) =
      (smulGraphRealizationMap G γ₁ (smulGraphRealizationMap G γ₂ x) : V →₀ ℝ)
    rw [smulGraphRealizationMap_val, smulGraphRealizationMap_val, smulGraphRealizationMap_val]
    have hm : ((γ₁ * γ₂) • · : V → V) = (γ₁ • ·) ∘ (γ₂ • ·) :=
      funext fun v ↦ mul_smul γ₁ γ₂ v
    rw [hm, Finsupp.mapDomain_comp]

/-- Every element `γ : Γ` acts continuously on `Realization (graphComplex G)`. -/
noncomputable instance instContinuousConstSMulRealizationGraphComplex
    {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [IsGraphAction Γ G] :
    ContinuousConstSMul Γ (Realization (graphComplex G)) where
  continuous_const_smul γ :=
    show Continuous (smulGraphRealizationMap G γ) from (smulGraphRealizationMap G γ).continuous

@[simp]
theorem smul_realization_graphComplex_val {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [IsGraphAction Γ G]
    (γ : Γ) (x : Realization (graphComplex G)) :
    ((γ • x : Realization (graphComplex G)) : V →₀ ℝ) = Finsupp.mapDomain (γ • ·) x.1 :=
  smulGraphRealizationMap_val G γ x

@[simp]
theorem smul_vertex_graphComplex {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [IsGraphAction Γ G] (γ : Γ) (v : V) :
    γ • vertex (graphComplex G) v = vertex (graphComplex G) (γ • v) := by
  apply Subtype.ext
  rw [smul_realization_graphComplex_val, vertex_val, Finsupp.mapDomain_single, vertex_val]

/-- Support of `γ • x` in `Realization (graphComplex G)` equals the `γ`-image of `x.1.support`. -/
theorem support_smul_realization_graphComplex {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (G : SimpleGraph V) [IsGraphAction Γ G] [DecidableEq V]
    (γ : Γ) (x : Realization (graphComplex G)) :
    (γ • x : Realization (graphComplex G)).1.support = x.1.support.image (γ • ·) := by
  rw [smul_realization_graphComplex_val]
  exact Finsupp.support_mapDomain_of_nonneg (fun i ↦ Realization.nonneg (graphComplex G) x i) _

/-- Simplicial isomorphism between graph complexes induced by a graph isomorphism `G ≃g H`. -/
@[expose] def Iso.graphComplexMap {V₁ V₂ : Type*} [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) :
    PreAbstractSimplicialComplex.SimplicialMap
      (graphComplex G₁).toPreAbstractSimplicialComplex
      (graphComplex G₂).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    intro σ hσ
    rcases mem_graphComplex_iff.1 hσ with ⟨hne, hcliq, hcard⟩
    refine mem_graphComplex_iff.2 ⟨hne.image _, ?_, Finset.card_image_le.trans hcard⟩
    intro x hx y hy hxy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨b, hb, rfl⟩
    exact f.map_adj_iff.2 (hcliq (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
      fun h ↦ hxy (congrArg f h))

@[simp]
theorem Iso.graphComplexMap_apply {V₁ V₂ : Type*} [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) (v : V₁) :
    Iso.graphComplexMap f v = f v := rfl

/-- Homeomorphism between geometric realizations `Realization (graphComplex G₁) ≃ₜ Realization`
`(graphComplex G₂)` induced by a graph isomorphism `G₁ ≃g G₂`. -/
noncomputable def Iso.realizationHomeomorph {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) :
    Realization (graphComplex G₁) ≃ₜ Realization (graphComplex G₂) :=
  let _ : DecidableEq V₁ := Classical.typeDecidableEq V₁
  let _ : DecidableEq V₂ := Classical.typeDecidableEq V₂
  PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (Iso.graphComplexMap f) (Iso.graphComplexMap f.symm)
    (by apply DFunLike.ext; intro v; simp)
    (by apply DFunLike.ext; intro v; simp)

/-- Every vertex of a locally finite graph `G` has finite closed star in `graphComplex G`. -/
theorem finite_closedStar_graphComplex {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hG : G.LocallyFinite) (v : V) :
    (PreAbstractSimplicialComplex.closedStar
      (graphComplex G).toPreAbstractSimplicialComplex {v}).faces.Finite := by
  let N : Finset V := insert v (G.neighborFinset v)
  refine N.powerset.finite_toSet.subset fun ρ hρ ↦ ?_
  have hρ' := PreAbstractSimplicialComplex.mem_closedStar.1 hρ
  rcases mem_graphComplex_iff.1 hρ'.2 with ⟨_, hcliq, _⟩
  simp only [Finset.mem_coe, Finset.mem_powerset]
  intro w hw
  by_cases hwv : w = v
  · subst hwv
    exact Finset.mem_insert_self w _
  · refine Finset.mem_insert_of_mem ((mem_neighborFinset G v w).2 ?_)
    exact hcliq (Finset.mem_coe.2 (Finset.mem_union_right ρ (Finset.mem_singleton_self v)))
      (Finset.mem_coe.2 (Finset.mem_union_left {v} hw)) (Ne.symm hwv)

/-- The geometric realization `Realization (graphComplex G)` of any locally finite simple graph
`G` is locally compact (and Hausdorff). -/
theorem locallyCompactSpace_realization_graphComplex {V : Type*} (G : SimpleGraph V)
    (hG : G.LocallyFinite) : LocallyCompactSpace (Realization (graphComplex G)) := by
  classical
  exact (graphComplex G).locallyCompactSpace_realization_of_finite_vertex_stars
    (finite_closedStar_graphComplex G hG)

/-- If a discrete group `Γ` acts properly discontinuously on `Realization (graphComplex G)`,
every vertex stabilizer is finite. -/
theorem finite_stabilizer_vertex_of_properlyDiscontinuousSMul_graphComplex
    {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V) [IsGraphAction Γ G]
    (hpd : ProperlyDiscontinuousSMul Γ (Realization (graphComplex G))) (v : V) :
    (MulAction.stabilizer Γ v : Set Γ).Finite := by
  have hfin := hpd.finite_disjoint_inter_image (K := {vertex (graphComplex G) v})
    (L := {vertex (graphComplex G) v}) isCompact_singleton isCompact_singleton
  refine hfin.subset fun γ hγ ↦ ?_
  refine ⟨vertex (graphComplex G) v,
    ⟨vertex (graphComplex G) v, Set.mem_singleton _, ?_⟩, Set.mem_singleton _⟩
  dsimp only
  rw [smul_vertex_graphComplex, MulAction.mem_stabilizer_iff.1 hγ]

/-- If a subgroup `H ≤ Γ` acts properly discontinuously on the product of graph realizations
`Realization (graphComplex G₁) × Realization (graphComplex G₂)`, then `H ∩ stabilizer Γ (v₁, v₂)`
is finite for every vertex pair `(v₁, v₂)`. -/
theorem finite_stabilizer_prod_vertex_of_properlyDiscontinuousSMul_graphComplex
    {Γ V₁ V₂ : Type*} [Group Γ] [MulAction Γ V₁] [MulAction Γ V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [IsGraphAction Γ G₁] [IsGraphAction Γ G₂]
    {H : Subgroup Γ}
    (hpd : ProperlyDiscontinuousSMul H
      (Realization (graphComplex G₁) × Realization (graphComplex G₂)))
    (v₁ : V₁) (v₂ : V₂) :
    ((H ⊓ MulAction.stabilizer Γ (v₁, v₂) : Subgroup Γ) : Set Γ).Finite := by
  let x₀ : Realization (graphComplex G₁) × Realization (graphComplex G₂) :=
    (vertex (graphComplex G₁) v₁, vertex (graphComplex G₂) v₂)
  have hfin := (Subgroup.properlyDiscontinuousSMul_iff H).1 hpd
    isCompact_singleton isCompact_singleton (K := {x₀}) (L := {x₀})
  refine hfin.subset fun γ ⟨hγH, hγstab⟩ ↦ ⟨hγH, ?_⟩
  refine ⟨x₀, ⟨x₀, Set.mem_singleton x₀, ?_⟩, Set.mem_singleton x₀⟩
  change (γ • x₀.1, γ • x₀.2) = x₀
  have h1 : γ • v₁ = v₁ := congrArg Prod.fst (MulAction.mem_stabilizer_iff.1 hγstab)
  have h2 : γ • v₂ = v₂ := congrArg Prod.snd (MulAction.mem_stabilizer_iff.1 hγstab)
  simp [x₀, smul_vertex_graphComplex, h1, h2]

/-- Reindexing a graph action along a group homomorphism preserves adjacency. -/
theorem isGraphAction_compHom {Γ Δ V : Type*} [Group Γ] [Group Δ] [MulAction Δ V]
    (G : SimpleGraph V) [hG : IsGraphAction Δ G] (f : Γ →* Δ) :
    @IsGraphAction Γ V _ (MulAction.compHom V f) G :=
  @IsGraphAction.mk Γ V _ (MulAction.compHom V f) G fun γ _ _ huv ↦ hG.adj_smul (f γ) huv

private lemma finite_smul_eq_of_finite_stabilizer
    {Γ α : Type*} [Group Γ] [MulAction Γ α] {H : Subgroup Γ} {u : α}
    (hfin : ((H ⊓ MulAction.stabilizer Γ u : Subgroup Γ) : Set Γ).Finite) (t : α) :
    {γ : Γ | γ ∈ H ∧ γ • u = t}.Finite := by
  by_cases hne : ({γ : Γ | γ ∈ H ∧ γ • u = t} : Set Γ).Nonempty
  · rcases hne with ⟨γ₀, hγ₀H, hγ₀u⟩
    refine Set.Finite.of_finite_image (f := fun γ ↦ γ₀⁻¹ * γ) (hfin.subset ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
    rintro _ ⟨γ, ⟨hγH, hγu⟩, rfl⟩
    refine ⟨H.mul_mem (H.inv_mem hγ₀H) hγH, ?_⟩
    change γ₀⁻¹ * γ ∈ MulAction.stabilizer Γ u
    rw [MulAction.mem_stabilizer_iff, mul_smul, hγu, ← hγ₀u, inv_smul_smul]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.finite_empty

private lemma smul_mem_insert_neighborSet_of_openStar
    {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V) [IsGraphAction Γ G]
    {u w : V} {x : Realization (graphComplex G)} {γ : Γ}
    (hx : x ∈ (graphComplex G).openStarRealization u)
    (hγx : γ • x ∈ (graphComplex G).openStarRealization w) :
    γ • u ∈ insert w (G.neighborSet w) := by
  classical
  have hu : u ∈ x.1.support := ((graphComplex G).mem_openStarRealization_iff_mem_support).1 hx
  have hγu : γ • u ∈ (γ • x).1.support := by
    rw [support_smul_realization_graphComplex]
    exact Finset.mem_image_of_mem _ hu
  have hw : w ∈ (γ • x).1.support :=
    ((graphComplex G).mem_openStarRealization_iff_mem_support).1 hγx
  rcases mem_graphComplex_iff.1 (support_mem (graphComplex G) (γ • x)) with ⟨_, hcliq, _⟩
  by_cases heq : γ • u = w
  · rw [heq]; exact Set.mem_insert w _
  · exact Set.mem_insert_of_mem w (hcliq hw hγu (Ne.symm heq))

/-- Along any reachability path in a locally finite graph with a graph action, finiteness of
`H ∩ stabilizer Γ u` propagates to `H ∩ stabilizer Γ v`. -/
theorem finite_stabilizer_of_reachable_of_graphAction
    {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V) (hG : G.LocallyFinite)
    [hact : IsGraphAction Γ G] (H : Subgroup Γ) {u v : V} (hr : G.Reachable u v) :
    ((H ⊓ MulAction.stabilizer Γ u : Subgroup Γ) : Set Γ).Finite ↔
      ((H ⊓ MulAction.stabilizer Γ v : Subgroup Γ) : Set Γ).Finite := by
  suffices hstep : ∀ {a b : V}, G.Adj a b →
      ((H ⊓ MulAction.stabilizer Γ a : Subgroup Γ) : Set Γ).Finite →
      ((H ⊓ MulAction.stabilizer Γ b : Subgroup Γ) : Set Γ).Finite by
    obtain ⟨w⟩ := hr
    constructor
    · intro hu
      induction w with
      | nil => exact hu
      | cons h _ ih => exact ih (hstep h hu)
    · intro hv
      induction w with
      | nil => exact hv
      | cons h _ ih => exact hstep h.symm (ih hv)
  intro a b hab ha
  let S : Subgroup Γ := H ⊓ MulAction.stabilizer Γ b
  let _ : Finite (G.neighborSet b) := Fintype.finite (hG b)
  have hsub : (S : Set Γ) ⊆ ⋃ y : G.neighborSet b, {γ : Γ | γ ∈ H ∧ γ • a = y.1} := by
    intro γ hγ
    refine Set.mem_iUnion.2 ⟨⟨γ • a, ?_⟩, hγ.1, rfl⟩
    change G.Adj b (γ • a)
    have hγb : γ • b = b := MulAction.mem_stabilizer_iff.1 hγ.2
    simpa only [hγb] using hact.adj_smul γ hab.symm
  exact (Set.finite_iUnion fun y : G.neighborSet b ↦
    finite_smul_eq_of_finite_stabilizer ha y.1).subset hsub

/-- Product version of `finite_stabilizer_of_reachable_of_graphAction`: along reachability paths
in two locally finite graphs with graph actions, finiteness of `H ∩ stabilizer Γ (u₁, u₂)`
propagates to `H ∩ stabilizer Γ (v₁, v₂)`. -/
theorem finite_stabilizer_prod_of_reachable_of_graphAction
    {Γ V₁ V₂ : Type*} [Group Γ] [MulAction Γ V₁] [MulAction Γ V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (hG₁ : G₁.LocallyFinite) (hG₂ : G₂.LocallyFinite)
    [IsGraphAction Γ G₁] [IsGraphAction Γ G₂] (H : Subgroup Γ)
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} (hr₁ : G₁.Reachable u₁ v₁) (hr₂ : G₂.Reachable u₂ v₂) :
    ((H ⊓ MulAction.stabilizer Γ (u₁, u₂) : Subgroup Γ) : Set Γ).Finite ↔
      ((H ⊓ MulAction.stabilizer Γ (v₁, v₂) : Subgroup Γ) : Set Γ).Finite := by
  have hstab₁ (x₁ : V₁) (x₂ : V₂) :
      ((H ⊓ MulAction.stabilizer Γ x₂) ⊓ MulAction.stabilizer Γ x₁ : Subgroup Γ) =
        H ⊓ MulAction.stabilizer Γ (x₁, x₂) := by
    ext γ
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]
    tauto
  have hstab₂ (x₁ : V₁) (x₂ : V₂) :
      ((H ⊓ MulAction.stabilizer Γ x₁) ⊓ MulAction.stabilizer Γ x₂ : Subgroup Γ) =
        H ⊓ MulAction.stabilizer Γ (x₁, x₂) := by
    ext γ
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]
    tauto
  have h1 := finite_stabilizer_of_reachable_of_graphAction G₁ hG₁
    (H ⊓ MulAction.stabilizer Γ u₂) hr₁
  have h2 := finite_stabilizer_of_reachable_of_graphAction G₂ hG₂
    (H ⊓ MulAction.stabilizer Γ v₁) hr₂
  rw [hstab₁ u₁ u₂, hstab₁ v₁ u₂] at h1
  rw [hstab₂ v₁ u₂, hstab₂ v₁ v₂] at h2
  exact h1.trans h2

/-- A subgroup `H ≤ Γ` acts properly discontinuously on `Realization (graphComplex G)` for a
connected locally finite graph `G` with a graph action iff a single vertex stabilizer
`H ∩ stabilizer Γ v` is finite. -/
theorem properlyDiscontinuousSMul_graphComplex_iff_finite_stabilizer
    {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V) (hG : G.LocallyFinite)
    (hc : G.Preconnected) [IsGraphAction Γ G] (H : Subgroup Γ) (v : V) :
    ProperlyDiscontinuousSMul H (Realization (graphComplex G)) ↔
      ((H ⊓ MulAction.stabilizer Γ v : Subgroup Γ) : Set Γ).Finite := by
  rw [Subgroup.properlyDiscontinuousSMul_iff H]
  constructor
  · intro hpd
    let x₀ : Realization (graphComplex G) := vertex (graphComplex G) v
    have hfin := hpd isCompact_singleton isCompact_singleton (K := {x₀}) (L := {x₀})
    refine hfin.subset fun γ ⟨hγH, hγstab⟩ ↦ ⟨hγH, ?_⟩
    refine ⟨x₀, ⟨x₀, Set.mem_singleton x₀, ?_⟩, Set.mem_singleton x₀⟩
    change γ • x₀ = x₀
    rw [smul_vertex_graphComplex, MulAction.mem_stabilizer_iff.1 hγstab]
  · intro hfin K L hK hL
    have hfin_u : ∀ u : V, ((H ⊓ MulAction.stabilizer Γ u : Subgroup Γ) : Set Γ).Finite :=
      fun u ↦ (finite_stabilizer_of_reachable_of_graphAction G hG H (hc u v)).2 hfin
    obtain ⟨I, hKI⟩ := hK.elim_finite_subcover (graphComplex G).openStarRealization
      (graphComplex G).isOpen_openStarRealization fun x _ ↦
        Set.mem_iUnion.2 ((graphComplex G).exists_mem_openStarRealization x)
    obtain ⟨J, hLJ⟩ := hL.elim_finite_subcover (graphComplex G).openStarRealization
      (graphComplex G).isOpen_openStarRealization fun y _ ↦
        Set.mem_iUnion.2 ((graphComplex G).exists_mem_openStarRealization y)
    have hcover : {γ : Γ | γ ∈ H ∧ (γ • K ∩ L).Nonempty} ⊆
        ⋃ u ∈ I, ⋃ w ∈ J, ⋃ t ∈ insert w (G.neighborSet w), {γ : Γ | γ ∈ H ∧ γ • u = t} := by
      rintro γ ⟨hγH, y, ⟨x, hxK, hxy⟩, hyL⟩
      rcases Set.mem_iUnion₂.1 (hKI hxK) with ⟨u, huI, hxu⟩
      rcases Set.mem_iUnion₂.1 (hLJ hyL) with ⟨w, hwJ, hyw⟩
      have hγx :
          (γ • x : Realization (graphComplex G)) ∈ (graphComplex G).openStarRealization w := by
        simpa [Set.mem_smul_set, hxy] using hyw
      have hmem := smul_mem_insert_neighborSet_of_openStar G hxu hγx
      exact Set.mem_iUnion₂.2 ⟨u, huI, Set.mem_iUnion₂.2 ⟨w, hwJ,
        Set.mem_iUnion₂.2 ⟨γ • u, hmem, hγH, rfl⟩⟩⟩
    refine ((I.finite_toSet).biUnion fun u _ ↦ (J.finite_toSet).biUnion fun w _ ↦ ?_).subset
      hcover
    have hNw : (insert w (G.neighborSet w)).Finite := Set.Finite.insert w (Fintype.finite (hG w))
    exact hNw.biUnion fun t _ ↦ finite_smul_eq_of_finite_stabilizer (hfin_u u) t

/-- Under the discrete topology on `H ≤ Γ`, `H` acts properly (`ProperSMul`) on
`Realization (graphComplex G)` for a connected locally finite graph `G` with a graph action
iff a single vertex stabilizer `H ∩ stabilizer Γ v` is finite. -/
theorem properSMul_graphComplex_iff_finite_stabilizer
    {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V) (hG : G.LocallyFinite)
    (hc : G.Preconnected) [IsGraphAction Γ G] (H : Subgroup Γ) [TopologicalSpace H]
    [DiscreteTopology H] (v : V) :
    ProperSMul H (Realization (graphComplex G)) ↔
      ((H ⊓ MulAction.stabilizer Γ v : Subgroup Γ) : Set Γ).Finite := by
  have _ : LocallyCompactSpace (Realization (graphComplex G)) :=
    locallyCompactSpace_realization_graphComplex G hG
  have _ : ContinuousConstSMul H (Realization (graphComplex G)) :=
    ⟨fun γ ↦ continuous_const_smul (γ : Γ)⟩
  have _ : CompactlyCoherentSpace (Realization (graphComplex G) × Realization (graphComplex G)) :=
    CompactlyCoherentSpace.of_weaklyLocallyCompactSpace
      (X := Realization (graphComplex G) × Realization (graphComplex G))
  exact (properlyDiscontinuousSMul_iff_properSMul (G := H)
    (X := Realization (graphComplex G))).symm.trans
    (properlyDiscontinuousSMul_graphComplex_iff_finite_stabilizer G hG hc H v)

/-- A subgroup `H ≤ Γ` acts properly discontinuously on the product of graph realizations
`Realization (graphComplex G₁) × Realization (graphComplex G₂)` for connected locally finite
graphs `G₁, G₂` with graph actions iff a single vertex-pair stabilizer
`H ∩ stabilizer Γ (v₁, v₂)` is finite. -/
theorem properlyDiscontinuousSMul_prod_graphComplex_iff_finite_stabilizer
    {Γ V₁ V₂ : Type*} [Group Γ] [MulAction Γ V₁] [MulAction Γ V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (hG₁ : G₁.LocallyFinite) (hG₂ : G₂.LocallyFinite)
    (hc₁ : G₁.Preconnected) (hc₂ : G₂.Preconnected)
    [IsGraphAction Γ G₁] [IsGraphAction Γ G₂]
    (H : Subgroup Γ) (v₁ : V₁) (v₂ : V₂) :
    ProperlyDiscontinuousSMul H
      (Realization (graphComplex G₁) × Realization (graphComplex G₂)) ↔
      ((H ⊓ MulAction.stabilizer Γ (v₁, v₂) : Subgroup Γ) : Set Γ).Finite := by
  constructor
  · intro hpd
    exact finite_stabilizer_prod_vertex_of_properlyDiscontinuousSMul_graphComplex G₁ G₂ hpd v₁ v₂
  · intro hfin
    rw [Subgroup.properlyDiscontinuousSMul_iff H]
    intro K L hK hL
    have hfin_u : ∀ u : V₁ × V₂,
        ((H ⊓ MulAction.stabilizer Γ u : Subgroup Γ) : Set Γ).Finite := fun u ↦
      (finite_stabilizer_prod_of_reachable_of_graphAction G₁ G₂ hG₁ hG₂ H
        (hc₁ u.1 v₁) (hc₂ u.2 v₂)).2 hfin
    let U : V₁ × V₂ → Set (Realization (graphComplex G₁) × Realization (graphComplex G₂)) :=
      fun p ↦
        (graphComplex G₁).openStarRealization p.1 ×ˢ (graphComplex G₂).openStarRealization p.2
    have hU_open : ∀ p, IsOpen (U p) := fun p ↦
      ((graphComplex G₁).isOpen_openStarRealization p.1).prod
        ((graphComplex G₂).isOpen_openStarRealization p.2)
    have hU_cov : ∀ x : Realization (graphComplex G₁) × Realization (graphComplex G₂),
        x ∈ ⋃ p : V₁ × V₂, U p := fun ⟨x₁, x₂⟩ ↦ by
      obtain ⟨p₁, hp₁⟩ := (graphComplex G₁).exists_mem_openStarRealization x₁
      obtain ⟨p₂, hp₂⟩ := (graphComplex G₂).exists_mem_openStarRealization x₂
      exact Set.mem_iUnion.2 ⟨(p₁, p₂), hp₁, hp₂⟩
    obtain ⟨I, hKI⟩ := hK.elim_finite_subcover U hU_open fun x _ ↦ hU_cov x
    obtain ⟨J, hLJ⟩ := hL.elim_finite_subcover U hU_open fun y _ ↦ hU_cov y
    let N : V₁ × V₂ → Set (V₁ × V₂) :=
      fun w ↦ insert w.1 (G₁.neighborSet w.1) ×ˢ insert w.2 (G₂.neighborSet w.2)
    have hcover : {γ : Γ | γ ∈ H ∧ (γ • K ∩ L).Nonempty} ⊆
        ⋃ u ∈ I, ⋃ w ∈ J, ⋃ t ∈ N w, {γ : Γ | γ ∈ H ∧ γ • u = t} := by
      rintro γ ⟨hγH, y, ⟨x, hxK, hxy⟩, hyL⟩
      rcases Set.mem_iUnion₂.1 (hKI hxK) with ⟨u, huI, hxu₁, hxu₂⟩
      rcases Set.mem_iUnion₂.1 (hLJ hyL) with ⟨w, hwJ, hyw₁, hyw₂⟩
      have hxy₁ : γ • x.1 = y.1 := congrArg Prod.fst hxy
      have hxy₂ : γ • x.2 = y.2 := congrArg Prod.snd hxy
      have hmem₁ := smul_mem_insert_neighborSet_of_openStar G₁ hxu₁ (hxy₁ ▸ hyw₁)
      have hmem₂ := smul_mem_insert_neighborSet_of_openStar G₂ hxu₂ (hxy₂ ▸ hyw₂)
      exact Set.mem_iUnion₂.2 ⟨u, huI, Set.mem_iUnion₂.2 ⟨w, hwJ,
        Set.mem_iUnion₂.2 ⟨γ • u, ⟨hmem₁, hmem₂⟩, hγH, rfl⟩⟩⟩
    refine ((I.finite_toSet).biUnion fun u _ ↦ (J.finite_toSet).biUnion fun w _ ↦ ?_).subset
      hcover
    have hNw : (N w).Finite :=
      (Set.Finite.insert w.1 (Fintype.finite (hG₁ w.1))).prod
        (Set.Finite.insert w.2 (Fintype.finite (hG₂ w.2)))
    exact hNw.biUnion fun t _ ↦ finite_smul_eq_of_finite_stabilizer (hfin_u u) t

/-- Under the discrete topology on `H ≤ Γ`, `H` acts properly (`ProperSMul`) on the product
`Realization (graphComplex G₁) × Realization (graphComplex G₂)` for connected locally finite
graphs `G₁, G₂` with graph actions iff a single vertex-pair stabilizer
`H ∩ stabilizer Γ (v₁, v₂)` is finite. -/
theorem properSMul_prod_graphComplex_iff_finite_stabilizer
    {Γ V₁ V₂ : Type*} [Group Γ] [MulAction Γ V₁] [MulAction Γ V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (hG₁ : G₁.LocallyFinite) (hG₂ : G₂.LocallyFinite)
    (hc₁ : G₁.Preconnected) (hc₂ : G₂.Preconnected)
    [IsGraphAction Γ G₁] [IsGraphAction Γ G₂]
    (H : Subgroup Γ) [TopologicalSpace H] [DiscreteTopology H] (v₁ : V₁) (v₂ : V₂) :
    ProperSMul H (Realization (graphComplex G₁) × Realization (graphComplex G₂)) ↔
      ((H ⊓ MulAction.stabilizer Γ (v₁, v₂) : Subgroup Γ) : Set Γ).Finite := by
  have _ : LocallyCompactSpace (Realization (graphComplex G₁)) :=
    locallyCompactSpace_realization_graphComplex G₁ hG₁
  have _ : LocallyCompactSpace (Realization (graphComplex G₂)) :=
    locallyCompactSpace_realization_graphComplex G₂ hG₂
  have _ : ContinuousConstSMul H (Realization (graphComplex G₁)) :=
    ⟨fun γ ↦ continuous_const_smul (γ : Γ)⟩
  have _ : ContinuousConstSMul H (Realization (graphComplex G₂)) :=
    ⟨fun γ ↦ continuous_const_smul (γ : Γ)⟩
  have _ : CompactlyCoherentSpace
      ((Realization (graphComplex G₁) × Realization (graphComplex G₂)) ×
        (Realization (graphComplex G₁) × Realization (graphComplex G₂))) :=
    CompactlyCoherentSpace.of_weaklyLocallyCompactSpace
      (X := (Realization (graphComplex G₁) × Realization (graphComplex G₂)) ×
        (Realization (graphComplex G₁) × Realization (graphComplex G₂)))
  exact (properlyDiscontinuousSMul_iff_properSMul (G := H)
    (X := Realization (graphComplex G₁) × Realization (graphComplex G₂))).symm.trans
    (properlyDiscontinuousSMul_prod_graphComplex_iff_finite_stabilizer G₁ G₂ hG₁ hG₂ hc₁ hc₂ H
      v₁ v₂)

end GraphRealization

end SimpleGraph

namespace BruhatTits

section TreeRealization

/-- `PGL(n, K)` acts as graph automorphisms on `vertexGraph π hπ`. -/
instance instIsGraphActionPGLVertexGraph {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K]
    {n : ℕ} (π : 𝒪) (hπ : IsUnit (algebraMap 𝒪 K π)) :
    SimpleGraph.IsGraphAction PGL(n, K)
      (vertexGraph (𝒪 := 𝒪) (K := K) (n := n) π hπ) where
  adj_smul γ _ _ h := (isAdjacent_pglSmul_iff π γ).2 h

/-- `PGL(2, ℚ_[p])` acts as graph automorphisms on the Bruhat–Tits tree `padicTree p`. -/
instance instIsGraphActionPGLPadicTree (p : ℕ) [Fact p.Prime] :
    SimpleGraph.IsGraphAction PGL(2, ℚ_[p]) (padicTree p) where
  adj_smul γ _ _ h := (isAdjacent_pglSmul_iff (p : ℤ_[p]) γ).2 h

/-- The geometric realization
`Realization (PaperLib.SimpleGraph.graphComplex (padicTree p))` is locally compact. -/
instance instLocallyCompactSpaceRealizationPadicTree (p : ℕ) [Fact p.Prime] :
    LocallyCompactSpace
      (AbstractSimplicialComplex.Realization
        (PaperLib.SimpleGraph.graphComplex (padicTree p))) :=
  SimpleGraph.locallyCompactSpace_realization_graphComplex (padicTree p) inferInstance

end TreeRealization

end BruhatTits

end
