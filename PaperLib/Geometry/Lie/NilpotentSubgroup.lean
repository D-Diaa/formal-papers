module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PaperLib.Geometry.Lie.BCHSeries
public import TauCeti.Geometry.Lie.Exponential.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Contractible
import PaperLib.Geometry.Lie.IntegralLeaf.IdealClosure
import PaperLib.Geometry.Lie.NilpotentBCH
import PaperLib.Geometry.Lie.NilpotentExponential
import PaperLib.Geometry.Lie.SecondTheorem
import TauCeti.Geometry.Lie.Subgroup.Embedded

/-!
# Global Exponential Homeomorphism and Subalgebra Integration in Nilpotent Lie Groups

This module proves under standard Lean axioms that on any finite-dimensional, Hausdorff,
boundaryless, simply connected real Lie group `G` with nilpotent Lie algebra `𝔤`:

1. **BCH closure of Lie subalgebras** (`PaperLib.LieAlgebra.bchTerm_mem_lieSubalgebra`,
   `PaperLib.LieAlgebra.bch_mem_lieSubalgebra`): every homogeneous Baker--Campbell--Hausdorff term
   `H_n(u, v)` and (when `L` is nilpotent) the global sum `LieAlgebra.bch u v` stay inside any
   Lie subalgebra containing `u` and `v`.
2. **Global exponential homeomorphism** (`PaperLib.LieGroup.nilpotent_lieExp_homeomorph`):
   `lieExp : LeftInvariantDerivation I G → G` is a homeomorphism satisfying
   `lieExp (LieAlgebra.bch u v) = lieExp u * lieExp v` for all `u, v`.
3. **Closed simply connected subalgebra integration**
   (`PaperLib.LieGroup.exists_closed_simplyConnected_subgroup_of_lieSubalgebra_nilpotent`):
   every Lie subalgebra `S` of `LeftInvariantDerivation I G` integrates to a closed, simply
   connected embedded Lie subgroup `K ≤ G` with `(K : Set G) = lieExp '' S` and Lie algebra
   isomorphic to `S` (Hilgert--Neeb 2012, Theorem 11.2.10).

## References

- J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, DOI: `10.1007/978-0-387-84794-8`, Theorem 11.2.10.
- L. J. Corwin and F. P. Greenleaf, *Representations of Nilpotent Lie Groups and Their
  Applications*, Cambridge University Press, 1990, Theorem 1.2.1.
- V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Springer, New York,
  1984, DOI: `10.1007/978-1-4612-1126-6`, Theorem 3.6.2.
-/

public section

noncomputable section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace PaperLib

namespace LieAlgebra

section BCHSubalgebra

private lemma bchBracketCoeff_mem_lieSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : LieSubalgebra ℝ L) {H : ℕ → L} (k r : ℕ) (hk : 1 ≤ k)
    (hH : ∀ j, 1 ≤ j → j ≤ r → H j ∈ S) :
    _root_.LieAlgebra.bchBracketCoeff H k r ∈ S := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [_root_.LieAlgebra.bchBracketCoeff_succ]
    refine sum_mem fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hHj : H j ∈ S := hH j hj.1 hj.2
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [_root_.LieAlgebra.bchBracketCoeff_zero]
      exact S.lie_mem hHj (S.smul_mem _ (hH (r - j + 1) (by omega) (by omega)))
    · exact S.lie_mem hHj (ih (r - j) hk_pos fun m hm1 hm2 ↦ hH m hm1 (by omega))

/-- Every homogeneous Baker--Campbell--Hausdorff Lie polynomial `bchTerm n u v` stays inside any
Lie subalgebra containing `u` and `v`. -/
theorem bchTerm_mem_lieSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : LieSubalgebra ℝ L) {u v : L} (hu : u ∈ S) (hv : v ∈ S) (n : ℕ) :
    _root_.LieAlgebra.bchTerm n u v ∈ S := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [_root_.LieAlgebra.bchTerm_zero]
    · simpa [_root_.LieAlgebra.bchTerm_one] using S.add_mem hu hv
    · rw [_root_.LieAlgebra.bchTerm_succ_succ]
      refine S.smul_mem _ (S.sub_mem (S.smul_mem _ ?_) (sum_mem fun j hj ↦ S.smul_mem _ ?_))
      · have had_mem : ∀ k : ℕ, ((_root_.LieAlgebra.ad ℝ L v) ^ k) u ∈ S := fun k ↦ by
          induction k with
          | zero => simpa using hu
          | succ k ihk =>
            rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
            exact S.lie_mem hv ihk
        exact had_mem (m + 1)
      · exact bchBracketCoeff_mem_lieSubalgebra S j (m + 1) (Finset.mem_Icc.mp hj).1
          fun k _ hk2 ↦ ih k (by omega)

/-- On any nilpotent topological real Lie algebra `L`, the global Baker--Campbell--Hausdorff sum
`bch u v` stays inside every Lie subalgebra containing `u` and `v`. -/
theorem bch_mem_lieSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [LieRing.IsNilpotent L]
    (S : LieSubalgebra ℝ L) {u v : L} (hu : u ∈ S) (hv : v ∈ S) :
    _root_.LieAlgebra.bch u v ∈ S := by
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ L L).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  rw [bch_eq_sum_of_lowerCentral_eq_bot hbot u v]
  exact sum_mem fun n _ ↦ bchTerm_mem_lieSubalgebra S hu hv n

end BCHSubalgebra

end LieAlgebra

namespace LieGroup

section NilpotentSubgroupIntegration

universe uE uH uG

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Global exponential homeomorphism on simply connected nilpotent real Lie groups**
(Corwin--Greenleaf 1990, Theorem 1.2.1; Varadarajan 1984, Theorem 3.6.2):
for any finite-dimensional, Hausdorff, boundaryless, simply connected real Lie group `G` whose
Lie algebra `LeftInvariantDerivation I G` is nilpotent, `lieExp` is a homeomorphism
`LeftInvariantDerivation I G ≃ₜ G` satisfying `lieExp (bch u v) = lieExp u * lieExp v`. -/
theorem nilpotent_lieExp_homeomorph
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (G : Type uG) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)] :
    ∃ e : LeftInvariantDerivation I G ≃ₜ G,
      (∀ X, e X = lieExp (I := I) (G := G) X) ∧
      (∀ u v, lieExp (I := I) (G := G) (_root_.LieAlgebra.bch u v) =
        lieExp (I := I) (G := G) u * lieExp (I := I) (G := G) v) := by
  let L := LeftInvariantDerivation I G
  have hL_fin : FiniteDimensional ℝ L :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let d : ℕ := Module.finrank ℝ L
  let eL : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ L).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  obtain ⟨M, _, _, _, _, _, _, _, _, toFun, invFun, hleft, hright, hcont_to, hcont_inv,
      _, hbch, D, hD_exp, _⟩ := exists_bchLieGroup d eL
  obtain ⟨Φ, hΦ_lie, _⟩ :=
    LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (I := I) (G := G) (I' := 𝓡 d) (G' := M) D.toLieHom
  obtain ⟨Ψ, hΨ_lie, _⟩ :=
    LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (I := 𝓡 d) (G := M) (I' := I) (G' := G) D.symm.toLieHom
  have hΨΦ : Ψ.comp Φ = ContMDiffMonoidMorphism.id := by
    obtain ⟨u, _, hu⟩ := LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (I := I) (G := G) (I' := I) (G' := G) LieHom.id
    have h1 : Ψ.comp Φ = u := hu (Ψ.comp Φ) (by
      dsimp only; rw [lieMap_comp, hΨ_lie, hΦ_lie]; ext x; simp)
    have h2 : ContMDiffMonoidMorphism.id = u := hu ContMDiffMonoidMorphism.id (by
      dsimp only; rw [lieMap_id]; rfl)
    exact h1.trans h2.symm
  have hΦΨ : Φ.comp Ψ = ContMDiffMonoidMorphism.id := by
    obtain ⟨u, _, hu⟩ := LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (I := 𝓡 d) (G := M) (I' := 𝓡 d) (G' := M) LieHom.id
    have h1 : Φ.comp Ψ = u := hu (Φ.comp Ψ) (by
      dsimp only; rw [lieMap_comp, hΦ_lie, hΨ_lie]; ext x; simp)
    have h2 : ContMDiffMonoidMorphism.id = u := hu ContMDiffMonoidMorphism.id (by
      dsimp only; rw [lieMap_id]; rfl)
    exact h1.trans h2.symm
  have hΨ_Φ : ∀ g : G, Ψ (Φ g) = g := fun g ↦ by
    have h := congrArg (fun f : ContMDiffMonoidMorphism I I ∞ G G ↦ f g) hΨΦ
    simpa [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id] using h
  have hΦ_Ψ : ∀ m : M, Φ (Ψ m) = m := fun m ↦ by
    have h := congrArg (fun f : ContMDiffMonoidMorphism (𝓡 d) (𝓡 d) ∞ M M ↦ f m) hΦΨ
    simpa [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id] using h
  have hΦ_exp : ∀ X : L, Φ (lieExp (I := I) X) = toFun X := fun X ↦ by
    rw [map_lieExp, hΦ_lie]
    exact hD_exp X
  have hΨ_to : ∀ X : L, Ψ (toFun X) = lieExp (I := I) X := fun X ↦ by
    rw [← hΦ_exp X, hΨ_Φ]
  let e : L ≃ₜ G :=
    { toFun := fun X ↦ lieExp (I := I) X
      invFun := fun g ↦ invFun (Φ g)
      left_inv := fun X ↦ by dsimp only; rw [hΦ_exp, hleft]
      right_inv := fun g ↦ by dsimp only; rw [← hΨ_to, hright, hΨ_Φ]
      continuous_toFun := by
        have heq : (fun X : L ↦ lieExp (I := I) X) = fun X ↦ Ψ (toFun X) := funext fun X ↦
          (hΨ_to X).symm
        rw [heq]
        exact Ψ.contMDiff_toFun.continuous.comp hcont_to
      continuous_invFun := hcont_inv.comp Φ.contMDiff_toFun.continuous }
  refine ⟨e, fun _ ↦ rfl, fun u v ↦ ?_⟩
  rw [← hΨ_to, hbch, map_mul Ψ, hΨ_to, hΨ_to]

private theorem simplyConnectedSpace_submodule {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
    (W : Submodule ℝ V) : SimplyConnectedSpace W := by
  let _ : ContractibleSpace W :=
    ⟨⟨{ toFun := ContinuousMap.const _ ()
        invFun := ContinuousMap.const _ (0 : W)
        left_inv := ⟨{
          toFun := fun p ↦ (p.1 : ℝ) • p.2
          continuous_toFun :=
            (continuous_subtype_val.comp continuous_fst).smul continuous_snd
          map_zero_left := fun x ↦ by
            simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, Set.Icc.coe_zero,
              zero_smul]
          map_one_left := fun x ↦ by
            simp only [Set.Icc.coe_one, one_smul]
            rfl }⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩
  infer_instance

/-- **Closed simply connected integration of Lie subalgebras in nilpotent Lie groups**
(Hilgert--Neeb 2012, Theorem 11.2.10, p. 438):
in any finite-dimensional, Hausdorff, boundaryless, simply connected real Lie group `G` whose Lie
algebra `LeftInvariantDerivation I G` is nilpotent, every Lie subalgebra `S` integrates to a
closed, simply connected embedded Lie subgroup `K ≤ G` with `(K : Set G) = lieExp '' S` and Lie
algebra isomorphic to `S`. -/
theorem exists_closed_simplyConnected_subgroup_of_lieSubalgebra_nilpotent
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (G : Type uG) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    (S : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    ∃ (K : Subgroup G),
      IsClosed (K : Set G) ∧
      (K : Set G) = lieExp (I := I) '' (S : Set (LeftInvariantDerivation I G)) ∧
      ∃ (EK : Type uE) (_ : NormedAddCommGroup EK) (_ : NormedSpace ℝ EK)
        (_ : FiniteDimensional ℝ EK)
        (_ : ChartedSpace EK K) (_ : LieGroup 𝓘(ℝ, EK) ∞ K),
        SimplyConnectedSpace K ∧
        Nonempty (LeftInvariantDerivation 𝓘(ℝ, EK) K ≃ₗ⁅ℝ⁆ S) := by
  let L := LeftInvariantDerivation I G
  have hL_fin : FiniteDimensional ℝ L :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  obtain ⟨e, he_apply, hbch_exp⟩ := nilpotent_lieExp_homeomorph (I := I) G
  let K : Subgroup G :=
    { carrier := lieExp (I := I) '' (S : Set L)
      one_mem' := ⟨0, S.zero_mem, lieExp_zero⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨_root_.LieAlgebra.bch u v, LieAlgebra.bch_mem_lieSubalgebra S hu hv,
          hbch_exp u v⟩
      inv_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨-u, S.neg_mem hu, lieExp_neg (I := I) u⟩ }
  have hK_eq : (K : Set G) = lieExp (I := I) '' (S : Set L) := rfl
  have hK_preimage : (K : Set G) = e.symm ⁻¹' (S : Set L) := by
    ext g
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [Set.mem_preimage, ← he_apply X, e.symm_apply_apply]
      exact hX
    · intro hg
      refine ⟨e.symm g, hg, ?_⟩
      rw [← he_apply, e.apply_symm_apply]
  have hS_closed : IsClosed (S : Set L) := Submodule.isClosed_of_finiteDimensional S.toSubmodule
  have hK_closed : IsClosed (K : Set G) := by
    rw [hK_preimage]
    exact hS_closed.preimage e.symm.continuous
  let eKS : K ≃ₜ S.toSubmodule :=
    { toFun := fun g ↦ ⟨e.symm g.1, (Set.ext_iff.mp hK_preimage g.1).mp g.2⟩
      invFun := fun X ↦ ⟨e X.1, by rw [← SetLike.mem_coe, hK_eq, he_apply]; exact ⟨X.1, X.2, rfl⟩⟩
      left_inv := fun g ↦ Subtype.ext (e.apply_symm_apply g.1)
      right_inv := fun X ↦ Subtype.ext (e.symm_apply_apply X.1)
      continuous_toFun :=
        Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) fun X ↦ by
          rw [← SetLike.mem_coe, hK_eq, Function.comp_apply, he_apply]
          exact ⟨X.1, X.2, rfl⟩ }
  have hS_sc : SimplyConnectedSpace S.toSubmodule := simplyConnectedSpace_submodule S.toSubmodule
  have hK_sc : SimplyConnectedSpace K := eKS.toHomotopyEquiv.simplyConnectedSpace
  have hK_closure :
      Subgroup.closure (lieExp (I := I) '' (S : Set L)) = K := by
    rw [← hK_eq, Subgroup.closure_eq]
  have hK_lie : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K = S := by
    rw [← hK_closure]
    exact lieSubalgebraOfSubgroup_closure_lieExp_eq_of_isClosed (I := I) G S
      (hK_closure.symm ▸ hK_closed)
  let E' := ↥(TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let dK : TauCeti.Lie.EmbeddedLieSubgroupData I K E' :=
    TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK_closed
  let L_iso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  let EK_sub : Submodule ℝ E :=
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map L_iso.toLinearEquiv.toLinearMap
  let EK : Type uE := EK_sub
  let e_iso : E' ≃ₗᵢ[ℝ] EK :=
    { toFun := fun x ↦ ⟨L_iso x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨L_iso.symm y.1, by
        rcases y.2 with ⟨w, hw, hwy⟩
        exact (show L_iso.symm y.1 = w by rw [← hwy]; exact L_iso.symm_apply_apply w) ▸ hw⟩
      left_inv := fun x ↦ Subtype.ext (L_iso.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (L_iso.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (L_iso.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (L_iso.map_smul r x.1)
      norm_map' := fun x ↦ L_iso.norm_map x.1 }
  let d : TauCeti.Lie.EmbeddedLieSubgroupData I K EK :=
    embeddedLieSubgroupDataOfLinearIsometryEquiv dK e_iso
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let e_lieSub : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K ≃ₗ⁅ℝ⁆ S :=
    { toFun := fun x ↦ ⟨x.1, hK_lie ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hK_lie.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  let e_lie : LeftInvariantDerivation 𝓘(ℝ, EK) K ≃ₗ⁅ℝ⁆ S :=
    d.lieEquivLieSubalgebraOfSubgroup.trans e_lieSub
  exact ⟨K, hK_closed, hK_eq, EK, inferInstance, inferInstance, inferInstance,
    d.chartedSpace, d.lieGroup, hK_sc, ⟨e_lie⟩⟩

end NilpotentSubgroupIntegration

end LieGroup

end PaperLib
