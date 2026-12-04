module

public import PaperLib.Combinatorics.Polytope.Nestohedron.Polytope
public import PaperLib.Combinatorics.SimplePolytope.DelzantChop
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nestohedron Facet Irredundancy, Affine Dimensions, Delzant Unimodularity, and Flagness

This module establishes the structural geometry of Minkowski-sum nestohedra `nestohedron B` built
upon `PaperLib.Combinatorics.Polytope.Nestohedron.Polytope`: triangular sum surjectivity for
maximal nested sets, facet irredundancy and injectivity, exact affine dimensions of `nestohedron B`
and every facet `nestohedronFacet B S`, Delzant unimodularity in the canonical zero-sum root basis
`{e_v - e_r}`, and geometric flagness of graph-associahedra.

## Main definitions

- `PaperLib.Nestohedron.nestedRootIncidenceMatrix`: root-basis incidence matrix for a maximal
  nested set.
- `PaperLib.Nestohedron.nestohedronHyperplaneHPolytope`,
  `PaperLib.Nestohedron.nestohedronGeomIntNormal`,
  `PaperLib.Nestohedron.nestohedronGeomHPolytope`: hyperplane and coordinate-reduced H-polytope
  presentations of connected nestohedra.

## Main results

- `PaperLib.Nestohedron.exists_sum_eq_of_isMaximalNestedSet`: triangular surjectivity of
  subset-sum functionals for a maximal nested set over any `AddCommGroup`.
- `PaperLib.Nestohedron.exists_mem_nestohedronFacet_strict`,
  `PaperLib.Nestohedron.nestohedronFacet_injective`,
  `PaperLib.Nestohedron.finrank_direction_affineSpan_nestohedron_eq`,
  `PaperLib.Nestohedron.finrank_direction_affineSpan_nestohedronFacet_eq`: facet irredundancy,
  facet injectivity, and affine dimensions of nestohedra and their facets.
- `PaperLib.Nestohedron.isUnit_det_nestedRootIncidenceMatrix`,
  `PaperLib.Nestohedron.isDelzantInStdBasis_nestohedronGeomHPolytope`,
  `PaperLib.Nestohedron.tauCeti_isDelzant_nestohedronGeomHPolytope`: Delzant unimodularity in the
  canonical root basis `{e_v - e_r}` and bridge to `TauCeti.Toric.IsDelzant`.
- `PaperLib.Nestohedron.nonempty_iInter_nestohedronFacet_graphicalBuildingSet_iff_pairwise`,
  `PaperLib.Nestohedron.nestohedron_simplexBuildingSet_eq`,
  `PaperLib.Nestohedron.simplexBuildingSet_three_non_flag_facets`: geometric flagness of
  graph-associahedra and simplex realizations.

## References

- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106. DOI: 10.1093/imrn/rnn153.
- A. Zelevinsky, *Nested Complexes and their Polyhedral Realizations*, Pure Appl. Math. Q. 2
  (2006), no. 3, 655–671. DOI: 10.4310/pamq.2006.v2.n3.a3.
- V. M. Buchstaber and T. E. Panov, *Toric Topology*, Mathematical Surveys and Monographs,
  vol. 204, AMS, 2015. DOI: 10.1090/surv/204.
-/

public section

namespace PaperLib.Nestohedron

/-! ### 1. Triangular surjectivity, facet irredundancy, and affine dimensions -/

section IrredundancyAndDimension

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Triangular surjectivity over any `AddCommGroup G`: for any maximal nested set `N` of `B` and
prescribed subset sums `g : Finset V → G`, there exists `u : V → G` realizing `∑ v ∈ S, u v = g S`
for every `S ∈ N ∪ maxSubsetsOf B Finset.univ`. -/
theorem exists_sum_eq_of_isMaximalNestedSet {G : Type*} [AddCommGroup G]
    {B N : Finset (Finset V)} (hB : IsBuildingSet B) (hmax : IsMaximalNestedSet B N)
    (g : Finset V → G) :
    ∃ u : V → G, ∀ S ∈ N ∪ maxSubsetsOf B Finset.univ, ∑ v ∈ S, u v = g S := by
  classical
  have hcover : ∀ v : V, ∃ S ∈ N ∪ maxSubsetsOf B Finset.univ, v ∈ nestedResidual N S := by
    intro v
    have hv : v ∈ (N ∪ maxSubsetsOf B Finset.univ).biUnion (nestedResidual N) := by
      rw [biUnion_nestedResidual_eq_univ hB N]; exact Finset.mem_univ v
    exact Finset.mem_biUnion.mp hv
  let owner : V → Finset V := fun v ↦ (hcover v).choose
  have howner_mem : ∀ v : V, owner v ∈ N ∪ maxSubsetsOf B Finset.univ := fun v ↦
    (hcover v).choose_spec.1
  have howner_res : ∀ v : V, v ∈ nestedResidual N (owner v) := fun v ↦
    (hcover v).choose_spec.2
  have howner_eq : ∀ {S : Finset V}, S ∈ N ∪ maxSubsetsOf B Finset.univ →
      ∀ {v : V}, v ∈ nestedResidual N S → owner v = S := by
    intro S hS v hv
    by_contra hne
    exact Finset.disjoint_left.mp
      (hmax.isNestedSet.pairwiseDisjoint_nestedResidual hB (howner_mem v) hS hne)
      (howner_res v) hv
  let u : V → G := fun v ↦ g (owner v) - ∑ T ∈ maxProperSubsetsIn N (owner v), g T
  refine ⟨u, ?_⟩
  have hind : ∀ n : ℕ, ∀ S ∈ N ∪ maxSubsetsOf B Finset.univ, S.card ≤ n → ∑ v ∈ S, u v = g S := by
    intro n
    induction n with
    | zero =>
      intro S hS hcard
      have hSB : S ∈ B := by
        rcases Finset.mem_union.mp hS with hSN | hSM
        · exact hmax.isNestedSet.subset_buildingSet hSN
        · exact maxSubsetsOf_subset B Finset.univ hSM
      have hpos : 0 < S.card := Finset.card_pos.mpr (hB.nonempty_of_mem hSB)
      omega
    | succ n ih =>
      intro S hS hcard
      have hres_sum := sum_nestedResidual_eq_sub hmax.isNestedSet.pairwiseCompatible S u
      obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (hmax.card_nestedResidual_eq_one hB hS)
      have hv₀_mem : v₀ ∈ nestedResidual N S := hv₀ ▸ Finset.mem_singleton_self v₀
      have howner_v₀ : owner v₀ = S := howner_eq hS hv₀_mem
      have hsum_res : ∑ v ∈ nestedResidual N S, u v =
          g S - ∑ T ∈ maxProperSubsetsIn N S, g T := by
        rw [hv₀, Finset.sum_singleton]
        simp [u, howner_v₀]
      have hsum_ch : ∑ T ∈ maxProperSubsetsIn N S, ∑ v ∈ T, u v =
          ∑ T ∈ maxProperSubsetsIn N S, g T := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rcases mem_maxProperSubsetsIn_iff.mp hT with ⟨hTN, hTS, _⟩
        have hTcard : T.card ≤ n := Nat.le_of_lt_succ ((Finset.card_lt_card hTS).trans_le hcard)
        exact ih T (Finset.mem_union_left _ hTN) hTcard
      rw [hsum_res, hsum_ch] at hres_sum
      exact sub_left_inj.mp hres_sum.symm
  intro S hS
  exact hind S.card S hS le_rfl

/-- Facet irredundancy witness: for every `S ∈ B \ maxSubsetsOf B Finset.univ`, there exists a
point `y ∈ nestohedronFacet B S` satisfying strict inequality on every other facet
`T ∈ B \ maxSubsetsOf B Finset.univ` (`T ≠ S`). -/
theorem exists_mem_nestohedronFacet_strict {B : Finset (Finset V)} (hB : IsBuildingSet B)
    {S : Finset V} (hS : S ∈ B \ maxSubsetsOf B Finset.univ) :
    ∃ y ∈ nestohedronFacet B S,
      ∀ T ∈ B \ maxSubsetsOf B Finset.univ, T ≠ S →
        ((restrictBuildingSet B T).card : ℝ) < ∑ v ∈ T, y v := by
  obtain ⟨N, hmax, hsub⟩ := exists_isMaximalNestedSet_superset (isNestedSet_singleton_iff.mpr hS)
  have hSN : S ∈ N := hsub (Finset.mem_singleton_self S)
  obtain ⟨u, hu⟩ := exists_sum_eq_of_isMaximalNestedSet hB hmax
    (fun T ↦ if T ∈ N ∧ T ≠ S then (1 : ℝ) else 0)
  let M : ℝ := 1 + ∑ v : V, |u v|
  have hMpos : 0 < M := by
    have hnn : 0 ≤ ∑ v : V, |u v| := Finset.sum_nonneg fun v _ ↦ abs_nonneg (u v)
    linarith
  let δ : ℝ := 1 / (2 * M)
  have hδpos : 0 < δ := by positivity
  let y : V → ℝ := nestohedronVertex B N + δ • u
  have hy_sum : ∀ T : Finset V, ∑ v ∈ T, y v =
      ∑ v ∈ T, nestohedronVertex B N v + δ * ∑ v ∈ T, u v := fun T ↦ by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hyH : y ∈ nestohedronHyperplane B := by
    rw [mem_nestohedronHyperplane_iff]
    intro C hC
    rw [hy_sum C]
    have hCnotN : C ∉ N := fun hCN ↦ hmax.isNestedSet.notMem_maxSubsetsOf_univ hCN hC
    have huC : ∑ v ∈ C, u v = 0 := by
      have := hu C (Finset.mem_union_right _ hC)
      simpa [hCnotN] using this
    have hvC := mem_nestohedronHyperplane_iff.mp
      (mem_nestohedronHyperplane_of_mem_nestohedron hB (nestohedronVertex_mem hB hmax)) C hC
    rw [huC, hvC, mul_zero, add_zero]
  have hyS : ∑ v ∈ S, y v = ((restrictBuildingSet B S).card : ℝ) := by
    rw [hy_sum S]
    have huS : ∑ v ∈ S, u v = 0 := by
      have := hu S (Finset.mem_union_left _ hSN)
      simpa using this
    have hvS := (sum_nestohedronVertex_eq_iff hB hmax
      (Finset.mem_sdiff.mp hS).1).mpr (Finset.mem_union_left _ hSN)
    rw [huS, hvS, mul_zero, add_zero]
  have hy_strict : ∀ T ∈ B \ maxSubsetsOf B Finset.univ, T ≠ S →
      ((restrictBuildingSet B T).card : ℝ) < ∑ v ∈ T, y v := by
    intro T hT hTS
    rcases Finset.mem_sdiff.mp hT with ⟨hTB, hTnotmax⟩
    rw [hy_sum T]
    by_cases hTN : T ∈ N
    · have huT : ∑ v ∈ T, u v = 1 := by
        have := hu T (Finset.mem_union_left _ hTN)
        simpa [hTN, hTS] using this
      have hvT := (sum_nestohedronVertex_eq_iff hB hmax hTB).mpr (Finset.mem_union_left _ hTN)
      rw [huT, hvT, mul_one]
      linarith
    · have hTnotU : T ∉ N ∪ maxSubsetsOf B Finset.univ := by simp [hTN, hTnotmax]
      have hvT := sum_nestohedronVertex_ge_add_one_of_notMem hB hmax hTB hTnotU
      have habs : |∑ v ∈ T, u v| ≤ M := by
        calc
          |∑ v ∈ T, u v| ≤ ∑ v ∈ T, |u v| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v : V, |u v| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
                fun v _ _ ↦ abs_nonneg (u v)
          _ ≤ M := by linarith
      have hδu : -(1 / 2 : ℝ) ≤ δ * ∑ v ∈ T, u v := by
        have h1 : -M ≤ ∑ v ∈ T, u v := (abs_le.mp habs).1
        have h2 : δ * (-M) ≤ δ * ∑ v ∈ T, u v := mul_le_mul_of_nonneg_left h1 hδpos.le
        have h3 : δ * (-M) = -(1 / 2 : ℝ) := by dsimp [δ]; field_simp [hMpos.ne']
        linarith
      linarith
  have hyP : y ∈ nestohedron B := by
    rw [nestohedron_eq_hyperplane_inter_halfspaces hB]
    refine ⟨hyH, Set.mem_iInter.mpr fun T ↦ Set.mem_iInter.mpr fun hT ↦
      mem_nestohedronHalfspace_iff.mpr ?_⟩
    by_cases hTS : T = S
    · subst hTS; exact hyS.ge
    · exact (hy_strict T hT hTS).le
  exact ⟨y, mem_nestohedronFacet_iff.mpr ⟨hyP, hyS⟩, hy_strict⟩

/-- Distinct elements of `B \ maxSubsetsOf B Finset.univ` determine distinct facets. -/
theorem nestohedronFacet_injective {B : Finset (Finset V)} (hB : IsBuildingSet B) :
    Set.InjOn (nestohedronFacet B) (B \ maxSubsetsOf B Finset.univ : Set (Finset V)) := by
  intro S₁ h₁ S₂ h₂ heq
  by_contra hne
  have h₁' : S₁ ∈ B \ maxSubsetsOf B Finset.univ := Finset.mem_sdiff.mpr ⟨h₁.1, h₁.2⟩
  have h₂' : S₂ ∈ B \ maxSubsetsOf B Finset.univ := Finset.mem_sdiff.mpr ⟨h₂.1, h₂.2⟩
  obtain ⟨y, hy₁, hstrict⟩ := exists_mem_nestohedronFacet_strict hB h₁'
  have hy₂ : y ∈ nestohedronFacet B S₂ := heq ▸ hy₁
  have hlt := hstrict S₂ h₂' (Ne.symm hne)
  linarith [(mem_nestohedronFacet_iff.mp hy₂).2]

omit [Fintype V] in
private lemma exists_pos_step_preserve_halfspaces {B : Finset (Finset V)} {x₀ u : V → ℝ}
    {F : Finset (Finset V)}
    (hstrict : ∀ T ∈ F, ((restrictBuildingSet B T).card : ℝ) < ∑ v ∈ T, x₀ v) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ T ∈ F, ((restrictBuildingSet B T).card : ℝ) ≤ ∑ v ∈ T, (x₀ + ε • u) v := by
  let M : ℝ := 1 + ∑ v ∈ F.biUnion id, |u v|
  have hMpos : 0 < M := by
    have hnn : 0 ≤ ∑ v ∈ F.biUnion id, |u v| := Finset.sum_nonneg fun v _ ↦ abs_nonneg (u v)
    linarith
  by_cases hFne : F.Nonempty
  · let gap : Finset V → ℝ := fun T ↦ ∑ v ∈ T, x₀ v - ((restrictBuildingSet B T).card : ℝ)
    obtain ⟨T₀, hT₀F, hT₀min⟩ := Finset.exists_min_image F gap hFne
    have hgap_pos : 0 < gap T₀ := sub_pos.mpr (hstrict T₀ hT₀F)
    refine ⟨gap T₀ / M, div_pos hgap_pos hMpos, fun T hTF ↦ ?_⟩
    have hgapT : gap T₀ ≤ gap T := hT₀min T hTF
    have habs : |∑ v ∈ T, u v| ≤ M := by
      calc
        |∑ v ∈ T, u v| ≤ ∑ v ∈ T, |u v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ F.biUnion id, |u v| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem id hTF)
              fun v _ _ ↦ abs_nonneg (u v)
        _ ≤ M := by linarith
    have h1 : -M ≤ ∑ v ∈ T, u v := (abs_le.mp habs).1
    have h2 : (gap T₀ / M) * (-M) ≤ (gap T₀ / M) * ∑ v ∈ T, u v :=
      mul_le_mul_of_nonneg_left h1 (div_pos hgap_pos hMpos).le
    have h3 : (gap T₀ / M) * (-M) = -gap T₀ := by field_simp [hMpos.ne']
    have hsum : ∑ v ∈ T, (x₀ + (gap T₀ / M) • u) v =
        ∑ v ∈ T, x₀ v + (gap T₀ / M) * ∑ v ∈ T, u v := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]
    dsimp [gap] at hgapT
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    exact ⟨1, zero_lt_one, fun T hTF ↦ (Finset.notMem_empty T (hFne ▸ hTF)).elim⟩

/-- The affine dimension of `nestohedron B` is `|V| - (maxSubsetsOf B Finset.univ).card`. -/
theorem finrank_direction_affineSpan_nestohedron_eq {B : Finset (Finset V)}
    (hB : IsBuildingSet B) :
    Module.finrank ℝ (affineSpan ℝ (nestohedron B)).direction =
      Fintype.card V - (maxSubsetsOf B Finset.univ).card := by
  let H₀ : Submodule ℝ (V → ℝ) :=
    { carrier := {u | ∀ C ∈ maxSubsetsOf B Finset.univ, ∑ v ∈ C, u v = 0}
      add_mem' := fun hu hv C hC ↦ by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hu C hC, hv C hC, add_zero]
      zero_mem' := fun C _ ↦ by simp
      smul_mem' := fun a u hu C hC ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu C hC, mul_zero] }
  have hdir : (affineSpan ℝ (nestohedron B)).direction = H₀ := by
    refine le_antisymm ?_ ?_
    · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩ C hC
      have hxH := mem_nestohedronHyperplane_iff.mp
        (mem_nestohedronHyperplane_of_mem_nestohedron hB hx) C hC
      have hyH := mem_nestohedronHyperplane_iff.mp
        (mem_nestohedronHyperplane_of_mem_nestohedron hB hy) C hC
      simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_sub_distrib, hxH, hyH, sub_self]
    · intro u hu
      let x₀ := nestohedronBarycenter B
      have hx₀P : x₀ ∈ nestohedron B := nestohedronBarycenter_mem hB
      have hx₀H := mem_nestohedronHyperplane_iff.mp
        (mem_nestohedronHyperplane_of_mem_nestohedron hB hx₀P)
      obtain ⟨ε, hεpos, hεF⟩ := exists_pos_step_preserve_halfspaces (B := B) (x₀ := x₀) (u := u)
        (F := B \ maxSubsetsOf B Finset.univ)
        fun S hS ↦ card_restrictBuildingSet_lt_sum_nestohedronBarycenter hB hS
      have hyP : x₀ + ε • u ∈ nestohedron B := by
        rw [nestohedron_eq_hyperplane_inter_halfspaces hB]
        refine ⟨mem_nestohedronHyperplane_iff.mpr fun C hC ↦ ?_,
          Set.mem_iInter.mpr fun S ↦ Set.mem_iInter.mpr fun hS ↦
            mem_nestohedronHalfspace_iff.mpr (hεF S hS)⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx₀H C hC, hu C hC, mul_zero, add_zero]
      have hmem : ε • u ∈ (affineSpan ℝ (nestohedron B)).direction := by
        rw [direction_affineSpan]
        have heq : ε • u = (x₀ + ε • u) -ᵥ x₀ := by simp [vsub_eq_sub]
        rw [heq]
        exact vsub_mem_vectorSpan ℝ hyP hx₀P
      have hu_eq : u = ε⁻¹ • (ε • u) := by rw [inv_smul_smul₀ hεpos.ne']
      rw [hu_eq]
      exact Submodule.smul_mem _ _ hmem
  rw [hdir]
  obtain ⟨N, hmax, _⟩ := exists_isMaximalNestedSet_superset (isNestedSet_empty B)
  let L : H₀ →ₗ[ℝ] ({S // S ∈ N} → ℝ) :=
    { toFun := fun u S ↦ ∑ v ∈ S.1, u.1 v
      map_add' := fun u₁ u₂ ↦ by ext S; simp [Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by ext S; simp [Finset.mul_sum] }
  have hinj : Function.Injective L := by
    intro u₁ u₂ heq
    apply Subtype.ext
    refine hmax.eq_of_sum_eq hB fun S hS ↦ ?_
    rcases Finset.mem_union.mp hS with hSN | hSM
    · exact congrFun heq ⟨S, hSN⟩
    · rw [u₁.2 S hSM, u₂.2 S hSM]
  have hsurj : Function.Surjective L := by
    intro c
    obtain ⟨u, hu⟩ := exists_sum_eq_of_isMaximalNestedSet hB hmax
      (fun S ↦ if hS : S ∈ N then c ⟨S, hS⟩ else 0)
    have huH₀ : u ∈ H₀ := fun C hC ↦ by
      have hCnotN : C ∉ N := fun hCN ↦ hmax.isNestedSet.notMem_maxSubsetsOf_univ hCN hC
      simpa [hCnotN] using hu C (Finset.mem_union_right _ hC)
    refine ⟨⟨u, huH₀⟩, ?_⟩
    ext ⟨S, hSN⟩
    simpa [L, hSN] using hu S (Finset.mem_union_left _ hSN)
  have hequiv : H₀ ≃ₗ[ℝ] ({S // S ∈ N} → ℝ) := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  rw [hequiv.finrank_eq, Module.finrank_pi, Fintype.card_coe, hmax.card_eq hB]

/-- Every facet `nestohedronFacet B S` for `S ∈ B \ maxSubsetsOf B Finset.univ` has affine
dimension `|V| - (maxSubsetsOf B Finset.univ).card - 1`. -/
theorem finrank_direction_affineSpan_nestohedronFacet_eq {B : Finset (Finset V)}
    (hB : IsBuildingSet B) {S : Finset V} (hS : S ∈ B \ maxSubsetsOf B Finset.univ) :
    Module.finrank ℝ (affineSpan ℝ (nestohedronFacet B S)).direction =
      Fintype.card V - (maxSubsetsOf B Finset.univ).card - 1 := by
  let HS : Submodule ℝ (V → ℝ) :=
    { carrier := {u | (∀ C ∈ maxSubsetsOf B Finset.univ, ∑ v ∈ C, u v = 0) ∧ ∑ v ∈ S, u v = 0}
      add_mem' := fun hu hv ↦ ⟨fun C hC ↦ by
          simp only [Pi.add_apply, Finset.sum_add_distrib, hu.1 C hC, hv.1 C hC, add_zero],
        by simp only [Pi.add_apply, Finset.sum_add_distrib, hu.2, hv.2, add_zero]⟩
      zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
      smul_mem' := fun a u hu ↦ ⟨fun C hC ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.1 C hC, mul_zero],
        by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2, mul_zero]⟩ }
  have hdir : (affineSpan ℝ (nestohedronFacet B S)).direction = HS := by
    refine le_antisymm ?_ ?_
    · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rcases mem_nestohedronFacet_iff.mp hx with ⟨hxP, hxS⟩
      rcases mem_nestohedronFacet_iff.mp hy with ⟨hyP, hyS⟩
      refine ⟨fun C hC ↦ ?_, ?_⟩
      · have hxH := mem_nestohedronHyperplane_iff.mp
          (mem_nestohedronHyperplane_of_mem_nestohedron hB hxP) C hC
        have hyH := mem_nestohedronHyperplane_iff.mp
          (mem_nestohedronHyperplane_of_mem_nestohedron hB hyP) C hC
        simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_sub_distrib, hxH, hyH, sub_self]
      · simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_sub_distrib, hxS, hyS, sub_self]
    · intro u hu
      obtain ⟨y₀, hy₀, hstrict⟩ := exists_mem_nestohedronFacet_strict hB hS
      rcases mem_nestohedronFacet_iff.mp hy₀ with ⟨hy₀P, hy₀S⟩
      have hy₀H := mem_nestohedronHyperplane_iff.mp
        (mem_nestohedronHyperplane_of_mem_nestohedron hB hy₀P)
      obtain ⟨ε, hεpos, hεF'⟩ := exists_pos_step_preserve_halfspaces (B := B) (x₀ := y₀) (u := u)
        (F := (B \ maxSubsetsOf B Finset.univ).erase S)
        fun T hT ↦ hstrict T (Finset.mem_erase.mp hT).2 (Finset.mem_erase.mp hT).1
      have hyS : ∑ v ∈ S, (y₀ + ε • u) v = ((restrictBuildingSet B S).card : ℝ) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy₀S, hu.2, mul_zero, add_zero]
      have hyF : y₀ + ε • u ∈ nestohedronFacet B S := by
        refine mem_nestohedronFacet_iff.mpr ⟨?_, hyS⟩
        rw [nestohedron_eq_hyperplane_inter_halfspaces hB]
        refine ⟨mem_nestohedronHyperplane_iff.mpr fun C hC ↦ ?_,
          Set.mem_iInter.mpr fun T ↦ Set.mem_iInter.mpr fun hT ↦
            mem_nestohedronHalfspace_iff.mpr ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hy₀H C hC, hu.1 C hC, mul_zero, add_zero]
        · by_cases hTS : T = S
          · subst hTS; exact hyS.ge
          · exact hεF' T (Finset.mem_erase.mpr ⟨hTS, hT⟩)
      have hmem : ε • u ∈ (affineSpan ℝ (nestohedronFacet B S)).direction := by
        rw [direction_affineSpan]
        have heq : ε • u = (y₀ + ε • u) -ᵥ y₀ := by simp [vsub_eq_sub]
        rw [heq]
        exact vsub_mem_vectorSpan ℝ hyF hy₀
      have hu_eq : u = ε⁻¹ • (ε • u) := by rw [inv_smul_smul₀ hεpos.ne']
      rw [hu_eq]
      exact Submodule.smul_mem _ _ hmem
  rw [hdir]
  obtain ⟨N, hmax, hsub⟩ := exists_isMaximalNestedSet_superset (isNestedSet_singleton_iff.mpr hS)
  have hSN : S ∈ N := hsub (Finset.mem_singleton_self S)
  let L : HS →ₗ[ℝ] ({T // T ∈ N.erase S} → ℝ) :=
    { toFun := fun u T ↦ ∑ v ∈ T.1, u.1 v
      map_add' := fun u₁ u₂ ↦ by ext T; simp [Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by ext T; simp [Finset.mul_sum] }
  have hinj : Function.Injective L := by
    intro u₁ u₂ heq
    apply Subtype.ext
    refine hmax.eq_of_sum_eq hB fun T hT ↦ ?_
    rcases Finset.mem_union.mp hT with hTN | hTM
    · by_cases hTS : T = S
      · subst hTS; rw [u₁.2.2, u₂.2.2]
      · exact congrFun heq ⟨T, Finset.mem_erase.mpr ⟨hTS, hTN⟩⟩
    · rw [u₁.2.1 T hTM, u₂.2.1 T hTM]
  have hsurj : Function.Surjective L := by
    intro c
    obtain ⟨u, hu⟩ := exists_sum_eq_of_isMaximalNestedSet hB hmax
      (fun T ↦ if hT : T ∈ N.erase S then c ⟨T, hT⟩ else 0)
    have huHS : u ∈ HS := by
      refine ⟨fun C hC ↦ ?_, ?_⟩
      · have hCnot : C ∉ N.erase S := fun h ↦
          hmax.isNestedSet.notMem_maxSubsetsOf_univ (Finset.mem_of_mem_erase h) hC
        simpa [hCnot] using hu C (Finset.mem_union_right _ hC)
      · simpa using hu S (Finset.mem_union_left _ hSN)
    refine ⟨⟨u, huHS⟩, ?_⟩
    ext ⟨T, hTer⟩
    simpa [L, hTer] using hu T (Finset.mem_union_left _ (Finset.mem_of_mem_erase hTer))
  have hequiv : HS ≃ₗ[ℝ] ({T // T ∈ N.erase S} → ℝ) := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  rw [hequiv.finrank_eq, Module.finrank_pi, Fintype.card_coe, Finset.card_erase_of_mem hSN,
    hmax.card_eq hB]

end IrredundancyAndDimension

/-! ### 2. Delzant unimodularity in the canonical root basis -/

section DelzantUnimodularity

section MatrixDef

variable {V : Type*} [DecidableEq V]

/-- The integer incidence matrix pairing facet normals `{1_S | S ∈ N}` with the canonical
zero-sum lattice basis `{e_v - e_r | v ≠ r}` along a bijection
`e : {S // S ∈ N} ≃ {v // v ≠ r}`. -/
def nestedRootIncidenceMatrix (N : Finset (Finset V)) (r : V)
    (e : {S : Finset V // S ∈ N} ≃ {v : V // v ≠ r}) :
    Matrix {S : Finset V // S ∈ N} {S : Finset V // S ∈ N} ℤ :=
  Matrix.of fun S₁ S₂ ↦
    (if (e S₂).1 ∈ S₁.1 then (1 : ℤ) else 0) - (if r ∈ S₁.1 then (1 : ℤ) else 0)

/-- Definitional unfolding of `nestedRootIncidenceMatrix`. -/
lemma nestedRootIncidenceMatrix_def (N : Finset (Finset V)) (r : V)
    (e : {S : Finset V // S ∈ N} ≃ {v : V // v ≠ r}) :
    nestedRootIncidenceMatrix N r e =
      Matrix.of fun S₁ S₂ ↦
        (if (e S₂).1 ∈ S₁.1 then (1 : ℤ) else 0) - (if r ∈ S₁.1 then (1 : ℤ) else 0) := by rfl

@[simp, grind =]
lemma nestedRootIncidenceMatrix_apply (N : Finset (Finset V)) (r : V)
    (e : {S : Finset V // S ∈ N} ≃ {v : V // v ≠ r}) (S₁ S₂ : {S : Finset V // S ∈ N}) :
    nestedRootIncidenceMatrix N r e S₁ S₂ =
      (if (e S₂).1 ∈ S₁.1 then (1 : ℤ) else 0) - (if r ∈ S₁.1 then (1 : ℤ) else 0) := by rfl

end MatrixDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a connected building set `B`, chosen root `r : V`, and maximal nested set `N`, the sets
`{S // S ∈ N}` and `{v // v ≠ r}` are equinumerous and admit a bijection. -/
theorem nonempty_equiv_of_isMaximalNestedSet {B N : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (hmax : IsMaximalNestedSet B N) (r : V) :
    Nonempty ({S : Finset V // S ∈ N} ≃ {v : V // v ≠ r}) := by
  refine Fintype.card_eq.mp ?_
  have hcard_ne : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Fintype.card_coe, hmax.card_eq_of_isConnected hB, hcard_ne]

/-- Delzant unimodularity: for a connected building set `B`, chosen root `r : V`, and maximal
nested set `N`, the incidence matrix of `{S ∈ N}` in the canonical basis `{e_v - e_r | v ≠ r}` has
determinant `±1`. -/
theorem isUnit_det_nestedRootIncidenceMatrix {B N : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (hmax : IsMaximalNestedSet B N) (r : V)
    (e : {S : Finset V // S ∈ N} ≃ {v : V // v ≠ r}) :
    IsUnit (nestedRootIncidenceMatrix N r e).det := by
  classical
  have hcol : ∀ T : {S : Finset V // S ∈ N},
      ∃ u : V → ℤ, (∀ S ∈ N, ∑ v ∈ S, u v = if S = T.1 then 1 else 0) ∧ ∑ v : V, u v = 0 := by
    intro T
    obtain ⟨u, hu⟩ := exists_sum_eq_of_isMaximalNestedSet hB.isBuildingSet hmax
      (fun S ↦ if S = T.1 then (1 : ℤ) else 0)
    refine ⟨u, fun S hSN ↦ hu S (Finset.mem_union_left _ hSN), ?_⟩
    have huniv_not : (Finset.univ : Finset V) ≠ T.1 := fun heq ↦
      hmax.isNestedSet.notMem_maxSubsetsOf_univ T.2
        (by rw [maxSubsetsOf_univ_of_isConnected hB, Finset.mem_singleton, ← heq])
    have huniv := hu Finset.univ (Finset.mem_union_right _
      (by rw [maxSubsetsOf_univ_of_isConnected hB]; exact Finset.mem_singleton_self _))
    simpa [huniv_not] using huniv
  let Q : Matrix {S : Finset V // S ∈ N} {S : Finset V // S ∈ N} ℤ :=
    Matrix.of fun S₂ T ↦ (hcol T).choose (e S₂).1
  refine Matrix.isUnit_det_of_right_inverse (B := Q) ?_
  ext S₁ T
  rw [Matrix.mul_apply, Matrix.one_apply]
  let u := (hcol T).choose
  have huN := (hcol T).choose_spec.1
  have hu0 := (hcol T).choose_spec.2
  have hur : u r = - ∑ v : {v : V // v ≠ r}, u v.1 := by
    have hsplit : ∑ v : V, u v = u r + ∑ v ∈ Finset.univ.erase r, u v :=
      (Finset.add_sum_erase Finset.univ u (Finset.mem_univ r)).symm
    have hcoe : ∑ v : {v : V // v ≠ r}, u v.1 = ∑ v ∈ Finset.univ.erase r, u v :=
      (Finset.sum_subtype (Finset.univ.erase r) (p := (· ≠ r)) (fun v ↦ by simp) u).symm
    linarith
  have hsum_reindex : ∑ S₂ : {S : Finset V // S ∈ N},
      nestedRootIncidenceMatrix N r e S₁ S₂ * Q S₂ T =
      ∑ v : {v : V // v ≠ r},
        ((if v.1 ∈ S₁.1 then (1 : ℤ) else 0) - (if r ∈ S₁.1 then (1 : ℤ) else 0)) * u v.1 :=
    Equiv.sum_comp e fun v ↦
      ((if v.1 ∈ S₁.1 then (1 : ℤ) else 0) - (if r ∈ S₁.1 then (1 : ℤ) else 0)) * u v.1
  rw [hsum_reindex]
  have hS₁_sum : ∑ v : {v : V // v ≠ r},
      ((if v.1 ∈ S₁.1 then (1 : ℤ) else 0) - (if r ∈ S₁.1 then (1 : ℤ) else 0)) * u v.1 =
      ∑ v ∈ S₁.1, u v := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ v : {v : V // v ≠ r}, (if v.1 ∈ S₁.1 then (1 : ℤ) else 0) * u v.1 =
        ∑ v ∈ S₁.1.erase r, u v := by
      calc
        ∑ v : {v : V // v ≠ r}, (if v.1 ∈ S₁.1 then (1 : ℤ) else 0) * u v.1
          = ∑ v ∈ Finset.univ.erase r, (if v ∈ S₁.1 then (1 : ℤ) else 0) * u v :=
            (Finset.sum_subtype (Finset.univ.erase r) (p := (· ≠ r)) (fun v ↦ by simp)
              (fun v ↦ (if v ∈ S₁.1 then (1 : ℤ) else 0) * u v)).symm
        _ = ∑ v ∈ Finset.univ.erase r, if v ∈ S₁.1 then u v else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
        _ = ∑ v ∈ (Finset.univ.erase r).filter (· ∈ S₁.1), u v := by rw [Finset.sum_filter]
        _ = ∑ v ∈ S₁.1.erase r, u v := by congr 1; ext v; simp [and_comm]
    rw [h1]
    by_cases hrS : r ∈ S₁.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrS), one_mul, ← Finset.add_sum_erase S₁.1 u hrS]
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrS), zero_mul, sub_zero,
        Finset.erase_eq_of_notMem hrS]
  rw [hS₁_sum, huN S₁.1 S₁.2]
  by_cases hST : S₁ = T
  · subst hST; simp
  · have hval : S₁.1 ≠ T.1 := fun h ↦ hST (Subtype.ext h)
    simp [hST, hval]

/-- Equivalent `±1` formulation of Delzant unimodularity. -/
theorem det_nestedRootIncidenceMatrix_eq_one_or_neg_one {B N : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (hmax : IsMaximalNestedSet B N) (r : V)
    (e : {S : Finset V // S ∈ N} ≃ {v : V // v ≠ r}) :
    (nestedRootIncidenceMatrix N r e).det = 1 ∨ (nestedRootIncidenceMatrix N r e).det = -1 :=
  Int.isUnit_iff.mp (isUnit_det_nestedRootIncidenceMatrix hB hmax r e)

/-- The canonical `HyperplaneHPolytope` realizing `nestohedron B` inside the hyperplane
`{x : V → ℝ | ∑ v, x v = B.card}` with outer normals `-1_S` and upper bounds `-|(B|_S)|` for
each facet `S ∈ B.erase Finset.univ`. -/
def nestohedronHyperplaneHPolytope (B : Finset (Finset V)) :
    HyperplaneHPolytope V {S : Finset V // S ∈ B.erase Finset.univ} where
  totalSum := (B.card : ℝ)
  normal S v := if v ∈ S.1 then (-1 : ℝ) else 0
  bound S := -((restrictBuildingSet B S.1).card : ℝ)

lemma nestohedronHyperplaneHPolytope_def (B : Finset (Finset V)) :
    nestohedronHyperplaneHPolytope B =
      ⟨(B.card : ℝ), fun S v ↦ if v ∈ S.1 then (-1 : ℝ) else 0,
        fun S ↦ -((restrictBuildingSet B S.1).card : ℝ)⟩ := by rfl

@[simp, grind =]
lemma nestohedronHyperplaneHPolytope_totalSum (B : Finset (Finset V)) :
    (nestohedronHyperplaneHPolytope B).totalSum = (B.card : ℝ) := by rfl

@[simp, grind =]
lemma nestohedronHyperplaneHPolytope_normal (B : Finset (Finset V))
    (S : {S : Finset V // S ∈ B.erase Finset.univ}) (v : V) :
    (nestohedronHyperplaneHPolytope B).normal S v = if v ∈ S.1 then (-1 : ℝ) else 0 := by rfl

@[simp, grind =]
lemma nestohedronHyperplaneHPolytope_bound (B : Finset (Finset V))
    (S : {S : Finset V // S ∈ B.erase Finset.univ}) :
    (nestohedronHyperplaneHPolytope B).bound S = -((restrictBuildingSet B S.1).card : ℝ) := by rfl

private lemma nestohedronHyperplaneHPolytope_dot (B : Finset (Finset V))
    (S : {S : Finset V // S ∈ B.erase Finset.univ}) (x : V → ℝ) :
    (nestohedronHyperplaneHPolytope B).normal S ⬝ᵥ x = - ∑ v ∈ S.1, x v := by
  simp only [dotProduct, nestohedronHyperplaneHPolytope_normal, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]

/-- For a connected building set `B`, the carrier of `nestohedronHyperplaneHPolytope B` equals the
Minkowski-sum nestohedron `nestohedron B`. -/
theorem carrier_nestohedronHyperplaneHPolytope {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) :
    (nestohedronHyperplaneHPolytope B).carrier = nestohedron B := by
  rw [nestohedron_eq_hyperplane_inter_halfspaces_of_isConnected hB]
  ext x
  simp only [HyperplaneHPolytope.mem_carrier_iff, nestohedronHyperplaneHPolytope_totalSum,
    nestohedronHyperplaneHPolytope_dot, nestohedronHyperplaneHPolytope_bound, neg_le_neg_iff,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, mem_nestohedronHalfspace_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun S hS ↦ h2 ⟨S, hS⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun S ↦ h2 S.1 S.2⟩⟩

/-- For a connected building set `B`, the face intersection of `nestohedronHyperplaneHPolytope B`
equals `nestohedron B ∩ ⋂ S ∈ σ, nestohedronFacet B S.1`. -/
theorem faceSet_nestohedronHyperplaneHPolytope {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (σ : Finset {S : Finset V // S ∈ B.erase Finset.univ}) :
    (nestohedronHyperplaneHPolytope B).faceSet σ =
      nestohedron B ∩ ⋂ S ∈ σ, nestohedronFacet B S.1 := by
  ext x
  simp only [HyperplaneHPolytope.mem_faceSet_iff, carrier_nestohedronHyperplaneHPolytope hB,
    nestohedronHyperplaneHPolytope_dot, nestohedronHyperplaneHPolytope_bound, neg_inj,
    Set.mem_inter_iff, Set.mem_iInter, mem_nestohedronFacet_iff]
  exact ⟨fun ⟨hxP, hσ⟩ ↦ ⟨hxP, fun S hS ↦ ⟨hxP, hσ S hS⟩⟩,
    fun ⟨hxP, hσ⟩ ↦ ⟨hxP, fun S hS ↦ (hσ S hS).2⟩⟩

/-- Face nonemptiness of `nestohedronHyperplaneHPolytope B` is equivalent to nestedness of the
facet subset `σ`. -/
theorem nonempty_faceSet_nestohedronHyperplaneHPolytope_iff {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (σ : Finset {S : Finset V // S ∈ B.erase Finset.univ}) :
    ((nestohedronHyperplaneHPolytope B).faceSet σ).Nonempty ↔
      IsNestedSet B (σ.map (Function.Embedding.subtype _)) := by
  have hsub : σ.map (Function.Embedding.subtype _) ⊆ B \ maxSubsetsOf B Finset.univ := by
    rw [sdiff_maxSubsetsOf_univ_of_isConnected hB]
    intro S hS
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp hS
    exact f.2
  rw [← nonempty_iInter_nestohedronFacet_iff_isNestedSet hB.isBuildingSet hsub]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · rw [HyperplaneHPolytope.mem_faceSet_iff, carrier_nestohedronHyperplaneHPolytope hB] at hx
    simp only [Set.mem_iInter, Finset.mem_map, Function.Embedding.coe_subtype,
      mem_nestohedronFacet_iff]
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hx.1, by simpa [nestohedronHyperplaneHPolytope_dot] using hx.2 f hf⟩
  · by_cases hne : σ.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hne
      simp only [Set.mem_iInter, Finset.mem_map, Function.Embedding.coe_subtype,
        mem_nestohedronFacet_iff] at hx
      refine ⟨x, ?_⟩
      rw [HyperplaneHPolytope.mem_faceSet_iff, carrier_nestohedronHyperplaneHPolytope hB]
      refine ⟨(hx f₀.1 ⟨f₀, hf₀, rfl⟩).1, fun f hf ↦ ?_⟩
      simpa [nestohedronHyperplaneHPolytope_dot] using (hx f.1 ⟨f, hf, rfl⟩).2
    · refine ⟨nestohedronBarycenter B, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, HyperplaneHPolytope.mem_faceSet_iff,
        carrier_nestohedronHyperplaneHPolytope hB]
      exact ⟨nestohedronBarycenter_mem hB.isBuildingSet, fun _ h ↦ by simp at h⟩

/-- Integer outer normal vector of the coordinate-reduced nestohedron in the root basis
`{e_v - e_r | v ≠ r}` via `e : Fin n ≃ {v : V // v ≠ r}`. -/
def nestohedronGeomIntNormal {n : ℕ} (B : Finset (Finset V)) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (S : {S : Finset V // S ∈ B.erase Finset.univ}) : Fin n → ℤ :=
  fun i ↦ (if r ∈ S.1 then (1 : ℤ) else 0) - (if (e i).1 ∈ S.1 then (1 : ℤ) else 0)

/-- Coordinate evaluation of `nestohedronGeomIntNormal`. -/
lemma nestohedronGeomIntNormal_apply {n : ℕ} (B : Finset (Finset V)) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (S : {S : Finset V // S ∈ B.erase Finset.univ}) (i : Fin n) :
    nestohedronGeomIntNormal B r e S i =
      (if r ∈ S.1 then (1 : ℤ) else 0) - (if (e i).1 ∈ S.1 then (1 : ℤ) else 0) := by
  rfl

/-- The coordinate-reduced `GeomHPolytope` of `nestohedron B` in the root basis
`{e_v - e_r | v ≠ r}` via `e : Fin n ≃ {v : V // v ≠ r}`. -/
def nestohedronGeomHPolytope {n : ℕ} (B : Finset (Finset V)) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) :
    GeomHPolytope {S : Finset V // S ∈ B.erase Finset.univ} n :=
  (nestohedronHyperplaneHPolytope B).toGeomHPolytope r e

lemma nestohedronGeomHPolytope_def {n : ℕ} (B : Finset (Finset V)) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) :
    nestohedronGeomHPolytope B r e = (nestohedronHyperplaneHPolytope B).toGeomHPolytope r e := by
  rfl

lemma nestohedronGeomHPolytope_normal_eq {n : ℕ} (B : Finset (Finset V)) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (S : {S : Finset V // S ∈ B.erase Finset.univ}) :
    (nestohedronGeomHPolytope B r e).normal S =
      GeomHPolytope.intVecToReal (nestohedronGeomIntNormal B r e S) := by
  ext i
  simp only [nestohedronGeomHPolytope, HyperplaneHPolytope.toGeomHPolytope_normal,
    nestohedronHyperplaneHPolytope_normal, GeomHPolytope.intVecToReal_apply,
    nestohedronGeomIntNormal, Int.cast_sub]
  split_ifs <;> norm_num

/-- Face nonemptiness of `nestohedronGeomHPolytope B r e` equals nestedness in `B`. -/
theorem nonempty_faceSet_nestohedronGeomHPolytope_iff {n : ℕ} {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (r : V) (e : Fin n ≃ {v : V // v ≠ r})
    (σ : Finset {S : Finset V // S ∈ B.erase Finset.univ}) :
    ((nestohedronGeomHPolytope B r e).faceSet σ).Nonempty ↔
      IsNestedSet B (σ.map (Function.Embedding.subtype _)) := by
  rw [nestohedronGeomHPolytope_def, HyperplaneHPolytope.nonempty_faceSet_toGeomHPolytope_iff,
    nonempty_faceSet_nestohedronHyperplaneHPolytope_iff hB]

private lemma isUnimodularBasis_nestohedronGeomIntNormal {n : ℕ} {B N : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (hmax : IsMaximalNestedSet B N) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r})
    (eN : Fin n ≃ {S : {S : Finset V // S ∈ B.erase Finset.univ} // S.1 ∈ N}) :
    IsUnimodularBasis (fun i : Fin n ↦ nestohedronGeomIntNormal B r e (eN i).1) := by
  classical
  let eSN : {S : Finset V // S ∈ N} ≃ {v : V // v ≠ r} :=
    { toFun := fun S ↦ e (eN.symm ⟨⟨S.1,
        (hB.isNestedSet_iff_erase_univ.mp hmax.isNestedSet).1 S.2⟩, S.2⟩)
      invFun := fun v ↦ ⟨(eN (e.symm v)).1.1, (eN (e.symm v)).2⟩
      left_inv := fun S ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ by simp }
  have hunit := isUnit_det_nestedRootIncidenceMatrix hB hmax r eSN
  let eIdx : Fin n ≃ {S : Finset V // S ∈ N} := e.trans eSN.symm
  have heIdx_val : ∀ i : Fin n, (eIdx i).1 = (eN i).1.1 := fun i ↦ by
    simp [eIdx, eSN]
  have heSN_eIdx : ∀ j : Fin n, eSN (eIdx j) = e j := fun j ↦ by
    simp [eIdx]
  have hM : (Matrix.of fun i j : Fin n ↦ nestohedronGeomIntNormal B r e (eN i).1 j) =
      -(Matrix.reindex eIdx.symm eIdx.symm (nestedRootIncidenceMatrix N r eSN)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, nestedRootIncidenceMatrix_apply, nestohedronGeomIntNormal, heIdx_val,
      heSN_eIdx]
    ring
  rw [isUnimodularBasis_iff, hM, Matrix.det_neg, Matrix.det_reindex_self]
  exact (isUnit_one.neg.pow _).mul hunit

/-- **Proposition 3 (Geometric Delzant theorem in the root basis)**: for every connected building
set `B` on finite `V`, root `r : V`, and bijection `e : Fin n ≃ {v : V // v ≠ r}`, the
coordinate-reduced nestohedron `nestohedronGeomHPolytope B r e` is Delzant in the standard basis
`ℤⁿ ⊆ ℝⁿ` (`GeomHPolytope.IsDelzantInStdBasis`). -/
theorem isDelzantInStdBasis_nestohedronGeomHPolytope {n : ℕ} {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (r : V) (e : Fin n ≃ {v : V // v ≠ r}) :
    (nestohedronGeomHPolytope B r e).IsDelzantInStdBasis (nestohedronGeomIntNormal B r e) := by
  classical
  let P := nestohedronGeomHPolytope B r e
  have hcardV : n = Fintype.card V - 1 := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h1
    exact h1
  have hbdd : Bornology.IsBounded P.carrier := by
    have hcomp : IsCompact (nestohedron B) := isCompact_nestohedron B
    have hproj_cont : Continuous (HyperplaneHPolytope.projPoint e) :=
      continuous_pi fun i ↦ by
        simpa only [HyperplaneHPolytope.projPoint_apply] using continuous_apply (e i).1
    have hsub : P.carrier ⊆ HyperplaneHPolytope.projPoint e '' nestohedron B := fun y hy ↦ by
      refine ⟨HyperplaneHPolytope.liftPoint (B.card : ℝ) r e y, ?_,
        HyperplaneHPolytope.projPoint_liftPoint _ r e y⟩
      rw [← carrier_nestohedronHyperplaneHPolytope hB]
      exact (HyperplaneHPolytope.liftPoint_mem_carrier_iff
        (nestohedronHyperplaneHPolytope B) r e y).mpr hy
    exact (hcomp.image hproj_cont).isBounded.subset hsub
  have hint : P.strictInterior.Nonempty := by
    let x₀ := nestohedronBarycenter B
    refine ⟨HyperplaneHPolytope.projPoint e x₀, GeomHPolytope.mem_strictInterior_iff.mpr fun S ↦ ?_⟩
    have hx₀_sum : ∑ v : V, x₀ v = (B.card : ℝ) := by
      have hx₀_mem : x₀ ∈ nestohedron B := nestohedronBarycenter_mem hB.isBuildingSet
      rw [← carrier_nestohedronHyperplaneHPolytope hB,
        HyperplaneHPolytope.mem_carrier_iff] at hx₀_mem
      exact hx₀_mem.1
    dsimp only [P]
    rw [nestohedronGeomHPolytope_def, HyperplaneHPolytope.dotProduct_toGeomHPolytope_eq,
      HyperplaneHPolytope.toGeomHPolytope_bound, nestohedronHyperplaneHPolytope_totalSum,
      HyperplaneHPolytope.liftPoint_projPoint _ r e hx₀_sum, sub_lt_sub_iff_right,
      nestohedronHyperplaneHPolytope_dot, nestohedronHyperplaneHPolytope_bound, neg_lt_neg_iff]
    exact card_restrictBuildingSet_lt_sum_nestohedronBarycenter hB.isBuildingSet
      (by rw [sdiff_maxSubsetsOf_univ_of_isConnected hB]; exact S.2)
  have hirr : ∀ S : {S : Finset V // S ∈ B.erase Finset.univ},
      ∃ y ∈ P.carrier, P.activeFacets y = {S} := by
    intro S
    have hS' : S.1 ∈ B \ maxSubsetsOf B Finset.univ := by
      rw [sdiff_maxSubsetsOf_univ_of_isConnected hB]; exact S.2
    obtain ⟨x, hxF, hstrict⟩ := exists_mem_nestohedronFacet_strict hB.isBuildingSet hS'
    have hxP : x ∈ (nestohedronHyperplaneHPolytope B).carrier := by
      rw [carrier_nestohedronHyperplaneHPolytope hB]; exact (mem_nestohedronFacet_iff.mp hxF).1
    have hx_sum : ∑ v : V, x v = (B.card : ℝ) :=
      (HyperplaneHPolytope.mem_carrier_iff.mp hxP).1
    let y := HyperplaneHPolytope.projPoint e x
    have hyP : y ∈ P.carrier :=
      (HyperplaneHPolytope.liftPoint_mem_carrier_iff
        (nestohedronHyperplaneHPolytope B) r e y).mp <| by
        rwa [nestohedronHyperplaneHPolytope_totalSum,
          HyperplaneHPolytope.liftPoint_projPoint _ r e hx_sum]
    refine ⟨y, hyP, ?_⟩
    ext T
    simp only [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
    dsimp only [P, y]
    rw [nestohedronGeomHPolytope_def, HyperplaneHPolytope.dotProduct_toGeomHPolytope_eq,
      HyperplaneHPolytope.toGeomHPolytope_bound, nestohedronHyperplaneHPolytope_totalSum,
      HyperplaneHPolytope.liftPoint_projPoint _ r e hx_sum, sub_left_inj,
      nestohedronHyperplaneHPolytope_dot, nestohedronHyperplaneHPolytope_bound, neg_inj]
    refine ⟨fun heq ↦ ?_, fun hTS ↦ hTS ▸ (mem_nestohedronFacet_iff.mp hxF).2⟩
    by_contra hne
    have hT' : T.1 ∈ B \ maxSubsetsOf B Finset.univ := by
      rw [sdiff_maxSubsetsOf_univ_of_isConnected hB]; exact T.2
    have hlt := hstrict T.1 hT' (fun h ↦ hne (Subtype.ext h))
    linarith
  have hli : ∀ σ : Finset {S : Finset V // S ∈ B.erase Finset.univ},
      (P.faceSet σ).Nonempty → LinearIndependent ℝ (fun f : σ ↦ P.normal f.1) := by
    intro σ hσ
    have hnest : IsNestedSet B (σ.map (Function.Embedding.subtype _)) :=
      (nonempty_faceSet_nestohedronGeomHPolytope_iff hB r e σ).mp hσ
    obtain ⟨Nmax, hmax, hsub⟩ := exists_isMaximalNestedSet_superset hnest
    let σmax : Finset {S : Finset V // S ∈ B.erase Finset.univ} :=
      Finset.univ.filter fun f ↦ f.1 ∈ Nmax
    have hσmax_card : σmax.card = n := by
      have hbij : σmax.card = Nmax.card := Finset.card_bij (fun f _ ↦ f.1)
        (fun _ hf ↦ (Finset.mem_filter.mp hf).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ ⟨⟨S, (hB.isNestedSet_iff_erase_univ.mp hmax.isNestedSet).1 hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩)
      rw [hbij, hmax.card_eq_of_isConnected hB, hcardV]
    obtain ⟨eN⟩ := Fintype.card_eq.mp (show Fintype.card (Fin n) =
        Fintype.card {S : {S : Finset V // S ∈ B.erase Finset.univ} // S.1 ∈ Nmax} by
      rw [Fintype.card_fin, ← hσmax_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun f ↦ ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
          invFun := fun f ↦ ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
    have huni := isUnimodularBasis_nestohedronGeomIntNormal hB hmax r e eN
    have hli_max := huni.linearIndependent_real
    let emb : σ → Fin n := fun f ↦
      eN.symm ⟨f.1, hsub (Finset.mem_map.mpr ⟨f.1, f.2, rfl⟩)⟩
    have hfun : (fun f : σ ↦ P.normal f.1) =
        (fun i : Fin n ↦ fun k : Fin n ↦
          (nestohedronGeomIntNormal B r e (eN i).1 k : ℝ)) ∘ emb := by
      ext f k
      simp [P, emb, nestohedronGeomHPolytope_normal_eq, GeomHPolytope.intVecToReal_apply]
    rw [hfun]
    exact hli_max.comp emb fun _ _ h ↦ Subtype.ext (by
      simpa [emb] using congrArg (fun i ↦ (eN i).1) h)
  refine ⟨⟨hbdd, hint, hirr, hli⟩, nestohedronGeomHPolytope_normal_eq B r e, fun w hw ↦ ?_⟩
  obtain ⟨hwP, hwcard⟩ := GeomHPolytope.mem_vertices_iff.mp hw
  have hσne : (P.faceSet (P.activeFacets w)).Nonempty :=
    ⟨w, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hwP).mp Finset.Subset.rfl⟩
  have hnest : IsNestedSet B ((P.activeFacets w).map (Function.Embedding.subtype _)) :=
    (nonempty_faceSet_nestohedronGeomHPolytope_iff hB r e _).mp hσne
  have hmax : IsMaximalNestedSet B ((P.activeFacets w).map (Function.Embedding.subtype _)) := by
    rw [isMaximalNestedSet_iff_card_eq hB.isBuildingSet]
    refine ⟨hnest, ?_⟩
    rw [Finset.card_map, hwcard, maxSubsetsOf_univ_of_isConnected hB, Finset.card_singleton, hcardV]
  obtain ⟨eW⟩ := Fintype.card_eq.mp (show Fintype.card (Fin n) = Fintype.card (P.activeFacets w) by
    rw [Fintype.card_fin, Fintype.card_coe, hwcard])
  let eN : Fin n ≃ {S : {S : Finset V // S ∈ B.erase Finset.univ} //
      S.1 ∈ (P.activeFacets w).map (Function.Embedding.subtype _)} :=
    eW.trans
      { toFun := fun f ↦ ⟨f.1, Finset.mem_map.mpr ⟨f.1, f.2, rfl⟩⟩
        invFun := fun f ↦ ⟨f.1, by
          obtain ⟨g, hg, hgf⟩ := Finset.mem_map.mp f.2
          exact Subtype.ext hgf ▸ hg⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine ⟨eW, isUnimodularBasis_nestohedronGeomIntNormal hB hmax r e eN⟩

/-- **Proposition 3 (`TauCeti.Toric.IsDelzant` bridge)**: for every connected building set `B` on
finite `V`, root `r : V`, and bijection `e : Fin n ≃ {v : V // v ≠ r}`, the inward facet
presentation of `nestohedronGeomHPolytope B r e` satisfies `TauCeti.Toric.IsDelzant`. -/
theorem tauCeti_isDelzant_nestohedronGeomHPolytope {n : ℕ} {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (r : V) (e : Fin n ≃ {v : V // v ≠ r}) :
    TauCeti.Toric.IsDelzant ((Int.castAddHom ℝ).compLeft (Fin n))
      (fun f : {S : Finset V // S ∈ B.erase Finset.univ} ↦ -nestohedronGeomIntNormal B r e f)
      (fun f : {S : Finset V // S ∈ B.erase Finset.univ} ↦
        -(nestohedronGeomHPolytope B r e).bound f) :=
  (GeomHPolytope.isDelzantInStdBasis_iff_tauCeti_isDelzant
    (P := nestohedronGeomHPolytope B r e) (v := nestohedronGeomIntNormal B r e)
    (nestohedronGeomHPolytope_normal_eq B r e)).mp
    (isDelzantInStdBasis_nestohedronGeomHPolytope hB r e)

end DelzantUnimodularity

/-! ### 3. Geometric flagness of graph-associahedra -/

section GeometricFlagness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Geometric flagness of graph-associahedra: for any simple graph `G`, a family `N` of facets
of `graphAssociahedron G` has nonempty total intersection if and only if its facets intersect
pairwise. -/
theorem nonempty_iInter_nestohedronFacet_graphicalBuildingSet_iff_pairwise
    (G : SimpleGraph V) {N : Finset (Finset V)}
    (hNsub : N ⊆ graphicalBuildingSet G \ maxSubsetsOf (graphicalBuildingSet G) Finset.univ) :
    (⋂ S ∈ N, nestohedronFacet (graphicalBuildingSet G) S).Nonempty ↔
      ∀ S₁ ∈ N, ∀ S₂ ∈ N,
        (nestohedronFacet (graphicalBuildingSet G) S₁ ∩
          nestohedronFacet (graphicalBuildingSet G) S₂).Nonempty := by
  have hBG : IsBuildingSet (graphicalBuildingSet G) := isBuildingSet_graphicalBuildingSet G
  refine ⟨fun ⟨x, hx⟩ S₁ h₁ S₂ h₂ ↦ ?_, fun hpair ↦ ?_⟩
  · simp only [Set.mem_iInter] at hx
    exact ⟨x, hx S₁ h₁, hx S₂ h₂⟩
  · rw [nonempty_iInter_nestohedronFacet_iff_isNestedSet hBG hNsub]
    have hpair_nest : ∀ S₁ ∈ N, ∀ S₂ ∈ N, IsNestedSet (graphicalBuildingSet G) {S₁, S₂} := by
      intro S₁ h₁ S₂ h₂
      have hsub2 : ({S₁, S₂} : Finset (Finset V)) ⊆
          graphicalBuildingSet G \ maxSubsetsOf (graphicalBuildingSet G) Finset.univ :=
        Finset.insert_subset_iff.mpr ⟨hNsub h₁, Finset.singleton_subset_iff.mpr (hNsub h₂)⟩
      rw [← nonempty_iInter_nestohedronFacet_iff_isNestedSet hBG hsub2]
      obtain ⟨x, hx₁, hx₂⟩ := hpair S₁ h₁ S₂ h₂
      refine ⟨x, ?_⟩
      simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      · exact hx₁
      · exact hx₂
    refine isNestedSet_iff.mpr ⟨hNsub, isPairwiseCompatible_iff.mpr fun S₁ S₂ h₁ h₂ ↦ ?_, ?_⟩
    · exact isPairwiseCompatible_iff.mp (hpair_nest S₁ h₁ S₂ h₂).pairwiseCompatible
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [hasNoDisjointUnionIn_graphicalBuildingSet_iff (hNsub.trans Finset.sdiff_subset)]
      intro S₁ S₂ h₁ h₂ hne hdisj
      exact ((isNestedSet_pair_iff hne).mp (hpair_nest S₁ h₁ S₂ h₂)).2.2.2 hdisj

end GeometricFlagness

/-! ### 4. Simplex, permutohedron, and associahedron witnesses -/

section Witnesses

private lemma restrictBuildingSet_singleton_card {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} (hB : IsBuildingSet B) (v : V) :
    (restrictBuildingSet B {v}).card = 1 := by
  have heq : restrictBuildingSet B {v} = {{v}} := by
    ext S
    rw [mem_restrictBuildingSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hSB, hsub⟩ ↦ ?_, ?_⟩
    · exact (Finset.subset_singleton_iff.mp hsub).resolve_left (hB.nonempty_of_mem hSB).ne_empty
    · rintro rfl
      exact ⟨hB.singleton_mem v, Finset.Subset.rfl⟩
  rw [heq, Finset.card_singleton]

private lemma restrictBuildingSet_pair_card {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} (hB : IsBuildingSet B) {u v : V} (huv : u ≠ v)
    (hp : ({u, v} : Finset V) ∈ B) :
    (restrictBuildingSet B {u, v}).card = 3 := by
  have heq : restrictBuildingSet B {u, v} = {{u}, {v}, {u, v}} := by
    ext S
    rw [mem_restrictBuildingSet_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hSB, hsub⟩ ↦ ?_, ?_⟩
    · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · refine Or.inr (Or.inr (Finset.Subset.antisymm hsub ?_))
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · exact (Finset.mem_singleton.mp hx') ▸ hv
      · refine Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hu))
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact Finset.mem_singleton_self _
        · exact (hv ((Finset.mem_singleton.mp hx') ▸ hx)).elim
      · refine Or.inr (Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hv)))
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact (hu hx).elim
        · exact hx'
      · obtain ⟨x, hx⟩ := hB.nonempty_of_mem hSB
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact (hu hx).elim
        · exact (hv ((Finset.mem_singleton.mp hx') ▸ hx)).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨hB.singleton_mem u, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
      · exact ⟨hB.singleton_mem v, Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      · exact ⟨hp, Finset.Subset.rfl⟩
  rw [heq, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; exact huv (Finset.singleton_injective (by
      have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair huv] at this
      omega))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ huv (Finset.singleton_injective h), fun h ↦ ?_⟩
    have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair huv] at this
    omega

/-- Exact coordinate description of the simplex nestohedron on any nontrivial finite type `V`. -/
theorem nestohedron_simplexBuildingSet_eq (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V] :
    nestohedron (simplexBuildingSet V) =
      {x : V → ℝ | ∑ v : V, x v = (Fintype.card V + 1 : ℝ) ∧ ∀ v : V, 1 ≤ x v} := by
  have hconn := isConnectedBuildingSet_simplexBuildingSet V
  have huniv_not : (Finset.univ : Finset V) ∉ singletonsBuildingSet V := by
    rw [mem_singletonsBuildingSet_iff]
    rintro ⟨v, hv⟩
    obtain ⟨w, hne⟩ := exists_ne v
    exact hne (Finset.mem_singleton.mp (hv ▸ Finset.mem_univ w))
  have hcard : (simplexBuildingSet V).card = Fintype.card V + 1 := by
    rw [simplexBuildingSet_def, Finset.card_insert_of_notMem huniv_not, singletonsBuildingSet_def,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  have herase : (simplexBuildingSet V).erase Finset.univ = singletonsBuildingSet V := by
    rw [simplexBuildingSet_def, Finset.erase_insert huniv_not]
  rw [nestohedron_eq_hyperplane_inter_halfspaces_of_isConnected hconn, herase, hcard]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, mem_nestohedronHalfspace_iff,
    mem_singletonsBuildingSet_iff, Nat.cast_add, Nat.cast_one]
  refine ⟨fun ⟨hsum, hF⟩ ↦ ⟨hsum, fun v ↦ ?_⟩, fun ⟨hsum, hge⟩ ↦ ⟨hsum, fun S ⟨v, hv⟩ ↦ ?_⟩⟩
  · have h := hF {v} ⟨v, rfl⟩
    rw [restrictBuildingSet_singleton_card hconn.isBuildingSet v, Nat.cast_one,
      Finset.sum_singleton] at h
    exact h
  · subst hv
    rw [restrictBuildingSet_singleton_card hconn.isBuildingSet v, Nat.cast_one,
      Finset.sum_singleton]
    exact hge v

/-- Pentagon witness: `(1, 2, 3)` belongs to the 2-dimensional Stasheff associahedron
`associahedron 3` and `associahedron 3` has affine dimension `2`. -/
private theorem associahedron_three_witness :
    (![1, 2, 3] : Fin 3 → ℝ) ∈ associahedron 3 ∧
      Module.finrank ℝ (affineSpan ℝ (associahedron 3)).direction = 2 := by
  have hconn := isConnectedBuildingSet_associahedronBuildingSet (n := 3) (by decide)
  have hB3 : associahedronBuildingSet 3 =
      {{0}, {1}, {2}, {0, 1}, {1, 2}, (Finset.univ : Finset (Fin 3))} := by
    ext S
    rw [mem_associahedronBuildingSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, le_rfl, by decide⟩
      · exact ⟨1, 1, le_rfl, by decide⟩
      · exact ⟨2, 2, le_rfl, by decide⟩
      · exact ⟨0, 1, by decide, by decide⟩
      · exact ⟨1, 2, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide⟩
  refine ⟨?_, ?_⟩
  · rw [associahedron_def, nestohedron_eq_hyperplane_inter_halfspaces_of_isConnected hconn]
    refine ⟨?_, Set.mem_iInter.mpr fun S ↦ Set.mem_iInter.mpr fun hS ↦ ?_⟩
    · have hcard : (associahedronBuildingSet 3).card = 6 := by rw [hB3]; decide
      rw [Set.mem_ofPred_eq, hcard, Fin.sum_univ_three]
      norm_num
    · rw [mem_nestohedronHalfspace_iff]
      have hS' : S ∈ ({({0} : Finset (Fin 3)), {1}, {2}, {0, 1}, {1, 2}} :
          Finset (Finset (Fin 3))) := by
        have heq : (associahedronBuildingSet 3).erase Finset.univ =
            {{0}, {1}, {2}, {0, 1}, {1, 2}} := by rw [hB3]; decide
        exact heq ▸ hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
      rcases hS' with rfl | rfl | rfl | rfl | rfl
      · rw [restrictBuildingSet_singleton_card hconn.isBuildingSet 0]; norm_num
      · rw [restrictBuildingSet_singleton_card hconn.isBuildingSet 1]; norm_num
      · rw [restrictBuildingSet_singleton_card hconn.isBuildingSet 2]; norm_num
      · rw [restrictBuildingSet_pair_card hconn.isBuildingSet (by decide)
          (by rw [hB3]; decide), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        norm_num
      · rw [restrictBuildingSet_pair_card hconn.isBuildingSet (by decide)
          (by rw [hB3]; decide), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        norm_num
  · rw [associahedron_def, finrank_direction_affineSpan_nestohedron_eq hconn.isBuildingSet,
      maxSubsetsOf_univ_of_isConnected hconn, Finset.card_singleton, Fintype.card_fin]

/-- Hexagon witness: `(1, 2, 4)` belongs to the 2-dimensional permutohedron on `Fin 3` and the
permutohedron has affine dimension `2`. -/
private theorem permutohedron_three_witness :
    (![1, 2, 4] : Fin 3 → ℝ) ∈ nestohedron (permutohedronBuildingSet (Fin 3)) ∧
      Module.finrank ℝ (affineSpan ℝ (nestohedron (permutohedronBuildingSet (Fin 3)))).direction =
        2 := by
  have hconn := isConnectedBuildingSet_permutohedronBuildingSet (Fin 3)
  have hP3 : permutohedronBuildingSet (Fin 3) =
      {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, (Finset.univ : Finset (Fin 3))} := by
    ext S
    rw [mem_permutohedronBuildingSet_iff]
    revert S; decide
  refine ⟨?_, ?_⟩
  · rw [nestohedron_eq_hyperplane_inter_halfspaces_of_isConnected hconn]
    refine ⟨?_, Set.mem_iInter.mpr fun S ↦ Set.mem_iInter.mpr fun hS ↦ ?_⟩
    · have hcard : (permutohedronBuildingSet (Fin 3)).card = 7 := by rw [hP3]; decide
      rw [Set.mem_ofPred_eq, hcard, Fin.sum_univ_three]
      norm_num
    · rw [mem_nestohedronHalfspace_iff]
      have hS' : S ∈ ({({0} : Finset (Fin 3)), {1}, {2}, {0, 1}, {0, 2}, {1, 2}} :
          Finset (Finset (Fin 3))) := by
        have heq : (permutohedronBuildingSet (Fin 3)).erase Finset.univ =
            {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by rw [hP3]; decide
        exact heq ▸ hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
      rcases hS' with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [restrictBuildingSet_singleton_card hconn.isBuildingSet 0]; norm_num
      · rw [restrictBuildingSet_singleton_card hconn.isBuildingSet 1]; norm_num
      · rw [restrictBuildingSet_singleton_card hconn.isBuildingSet 2]; norm_num
      · rw [restrictBuildingSet_pair_card hconn.isBuildingSet (by decide)
          (by rw [hP3]; decide), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        norm_num
      · rw [restrictBuildingSet_pair_card hconn.isBuildingSet (by decide)
          (by rw [hP3]; decide), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        norm_num
      · rw [restrictBuildingSet_pair_card hconn.isBuildingSet (by decide)
          (by rw [hP3]; decide), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        norm_num
  · rw [finrank_direction_affineSpan_nestohedron_eq hconn.isBuildingSet,
      maxSubsetsOf_univ_of_isConnected hconn, Finset.card_singleton, Fintype.card_fin]

/-- Geometric non-flagness witness: on `simplexBuildingSet (Fin 3)`, the three singleton facets
intersect pairwise yet have empty triple intersection. -/
theorem simplexBuildingSet_three_non_flag_facets :
    (∀ i j : Fin 3,
      (nestohedronFacet (simplexBuildingSet (Fin 3)) {i} ∩
        nestohedronFacet (simplexBuildingSet (Fin 3)) {j}).Nonempty) ∧
      (⋂ i : Fin 3, nestohedronFacet (simplexBuildingSet (Fin 3)) {i}) = ∅ := by
  have hB := isBuildingSet_simplexBuildingSet (Fin 3)
  have hconn := isConnectedBuildingSet_simplexBuildingSet (Fin 3)
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hsub : ({({i} : Finset (Fin 3)), {j}} : Finset (Finset (Fin 3))) ⊆
        simplexBuildingSet (Fin 3) \ maxSubsetsOf (simplexBuildingSet (Fin 3)) Finset.univ := by
      rw [sdiff_maxSubsetsOf_univ_of_isConnected hconn]
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rw [Finset.mem_erase, mem_simplexBuildingSet_iff]
      rcases hS with rfl | rfl
      · exact ⟨fun heq ↦ by
          have := congrArg Finset.card heq; simp at this, Or.inr ⟨i, rfl⟩⟩
      · exact ⟨fun heq ↦ by
          have := congrArg Finset.card heq; simp at this, Or.inr ⟨j, rfl⟩⟩
    have hnest : IsNestedSet (simplexBuildingSet (Fin 3)) {{i}, {j}} := by
      by_cases hij : i = j
      · subst hij
        rw [Finset.pair_eq_singleton, isNestedSet_singleton_iff]
        exact hsub (Finset.mem_insert_self _ _)
      · have hne : ({i} : Finset (Fin 3)) ≠ {j} := fun h ↦ hij (Finset.singleton_injective h)
        rw [isNestedSet_pair_iff hne]
        refine ⟨hsub (Finset.mem_insert_self _ _),
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          areCompatible_iff.mpr (Or.inr (Or.inr (Finset.disjoint_singleton.mpr hij))),
          fun _ hmem ↦ ?_⟩
        rw [mem_simplexBuildingSet_iff] at hmem
        have hcard2 : ({i} ∪ {j} : Finset (Fin 3)).card = 2 := by
          rw [Finset.singleton_union, Finset.card_pair hij]
        rcases hmem with huniv | ⟨w, hw⟩
        · have h3 : ({i} ∪ {j} : Finset (Fin 3)).card = 3 := by rw [huniv]; decide
          omega
        · have h1 : ({i} ∪ {j} : Finset (Fin 3)).card = 1 := by rw [hw, Finset.card_singleton]
          omega
    obtain ⟨x, hx⟩ := (nonempty_iInter_nestohedronFacet_iff_isNestedSet hB hsub).mpr hnest
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hx
    exact ⟨x, hx {i} (Or.inl rfl), hx {j} (Or.inr rfl)⟩
  · ext x
    simp only [Set.mem_iInter, mem_nestohedronFacet_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxP : x ∈ nestohedron (simplexBuildingSet (Fin 3)) := (hx 0).1
    rw [nestohedron_simplexBuildingSet_eq] at hxP
    have hsum : x 0 + x 1 + x 2 = 4 := by
      have := hxP.1
      rw [Fin.sum_univ_three, Fintype.card_fin] at this
      norm_num at this
      exact this
    have h0 : x 0 = 1 := by
      have h := (hx 0).2
      rw [Finset.sum_singleton, restrictBuildingSet_singleton_card hB 0, Nat.cast_one] at h
      exact h
    have h1 : x 1 = 1 := by
      have h := (hx 1).2
      rw [Finset.sum_singleton, restrictBuildingSet_singleton_card hB 1, Nat.cast_one] at h
      exact h
    have h2 : x 2 = 1 := by
      have h := (hx 2).2
      rw [Finset.sum_singleton, restrictBuildingSet_singleton_card hB 2, Nat.cast_one] at h
      exact h
    linarith

end Witnesses

end PaperLib.Nestohedron
